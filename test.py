#!/usr/bin/env python3
import random, subprocess, os, sys, tempfile

def ref_run(commands):
    # reference: dict index -> sorted set of values (sorted list)
    data = {}  # index -> list of values (sorted, unique)
    out = []
    for c in commands:
        parts = c.split()
        if parts[0] == 'insert':
            idx, val = parts[1], int(parts[2])
            lst = data.setdefault(idx, [])
            if val not in lst:
                # insert keeping sorted
                import bisect
                bisect.insort(lst, val)
        elif parts[0] == 'delete':
            idx, val = parts[1], int(parts[2])
            lst = data.get(idx)
            if lst and val in lst:
                lst.remove(val)
        elif parts[0] == 'find':
            idx = parts[1]
            lst = data.get(idx)
            if not lst:
                out.append("null")
            else:
                out.append(" ".join(str(v) for v in lst))
    return out

def gen_commands(n, nidx=20, maxval=1000, seed=0):
    random.seed(seed)
    cmds = []
    for _ in range(n):
        r = random.random()
        idx = "k%d" % random.randint(0, nidx)
        if r < 0.45:
            cmds.append("insert %s %d" % (idx, random.randint(-maxval, maxval)))
        elif r < 0.70:
            cmds.append("delete %s %d" % (idx, random.randint(-maxval, maxval)))
        else:
            cmds.append("find %s" % idx)
    return cmds

def run_once(cmds, wd):
    inp = str(len(cmds)) + "\n" + "\n".join(cmds) + "\n"
    code_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "code")
    p = subprocess.run([code_path], input=inp, capture_output=True, text=True, cwd=wd)
    return p.stdout

def main(n=2000, seed=1):
    wd = tempfile.mkdtemp()
    # ensure clean db
    dbp = os.path.join(wd, "bpt.db")
    if os.path.exists(dbp): os.remove(dbp)

    # build commands
    cmds = gen_commands(n, seed=seed)
    expected = ref_run(cmds)

    # single run
    got = run_once(cmds, wd).split("\n")
    # remove trailing empty
    while got and got[-1] == "":
        got.pop()
    if got == expected:
        print("SINGLE RUN OK (n=%d, seed=%d)" % (n, seed))
    else:
        print("SINGLE RUN MISMATCH (n=%d, seed=%d)" % (n, seed))
        for i in range(max(len(got), len(expected))):
            g = got[i] if i < len(got) else "<none>"
            e = expected[i] if i < len(expected) else "<none>"
            if g != e:
                print("  line %d: got=%r exp=%r" % (i, g, e))
                if i > 5: break
        return False

    # cross-run test: split commands into chunks, run sequentially sharing bpt.db
    if os.path.exists(dbp): os.remove(dbp)
    out_chunks = []
    chunk = max(1, n // 5)
    for s in range(0, len(cmds), chunk):
        sub = cmds[s:s+chunk]
        inp = str(len(sub)) + "\n" + "\n".join(sub) + "\n"
        code_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "code")
        p = subprocess.run([code_path], input=inp, capture_output=True, text=True, cwd=wd)
        for line in p.stdout.split("\n"):
            if line != "":
                out_chunks.append(line)
    if out_chunks == expected:
        print("CROSS-RUN OK (n=%d, seed=%d)" % (n, seed))
    else:
        print("CROSS-RUN MISMATCH (n=%d, seed=%d)" % (n, seed))
        for i in range(max(len(out_chunks), len(expected))):
            g = out_chunks[i] if i < len(out_chunks) else "<none>"
            e = expected[i] if i < len(expected) else "<none>"
            if g != e:
                print("  line %d: got=%r exp=%r" % (i, g, e))
                if i > 5: break
        return False
    return True

if __name__ == "__main__":
    ok = True
    for seed in range(1, 8):
        ok = main(3000, seed) and ok
    sys.exit(0 if ok else 1)
