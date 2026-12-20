#!/usr/bin/env python3
"""Compare all 40 canonical candidates, restarting at the first shorter equivalent word."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import os,subprocess
def run(args):
    word,budget=args
    results=[]
    while word:
        s=subprocess.check_output(['./search',word,str(budget),'3000000'],env=dict(os.environ,DESCEND='1'),text=True)
        results.append(s)
        end=s.splitlines()[-1].split()
        if end[0]!='shorter':break
        assert int(end[1])<len(word)
        word=end[2] if int(end[1]) else ""
    return ''.join(results)
cases=[s.split()[1] for s in Path('cases.txt').read_text().splitlines()[1:]]
assert len(cases)==40
with ThreadPoolExecutor(max_workers=6) as pool:
    unique=set()
    for w,res in zip(cases,pool.map(run,[(w,6) for w in cases])):
        print('input',w,flush=True)
        print(res,end='',flush=True)
        unique.add([s.split()[1] for s in res.splitlines() if s.startswith('start ')][-1])
    shorter=sorted(w for w in unique if len(w)<=28)
    print('terminals',len(unique),'short',len(shorter),flush=True)
    for w,res in zip(shorter,pool.map(run,[(w,8) for w in shorter])):
        print('deeper',w,flush=True)
        print(res,end='',flush=True)
