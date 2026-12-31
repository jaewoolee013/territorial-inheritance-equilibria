#!/usr/bin/env python3
"""Reads names.tsv and edges.txt written by Graph.lean and decides, without Lean, which axioms each constant reaches.
usage: python3 -I graph.py FOLDER MAIN.tsv [--modules]
MAIN.tsv: list of the main theorems (label <tab> name).  Two methods are compared:
  backward  from every axiom along reversed edges
  forward   from every main theorem along the edges
Exit code 0 only if every main theorem is found, is a theorem, and nothing in the project reaches an axiom other than
propext, Classical.choice, Quot.sound."""
import sys,collections
d=sys.argv[1];main=[l.rstrip('\n').split('\t') for l in open(sys.argv[2]) if l.strip() and not l.startswith('#')]
name=[];kind=[];flag=[];mod=[]
for l in open(d+'/names.tsv',encoding='utf-8'):
    p=l.rstrip('\n').split('\t');name.append(p[1]);kind.append(p[2]);flag.append(p[3]);mod.append(p[4])
E=[]
miss=0
for l in open(d+'/edges.txt'):
    k,r=l.split(':',1)
    if r.strip()=='?': miss+=1;E.append([]);continue
    E.append([int(x) for x in r.split()])
assert len(E)==len(name)
ok={'propext','Classical.choice','Quot.sound'}
ax=[i for i,k in enumerate(kind) if k=='axiom']
R=collections.defaultdict(list)
for i,e in enumerate(E):
    for j in e: R[j].append(i)
reach=[set() for _ in name]
for a in ax:
    st=[a];seen={a}
    while st:
        x=st.pop();reach[x].add(name[a])
        for y in R[x]:
            if y not in seen: seen.add(y);st.append(y)
proj=[i for i,m in enumerate(mod) if m.startswith('SR0') or m.startswith('SP01')]
bad=[i for i in proj if not reach[i]<=ok]
print('constants',len(name),'edges',sum(map(len,E)),'not found',miss,'axioms in the graph',sorted(name[a] for a in ax))
print('project constants',len(proj),'theorems',sum(kind[i]=='theorem' for i in proj),'project axioms',sum(kind[i]=='axiom' for i in proj),'opaque',sum(kind[i]=='opaque' for i in proj),'flagged',collections.Counter(flag[i] for i in proj if flag[i]))
print('axiom sets of project constants',dict(collections.Counter(' '.join(sorted(reach[i])) or '(none)' for i in proj)))
idx={n:i for i,n in enumerate(name)}
err=len(bad)+miss;use=set()
for lab,n in main:
    if n not in idx: print('MISSING',lab,n);err+=1;continue
    st=[idx[n]];seen={idx[n]}
    while st:
        x=st.pop()
        for y in E[x]:
            if y not in seen: seen.add(y);st.append(y)
    f={name[x] for x in seen if kind[x]=='axiom'};use|=seen
    same=f==reach[idx[n]];good=kind[idx[n]]=='theorem' and same and f<=ok and not any(flag[x] for x in seen)
    err+=not good
    print(f"{lab}\t{n}\t{kind[idx[n]]}\t{mod[idx[n]]}\t{' '.join(sorted(f))}\tconstants below {len(seen)}, project constants {sum(mod[x].startswith(('SR0','SP01')) for x in seen)}\t{'agree' if same else 'DISAGREE'}")
print('main theorems',len(main),'distinct names',len({n for _,n in main}))
if '--modules' in sys.argv:
    um={mod[x] for x in use};pm=sorted({m for m in mod if m.startswith(('SR0','SP01'))})
    n=collections.Counter(mod[x] for x in use);t=collections.Counter(mod[x] for x in proj)
    with open(d+'/modules.tsv','w') as f:
        f.write('module\tconstants\tused by the main theorems\n')
        for m in pm: f.write(f'{m}\t{t[m]}\t{n[m]}\n')
    print('project modules with constants',len(pm),'used by the main theorems',sum(m in um for m in pm))
print('problems',err);sys.exit(1 if err else 0)
