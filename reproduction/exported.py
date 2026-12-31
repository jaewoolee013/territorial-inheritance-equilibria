#!/usr/bin/env python3
"""Lists what an export file declares.  usage: python3 -I exported.py EXPORT NAMES.txt
Exit code 0 only if every name of NAMES.txt is declared in the export as a theorem and the axioms are among propext, Classical.choice,
Quot.sound.  (A checker accepts an empty export too, so its success alone says nothing about a name.)"""
import sys,json,collections
name={0:''};kind=collections.Counter();thm=set();ax=set()
for l in open(sys.argv[1],encoding='utf-8'):
    if l.startswith('{"in":'):
        d=json.loads(l)
        if 'str' in d: p,s=d['str']['pre'],d['str']['str']
        else: p,s=d['num']['pre'],str(d['num']['i'])
        name[d['in']]=(name[p]+'.' if p else '')+s
    elif l.startswith(('{"thm"','{"axiom"','{"def"','{"opaque"','{"inductive"','{"quot"')):
        d=json.loads(l);k=next(iter(d));kind[k]+=1
        if k=='thm': thm.add(name[d[k]['name']])
        if k=='axiom': ax.add(name[d[k]['name']])
want=[l.strip() for l in open(sys.argv[2],encoding='utf-8') if l.strip()];miss=[w for w in want if w not in thm]
print('declared',dict(kind),'axioms',sorted(ax));print('names asked for',len(want),'declared as theorems',len(want)-len(miss),'missing',miss)
sys.exit(1 if miss or not ax<={'propext','Classical.choice','Quot.sound'} else 0)
