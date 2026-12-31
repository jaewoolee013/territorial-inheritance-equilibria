"""Static scan of a Lean source folder. usage: python3 -I scan.py LEAN_DIR [file with module names]
Reports, outside comments and strings, words that could let a declaration avoid the kernel or add an axiom, and anywhere words for unfinished
work.  Exit code 1 if a word of the first kind occurs."""
import re,sys,glob,os,collections
d=sys.argv[1]
fs=sorted(glob.glob(os.path.join(d,'*.lean')))
if len(sys.argv)>2:
    keep=set(open(sys.argv[2]).read().split());fs=[f for f in fs if os.path.basename(f)[:-5] in keep]
W="sorry admit native_decide unsafe partial implemented_by ofReduceBool ofReduceNat csimp extern axiom opaque constant skipKernelTC run_cmd run_tac elab macro initialize addDecl unsafeCast lcProof reduceBool".split()
def strip(s):
    out=[];i=0;dp=0;n=len(s)
    while i<n:
        if s.startswith('/-',i): dp+=1;i+=2;continue
        if dp and s.startswith('-/',i): dp-=1;i+=2;continue
        if dp:
            if s[i]=='\n': out.append('\n')
            i+=1;continue
        if s.startswith('--',i):
            while i<n and s[i]!='\n': i+=1
            continue
        if s[i]=='"':
            i+=1
            while i<n and s[i]!='"': i+=2 if s[i]=='\\' else 1
            i+=1;out.append('""');continue
        out.append(s[i]);i+=1
    return ''.join(out)
rx=re.compile(r'(?<![\w.#])(?:'+'|'.join(map(re.escape,W))+r')(?![\w])')
todo=re.compile(r'\b(TODO|FIXME|XXX|unproved|not proved|unfinished|conjecture)\b',re.I)
bad=0;opts=collections.Counter();lines=0
for f in fs:
    s=open(f,encoding='utf-8').read();b=os.path.basename(f);t=strip(s);lines+=s.count('\n')
    for i,l in enumerate(t.split('\n'),1):
        m=rx.search(l)
        if m: bad+=1;print('WORD',b,i,l.strip()[:140])
        m=re.search(r'set_option\s+(\S+)\s+(\S+)',l)
        if m: opts[m.group(1)+' '+m.group(2)]+=1
        if re.search(r'^\s*#(eval|check|print|reduce)',l): print('CMD',b,i,l.strip()[:120])
    for i,l in enumerate(s.split('\n'),1):
        if todo.search(l): print('TODO',b,i,l.strip()[:200])
print('files',len(fs),'lines',lines,'bypass words',bad);print('set_option',dict(opts));print('decide +kernel',sum(len(re.findall(r'decide \+kernel',strip(open(f).read()))) for f in fs))
sys.exit(1 if bad else 0)
