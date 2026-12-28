"""All admissible words, exact integer arithmetic, no NumPy."""
import json,sys
from fractions import Fraction as Q
from pathlib import Path
from math import prod
def check(ok):
 if not ok:raise ValueError('bad witness')
def inspect(path):
 z=json.loads(Path(path).read_text());n=z['n'];p=Q(z['p'])
 check(n==28 and p==Q('0.36185'))
 h,d=p.numerator,p.denominator;u=(n+1)//2
 D=z['d'];ys={tuple(t):a for t,a in z['values']}
 check(ys[()]==D and type(D)==int and D>0 and all(type(v)==int and 0<=v<=D for v in ys.values()))
 words=[0];k=1
 for i in range(n):
  old=len(words)
  words.extend([w+2**i for w in words[:k]]);k=old
 coeff=[h**r*d**(u-r) for r in range(u+1)]
 vals={}
 def value(w):
  t=[];s=0
  while w:
   bit=w&-w;r=0
   while w&bit:w-=bit;bit*=4;r+=1
   if r==1:s+=1
   else:t.append(r)
  return coeff[s]*ys[tuple(sorted(t))]
 for w in words:vals[w]=value(w)
 for i in range(n):
  b=1<<i
  for w in words:
   if w&b:vals[w-b]-=vals[w]
 check(min(vals.values())>0 and sum(vals.values())==D*d**u)
 print('ordinary lift feasible at',p,'words',len(words),'least word mass',float(Q(min(vals.values()),D*d**u)))
 for t in sorted(ys):
  prodkey=tuple(sorted(t+t))
  if prodkey in ys and ys[prodkey]*D<ys[t]**2:
   print('negative variance for',t,float(Q(ys[prodkey]*D-ys[t]**2,D**2)));break
if __name__=='__main__':inspect(Path(__file__).with_name('pseudo.json'))
