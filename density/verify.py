"""Pure Python, no optimizer or foreign code. Reconstruct the polynomial exactly."""
import sys,json
from functools import lru_cache
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
def check(ok):
 if not ok:raise ValueError('bad certificate')
@lru_cache(maxsize=40000)
def inclusion(n,w):
 # A configuration is empty at zero, or starts with a unique maximal
 # step-two run. The next possible 1 is at least three past its last site.
 if n<=0:
  check(w==0);return {():1}
 c=Counter()
 if not w&1:c.update(inclusion(n-1,w>>1))
 mask=0
 for r in range(1,(n+1)//2+1):
  mask|=1<<(2*r-2)
  skip=2*r+1
  if w & ((1<<skip)-1) & ~mask:continue
  for t,v in inclusion(n-skip,w>>skip).items():
   c[tuple(sorted(t+(r,)))]+=v*(-1)**r
 return dict(c)
def terms(n,w,h,d):
 sig=(-1)**w.bit_count();u=(n+1)//2
 for t,v in inclusion(n,w).items():
  r=t.count(1)
  yield t[r:],sig*v*h**r*d**(u-r)
def verify(path,show=True):
 z=json.loads(Path(path).read_text());n=z['n'];p=Q(z['p'])
 check(0<p<1 and 2<=n<=40)
 h,d=p.numerator,p.denominator;u=(n+1)//2;D=d**u
 c=Counter();mass=0
 for bits,v in z['words'].items():
  check(type(v)==int and v>0 and len(bits)==n and set(bits)<={'0','1'} and '11' not in bits)
  mass+=v
  for t,a in terms(n,int(bits,2),h,d):c[t]+=a*v*10**32
 for s in z['sq']:
  b=s['weight']; check(type(b)==int and b>=0)
  for t,v in s['terms']:
   check(type(v)==int and all(type(i)==int and 2<=i<=u for i in t))
   for r,w in s['terms']:c[tuple(sorted(t+r))]+=v*w*b*D
 # All unknown factors are probabilities. On a run, every second site
 # in the list is independent of the others by distance four.
 constant=c.pop((),0);loss=sum(v*p**sum((j+1)//2 for j in t) for t,v in c.items() if v>0)
 bound=(constant+loss)/(D*10**32*Q(mass))
 if show:print(path,'p',p,'n',n,'words',len(z['words']),'squares',len(z['sq']),'constant',float(Q(constant,D*10**32*mass)),'upper',float(bound),'strict',bound<0)
 check(bound<0);return bound
if __name__=='__main__':
 for p in sys.argv[1:] or sorted(Path(__file__).parent.glob('bound*.json')):verify(p)
