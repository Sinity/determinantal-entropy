"""Write Density30/Certificate3.lean from upper3.txt of the public repository.
The numbers printed here are only claims. The kernel recomputes every step.
Usage: python3 -I -B upper3.py upper3.txt > Certificate3.lean"""
import sys
GROUP = 9


def insert(s, T):
    for i, a in enumerate(T):
        if s <= a:
            return T[:i] + (s,) + T[i:]
    return T + (s,)


def add(T, c, t):
    p, m = max(c, 0), max(-c, 0)
    if t is None:
        return (None, T, p, m, None)
    l, S, a, b, r = t
    if T == S:
        return (l, S, a + p, b + m, r)
    return (add(T, c, l), S, a, b, r) if T < S else (l, S, a, b, add(T, c, r))


def scan(w, T, s, g, c, t):
    if not w:
        if s == 0:
            return add(T, 5*c, t)
        return add(T, 2*c, t) if s == 1 else add(insert(s, T), 5*c, t)
    b, w = w[0], w[1:]
    m = 5*c if b == '1' else -5*c
    if s == 0:
        t = scan(w, T, 1, 0, m, t)
    elif g:
        t = scan(w, T, s*2**(g+1)+1, 0, m, t)
    if b == '1':
        return t
    if s == 0:
        return scan(w, T, 0, 0, 5*c, t)
    if g == 2:
        return scan(w, T, 0, 0, 2*c, t) if s == 1 else scan(w, insert(s, T), 0, 0, 5*c, t)
    return scan(w, T, s, g+1, 5*c, t)


def show(t):
    if t is None:
        return '.leaf'
    l, T, p, m, r = t
    return f'(.node {show(l)} {list(T)} {p} {m} {show(r)})'


def cap(t):
    if t is None:
        return 0
    l, T, p, m, r = t
    return cap(l) + (max(p-m, 0) if T else p-m) + cap(r)


rows = [x.split() for x in open(sys.argv[1]).read().splitlines()[1:]]
print('''import Density30.Scan3

/-! # The certificate for density `2/5` at range three

Written by `generate/upper3.py`. The 162 words on 16 sites and their weights are those of
`programs/density/upper3.txt` in the public repository. A word is a binary number with 16 digits.
The kernel expands the words in groups and compares each partial sum with the tree given here.
The last tree has a negative cap. -/

namespace Density30.Three

/-- The `n` lowest binary digits of `a`, highest first. -/
def digits (a : ℕ) : ℕ → List Bool
  | 0 => []
  | n + 1 => Nat.testBit a n :: digits a n

def read (l : List (ℕ × ℕ)) : List (List Bool × ℕ) := l.map fun a => (digits a.1 16, a.2)

def tree0 : Tree := .leaf''')
t, n = None, 0
for i in range(0, len(rows), GROUP):
    part = rows[i:i+GROUP]
    for w, c in part:
        t = scan(w, (), 0, 0, int(c), t)
    n += 1
    print(f'\ndef words{n} : List (ℕ × ℕ) := [')
    print(',\n'.join(f'  (0b{w}, {c})' for w, c in part) + ']')
    print(f'\ndef tree{n} : Tree :=\n  {show(t)[1:-1]}')
    print(f'\ntheorem step{n} : collect (read words{n}) tree{n-1} = tree{n} := by decide +kernel')
assert cap(t) < 0
chain = 'valid_leaf'
print(f'\ntheorem cap_neg : tree{n}.cap = {cap(t)} := by decide +kernel')
print(f'\n/-- The weighted sum of all {len(rows)} words. -/\ntheorem valid : Valid tree{n} :=')
print('  valid_leaf' + ''.join(f'\n    |>.step _ step{j}' for j in range(1, n+1)))
print('''
/-- No stationary three-dependent hard-core law has density `2/5`. -/
theorem not_masks (I : List Bool → ℝ) : ¬ Masks I :=
  valid.no_masks (by rw [cap_neg]; decide) I

end Density30.Three''')
print('cap / 5**9 =', cap(t)/5**9, file=sys.stderr)
