"""Export exact guarded matrix certificates as closed Lean proof obligations.

No user text, labels or symbolic expressions are interpolated as Lean
source. Only bounded integer literals and fixed identifiers are emitted.
The Lean kernel must check the generated file; export alone is not proof.
"""
from fractions import Fraction as F
from math import lcm
from sympy import Matrix

from .guarded_composition import GuardedComposition, compose_guarded, worked_example
from .ordered_kernel import OrderedKernelCertificate, certify_ordered_kernel
from .transformations import Lattice, LatticeMap, matmul

HEADER = ("import GuardedMatrixBridge\n"
          "open GuardedMatrixBridge GuardedTransformation\n"
          "set_option maxRecDepth 4096\n"
          "set_option maxHeartbeats 2000000\n")


def _exact(value):
    if type(value) not in (int, F):
        raise ValueError("Expected exact rational coefficient")
    return F(value)


def _literal(value):
    if type(value) is not int or value.bit_length() > 256:
        raise ValueError("Expected integer literal within 256-bit export budget")
    return str(value) if value >= 0 else f"({value})"


def _matrix(name, matrix):
    rows = tuple(tuple(row) for row in matrix)
    if not 1 <= len(rows) <= 8 or not 1 <= len(rows[0]) <= 8:
        raise ValueError("Bridge supports positive ranks through eight")
    n = len(rows[0])
    if any(len(row) != n for row in rows):
        raise ValueError("Ragged export matrix")
    literal = "[" + ", ".join("[" + ", ".join(_literal(x) for x in row) + "]"
                              for row in rows) + "]"
    return f"def {name} : Mat {len(rows)} {n} := ofRows {len(rows)} {n} {literal} (by decide)"


def _integer_rows(matrix):
    rows = tuple(tuple(_exact(x) for x in row) for row in matrix)
    if any(x.denominator != 1 for row in rows for x in row):
        raise ValueError("Expected integral coefficient matrix")
    return tuple(tuple(int(x) for x in row) for row in rows)


def _scale(matrix, d):
    return _integer_rows(tuple(tuple(d*_exact(x) for x in row) for row in matrix))


def _parts(matrix):
    return (tuple(tuple(_exact(x).numerator for x in row) for row in matrix),
            tuple(tuple(_exact(x).denominator for x in row) for row in matrix))


def _factor(step):
    """Solve (R-E)=H B over Q; Lean checks the resulting factor identity."""
    if type(step) is not OrderedKernelCertificate or not step.verify():
        raise ValueError("Expected a verified ordered-kernel certificate")
    diff = Matrix(step.reference)-Matrix(step.replacement.matrix)
    sol, params = Matrix(step.later.matrix).T.gauss_jordan_solve(diff.T)
    sol = sol.subs({x:0 for x in params}).T
    h = tuple(tuple(F(int(x.p),int(x.q)) for x in row) for row in sol.tolist())
    d = lcm(*(x.denominator for m in (step.reference,h) for row in m for x in row))
    R, E, H = _scale(step.reference,d), _scale(step.replacement.matrix,d), _scale(h,d)
    B = _integer_rows(step.later.matrix)
    hb = matmul(H,B)
    if R != tuple(tuple(e+v for e,v in zip(er,hr)) for er,hr in zip(E,hb)):
        raise ArithmeticError("Correction factor does not replay")
    return d,R,H


def _case(composition, entry, case_number, *, negative_controls=False):
    if (type(composition) is not GuardedComposition or type(entry) is not LatticeMap
            or not composition.verify() or not composition.allows(entry)):
        raise ValueError("Expected verified guarded composition and allowed entry")
    if len(composition.steps)>8 or any(
        max(m.source.rank,m.target.rank)>8 for m in
        (entry,composition.replacement,*composition.guards,
         *(s.replacement if type(s) is OrderedKernelCertificate else s
           for s in composition.steps))):
        raise ValueError("Bridge step or rank budget exceeded")
    if type(case_number) is not int or case_number<0:
        raise ValueError("Invalid generated case index")
    ns = f"GeneratedGuarded{case_number}"
    n,k = entry.target.rank,entry.source.rank
    lines = [f"namespace {ns}", _matrix("entry",_integer_rows(entry.matrix))]
    def add(s):
        lines.append(s)
    def matrix(name,m):
        add(_matrix(name,m))
    def checked(p):
        add(f"example : {p} := by decide")
    def bind_rational(name,m,d,cleared):
        num,den = _parts(m)
        matrix(name+"Num",num)
        matrix(name+"Den",den)
        checked(f"∀ i j, 0 < {name}Den i j ∧ {cleared} i j * {name}Den i j = {d} * {name}Num i j")
    total_d,guard_index = 1,0
    last_guard = None
    for i,step in enumerate(composition.steps):
        guarded = type(step) is OrderedKernelCertificate
        if not guarded and type(step) is not LatticeMap:
            raise ValueError("Invalid step")
        e = step.replacement if guarded else step
        matrix(f"rawE{i}",_integer_rows(e.matrix))
        if guarded:
            d,R,H = _factor(step)
            B = _integer_rows(step.later.matrix)
            matrix(f"B{i}",B)
            matrix(f"H{i}",H)
            matrix(f"R{i}",R)
            checked(f"(0 : Int) < {_literal(d)}")
            bind_rational(f"local{i}",step.reference,_literal(d),f"R{i}")
            add(f"def E{i} := scaleMat {_literal(d)} rawE{i}")
            add(f"def localMap{i} := factorMap R{i} E{i} B{i} H{i} (by decide)")
            # Python's detector pulled through the preceding *unscaled*
            # replacement must agree with the independently composed
            # cleared prefix, including the accumulated scale.
            actual = _integer_rows(composition.guards[guard_index].matrix)
            guard_index += 1
            matrix(f"guard{i}",actual)
            if i:
                add(f"def pulled{i} := mmul B{i} prefixE{i-1}")
            else:
                add(f"def pulled{i} := B{i}")
            checked(f"∀ a b, pulled{i} a b = {_literal(total_d)} * guard{i} a b")
            add(f"theorem guardAction{i} (x : Vec {k}) : act pulled{i} (act entry x) = (fun _ => 0) :=\n"
                f"  zero_product_action pulled{i} entry (by decide) x")
            last_guard = i
            if negative_controls and i==1:
                # The swapped example has a stale first-axis entry.
                matrix("staleEntry",((1,),(0,)))
                checked(f"¬ (∀ a b, mmul pulled{i} staleEntry a b = 0)")
                # A changed reference coefficient cannot satisfy the factor.
                bad = ((R[0][0]+1,*R[0][1:]),*R[1:])
                matrix("badR",bad)
                checked(f"¬ (∀ a b, badR a b = E{i} a b + mmul H{i} B{i} a b)")
        else:
            d=1
            add(f"def E{i} := rawE{i}")
            add(f"def R{i} := E{i}")
            add(f"def localMap{i} := ordinary (act E{i})")
        total_d *= d
        _literal(total_d)
        if i:
            add(f"def prefixE{i} := mmul E{i} prefixE{i-1}")
            add(f"def prefixR{i} := mmul R{i} prefixR{i-1}")
            add(f"def chain{i} := compose chain{i-1} localMap{i}")
            for label,field in (("E","replacement"),("R","reference")):
                add(f"theorem prefix{label}Action{i} (x : Vec {n}) : act prefix{label}{i} x = chain{i}.{field} x := by\n"
                    f"  change act (mmul {label}{i} prefix{label}{i-1}) x = act {label}{i} (chain{i-1}.{field} x)\n"
                    f"  rw [act_mul, prefix{label}Action{i-1}]")
        else:
            add("def prefixE0 := E0\ndef prefixR0 := R0\ndef chain0 := localMap0")
            for label,field in (("E","replacement"),("R","reference")):
                add(f"theorem prefix{label}Action0 (x : Vec {n}) : act prefix{label}0 x = chain0.{field} x := rfl")
        add(f"theorem entryGuard{i} (x : Vec {k}) : chain{i}.guard (act entry x) := by")
        if i:
            add(f"  change chain{i-1}.guard (act entry x) ∧ localMap{i}.guard (chain{i-1}.replacement (act entry x))\n"
                f"  refine ⟨entryGuard{i-1} x, ?_⟩")
        if guarded:
            if i:
                add(f"  change act B{i} (chain{i-1}.replacement (act entry x)) = (fun _ => 0)\n"
                    f"  rw [← prefixEAction{i-1}, ← act_mul B{i} prefixE{i-1}]\n"
                    f"  exact guardAction{i} x")
            else:
                add(f"  exact guardAction{i} x")
        else:
            add("  exact True.intro")
    i=len(composition.steps)-1
    if last_guard is None or guard_index!=len(composition.guards):
        raise ArithmeticError("Guard count mismatch")
    matrix("finalE",_integer_rows(composition.replacement.matrix))
    bind_rational("finalR",composition.reference,_literal(total_d),f"prefixR{i}")
    checked(f"∀ a b, prefixE{i} a b = {_literal(total_d)} * finalE a b")
    matrix("restricted",_integer_rows(composition.restricted_map(entry).matrix))
    checked(f"∀ a b, mmul prefixE{i} entry a b = {_literal(total_d)} * restricted a b")
    # Use the actual abstract composition theorem, not just numerical samples.
    add(f"theorem guarded_result (x : Vec {k}) : act prefixR{i} (act entry x) = act prefixE{i} (act entry x) := by\n"
        f"  rw [prefixRAction{i}, prefixEAction{i}]\n"
        f"  exact chain{i}.agreement _ (entryGuard{i} x)")
    add(f"theorem restricted_result (x : Vec {k}) : act prefixR{i} (act entry x) = act (scaleMat {_literal(total_d)} restricted) x := by\n"
        f"  rw [guarded_result, ← act_mul]\n"
        f"  exact act_congr (mmul prefixE{i} entry) (scaleMat {_literal(total_d)} restricted) (by decide) x")
    add(f"end {ns}")
    return "\n".join(lines)+"\n"


def export_guarded_lean(composition,entry):
    """Return Lean source for one verified exact coefficient certificate."""
    return HEADER+_case(composition,entry,0)


def _diagonal(name,diagonal):
    return Lattice(name,tuple(tuple(v if i==j else 0 for j in range(len(diagonal)))
                              for i,v in enumerate(diagonal)))


def bridge_examples():
    c,j=worked_example()
    yield c,j
    # Rational reference, noncoordinate guard, and a different output rank.
    A=Lattice("oblique",((5,7),(7,12)))
    T=_diagonal("target",(1,))
    B=LatticeMap(A,_diagonal("detector",(1,)),((1,1),))
    E=LatticeMap(A,T,((1,0),))
    local=certify_ordered_kernel(((F(3,2),F(1,2)),),E,B)
    yield compose_guarded(local),local.inclusion
    # Two pulled-back guards with a rational reference in a later step.
    L,T,U=(_diagonal(name,ds) for name,ds in
           (("L",(1,1,4)),("T",(1,4,4)),("U",(1,4,4))))
    B1=LatticeMap(L,_diagonal("B1",(1,)),((0,0,1),))
    E1=LatticeMap(L,T,((1,0,1),(0,1,1),(0,0,1)))
    c1=certify_ordered_kernel(((1,0,0),(0,1,0),(0,0,1)),E1,B1)
    B2=LatticeMap(T,_diagonal("B2",(1,1)),((0,1,0),(0,0,1)))
    E2=LatticeMap(T,U,((2,0,0),(0,1,0),(0,0,1)))
    c2=certify_ordered_kernel(((2,F(1,2),0),(0,1,0),(0,0,1)),E2,B2)
    chain=compose_guarded(c1,c2)
    yield chain,LatticeMap(_diagonal("entry",(1,)),L,((1,),(0,),(0,)))
    # Zero entry is valid despite no injectivity assumption.
    yield chain,LatticeMap(L,L,((0,0,0),(0,0,0),(0,0,0)))


def main():
    print(HEADER+"\n".join(_case(c,j,i,negative_controls=i==0)
                            for i,(c,j) in enumerate(bridge_examples())))


if __name__=="__main__":
    main()
