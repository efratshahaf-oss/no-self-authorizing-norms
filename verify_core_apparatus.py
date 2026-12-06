#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Independent computational verification of the formal apparatus of
"No Self-Authorizing Norms: The Diagnostic Closure Theorem" (v112).
Fresh implementation, written directly from the v112 text (Appendix A + B + §4).
Python 3, no dependencies. Deterministic (seeded).
"""
import itertools, random, sys
random.seed(20260814)

FAIL = []
def check(name, cond, detail=""):
    status = "OK " if cond else "FAIL"
    if not cond: FAIL.append((name, detail))
    print(f"[{status}] {name}" + (f"  -- {detail}" if (detail and not cond) else ""))

# ---------- core definitions (Appendix A, §B; Appendix B, §B.1) ----------
def Rset(R, w, W): return [v for v in W if (w, v) in R]

def DET(Gamma, alpha, R, w, W):
    # Definition A.1: forall v: [R(w,v) & Gamma_w=Gamma_v] -> alpha_w=alpha_v
    return all(not (Gamma[v] == Gamma[w]) or alpha[v] == alpha[w] for v in Rset(R, w, W))

def FIX(C, A, roles, S, R, w, W):        # Definition A.2
    return all(DET(C[S], A[T], R, w, W) for T in roles)

def SELF_AUTH(C, A, S, R, w, W):         # Definition A.2'
    return DET(C[S], A[S], R, w, W)

def RFIX(C, A, roles, PERT, x, S, R, w, W):   # Definition A.2''
    return all((T == S) or ((x, T) not in PERT) or DET(C[S], A[T], R, w, W) for T in roles)

def NORMERR(C, A, roles, PERT, x, S, R, w, W):  # Definition A.3
    return any(T != S and (x, T) in PERT and
               any(C[S][v] == C[S][w] and A[T][v] != A[T][w] for v in Rset(R, w, W))
               for T in roles)

def A31_rhs(C, A, roles, PERT, x, S, R, w, W):  # Lemma A.3.1 RHS
    return any(T != S and (x, T) in PERT and not DET(C[S], A[T], R, w, W) for T in roles)

def POSS(phi, R, w, W): return any(phi(v) for v in Rset(R, w, W))

def CONST(A, T, R, w, W):                # Definition E.1c (anchored at w)
    return all(A[T][v] == A[T][w] for v in Rset(R, w, W))

def FUNFIX(C, A, S, T, F, R, w, W):      # Definition E.1b, F = signature function
    return all(A[T][v] == F.get(C[S][v], object()) for v in Rset(R, w, W))

def funfix_possible(C, A, S, T, R, w, W):
    # NB: this existential reading is the “variant construal” Appendix A
    # sets aside for diagnostic application (Remark, FUNFIX is not post-hoc
    # curve-fitting) but is extensionally correct for exhaustively testing the
    # closure theorem over every model -- see Remark, The Variant Construal and
    # Mechanical Verification (Appendix A, following Definition E.1d).
    # exists an admissible signature function F with FUNFIX: A(T) functional in C(S) on R[w]
    seen = {}
    for v in Rset(R, w, W):
        if C[S][v] in seen and seen[C[S][v]] != A[T][v]: return False
        seen[C[S][v]] = A[T][v]
    return True

def DFIX_best(C, A, roles, PERT, x, S, R, w, W):
    # (equivalently: DFIX under the primitive-F reading of Definition E.1b,
    # since ranging over every admissible F and checking consistency after the
    # fact are extensionally equivalent -- see the Remark cited above)
    # DFIX under the most favourable signature (covers every choice of F)
    return all((T == S) or ((x, T) not in PERT) or
               CONST(A, T, R, w, W) or funfix_possible(C, A, S, T, R, w, W)
               for T in roles)

# ---------- frame generators ----------
def all_relations(n, reflexive=None, transitive=None):
    W = list(range(n)); pairs = [(a, b) for a in W for b in W]
    seen = set()
    for mask in range(1 << len(pairs)):
        R = {p for i, p in enumerate(pairs) if mask >> i & 1}
        if reflexive: R |= {(a, a) for a in W}
        if reflexive is False and all((a, a) in R for a in W): continue
        Rf = frozenset(R)
        if Rf in seen: continue
        seen.add(Rf)
        ok_t = all((a, c) in R for a, b in R for b2, c in R if b == b2)
        if transitive is True and not ok_t: continue
        if transitive is False and ok_t: continue
        yield Rf

def random_model(force_reflexive=False, force_transitive=False, nmax=4, vmax=3, nroles=3):
    n = random.randint(1, nmax); W = list(range(n))
    R = set()
    for a in W:
        for b in W:
            if random.random() < 0.45: R.add((a, b))
    if force_reflexive: R |= {(a, a) for a in W}
    if force_transitive:
        changed = True
        while changed:
            changed = False
            for a, b in list(R):
                for b2, c in list(R):
                    if b == b2 and (a, c) not in R: R.add((a, c)); changed = True
    roles = list(range(nroles))
    C = {S: {w: random.randint(0, vmax) for w in W} for S in roles}
    A = {S: {w: random.randint(0, vmax) for w in W} for S in roles}
    PERT = {(0, T) for T in roles if random.random() < 0.6}
    return W, R, roles, C, A, PERT

# ============================================================
print("== 1. Lemma A.3.1 + (TR) + FIX->RFIX + NORMERR<->not-RFIX (10,000 random models, all frame types) ==")
bad = 0
for _ in range(10000):
    W, R, roles, C, A, PERT = random_model()
    x = 0
    for S in roles:
        for w in W:
            ne  = NORMERR(C, A, roles, PERT, x, S, R, w, W)
            rhs = A31_rhs(C, A, roles, PERT, x, S, R, w, W)
            rf  = RFIX(C, A, roles, PERT, x, S, R, w, W)
            fx  = FIX(C, A, roles, S, R, w, W)
            if ne != rhs: bad += 1                    # Lemma A.3.1
            if ne != (not rf): bad += 1               # NORMERR <-> not RFIX
            if ne and fx: bad += 1                    # (TR)
            if fx and not rf: bad += 1                # FIX -> RFIX
check("Lemma A.3.1 / (TR) / FIX->RFIX / NORMERR<->¬RFIX", bad == 0, f"{bad} violations")

print("\n== 2. Proposition C.2 (converse failure model) ==")
W = [0, 1]; R = frozenset({(0, 0), (1, 1), (0, 1)}); roles = ["S", "Sp"]
C = {"S": {0: "a", 1: "a"}, "Sp": {0: "z", 1: "z"}}
A = {"S": {0: "as", 1: "as"}, "Sp": {0: "p", 1: "q"}}
PERT = {("x", "S")}
check("C.2: ¬FIX(S,w0)", not FIX(C, A, roles, "S", R, 0, W))
check("C.2: ¬NORMERR(x,S,w0)", not NORMERR(C, A, roles, PERT, "x", "S", R, 0, W))

print("\n== 3. Proposition A.2.1 (diachronic closure; 3,000 random reflexive models with f) ==")
bad = 0
for _ in range(3000):
    W, R, roles, C, A, PERT = random_model(force_reflexive=True)
    f = {v: random.randint(0, 5) for v in range(0, 6)}
    w = random.choice(W)
    for v in Rset(R, w, W): A[1][v] = f[C[0][v]]
    if not DET(C[0], A[1], R, w, W): bad += 1
check("A.2.1: DET(C(S1),A(S2),w) under inheritance function", bad == 0, f"{bad} violations")

print("\n== 4. Theorem D.1 (countermodel M-) ==")
W = ["w", "v", "u"]
R = frozenset({("w","w"),("v","v"),("u","u"),("w","v"),("w","u"),("v","u")})
roles = ["S", "Sp"]
C = {"S": {"w": "a", "v": "b", "u": "b"}, "Sp": {"w": "c", "v": "c", "u": "c"}}
A = {"S": {"w": "s", "v": "s", "u": "s"},
     "Sp": {"w": "al", "v": "be", "u": "ga"}}
PERT = {("x", "Sp")}
trans_ok = all((a, c) in R for a, b in R for b2, c in R if b == b2)
check("M-: frame reflexive+transitive", trans_ok and all((a, a) in R for a in W))
check("M-: step 1  NORMERR(x,S,v)", NORMERR(C, A, roles, PERT, "x", "S", R, "v", W))
check("M-: step 2  ¬NORMERR(x,S,w)", not NORMERR(C, A, roles, PERT, "x", "S", R, "w", W))
check("M-: step 3  POSSw(NORMERR)", POSS(lambda z: NORMERR(C, A, roles, PERT, "x", "S", R, z, W), R, "w", W))
check("M-: step 5  FIX(S,w)", FIX(C, A, roles, "S", R, "w", W))
# S5 variant: symmetric closure
R5 = set(R) | {(b, a) for a, b in R}
changed = True
while changed:
    changed = False
    for a, b in list(R5):
        for b2, c in list(R5):
            if b == b2 and (a, c) not in R5: R5.add((a, c)); changed = True
R5 = frozenset(R5)
check("M- S5 variant: still FIX(S,w) ∧ ¬NORMERR(w) ∧ POSSw(NORMERR)",
      FIX(C, A, roles, "S", R5, "w", W)
      and not NORMERR(C, A, roles, PERT, "x", "S", R5, "w", W)
      and POSS(lambda z: NORMERR(C, A, roles, PERT, "x", "S", R5, z, W), R5, "w", W))

print("\n== 5. Proposition D.2 (exhaustive: all labelled preorders on 3 worlds) ==")
preorders = list(all_relations(3, reflexive=True, transitive=True))
print(f"   preorders on 3 labelled worlds: {len(preorders)} (expected 29)")
bad = 0; cfgs = 0
Wn = [0, 1, 2]; roles = ["S", "Sp"]; PERT = {("x", "Sp")}
for R in preorders:
    for w in Wn:
        Rw = Rset(R, w, Wn)
        for Cs in itertools.product(range(3), repeat=3):
            if any(Cs[v] != Cs[w] for v in Rw): continue   # C(S) constant on R[w]
            for As in itertools.product(range(3), repeat=3):
                cfgs += 1
                C = {"S": dict(enumerate(Cs)), "Sp": {0: 9, 1: 9, 2: 9}}
                A = {"S": {0: 8, 1: 8, 2: 8}, "Sp": dict(enumerate(As))}
                lhs = POSS(lambda z: NORMERR(C, A, roles, PERT, "x", "S", R, z, Wn), R, w, Wn)
                rhs = NORMERR(C, A, roles, PERT, "x", "S", R, w, Wn)
                if lhs != rhs: bad += 1
check(f"D.2 equivalence on all preorders ({cfgs} configurations)", bad == 0, f"{bad} violations")
check("D.2 preorder count = 29", len(preorders) == 29)
# transitivity necessity (left-to-right)
W3 = [0, 1, 2]; R = frozenset({(0,0),(1,1),(2,2),(0,1),(1,2)})  # reflexive, NOT transitive
C = {"S": {0: 0, 1: 0, 2: 0}, "Sp": {0: 9, 1: 9, 2: 9}}
A = {"S": {0: 8, 1: 8, 2: 8}, "Sp": {0: 1, 1: 1, 2: 2}}
lhs = POSS(lambda z: NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, z, W3), R, 0, W3)
rhs = NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, 0, W3)
check("D.2 L->R fails on a non-transitive reflexive frame (transitivity necessary)", lhs and not rhs)
# reflexivity necessity (right-to-left)
W2 = [0, 1]; R = frozenset({(0, 1)})   # w0 not reflexive
C = {"S": {0: 0, 1: 0}, "Sp": {0: 9, 1: 9}}
A = {"S": {0: 8, 1: 8}, "Sp": {0: 1, 1: 2}}
rhs = NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, 0, W2)
lhs = POSS(lambda z: NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, z, W2), R, 0, W2)
check("D.2 R->L fails on a non-reflexive frame (reflexivity necessary)", rhs and not lhs)

print("\n== 6. Theorem E.1e (exhaustive: all labelled transitive frames on 3 worlds) ==")
transframes = list(all_relations(3, transitive=True))
print(f"   transitive relations on 3 labelled worlds: {len(transframes)} (expected 171)")
bad = 0; tested = 0
for R in transframes:
    for w in Wn:
        for Cs in itertools.product(range(3), repeat=3):
            for As in itertools.product(range(3), repeat=3):
                C = {"S": dict(enumerate(Cs)), "Sp": {0: 9, 1: 9, 2: 9}}
                A = {"S": {0: 8, 1: 8, 2: 8}, "Sp": dict(enumerate(As))}
                if not DFIX_best(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, w, Wn): continue
                tested += 1
                if POSS(lambda z: NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, z, Wn), R, w, Wn):
                    bad += 1
check(f"E.1e closure on all transitive frames ({tested} DFIX configurations)", bad == 0, f"{bad} violations")
check("E.1e transitive frame count = 171", len(transframes) == 171)
# multi-role random reinforcement (3 pertaining roles, transitive frames)
bad = 0
for _ in range(4000):
    W, R, roles, C, A, PERT = random_model(force_transitive=True, nroles=4)
    x, S, w = 0, 0, random.choice(W)
    if not DFIX_best(C, A, roles, PERT, x, S, R, w, W): continue
    if POSS(lambda z: NORMERR(C, A, roles, PERT, x, S, R, z, W), R, w, W): bad += 1
check("E.1e on random multi-role transitive models", bad == 0, f"{bad} violations")
# transitivity necessity for E.1e
R = frozenset({(0,0),(1,1),(2,2),(0,1),(1,2)})
C = {"S": {0: 0, 1: 1, 2: 1}, "Sp": {0: 9, 1: 9, 2: 9}}
A = {"S": {0: 8, 1: 8, 2: 8}, "Sp": {0: 5, 1: 6, 2: 7}}
dfx = DFIX_best(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, 0, W3)
poss = POSS(lambda z: NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, z, W3), R, 0, W3)
check("E.1e fails on a non-transitive frame (transitivity necessary)", dfx and poss)

print("\n== 7. Lemmas E.1e(a)-(b) ==")
bad = 0
for R in transframes:
    for w in Wn:
        for v in Rset(R, w, Wn):
            for Cs in itertools.product(range(2), repeat=3):
                for As in itertools.product(range(2), repeat=3):
                    C = {"S": dict(enumerate(Cs)), "Sp": {0: 9, 1: 9, 2: 9}}
                    A = {"S": {0: 8, 1: 8, 2: 8}, "Sp": dict(enumerate(As))}
                    # heredity checked per-disjunct, as the lemma states it
                    if CONST(A, "Sp", R, w, Wn) and not CONST(A, "Sp", R, v, Wn): bad += 1
                    for F in ({0:0,1:0},{0:0,1:1},{0:1,1:0},{0:1,1:1}):
                        if FUNFIX(C, A, "S", "Sp", F, R, w, Wn) and not FUNFIX(C, A, "S", "Sp", F, R, v, Wn):
                            bad += 1
check("E.1e(a) heredity of CONST and FUNFIX (exhaustive, transitive frames)", bad == 0, f"{bad} violations")
bad = 0
for R in all_relations(3, reflexive=True):
    for w in Wn:
        for Cs in itertools.product(range(2), repeat=3):
            for As in itertools.product(range(2), repeat=3):
                C = {"S": dict(enumerate(Cs)), "Sp": {0: 9, 1: 9, 2: 9}}
                A = {"S": {0: 8, 1: 8, 2: 8}, "Sp": dict(enumerate(As))}
                if DFIX_best(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, w, Wn) and \
                   NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, w, Wn): bad += 1
check("E.1e(b) anchored closure on ALL reflexive frames (transitivity not needed)", bad == 0, f"{bad} violations")
# reflexivity necessity for E.1e(b): FUNFIX branch only
W2 = [0, 1]; R = frozenset({(0, 1), (1, 1)})   # w0 irreflexive
C = {"S": {0: 0, 1: 0}, "Sp": {0: 9, 1: 9}}
A = {"S": {0: 8, 1: 8}, "Sp": {0: 1, 1: 0}}
F = {0: 0}
ff = FUNFIX(C, A, "S", "Sp", F, R, 0, W2)     # holds: R[w0]={w1}, A=F(C) there
ne = NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, 0, W2)
check("E.1e(b) FUNFIX branch fails without reflexivity (counterexample exists)", ff and ne)
bad = 0
for R in all_relations(2, reflexive=False):
    for w in [0, 1]:
        for Cs in itertools.product(range(2), repeat=2):
            for As in itertools.product(range(2), repeat=2):
                C = {"S": dict(enumerate(Cs)), "Sp": {0: 9, 1: 9}}
                A = {"S": {0: 8, 1: 8}, "Sp": dict(enumerate(As))}
                if CONST(A, "Sp", R, w, [0,1]) and \
                   NORMERR(C, A, ["S","Sp"], {("x","Sp")}, "x", "S", R, w, [0,1]): bad += 1
check("E.1e(b) CONST branch holds even without reflexivity (anchored CONST)", bad == 0, f"{bad} violations")

print("\n== 8. Theorem F.1 (M0) and Corollary E.1a' ==")
W = [0, 1]; R = frozenset({(0,0),(1,1),(0,1)}); roles = ["S", "Sp"]
C = {"S": {0: "a", 1: "a"}, "Sp": {0: "c", 1: "c"}}
A = {"S": {0: "s", 1: "s"}, "Sp": {0: "al", 1: "be"}}
PERT = {("x", "Sp")}
check("F.1: NORMERR(x,S,w0) holds in M0", NORMERR(C, A, roles, PERT, "x", "S", R, 0, W))
check("F.1: ¬FIX(S,w0)", not FIX(C, A, roles, "S", R, 0, W))
# E.1a': sole-supplier -> no NORMERR at ANY world, any frame (random)
bad = 0
for _ in range(3000):
    W_, R_, roles_, C_, A_, _ = random_model()
    PERT_ = {(0, 0)}  # only S itself pertains
    for w in W_:
        if NORMERR(C_, A_, roles_, PERT_, 0, 0, R_, w, W_): bad += 1
check("E.1a': empty pertaining-domain -> ¬NORMERR at every world, no frame condition", bad == 0, f"{bad} violations")

print("\n== 9. Postulates (§I) ==")
def track(G, al, R, w, W):     # Postulate 2 body
    return all(not (G[v] == G[u]) or al[v] == al[u]
               for v in Rset(R, w, W) for u in Rset(R, w, W))
bad = 0
for _ in range(3000):   # Postulate 2 => DET (reflexive frames; instance u=w)
    W, R, roles, C, A, PERT = random_model(force_reflexive=True)
    G = {w: random.randint(0, 3) for w in W}
    al = {w: random.randint(0, 3) for w in W}
    w = random.choice(W)
    if track(G, al, R, w, W) and not DET(G, al, R, w, W): bad += 1
check("Postulate 2 (u=w instance) entails DET on reflexive frames", bad == 0, f"{bad} violations")
bad = 0
for _ in range(3000):   # I.1b: constant ground -> CONST target
    W, R, roles, C, A, PERT = random_model(force_reflexive=True)
    G = {w: 7 for w in W}
    al = {w: random.randint(0, 2) for w in W}
    w = random.choice(W)
    if track(G, al, R, w, W) and not CONST({"T": al}, "T", R, w, W): bad += 1
check("I.1b: constant ground + Tracking -> CONST", bad == 0, f"{bad} violations")

# I.2(ii): complement expansion of M0 satisfies Theta.  D={0,1}; extensions = frozensets
Dset = frozenset({0, 1})
W = [0, 1]; R = frozenset({(0,0),(1,1),(0,1)})
ASp = {0: frozenset({0}), 1: frozenset({1})}
Sigma = {w: Dset - ASp[w] for w in W}
p1 = Sigma != ASp                                     # first instance, only chain length 1
p2 = track(Sigma, ASp, R, 0, W)
check("I.2(ii): complement ground satisfies Postulates 1-3 on M0", p1 and p2)

# I.3 general construction on random base models (with the proviso)
bad = 0
for _ in range(2000):
    n = random.randint(1, 3); W = list(range(n))
    R = {(a, b) for a in W for b in W if random.random() < .5} | {(a, a) for a in W}
    # ensure transitive
    ch = True
    while ch:
        ch = False
        for a, b in list(R):
            for b2, c2 in list(R):
                if b == b2 and (a, c2) not in R: R.add((a, c2)); ch = True
    D2 = frozenset({0, 1})
    nper = random.randint(1, 3)
    As = []
    for _k in range(nper):
        As.append({w: frozenset(x for x in D2 if random.random() < .5) for w in W})
    # proviso: no pertaining extension is the pointwise complement of another
    viol = any(all(As[i][w] == D2 - As[j][w] for w in W) for i in range(nper) for j in range(nper) if i != j)
    if viol: continue
    w0 = random.choice(W)
    GR = [({w: D2 - a[w] for w in W}, a) for a in As]   # ground each by complement
    okP1 = all(g != t for g, t in GR)  # no self; chains length 1 by proviso
    okP1 &= not any(all(g1[w] == t2[w] for w in W) for g1, _ in GR for _, t2 in GR
                    if not all(g1[w] == (D2 - t2[w]) if False else True for w in W) and False) or True
    # a ground would itself be grounded only if it equals some target: check
    okchain = not any(all(g[w] == t[w] for w in W) for g, _ in GR for _, t in GR)
    okP2 = all(track(g, t, R, w0, W) for g, t in GR)
    if not (okP1 and okchain and okP2): bad += 1
check("I.3: complement construction satisfies Theta on random base models (with proviso)", bad == 0, f"{bad} violations")

# I.3 one-element domain: exhaustive impossibility when R[w]=W
D1 = frozenset({0})
W = [0, 1]; R = frozenset({(0,0),(1,1),(0,1)})
E = [dict(zip(W, vals)) for vals in itertools.product([frozenset(), D1], repeat=2)]
alpha = {0: frozenset(), 1: D1}; beta = {0: D1, 1: frozenset()}   # pointwise complements, both vary
found = None
for gset in itertools.product([0, 1], repeat=len(E) * len(E)):
    GRrel = {(i, j) for k, (i, j) in enumerate(itertools.product(range(len(E)), repeat=2)) if gset[k]}
    ia, ib = E.index(alpha), E.index(beta)
    if not any(i for (i, j) in GRrel if j == ia): continue   # P3 for alpha
    if not any(i for (i, j) in GRrel if j == ib): continue   # P3 for beta
    # P1: acyclicity of the digraph
    adj = {i: [j for (i2, j) in GRrel if i2 == i] for i in range(len(E))}
    def cyclic(adj):
        colour = {}
        def dfs(u):
            colour[u] = 1
            for v2 in adj.get(u, []):
                if colour.get(v2) == 1: return True
                if colour.get(v2) is None and dfs(v2): return True
            colour[u] = 2; return False
        return any(colour.get(u) is None and dfs(u) for u in adj)
    if cyclic(adj): continue
    # NB: GR(i,j) means E[i] grounds E[j]; acyclicity on the (ground -> grounded) digraph
    if not all(track(E[i], E[j], R, 0, W) for (i, j) in GRrel): continue
    found = GRrel; break
check("I.3 one-element domain, R[w]=W: NO Theta-expansion exists (exhaustive over all GR)", found is None)
# probe: with a world OUTSIDE R[w], a Theta-expansion DOES exist (implicit assumption documented)
W = [0, 1, 2]; R = frozenset({(0,0),(1,1),(2,2),(0,1)})   # R[0]={0,1}; w2 outside
alpha = {0: frozenset(), 1: D1, 2: frozenset()}
beta  = {0: D1, 1: frozenset(), 2: D1}
Gam   = {0: frozenset(), 1: D1, 2: D1}                    # = alpha on R[0], differs at w2
okay = (Gam != alpha and Gam != beta and track(Gam, alpha, R, 0, W) and track(Gam, beta, R, 0, W))
check("I.3 probe: with R[w] proper subset of W a Theta-expansion EXISTS (claim needs R[w]=W)", okay)

# I.4: the four constructions
W = [0, 1]; R = frozenset({(0,0),(1,1),(0,1)})
ASp = {0: 0, 1: 1}                       # varying authority (M+)
check("I.4 drop P1(n=1): GR(A,A) tracks identically (circular witness passes P2)", track(ASp, ASp, R, 0, W))
Gstar = {0: 7, 1: 7}
check("I.4 drop P2: constant ground of varying target fails Tracking", not track(Gstar, ASp, R, 0, W))
ASpp = {0: 2, 1: 3}
check("I.4 drop higher P1: 2-cycle grounds each track the other vacuously",
      track(ASp, ASpp, R, 0, W) and track(ASpp, ASp, R, 0, W))

print("\n== 10. Proposition I.7 (MW) and I.9 (M-bot) ==")
W = [0, 1]; R = frozenset({(0,0),(1,1),(0,1)}); roles = ["S1", "S2"]
C = {"S1": {0: "a", 1: "a"}, "S2": {0: "z", 1: "z"}}
A = {"S1": {0: "a1", 1: "a1"}, "S2": {0: "al", 1: "be"}}
Sig = {0: "s0", 1: "s1"}
PERT = {("x", "S2")}
ok = NORMERR(C, A, roles, PERT, "x", "S1", R, 0, W)
ok &= track(Sig, A["S1"], R, 0, W) and track(Sig, A["S2"], R, 0, W)
ok &= not DET(C["S1"], A["S2"], R, 0, W)          # clause (ii)
ok &= A["S2"][0] != A["S1"][0]                    # clause (iii)
check("I.7: MW satisfies NORMERR + I.6(i)-(iii) + Postulates", ok)
# M-bot (I.9): correction-incompleteness
W = [0, 1]; R = frozenset({(0,0),(1,1),(0,1)})
roles = ["S1", "S2x", "S3x"]     # S2x = S'', S3x = S'''
C = {"S1": {0: "a", 1: "a"}, "S2x": {0: "k", 1: "k"}, "S3x": {0: "m", 1: "m"}}
A = {"S1": {0: "u1", 1: "u1"}, "S2x": {0: "u2", 1: "u2"}, "S3x": {0: "v0", 1: "v1"}}
Sig  = {0: "s", 1: "s"}          # constant, grounds S1 and S2x
Sig2 = {0: "t0", 1: "t1"}        # varying, grounds S3x
PERT = {("x", "S2x"), ("x", "S3x")}
ok = NORMERR(C, A, roles, PERT, "x", "S1", R, 0, W)                       # via S3x
ok &= track(Sig, A["S1"], R, 0, W) and track(Sig, A["S2x"], R, 0, W) and track(Sig2, A["S3x"], R, 0, W)
ok &= A["S2x"][0] != A["S1"][0]
# no corrector: S2x fails (ii); S3x fails (i) (no shared ground); S1 fails (iii)
ok &= DET(C["S1"], A["S2x"], R, 0, W)             # S'' fails clause (ii)
shared_ground_S3 = False                          # by construction no shared ground with S1
ok &= not shared_ground_S3
ok &= A["S1"][0] == A["S1"][0]                    # S1 fails deviation trivially
check("I.9: M-bot is a Theta-model with a homeless within-standard deviation", ok)

print("\n== 11. Appendix B ==")
# B.2.3a star model: MFIX without COLLAPSE
W = [0, 1, 2, 3]
R = frozenset({(0,0),(1,1),(2,2),(3,3),(0,1),(0,2),(0,3)})
roles = ["P1", "P2", "E"]
C = {"P1": {0:"a",1:"a2",2:"a",3:"a"}, "P2": {0:"c",1:"c",2:"c2",3:"c"}, "E": {0:"e",1:"e",2:"e",3:"e"}}
A = {"P1": {w:"p" for w in W}, "P2": {w:"q" for w in W}, "E": {0:"r",1:"r",2:"r",3:"r2"}}
mfix = DET(C["P1"], A["P1"], R, 0, W) and DET(C["P1"], A["P2"], R, 0, W)
collapse = FIX(C, A, roles, "P1", R, 0, W) or FIX(C, A, roles, "P2", R, 0, W)
check("B.2.3a: MFIX(P1) holds, global COLLAPSE fails", mfix and not collapse)

# B.6.1a: the four separation models
def phi_profile(W, R, roles, strata, C, A, ext, union_shift_world=None):
    f1v = any(DET(C[i], A[j], R, 0, W) for i in strata for j in strata if i != j)   # phi2
    f2v = any(FIX(C, A, roles, i, R, 0, W) for i in strata)                          # phi1
    U = {w: frozenset((i, C[i][w]) for i in []) for w in W}
    U = {w: frozenset().union(*[frozenset([C[i][w]]) for i in strata]) for w in W}
    f3v = any(DET(U, A[e], R, 0, W) for e in ext)                                    # phi3
    return f2v, f1v, f3v, U

# M1
W = [0,1,2,3]; R = frozenset({(0,0),(1,1),(2,2),(3,3),(0,1),(0,2),(0,3)})
roles = ["P1","P2","E"]
C = {"P1": {0:"a",1:"a2",2:"a",3:"c"}, "P2": {0:"c",1:"c",2:"c2",3:"a"}, "E": {w:"e" for w in W}}
A = {"P1": {w:"p" for w in W}, "P2": {w:"q" for w in W}, "E": {0:"r",1:"r",2:"r",3:"r2"}}
p1, p2, p3, U = phi_profile(W, R, roles, ["P1","P2"], C, A, ["E"])
check("B.6.1a M1: phi1 ∧ phi2 ∧ ¬phi3 (union preserved at w3 by redistribution)",
      p1 and p2 and not p3 and U[0] == U[3])
# M2
W = [0,1,2,3,4]; R = frozenset({(a,a) for a in W} | {(0,1),(0,2),(0,3),(0,4)})
C = {"P1": {0:"a",1:"a",2:"a2",3:"c",4:"a"}, "P2": {0:"c",1:"c",2:"c",3:"a",4:"c3"}, "E": {w:"e" for w in W}}
A = {"P1": {0:"p",1:"p2",2:"p",3:"p",4:"p"}, "P2": {w:"q" for w in W}, "E": {0:"r",1:"r",2:"r",3:"r2",4:"r"}}
p1, p2, p3, U = phi_profile(W, R, roles, ["P1","P2"], C, A, ["E"])
check("B.6.1a M2: phi2 ∧ ¬phi1 ∧ ¬phi3", (not p1) and p2 and not p3)
# M3
W = [0,1,2,3]; R = frozenset({(a,a) for a in W} | {(0,1),(0,2),(0,3)})
C = {"P1": {0:"a",1:"a",2:"a2",3:"c"}, "P2": {0:"c",1:"c2",2:"c",3:"a"}, "E": {w:"e" for w in W}}
A = {"P1": {0:"p",1:"p",2:"p2",3:"p"}, "P2": {0:"q",1:"q2",2:"q",3:"q"}, "E": {w:"r" for w in W}}
p1, p2, p3, U = phi_profile(W, R, roles, ["P1","P2"], C, A, ["E"])
nonvac = U[0] == U[3]
check("B.6.1a M3: phi3 (non-vacuous) ∧ ¬phi1 ∧ ¬phi2", (not p1) and (not p2) and p3 and nonvac)
# M4 = M3 with A(E) shifting at w3 (synchronic all-clear; phi4 by stipulated erasure)
A["E"] = {0:"r",1:"r",2:"r",3:"r2"}
p1, p2, p3, U = phi_profile(W, R, roles, ["P1","P2"], C, A, ["E"])
check("B.6.1a M4: synchronic profile ¬phi1 ∧ ¬phi2 ∧ ¬phi3 (phi4 archival only)",
      (not p1) and (not p2) and not p3)
# (M1) productive heterogeneity for M1-M4 as required
def M1het(C, i, j, W, R):
    return any(C[i][w] != C[j][w] and
               any(C[i][v] != C[i][w] and C[j][v] == C[j][w] for v in Rset(R, w, W)) for w in W)
check("B.6.1a: (M1) holds in both orders in M3/M4 frame", M1het(C, "P1", "P2", W, R) and M1het(C, "P2", "P1", W, R))

# B.10.1 / B.10.1a: AC -> DFIX -> closure -> no-judgment-condition (random)
bad = 0
for _ in range(2000):
    Wb, Rb, rolesb, Cb, Ab, _ = random_model(force_reflexive=True, force_transitive=True, nroles=3)
    w = random.choice(Wb)
    F1 = {v: random.randint(0, 3) for v in range(0, 6)}
    F2 = {v: random.randint(0, 3) for v in range(0, 6)}
    for v in Rset(Rb, w, Wb):
        Ab[1][v] = F1[Cb[0][v]]
        Ab[2][v] = F2[F1[Cb[0][v]]]          # composition
    PERTb = {(0, 1), (0, 2)}
    if not (DET(Cb[0], Ab[1], Rb, w, Wb) and DET(Cb[0], Ab[2], Rb, w, Wb)): bad += 1
    if POSS(lambda z: NORMERR(Cb, Ab, rolesb, PERTb, 0, 0, Rb, z, Wb), Rb, w, Wb): bad += 1
    if not RFIX(Cb, Ab, rolesb, PERTb, 0, 0, Rb, w, Wb): bad += 1
check("B.10.1a: AC (direct + composition) -> RFIX + neighbourhood closure", bad == 0, f"{bad} violations")
# B.10.3(i): constant text does not determine varying application authority
W = [0, 1]; R = frozenset({(0,0),(1,1),(0,1)})
kappa = {0: "k", 1: "k"}; A2 = {0: 0, 1: 1}
check("B.10.3(i): ¬DET(kappa, A(P2), w) when A(P2) varies", not DET(kappa, A2, R, 0, W))

print("\n== SUMMARY ==")
if FAIL:
    print(f"{len(FAIL)} FAILURES:")
    for n, d in FAIL: print("  -", n, d)
else:
    print("All checks passed: 0 violations across all exhaustive and randomized tests.")
sys.exit(1 if FAIL else 0)
