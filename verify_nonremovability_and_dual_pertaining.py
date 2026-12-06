#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Delta verification for v118 of "No Self-Authorizing Norms: The Diagnostic
Closure Theorem" - targets the formal content changed since v112:
  (1) the rewritten non-removability model inside the proof of Proposition I.3
      (introduced in v116, final wording in v118): D={d}, W={w0,w1}, R=WxW,
      C(S) constant, S1,S2 pertaining, VERDICT/AIMNORM/JUDGMENT at w0,
      A(S1)=(emptyset,{d}), A(S2) its pointwise complement;
  (2) the two load-bearing features that model's closing sentence records;
  (3) Proposition B.10.3(ii) under the v117 typing of kappa (composition route);
  (4) an extended exhaustive pass on Theorem E.1e with TWO pertaining roles.
Python 3, no dependencies. Deterministic (seeded).
"""
import itertools, random, sys
random.seed(20260814)

FAIL = []
def check(name, cond, detail=""):
    status = "OK " if cond else "FAIL"
    if not cond: FAIL.append((name, detail))
    print(f"[{status}] {name}" + (f"  -- {detail}" if (detail and not cond) else ""))

def Rset(R, w, W): return [v for v in W if (w, v) in R]
def DET(G, a, R, w, W):
    return all(not (G[v] == G[w]) or a[v] == a[w] for v in Rset(R, w, W))
def NORMERR_via(C, A, T, S, R, w, W):
    return T != S and any(C[S][v] == C[S][w] and A[T][v] != A[T][w] for v in Rset(R, w, W))
def NORMERR(C, A, roles, PERT, x, S, R, w, W):
    return any((x, T) in PERT and NORMERR_via(C, A, T, S, R, w, W) for T in roles)
def POSS(phi, R, w, W): return any(phi(v) for v in Rset(R, w, W))
def CONST(Amap, R, w, W): return all(Amap[v] == Amap[w] for v in Rset(R, w, W))
def track(G, a, R, w, W):   # Postulate 2 body (pairwise on R[w])
    return all(not (G[v] == G[u]) or a[v] == a[u]
               for v in Rset(R, w, W) for u in Rset(R, w, W))
def is_refl(R, W): return all((a, a) in R for a in W)
def is_trans(R, W): return all((a, c) in R for (a, b) in R for (b2, c) in R if b == b2)

def acyclic(GRrel, nverts):
    adj = {i: [j for (i2, j) in GRrel if i2 == i] for i in range(nverts)}
    colour = {}
    def dfs(u):
        colour[u] = 1
        for v2 in adj.get(u, []):
            if colour.get(v2) == 1: return True
            if colour.get(v2) is None and dfs(v2): return True
        colour[u] = 2; return False
    return not any(colour.get(u) is None and dfs(u) for u in range(nverts))

print("== 1. Proposition I.3, non-removability model as printed in v118 ==")
# D = {d}; W = {w0, w1}; R = W x W; C(S) constant; S1, S2 pertain to x;
# VERDICT(x,S,w0), AIMNORM(x), JUDGMENT(x,S,w0); A(S1)w0=empty, A(S1)w1={d};
# A(S2) = pointwise complement of A(S1).
d = "d"; Dset = frozenset({d})
W = [0, 1]
R = frozenset({(a, b) for a in W for b in W})            # R = W x W, as printed
check("frame: R = WxW is reflexive and transitive (S5 frame)", is_refl(R, W) and is_trans(R, W))
check("frame: R[w0] exhausts W (the recorded load-bearing condition)", set(Rset(R, 0, W)) == set(W))

CS  = {0: frozenset({"a"}), 1: frozenset({"a"})}          # C(S) constant
AS1 = {0: frozenset(),      1: Dset}                      # A(S1)
AS2 = {0: Dset - AS1[0],    1: Dset - AS1[1]}             # pointwise complement
C = {"S": CS, "S1": {w: frozenset({"k"}) for w in W}, "S2": {w: frozenset({"m"}) for w in W}}
A = {"S": {w: frozenset({"s"}) for w in W}, "S1": AS1, "S2": AS2}
roles = ["S", "S1", "S2"]; PERT = {("x", "S1"), ("x", "S2")}

# (a) consistency of the JUDGMENT ascription with Definition A.4:
#     NORMERR(x,S,w0) "being witnessed through either authority"
check("NORMERR(x,S,w0) witnessed via S1", NORMERR_via(C, A, "S1", "S", R, 0, W))
check("NORMERR(x,S,w0) witnessed via S2", NORMERR_via(C, A, "S2", "S", R, 0, W))
check("NORMERR(x,S,w0) holds (clause (iii) of Definition A.4 satisfiable)",
      NORMERR(C, A, roles, PERT, "x", "S", R, 0, W))

# (b) "the two authority-extensions are the only varying members of E"
E = [dict(zip(W, vals)) for vals in itertools.product([frozenset(), Dset], repeat=len(W))]
varying = [e for e in E if len(set(map(frozenset, e.values()))) > 1]
check(f"|E| = 4 and exactly 2 vary, and they are A(S1), A(S2)  (|E|={len(E)})",
      len(E) == 4 and len(varying) == 2 and AS1 in varying and AS2 in varying)

# (c) "Tracking forces any ground of either to vary with it, hence to be one of those two"
forced = all((not track(g, t, R, 0, W)) or (g in (AS1, AS2))
             for t in (AS1, AS2) for g in E if True)
# i.e. any g in E that tracks a varying target must itself vary (hence be AS1 or AS2)
forced = all((g in (AS1, AS2)) or not track(g, t, R, 0, W) for t in (AS1, AS2) for g in E)
check("any tracking ground of A(S1)/A(S2) lies in {A(S1), A(S2)}", forced)

# (d) exhaustive: no Theta-expansion. GR as a relation on E x E at w0: 16 pairs -> 65,536.
ia, ib = E.index(AS1), E.index(AS2)
pairs = list(itertools.product(range(len(E)), repeat=2))
n_theta = 0
diagnosis_ok = True
for mask in range(1 << len(pairs)):
    GRrel = {pairs[k] for k in range(len(pairs)) if mask >> k & 1}
    p3 = any(j == ia for (_, j) in GRrel) and any(j == ib for (_, j) in GRrel)
    if not p3: continue                                   # Postulate 3 (JUDGMENT + PERTAINS fire)
    p2 = all(track(E[i], E[j], R, 0, W) for (i, j) in GRrel)
    if not p2: continue                                   # Postulate 2
    p1 = acyclic(GRrel, len(E))                           # Postulate 1 (all instances)
    if p1:
        n_theta += 1
    else:
        # diagnosis, per the printed reasoning: tracking confines grounds of A(S1)/A(S2)
        # to {A(S1), A(S2)}; the n=1 instance of Postulate 1 kills self-loops; what must
        # then remain is the mutual 2-cycle. So every P2+P3 relation either contains a
        # self-loop at ia/ib (n=1 instance) or contains both cross edges (higher instance).
        selfloop = (ia, ia) in GRrel or (ib, ib) in GRrel
        twocycle = (ib, ia) in GRrel and (ia, ib) in GRrel
        if not (selfloop or twocycle): diagnosis_ok = False
        # and tracking really confines the grounds:
        if not all(i in (ia, ib) for (i, j) in GRrel if j in (ia, ib)): diagnosis_ok = False
check("EXHAUSTIVE over all 65,536 GR-relations: NO Theta-expansion exists", n_theta == 0)
check("diagnosis exact: every P2+P3 GR is killed by P1 n=1 (self-loop) or the S1<->S2 2-cycle",
      diagnosis_ok)

print("\n== 2. The two load-bearing features of the construction (closing sentence) ==")
# (i) "without the judgment-configuration, Postulate 3 fires nowhere and GR = 0 satisfies Theta vacuously"
GR_empty = set()
JUDG_none = set()                                          # no judgment-configuration stipulated
p1 = acyclic(GR_empty, len(E))
p2 = all(track(E[gi], E[ai], R, 0, W) for (gi, ai) in GR_empty)        # computed; vacuous
p3 = all(any((gi2, ai) in GR_empty for gi2 in range(len(E)))
         for (_x, _S, _w) in JUDG_none for ai in (1, 2))               # computed; vacuous
check("without JUDGMENT: GR = empty satisfies Postulates 1-3 vacuously "
      "(all three conjuncts computed over the empty structures)", p1 and p2 and p3)

# (ii) "without R[w0] exhausting W, a ground could copy the separating profile on R[w0]
#      while differing at a configuration beyond it, and the cycle would not close"
W3 = [0, 1, 2]
R3 = frozenset({(0, 0), (1, 1), (2, 2), (0, 1)})          # R[0] = {0,1}; w2 beyond
check("variant frame reflexive+transitive, R[w0] proper subset of W",
      is_refl(R3, W3) and is_trans(R3, W3) and set(Rset(R3, 0, W3)) == {0, 1})
A1v = {0: frozenset(), 1: Dset, 2: frozenset()}           # A(S1) extended
A2v = {0: Dset, 1: frozenset(), 2: Dset}                  # A(S2) = pointwise complement
G1  = {0: frozenset(), 1: Dset, 2: Dset}                  # copies A(S1) on R[0], differs at w2
G2  = {0: Dset, 1: frozenset(), 2: frozenset()}           # copies A(S2) on R[0], differs at w2
distinct = len({tuple(sorted((k, frozenset(v)) for k, v in m.items())) for m in (A1v, A2v, G1, G2)}) == 4
E3v = [A1v, A2v, G1, G2]                                   # indexed extension space of the variant
GRv = {(2, 0), (3, 1)}                                     # GR: G1 grounds A(S1), G2 grounds A(S2)
p1v = acyclic(GRv, len(E3v))                               # computed acyclicity
p2v = all(track(E3v[gi], E3v[ai], R3, 0, W3) for (gi, ai) in GRv)
p3v = all(any(ai == t for (_gi, ai) in GRv) for t in (0, 1))   # both pertaining authorities grounded
check("variant: Theta-expansion EXISTS (grounds copy profiles on R[w0], differ at w2; "
      "P1-P3 all computed on the exhibited GR)",
      distinct and p1v and p2v and p3v)
# and the same grounds are unavailable in the printed model (no third world to differ at):
check("in the printed model no such ground exists outside {A(S1),A(S2)}",
      all(g in (AS1, AS2) or not (track(g, AS1, R, 0, W) or track(g, AS2, R, 0, W)) for g in E))

print("\n== 3. Proposition B.10.3(ii) under the v117 typing of kappa ==")
# kappa: designated constant member of E, value = one fixed subset of D at every configuration.
# A(P2)_v = g(kappa, h(C(P1)_v)) with g, h constant across R[w]  =>  DET(C(P1), A(P2), w),
# and with AC the closure of Corollary B.10.1a.
bad = 0
for _ in range(4000):
    n = random.randint(1, 4); Wr = list(range(n))
    Rr = {(a, b) for a in Wr for b in Wr if random.random() < 0.5} | {(a, a) for a in Wr}
    ch = True
    while ch:
        ch = False
        for a, b in list(Rr):
            for b2, c2 in list(Rr):
                if b == b2 and (a, c2) not in Rr: Rr.add((a, c2)); ch = True
    Dbig = frozenset(range(4))
    kap_val = frozenset(random.sample(range(4), random.randint(0, 4)))
    kappa = {w: kap_val for w in Wr}                       # constant member of E (v117 typing)
    CP1 = {w: random.randint(0, 3) for w in Wr}
    h = {v: random.randint(0, 3) for v in range(4)}        # constant across R[w]
    g = {(frozenset(kap_val), i): random.randint(0, 5) for i in range(4)}
    w = random.choice(Wr)
    AP2 = {v: None for v in Wr}
    for v in Wr:
        AP2[v] = g[(frozenset(kap_val), h[CP1[v]])] if v in Rset(Rr, w, Wr) else random.randint(0, 5)
    if not DET(CP1, AP2, Rr, w, Wr): bad += 1              # B.10.3(ii) first conjunct
    Cc = {"P1": CP1, "P2": {v: 9 for v in Wr}}
    Aa = {"P1": {v: 8 for v in Wr}, "P2": AP2}
    if POSS(lambda z: NORMERR(Cc, Aa, ["P1", "P2"], {("x", "P2")}, "x", "P1", Rr, z, Wr), Rr, w, Wr):
        bad += 1                                           # closure via B.10.1a
check("B.10.3(ii): f = g(kappa, h(.)) constant on R[w] -> DET + neighbourhood closure", bad == 0, f"{bad} violations")
# B.10.3(i) restated with the v117 typing: kappa constant in E, A(P2) non-constant -> not DET
W2 = [0, 1]; R2 = frozenset({(0, 0), (1, 1), (0, 1)})
kappa = {0: frozenset({1, 2}), 1: frozenset({1, 2})}
AP2 = {0: frozenset({0}), 1: frozenset({1})}
check("B.10.3(i): kappa in E constant, A(P2) varying -> ¬DET(kappa, A(P2), w0)",
      not DET(kappa, AP2, R2, 0, W2))

print("\n== 4. Theorem E.1e, extended exhaustive: TWO pertaining roles, all transitive 3-frames ==")
def all_transitive(n):
    Wl = list(range(n)); pairs = [(a, b) for a in Wl for b in Wl]
    for mask in range(1 << len(pairs)):
        R = frozenset(p for i, p in enumerate(pairs) if mask >> i & 1)
        if is_trans(R, Wl): yield R
def funfix_possible(Cs, Am, R, w, Wl):
    seen = {}
    for v in Rset(R, w, Wl):
        if Cs[v] in seen and seen[Cs[v]] != Am[v]: return False
        seen[Cs[v]] = Am[v]
    return True
Wn = [0, 1, 2]
transframes = list(all_transitive(3))
bad = 0; tested = 0
for R in transframes:
    for w in Wn:
        for Csv in itertools.product(range(2), repeat=3):
            Cs = dict(enumerate(Csv))
            for A1v_ in itertools.product(range(2), repeat=3):
                for A2v_ in itertools.product(range(2), repeat=3):
                    A1m = dict(enumerate(A1v_)); A2m = dict(enumerate(A2v_))
                    dfix = all(CONST(Am, R, w, Wn) or funfix_possible(Cs, Am, R, w, Wn)
                               for Am in (A1m, A2m))
                    if not dfix: continue
                    tested += 1
                    Cc = {"S": Cs, "T1": {v: 7 for v in Wn}, "T2": {v: 7 for v in Wn}}
                    Aa = {"S": {v: 8 for v in Wn}, "T1": A1m, "T2": A2m}
                    if POSS(lambda z: NORMERR(Cc, Aa, ["S", "T1", "T2"],
                                              {("x", "T1"), ("x", "T2")}, "x", "S", R, z, Wn),
                            R, w, Wn):
                        bad += 1
check(f"E.1e two-pertaining-role exhaustive on all {len(transframes)} transitive frames "
      f"({tested} DFIX configurations)", bad == 0, f"{bad} violations")

print("\n== SUMMARY ==")
if FAIL:
    print(f"{len(FAIL)} FAILURES:")
    for n, dd in FAIL: print("  -", n, dd)
else:
    print("All delta checks passed: 0 violations.")
sys.exit(1 if FAIL else 0)
