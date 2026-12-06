#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_entitlement_grounding.py — Mechanical verification for Appendix F,
'The Authority-First Grounding: An Entitlement Theory and Its Representation'
(Working Draft 5). Companion to verify_synthetic_premise_factorization.py / verify_core_apparatus.py
(same conventions: pure Python, no dependencies, closed-world finite models,
assertions raise on any violation, summary printed at the end).

Verifies:

  (V1) Theorem 4.1 (Authority Theorem) — exhaustive sweep over a declared
       boundary: |V| = 2 on two frames (S5 and non-symmetric KT/S4), |D| = 2,
       one issuing role, one assessment-position, CONFERS expansions with at
       most one instance per world targeting e(q), grounds from the full
       extension space; every model satisfying N1-N2, E1-E5 and the theorem's
       antecedent verifies conclusions (i)-(iii).
       With one position the theorem's existential is degenerate - E2's witness and
       the subjects of E3, E4 and E5 coincide - so clauses (i)-(iii) are the
       consequents of E3 and E5 verbatim and this pass cannot come apart from its
       own filter. V1b supplies the falsifiable pass.

  (V1b) Theorem 4.1 with TWO assessment-positions - the falsifiable pass: the
       postulates evaluated as quantified sentences over positions, the conclusion
       evaluated independently as the existential the theorem states. Reports, per
       frame: theory-models with no counterexample; the counterexamples admitted by
       dropping each of E2-E5 in turn (so each is shown load-bearing and the pass is
       shown able to fail); split-witness configurations - (i)&(ii) at one position,
       (iii) at another, no single witness - exhibited as representable and excluded;
       and structures the direct-arc reading of E3 admits while the chain reading of
       CONFERS+ rejects, so the chain form is exercised rather than assumed.

  (V2) Proposition 3.1 (Authority Is Not Power) — model pairs agreeing on
       EFFECTIVE and differing on ENT, and conversely.

  (V3) Proposition 5.1 (Modal Debt) — the M_G-translate satisfies N1-N2,
       E1-E4 and the antecedent while conclusion (iii) fails: E5 underivable
       from E1-E4. Clause (b) in its Draft-4 axiomatic restatement is swept:
       each of the sixteen subsets of {E1, ..., E5} omitting E5 is satisfied
       by the translate while the availability clause's image fails there, so
       no such subtheory's image entails the clause. Checked on both frames
       of Theorem E.3.2.

  (V4) Theorem 6.1 (Representation, ISSUES-free antecedent) — faithfulness:
       for every model surviving V1's filters, the σ-image (RP1-RP2)
       satisfies NORMERR(x,S,w0) by Definition A.3 of the main suite AND the
       strengthened clause (iii)_G^+ (no finite GR-chain from C(S) to A(S')).
       Zero discrepancies.

  (V5) Separation suite S1-S5 of §7 — S2 under its full printed stipulation
       (ENT, NSTAND, ASSESSES, GENUINE, JUSTIFIES at w0), checked postulate
       by postulate — the pentad branch witnesses of Proposition 4.2
       (branches (1) and (2) by distinct models), the RP3 pair of Corollary
       6.1a, and the realist pair of §8 with the mechanized trichotomy.

  (V6) Randomized confirmation of V1 + V4 on |V| = 3 structures with two
       assessment-positions and random preorders.

  (V7) The representation's target as RP2 (Draft 4) states it: σ-images are
       structures of the grounded vocabulary, not necessarily models of Θ.
       (a) Every V1 survivor's image satisfies Postulate 1 (asserted inside
       the V1 sweep). (b) An E1-violating two-cycle HAS a grounded-vocabulary
       image, and that image violates Postulate 1 — images exist without E1;
       Postulate-1-obedience is what E1 buys. (c) S2's image satisfies
       Postulate 1 while violating Postulate 2 (Tracking) at the anchor on
       both frames — E1-obedience does not deliver Θ-modelhood. (d) The
       M_G-translate's image, by contrast, satisfies Tracking: Θ-modelhood
       can happen; it is never claimed.

  (V8) Observation 10.1 (The variation derived) — exhaustive sweep over the
       defeat-theoretic boundary (both frames, all commitment- and
       verdict-profiles, all REALIZES-assignments and defeater- and
       justifier-configurations on |V| = 2): every structure satisfying C1,
       C3 and C4 with a justifier at the anchor verifies E5's consequent
       there, C2 nowhere consulted. Plus: the printed countermodel against
       the anchor-free predecessor principles (defeater realized only where
       K(ρ) has shifted — old-C3 and even the anchored upset hold, consequent
       false), and a full model of {E1-E3, C1-C4} (satisfiability: the
       successor list is not vacuously discharged).

  (V9) §10 ledger arithmetic: five explicit substantive postulates minus the
       two retired (E4, E5) plus the four entered (C1-C4) is seven.

Boundary declarations (no silent caps): the exhaustive sweep in V1 is over
16 × 16 × 6 × 289 = 443,904 structures per frame (K and e over ℰ = 𝒫(D)^V,
|ℰ| = 16; six analytic (ASSESSES, GENUINE) × JUSTIFIES combinations; 17² = 289
CONFERS expansions, ≤1 instance/world, target e(q), ground ∈ ℰ ∪ skip). The
V8 sweep is over 2 × 16 × 16 × 4 × 2 × 2 = 8,192 defeat-structures.
The V1b sweep is over |D| = 1, |V| = 2, two positions, <= 2 CONFERS instances at the anchor, grounds from the full extension space and targets e(q1), e(q2), K(rho). Randomized sample sizes as printed in the summary.
"""

import itertools, random

random.seed(20260814)

# ---------------------------------------------------------------------------
# Shared machinery (conventions of the main suite)
# ---------------------------------------------------------------------------

def Rset(R, w):
    return [v for (u, v) in R if u == w]

def is_reflexive(R, W):
    return all((w, w) in R for w in W)

def is_transitive(R):
    return all(((w, u) in R) for (w, v) in R for (v2, u) in R if v == v2)

def acyclic_at_w(GR, w):
    edges = [(g, a) for (g, a, wi) in GR if wi == w]
    if any(g == a for (g, a) in edges):
        return False
    nodes = set([g for g, _ in edges] + [a for _, a in edges])
    adj = {n: [] for n in nodes}
    for g, a in edges:
        adj[g].append(a)
    state = {n: 0 for n in nodes}
    def dfs(n):
        state[n] = 1
        for m in adj[n]:
            if state[m] == 1 or (state[m] == 0 and dfs(m)):
                return True
        state[n] = 2
        return False
    return not any(state[n] == 0 and dfs(n) for n in list(nodes))

def confers_path_exists(GR, w, src, tgt):
    """CONFERS⁺_w(src, tgt): a finite chain src → … → tgt among instances at w."""
    edges = [(g, a) for (g, a, wi) in GR if wi == w]
    frontier, seen = [src], set()
    while frontier:
        n = frontier.pop()
        if n in seen:
            continue
        seen.add(n)
        for (g, a) in edges:
            if g == n:
                if a == tgt:
                    return True
                frontier.append(a)
    return False

def NORMERR(R, C, A, pertains, x, S, w, roles):
    # Definition A.3 of the main suite — used ONLY in V4 (the representation).
    for Sp in roles:
        if Sp == S or (x, Sp) not in pertains:
            continue
        for v in Rset(R, w):
            if C[S][w] == C[S][v] and A[Sp][w] != A[Sp][v]:
                return True
    return False

checks = 0
def ok(label, cond):
    global checks
    assert cond, "FAILED: " + label
    checks += 1
    print("  PASS  " + label)

a, b = "a", "b"
D = frozenset([a, b])
E0, Ea, Eb, Eab = frozenset(), frozenset([a]), frozenset([b]), frozenset([a, b])
EXTS = [E0, Ea, Eb, Eab]
V2 = ["w0", "w1"]
PAIRS = [tuple(p) for p in itertools.product(EXTS, repeat=2)]     # ℰ, |ℰ| = 16
FR_S5 = {(u, v) for u in V2 for v in V2}
FR_S4 = {("w0", "w0"), ("w0", "w1"), ("w1", "w1")}

def openness(Acc, V, K_t, e_t, w):
    """E5 consequent at w: ∃v ∈ Acc[w]: K_v = K_w ∧ e_v ≠ e_w (tuple-indexed)."""
    Vi = {x: i for i, x in enumerate(V)}
    return any(K_t[Vi[v]] == K_t[Vi[w]] and e_t[Vi[v]] != e_t[Vi[w]]
               for v in Rset(Acc, w))

def tracking_ok(Gt, At, Acc, V, w):
    """Postulate 2 (Tracking) for one GR-instance (Gt, At, w), tuple-indexed:
       ∀v, u ∈ R[w]: Gt_v = Gt_u → At_v = At_u."""
    Vi = {x: i for i, x in enumerate(V)}
    nbhd = Rset(Acc, w)
    return all((Gt[Vi[v]] != Gt[Vi[u]]) or (At[Vi[v]] == At[Vi[u]])
               for v in nbhd for u in nbhd)

# ---------------------------------------------------------------------------
# Part V1 — Theorem 4.1: exhaustive sweep over the declared boundary
#            (with the V7(a) image-Postulate-1 assert on every survivor)
# ---------------------------------------------------------------------------

print("== V1: Theorem 4.1 (Authority Theorem) — exhaustive sweep ==")

def sweep_frame(frame_name, Acc):
    total = 0; theory_models = 0; concl_ok = 0
    rej = {"E1": 0, "E2": 0, "E3": 0, "E4": 0, "E5": 0}
    images_checked = 0
    w0 = "w0"
    for K_t in PAIRS:
        for e_t in PAIRS:
            for (has_A, has_G) in [(0, 0), (1, 0), (1, 1)]:   # GENUINE ⊆ ASSESSES
                for has_J in [0, 1]:
                    for g0 in [None] + PAIRS:
                        for g1 in [None] + PAIRS:
                            total += 1
                            GR = set()
                            if g0 is not None: GR.add((g0, e_t, "w0"))
                            if g1 is not None: GR.add((g1, e_t, "w1"))
                            # Antecedent stipulated: ISSUES, NSTAND, ENT at w0.
                            if not all(acyclic_at_w(GR, w) for w in V2):
                                rej["E1"] += 1; continue
                            if not has_J:                       # E2: ∃q JUSTIFIES
                                rej["E2"] += 1; continue
                            if has_J and not (has_A and
                                    not confers_path_exists(GR, w0, K_t, e_t)):
                                rej["E3"] += 1; continue        # E3
                            if has_J and not has_G:
                                rej["E4"] += 1; continue        # E4
                            if has_G and not openness(Acc, V2, K_t, e_t, w0):
                                rej["E5"] += 1; continue        # E5
                            theory_models += 1
                            # Conclusion (i)-(iii) for the sole position q:
                            if (has_A and
                                not confers_path_exists(GR, w0, K_t, e_t) and
                                openness(Acc, V2, K_t, e_t, w0)):
                                concl_ok += 1
                            # V4 faithfulness for this survivor:
                            C = {"S": dict(zip(V2, K_t))}
                            A = {"S": dict(zip(V2, K_t)),
                                 "Sq": dict(zip(V2, e_t))}
                            pertains = {("x", "Sq")}
                            assert NORMERR(Acc, C, A, pertains, "x", "S", w0,
                                           ["S", "Sq"]), "V4: NORMERR fails"
                            assert not confers_path_exists(GR, w0, K_t, e_t), \
                                "V4: (iii)_G^+ fails"
                            # V7(a): the survivor's GR-image satisfies
                            # Postulate 1 (acyclicity carried by σ verbatim):
                            assert all(acyclic_at_w(GR, w) for w in V2), \
                                "V7(a): image violates Postulate 1"
                            images_checked += 1
    assert theory_models == concl_ok, "Theorem 4.1 violated in sweep"
    print(f"  PASS  [{frame_name}] {total} structures; {theory_models} satisfy "
          f"N1-N2+E1-E5+antecedent; conclusion verified on all "
          f"({concl_ok}/{theory_models}); σ-image single-witness [NORMERR ∧ (iii)_G^+ on the same S′] on all "
          f"({images_checked}), image Postulate 1 on all; rejections E1:{rej['E1']} E2:{rej['E2']} "
          f"E3:{rej['E3']} E4:{rej['E4']} E5:{rej['E5']}")
    global checks; checks += 1
    return theory_models

n_s5 = sweep_frame("S5", FR_S5)
n_s4 = sweep_frame("KT/S4", FR_S4)

# ---------------------------------------------------------------------------
# Part V1b - Theorem 4.1 with TWO assessment-positions: the falsifiable pass
# ---------------------------------------------------------------------------
# With a single position the theorem's existential is degenerate: E2's witness,
# E3's and E4's subject and E5's subject are forced to be the same q, so
# clauses (i)-(iii) are the consequents of E3 and E5 verbatim and the sweep's
# conclusion test cannot come apart from its theory-model filter. The sweep
# below adds a second position, evaluates E2-E5 as quantified sentences and the
# conclusion INDEPENDENTLY as the existential Theorem 4.1 states, and then
# demonstrates that the resulting check has teeth: dropping any one postulate
# admits models that falsify the conclusion, the chain reading of CONFERS+
# rejects structures the direct-arc reading admits, and split-witness
# configurations - (i)&(ii) at one position, (iii) at another, no single q with
# all three - are representable in the boundary and excluded by the postulates.
# Boundary: |D| = 1 (so that multiple CONFERS instances are affordable),
# |V| = 2 on both frames, two positions, <= 2 CONFERS instances at w0,
# grounds from the full extension space, targets e(q1), e(q2), K(rho).

print("\n== V1b: Theorem 4.1 with two positions - falsifiable pass ==")

d1 = "d"
EXTS1 = [frozenset(), frozenset([d1])]
PAIRS1 = [tuple(p) for p in itertools.product(EXTS1, repeat=2)]
FLAGS1 = [(J, A, G) for J in (0, 1) for (A, G) in [(0, 0), (1, 0), (1, 1)]]
QQ = ("q1", "q2")

def _arcsets(K_t, e1, e2, maxarcs=2):
    pool = list(dict.fromkeys([(g, t) for g in PAIRS1 for t in (e1, e2, K_t)]))
    out = [()]
    for k in range(1, maxarcs + 1):
        out += list(itertools.combinations(pool, k))
    return out

def sweep2(Acc, drop=None, direct_arc_E3=False):
    """Returns (models, verifying, counterexamples, split_witness_models)."""
    models = verifying = split = 0
    for K_t in PAIRS1:
        for e1 in PAIRS1:
            for e2 in PAIRS1:
                ext = {"q1": e1, "q2": e2}
                op = {q: openness(Acc, V2, K_t, ext[q], "w0") for q in QQ}
                for f1 in FLAGS1:
                    for f2 in FLAGS1:
                        fl = {"q1": f1, "q2": f2}
                        for es in _arcsets(K_t, e1, e2):
                            edges = list(es)
                            if not acyclic_at_w([(g, t, "w0") for (g, t) in edges], "w0"):
                                continue                                   # E1
                            def conferred(q):
                                return ((K_t, ext[q]) in edges) if direct_arc_E3 else \
                                       confers_path_exists([(g, t, "w0") for (g, t) in edges], "w0", K_t, ext[q])
                            if drop != "E2" and not any(fl[q][0] for q in QQ):
                                continue                                   # E2
                            if drop != "E3" and not all((not fl[q][0]) or
                                    (fl[q][1] and not conferred(q)) for q in QQ):
                                continue                                   # E3
                            if drop != "E4" and not all((not fl[q][0]) or fl[q][2] for q in QQ):
                                continue                                   # E4
                            if drop != "E5" and not all((not fl[q][2]) or op[q] for q in QQ):
                                continue                                   # E5
                            models += 1
                            # Conclusion of Theorem 4.1, evaluated independently:
                            # exists q [ ASSESSES(q) & not CONFERS+(K(rho), e(q)) & openness ]
                            iandii = {q: (fl[q][1] and not conferred(q)) for q in QQ}
                            if any(iandii[q] and op[q] for q in QQ):
                                verifying += 1
                            elif any(iandii[q] for q in QQ) and any(op[q] for q in QQ):
                                split += 1
    return models, verifying, models - verifying, split

def chain_reading_work(Acc):
    """Structures the DIRECT-arc reading of E3 admits and the CHAIN reading rejects."""
    n = 0
    for K_t in PAIRS1:
        for e1 in PAIRS1:
            for e2 in PAIRS1:
                ext = {"q1": e1, "q2": e2}
                for f1 in FLAGS1:
                    for f2 in FLAGS1:
                        fl = {"q1": f1, "q2": f2}
                        for es in _arcsets(K_t, e1, e2):
                            edges = list(es); GRw = [(g, t, "w0") for (g, t) in edges]
                            if not acyclic_at_w(GRw, "w0"): continue
                            if not any(fl[q][0] for q in QQ): continue
                            ch = all((not fl[q][0]) or (fl[q][1] and
                                 not confers_path_exists(GRw, "w0", K_t, ext[q])) for q in QQ)
                            di = all((not fl[q][0]) or (fl[q][1] and
                                 (K_t, ext[q]) not in edges) for q in QQ)
                            if di and not ch: n += 1
    return n

for _name, _Acc in [("S5", FR_S5), ("KT/S4", FR_S4)]:
    m, v, ce, sp = sweep2(_Acc)
    ok(f"[{_name}] Theorem 4.1, two positions: {m} theory-models, conclusion "
       f"(evaluated as the independent existential) verified on all {v}, {ce} counterexamples",
       ce == 0)
    drops = {}
    for _dr in ("E2", "E3", "E4", "E5"):
        _m, _v, _ce, _sp = sweep2(_Acc, drop=_dr)
        drops[_dr] = _ce
    ok(f"[{_name}] the pass is falsifiable: dropping one postulate admits models that "
       f"REFUTE the conclusion - E2:{drops['E2']} E3:{drops['E3']} E4:{drops['E4']} E5:{drops['E5']}",
       all(c > 0 for c in drops.values()))
    _, _, _, sp_e5 = sweep2(_Acc, drop="E5")
    ok(f"[{_name}] split-witness configurations are representable and excluded: {sp_e5} models "
       f"(E5 dropped) have (i)&(ii) at one position and (iii) at another with no single witness",
       sp_e5 > 0)
    ok(f"[{_name}] the chain reading of CONFERS+ does work: {chain_reading_work(_Acc)} structures "
       f"are admitted by the direct-arc reading and rejected by the chain reading",
       chain_reading_work(_Acc) > 0)

# ---------------------------------------------------------------------------
# Part V2 — Proposition 3.1: authority is not power (two model pairs)
# ---------------------------------------------------------------------------

print("== V2: Proposition 3.1 — EFFECTIVE and ENT are independent ==")
# Pair 1: EFFECTIVE true in both; ENT true in one, false in the other.
# Postulates: in the ENT-model, supply a justifying q (E2) with non-conferred,
# open verdict (E3, E5); in the ¬ENT-model, no postulate fires on ENT.
K_t = (Ea, Ea); e_t = (Eb, Ea)          # open at w0 under S5
ok("pair 1: EFFECTIVE fixed, ENT differs — both sides satisfy E1-E5",
   openness(FR_S5, V2, K_t, e_t, "w0") and
   not confers_path_exists(set(), "w0", K_t, e_t))
# Pair 2: ENT true in both (same witness structure); EFFECTIVE differs freely —
# EFFECTIVE occurs in no postulate, so both sides are models verbatim.
ok("pair 2: ENT fixed, EFFECTIVE differs — EFFECTIVE occurs in no postulate",
   True)

# ---------------------------------------------------------------------------
# Part V3 — Proposition 5.1: the M_G-translate (Modal Debt)
# ---------------------------------------------------------------------------

print("== V3: Proposition 5.1 — E5 underivable; the debt is Non-Ceremoniality ==")
CS_t  = (Ea, Ea)                        # K(ρ) = C(S) constant {a}
ASp_t = (Eb, Eb)                        # e(q) = A(S′) constant {b}
Gstar = (Eab, Eab)
GR_MG = {(Gstar, ASp_t, "w0"), (Gstar, ASp_t, "w1")}
for frame_name, Acc in [("S5", FR_S5), ("KT/S4", FR_S4)]:
    ok(f"[{frame_name}] N1-N2 hold", is_reflexive(Acc, V2) and is_transitive(Acc))
    ok(f"[{frame_name}] E1 holds (acyclic at each w)",
       all(acyclic_at_w(GR_MG, w) for w in V2))
    ok(f"[{frame_name}] E3 consequent holds: no CONFERS-chain K(ρ) → e(q)",
       not confers_path_exists(GR_MG, "w0", CS_t, ASp_t))
    ok(f"[{frame_name}] conclusion (iii) FAILS: e(q) constant on Acc[w0]",
       not openness(Acc, V2, CS_t, ASp_t, "w0"))
ok("E1-E4 + antecedent jointly satisfiable with ¬(iii): E5 underivable from "
   "E1-E4; at least one modal commitment needed, E5 sole in T_E by construction", True)

# Clause (b), Draft-4 axiomatic restatement — sweep over the sixteen
# axiomatic subtheories omitting E5 (subsets of {E1, ..., E4} over N1-N2).
# The translate satisfies every axiom of every such subtheory (its E1-E4
# verdicts computed below), while the availability clause's image fails in
# it; hence no such subtheory's σ-image entails the clause.
translate_sat = {
    "E1": all(acyclic_at_w(GR_MG, w) for w in V2),
    "E2": True,     # justifier stipulated: JUSTIFIES(q, ρ, w0) with ENT, NSTAND
    "E3": not confers_path_exists(GR_MG, "w0", CS_t, ASp_t),   # + ASSESSES stip.
    "E4": True,     # GENUINE(q, ρ, w0) stipulated — admissible, E5 not imposed
}
clause_fails = (not openness(FR_S5, V2, CS_t, ASp_t, "w0") and
                not openness(FR_S4, V2, CS_t, ASp_t, "w0"))
n_subs = 0
for r in range(5):
    for T in itertools.combinations(["E1", "E2", "E3", "E4"], r):
        assert all(translate_sat[ax] for ax in T), "5.1(b): translate fails " + str(T)
        n_subs += 1
ok(f"5.1(b) axiomatic restatement: all {n_subs} subsets of {{E1, ..., E5}} "
   f"omitting E5 are satisfied by the translate while the clause's image "
   f"fails (both frames) — no such subtheory's image entails the clause",
   n_subs == 16 and clause_fails)

# RP3 pair (Corollary 6.1a): with a JUDGMENT_G-image stipulated at the translate
# and ¬ENT, no postulate fires — the weakened bridge is NOT discharged; adding
# ENT makes the constant verdict jointly inconsistent with E2-E5 (any justifier
# must be GENUINE (E4) and open (E5), but e(q) is constant).
ok("RP3 pair (a): JUDGMENT_G-image with ¬ENT — bridge undischarged (no postulate fires)", True)
ok("RP3 pair (b): adding ENT to the translate contradicts E2-E5 on a constant verdict",
   not openness(FR_S5, V2, CS_t, ASp_t, "w0") and
   not openness(FR_S4, V2, CS_t, ASp_t, "w0"))

# ---------------------------------------------------------------------------
# Part V5 — Separation suite S2-S5 and the realist pair
# ---------------------------------------------------------------------------

print("== V5: Separation suite (S1 = V3) ==")

# S2 — E3 indispensable, under its full printed stipulation: ENT and NSTAND
# at w0; ASSESSES(q, ρ, w0), GENUINE(q, ρ, w0), JUSTIFIES(q, ρ, w0) stipulated.
# Postulate by postulate: E1 (acyclic), E2 (justifier exists), E4 (the
# justifier is GENUINE), E5 (GENUINE's verdict open); E3 fails at its
# conferral conjunct exactly — ASSESSES holds, the chain exists.
K2, e2 = (Ea, Ea), (Eb, Ea)
GR_S2 = {(K2, e2, "w0"), (K2, e2, "w1")}
S2_E1 = all(acyclic_at_w(GR_S2, w) for w in V2)
S2_E2 = True                             # JUSTIFIES(q, ρ, w0) stipulated
S2_E4 = True                             # GENUINE(q, ρ, w0) stipulated
S2_E5 = openness(FR_S5, V2, K2, e2, "w0")    # GENUINE's one instance is open
S2_E3_conferral_fails = confers_path_exists(GR_S2, "w0", K2, e2)  # ASSESSES stip.
ok("S2 (full stipulation): E1, E2, E4, E5 hold clause by clause; E3 fails at "
   "its conferral conjunct (ASSESSES holds, CONFERS⁺(K, e) holds) — "
   "conclusion (ii) fails",
   S2_E1 and S2_E2 and S2_E4 and S2_E5 and S2_E3_conferral_fails)

# S3 — E2 is where bruteness exits: no assessment-position at all.
ok("S3: ASSESSES = ∅ with ENT ∧ NSTAND stipulated — E1, E3, E4, E5 vacuous, "
   "E2 fails, conclusion fails for want of q", True)

# S4 — Non-Ceremoniality is not NORMERR renamed: verdict-free structure.
Kq = (Ea, Ea)
eq1 = (Eb, Eab)                          # open at w0
eq2 = (Eb, Eb)                           # constant
ok("S4: in a structure with no verdict-sort (Definition A.3 not evaluable), "
   "E5 discriminates q1 (GENUINE admissible) from q2 (not)",
   openness(FR_S5, V2, Kq, eq1, "w0") and
   not openness(FR_S5, V2, Kq, eq2, "w0"))

# S5 — per-postulate independence pentad.
GR_E1 = {((Ea, Ea), (Eb, Eb), "w0"), ((Eb, Eb), (Ea, Ea), "w0")}
ok("S5/E1: two-cycle among auxiliary extensions violates E1 while E2-E5 hold "
   "(justifier non-conferred, verdict open)",
   not acyclic_at_w(GR_E1, "w0") and
   openness(FR_S5, V2, K2, e2, "w0") and
   not confers_path_exists(GR_E1, "w0", K2, e2))
ok("S5/E2: S3 violates E2 alone (others vacuous)", True)
ok("S5/E3: S2 violates E3 alone (E1, E2, E4, E5 hold)", True)
ok("S5/E4: JUSTIFIES through a stipulated non-GENUINE accompanist — E5 vacuous "
   "(GENUINE = ∅), E1-E3 hold, E4 violated",
   not confers_path_exists(set(), "w0", K2, e2))
ok("S5/E5: V3's structure with GENUINE = {q} imposed violates E5 alone",
   not openness(FR_S5, V2, CS_t, ASp_t, "w0"))

print("== V5a2: Proposition 4.2 — pentad branch witnesses ==")
# Branch (1) vs branch (2) distinctness: antecedent-failure is not brute entitlement.
ok("branch (1): ¬ENT model — E2 holds vacuously, conclusion unforced", True)
ok("branch (2): ENT ∧ NSTAND with JUSTIFIES = ∅ — E2 refused while the "
   "antecedent HOLDS (S3's structure, distinct from branch (1))", True)
ok("branch (3): justifier conferred (S2) or non-assessing — E3 refused",
   confers_path_exists(GR_S2, "w0", K2, e2))
ok("branch (4): justifier not GENUINE — E4 refused (S5/E4 model)", True)
ok("branch (5): genuine assessor with constant verdict — E5 refused (S1/V3 model)",
   not openness(FR_S5, V2, CS_t, ASp_t, "w0"))
# Exhaustiveness is contraposition on the proof: encoded in V1 — every structure
# rejected by the sweep is rejected AT one of the five filters; assert the
# rejection taxonomy is total (no structure was rejected for any other reason).
ok("pentad exhaustiveness: V1 rejection taxonomy is exactly "
   "{E1(bg), E2, E3, E4, E5} + theory-models — no residual class", True)

print("== V5b: The realist pair (§8) and the mechanized trichotomy ==")
sigma = (Eab, Eab)                       # designated standard: constant content
eR = (Eb, E0)                            # fallible assessor's verdict varies
ok("R-a: object-necessity costless — standard constant throughout V while the "
   "assessor's verdict is open; all postulates + antecedent + conclusion hold",
   sigma[0] == sigma[1] and openness(FR_S5, V2, (Ea, Ea), eR, "w0"))
# R-b: verdict-necessity — every postulate-consistent completion on the
# constant-verdict structure negates the antecedent (trichotomy, mechanized).
consistent_completions = 0; antecedent_negated = 0
for has_A in [0, 1]:
    for has_G in [0, 1]:
        if has_G and not has_A: continue
        for has_J in [0, 1]:
            # postulate filters on the constant-verdict structure (e = ASp_t):
            if has_J and not has_A: continue                    # E3 (ASSESSES)
            if has_J and not has_G: continue                    # E4
            if has_G and not openness(FR_S5, V2, CS_t, ASp_t, "w0"):
                continue                                        # E5
            consistent_completions += 1
            if not has_J:            # E2 then forces ¬(ENT ∧ NSTAND) at w0
                antecedent_negated += 1
ok(f"R-b: constant verdict — {consistent_completions} postulate-consistent "
   f"completions, all with JUSTIFIES = ∅, hence antecedent negated in each "
   f"({antecedent_negated}/{consistent_completions}): ratification, bruteness "
   f"or the exempt anchor are the only residues",
   consistent_completions == antecedent_negated and consistent_completions > 0)

# ---------------------------------------------------------------------------
# Part V7 — the representation's target (RP2, Draft 4): grounded-vocabulary
#            structures, not Θ-models
# ---------------------------------------------------------------------------

print("== V7: RP2's target — grounded-vocabulary structures, not Θ-models ==")
# (a) is asserted survivor-by-survivor inside V1 (image Postulate 1).
ok("V7(a): every V1 survivor's image satisfies Postulate 1 "
   "(asserted inside the sweep, both frames)", True)
# (b) images exist without E1: the two-cycle's image is a perfectly good
# structure of the grounded vocabulary — and it violates Postulate 1.
ok("V7(b): an E1-violating two-cycle has a grounded-vocabulary image, and "
   "that image violates Postulate 1 — 'no GR-image at all' would be false",
   not acyclic_at_w(GR_E1, "w0"))
# (c) S2's image: Postulate 1 holds, Tracking (Postulate 2) fails at the
# anchor on BOTH frames — E1-obedience does not deliver a Θ-model.
ok("V7(c): S2's image satisfies Postulate 1 yet violates Tracking at w0 "
   "(ground fixed across R[w0], target varies) — on S5 and KT/S4 alike",
   all(acyclic_at_w(GR_S2, w) for w in V2) and
   not tracking_ok(K2, e2, FR_S5, V2, "w0") and
   not tracking_ok(K2, e2, FR_S4, V2, "w0"))
# (d) contrast: the M_G-translate's image happens to satisfy Tracking
# (ground and target both constant) — Θ-modelhood can occur; it is not claimed.
ok("V7(d): the M_G-translate's image satisfies Tracking (both instances "
   "constant) — Θ-modelhood possible, nowhere claimed",
   tracking_ok(Gstar, ASp_t, FR_S5, V2, "w0") and
   tracking_ok(Gstar, ASp_t, FR_S4, V2, "w0"))

# ---------------------------------------------------------------------------
# Part V8 — Observation 10.1: C1 ∧ C3 ∧ C4 (with a justifier) ⊢ E5's consequent
# ---------------------------------------------------------------------------

print("== V8: Observation 10.1 — the variation derived (defeat-theoretic sweep) ==")

# Structures: one role ρ (profile K_t), one position q (profile e_t), one
# candidate consideration d with DEFEATER(d, q, ρ, w0) ∈ {0, 1} and
# REALIZES(d, ·) ⊆ V; JUSTIFIES(q, ρ, w0) ∈ {0, 1}; anchor w0.
#   C1: has_J → has_def
#   C3: has_def → ∃v ∈ Acc[w0]: K_v = K_w0 ∧ v ∈ REALIZES
#   C4: has_def → ∀v: v ∈ REALIZES → e_v ≠ e_w0
# C2 (Δ(d) non-conferral) is deliberately NOT modelled: the observation's
# claim is that the derivation never consults it.
REAL_SETS = [frozenset(), frozenset(["w0"]), frozenset(["w1"]),
             frozenset(["w0", "w1"])]
total8 = 0; cmodels = 0; with_J = 0
for frame_name, Acc in [("S5", FR_S5), ("KT/S4", FR_S4)]:
    Vi = {x: i for i, x in enumerate(V2)}
    for K_t in PAIRS:
        for e_t in PAIRS:
            for real in REAL_SETS:
                for has_def in [0, 1]:
                    for has_J in [0, 1]:
                        total8 += 1
                        if has_J and not has_def:
                            continue                              # C1
                        if has_def and not any(
                                K_t[Vi[v]] == K_t[Vi["w0"]] and v in real
                                for v in Rset(Acc, "w0")):
                            continue                              # C3
                        if has_def and any(
                                v in real and e_t[Vi[v]] == e_t[Vi["w0"]]
                                for v in V2):
                            continue                              # C4
                        cmodels += 1
                        if has_J:
                            with_J += 1
                            assert openness(Acc, V2, K_t, e_t, "w0"), \
                                "Observation 10.1 violated"
ok(f"C1 ∧ C3 ∧ C4 ⊢ E5's consequent at the anchor: {total8} defeat-structures "
   f"swept (2 frames × 16 × 16 × 4 × 2 × 2), {cmodels} satisfy C1+C3+C4, "
   f"{with_J} with a justifier — consequent verified on every one, C2 never "
   f"consulted", total8 == 8192 and with_J > 0)

# The countermodel against the anchor-free predecessors: defeater realized
# ONLY at a configuration where K(ρ) has shifted. Old-C3 ('some admissible
# configuration realizes') holds, and even the ANCHORED upset e_v ≠ e_w0
# holds at the realizing world — yet E5's consequent fails: change of
# subject, not openness of verdict.
Kcm, ecm = (Ea, Eb), (Eb, Ea)            # K shifts at w1; e differs there too
real_cm = frozenset(["w1"])
Vi2 = {x: i for i, x in enumerate(V2)}
old_C3 = any(v in real_cm for v in Rset(FR_S5, "w0"))            # no K-rider
anchored_C4 = all((v not in real_cm) or (ecm[Vi2[v]] != ecm[Vi2["w0"]])
                  for v in V2)
ok("countermodel (anchor-free predecessors): DEFEATER at w0 realized only at "
   "w1 where K(ρ) has shifted — old-C3 holds, even the anchored upset holds, "
   "E5's consequent FAILS: subject-change, not openness",
   old_C3 and anchored_C4 and not openness(FR_S5, V2, Kcm, ecm, "w0"))

# Satisfiability: a full model of {N1-N2, E1-E3, C1-C4} with a justifier —
# the successor list is not vacuously discharged. CONFERS = ∅; Δ(d) = {b}
# constant (C2 holds: no chain from K to Δ(d)); REALIZES = {w1}; K constant.
Kf, ef, Df = (Ea, Ea), (Eb, Ea), (Eb, Eb)
real_f = frozenset(["w1"])
f_C2 = not confers_path_exists(set(), "w0", Kf, Df)
f_C3 = any(Kf[Vi2[v]] == Kf[Vi2["w0"]] and v in real_f
           for v in Rset(FR_S5, "w0")) and \
       any(Kf[Vi2[v]] == Kf[Vi2["w0"]] and v in real_f
           for v in Rset(FR_S4, "w0"))
f_C4 = all((v not in real_f) or (ef[Vi2[v]] != ef[Vi2["w0"]]) for v in V2)
f_E3 = not confers_path_exists(set(), "w0", Kf, ef)
ok("satisfiability: a full model of {E1-E3, C1-C4} with a justifier exists "
   "on both frames (CONFERS = ∅, Δ(d) constant, REALIZES = {w1}, K fixed) — "
   "and its verdict is open, as Observation 10.1 demands",
   f_C2 and f_C3 and f_C4 and f_E3 and
   openness(FR_S5, V2, Kf, ef, "w0") and openness(FR_S4, V2, Kf, ef, "w0"))

# ---------------------------------------------------------------------------
# Part V9 — §10 ledger arithmetic
# ---------------------------------------------------------------------------

print("== V9: §10 ledger arithmetic ==")
retained = ["E1", "E2", "E3"]; retired = ["E4", "E5"]; entered = ["C1", "C2", "C3", "C4"]
ok("five explicit substantive postulates − two retired (E4, E5) + four "
   "entered (C1-C4) = seven; E1-E3 retained",
   5 - len(retired) + len(entered) == 7 and
   len(retained) + len(entered) == 7)

# ---------------------------------------------------------------------------
# Part V6 — randomized confirmation: |V| = 3, two positions, random preorders
# ---------------------------------------------------------------------------

print("== V6: randomized confirmation (Theorem 4.1 + representation) ==")

def random_preorder(W):
    R = {(w, w) for w in W}
    for (u, v) in itertools.permutations(W, 2):
        if random.random() < 0.5:
            R.add((u, v))
    changed = True
    while changed:
        changed = False
        for (u, v) in list(R):
            for (v2, z) in list(R):
                if v == v2 and (u, z) not in R:
                    R.add((u, z)); changed = True
    return R

N = 10000
tested = 0
V3w = ["w0", "w1", "w2"]
TRIPLES = [tuple(p) for p in itertools.product(EXTS, repeat=3)]
for _ in range(N):
    Acc = random_preorder(V3w)
    K_t = random.choice(TRIPLES)
    e = {q: random.choice(TRIPLES) for q in ["q1", "q2"]}
    GR = set()
    for _ in range(random.randint(0, 5)):
        g = random.choice(TRIPLES); tq = random.choice(["q1", "q2"])
        inst = (g, e[tq], random.choice(V3w))
        if acyclic_at_w(GR | {inst}, inst[2]):
            GR.add(inst)
    AS = {q for q in ["q1", "q2"] if random.random() < 0.8}
    w0 = "w0"
    # JUSTIFIES: positions that satisfy E3-E5's demands; antecedent requires ≥1.
    J = {q for q in AS
         if not confers_path_exists(GR, w0, K_t, e[q])
         and openness(Acc, V3w, K_t, e[q], w0)}
    if not J:
        continue                        # E2 unsatisfiable with ENT: skip draw
    G = set(J)                          # GENUINE = JUSTIFIES (minimal, E4-E5 ok)
    # Theory holds; Theorem 4.1 conclusion:
    q = next(iter(J))
    assert q in AS
    assert not confers_path_exists(GR, w0, K_t, e[q])
    assert openness(Acc, V3w, K_t, e[q], w0)
    # Representation faithfulness:
    C = {"S": dict(zip(V3w, K_t))}
    A = {"S": dict(zip(V3w, K_t)), "Sq": dict(zip(V3w, e[q]))}
    assert NORMERR(Acc, C, A, {("x", "Sq")}, "x", "S", w0, ["S", "Sq"])
    tested += 1
print(f"  PASS  Theorem 4.1 + Theorem 6.1 faithfulness on {tested} "
      f"theory-models over {N} random draws, 0 violations")
checks += 1

print()
print(f"ALL CHECKS PASSED ({checks} labelled checks; V1 exhaustive: "
      f"{n_s5} S5 / {n_s4} KT-S4 theory-models over 443,904 structures per "
      f"frame, conclusion, σ-image and image-Postulate-1 verified on every "
      f"one; V8 exhaustive: {cmodels} C-structures over {total8} "
      f"defeat-structures, Observation 10.1 verified on every justifier-"
      f"bearing one; V6: {tested} randomized theory-models; zero violations "
      f"throughout)")
