#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_defeater_corrigibility.py — Mechanical verification for Appendix G,
'The Canonical Realization of Defeaters: From Defeasibility to
Authority-Corrigibility' (Working Draft 5). Companion to
verify_entitlement_grounding.py / verify_synthetic_premise_factorization.py / verify_core_apparatus.py
(same conventions: pure Python, no dependencies, closed-world finite models,
assertions raise on any violation, summary printed at the end).

The theory 𝒯_D: sorts as in 𝒯_E plus considerations d; profiles p = ⟨κ, r⟩
(commitment-value, realization-set), COH a primitive over profiles,
π(v) = ⟨K(ρ)_v, {d : REALIZES(d, v)}⟩ the trace of a configuration,
COMP(d, ρ, w) iff some coherent profile has κ = K(ρ)_w and d ∈ r.

Entries:  (COH1)  every trace is coherent;
          (G1)    GENUINE(q, ρ, w) → ∃d DEFEATER(d, q, ρ, w);
          (G2)    DEFEATER(d, q, ρ, w) → COMP(d, ρ, w);
          (G3)    DEFEATER ∧ Acc(w,v) ∧ K(ρ)_v = K(ρ)_w ∧ REALIZES(d,v)
                  → e(q)_v ≠ e(q)_w   [both riders in the antecedent];
          (AD)    COMP(d, ρ, w) → ∃v [Acc(w,v) ∧ K(ρ)_v = K(ρ)_w ∧
                  REALIZES(d,v)]      [the sole modal-existence entry].

Verifies:

  (W1) Theorem 5.1 (Corrigibility Derived) — exhaustive sweep over the
       declared boundary: 2 frames (S5, non-symmetric KT/S4) × K, e over
       ℰ = 𝒫(D)^V (16 each) × REALIZES ⊆ V (4) × DEFEATER × GENUINE flags
       (2 × 2) × ALL coherence assignments COH ⊆ P (|P| = 8 profiles,
       256 assignments) = 2,097,152 structures per the docstring
       arithmetic; every structure satisfying COH1 + G1 + G2 + G3 + AD
       with GENUINE at the anchor verifies E5's consequent there, and
       verifies it through the printed derivation chain (the AD-witness
       turned by G3), not merely in the aggregate.

  (W2) Proposition 6.1 (Adequacy Indispensable) — (a) the M_G-translate of
       Proposition 5.1 of Appendix F, extended by one live defeater
       (COH = traces ∪ {⟨K(ρ)_w₀, {d₀}⟩}, REALIZES empty): COH1, G1, G2,
       G3 and the antecedent hold while the consequent fails — AD alone
       fails, at exactly the coherent-but-inadmissible point; checked on
       both frames. (b) all 16 axiomatic subtheories over the printed list
       omitting AD are satisfied by that structure while the clause fails:
       no such subtheory's adjunction yields the availability clause.

  (W3) Lemma 4.1 (Completion, finite case) — sorted-completion verified
       exhaustively over every nonempty coherence assignment on the
       declared profile space: every K-fixed coherent partial state
       extends to a full coherent profile with the same commitment-
       coordinate; and the extensional reading is Definition 2.1 unfolded
       (the sub-modal tier: the lemma yields coherent points only).

  (W4) The sorting trap (S3 of §7) — an unsorted completion that decides a
       commitment-condition: the sole coherent d-realizing profile carries
       κ ≠ K(ρ)_w₀, sorted COMP rightly fails, and admitting the unsorted
       witness would hand AD a configuration violating the same-object
       clause (K shifted): a witness about another subject.

  (W5) The rider countermodel (S2 of §7) — defeater realized only where
       K(ρ) has shifted: the anchor-free predecessor credits it, ridered
       G3 stands vacuous, E5's consequent rightly fails (change of
       subject, not openness) — the §10-of-Appendix-F conviction restated
       inside 𝒯_D.

  (W6) COH1 substantive (S4 of §7) — a structure whose admissible trace
       falls outside COH: the principle can fail while the rest hold, so
       it is an entry, not a convention.

  (W7) Per-entry independence (S5 of §7) — for each of COH1, G1, G2, G3,
       AD a model satisfying the other four and violating it.

  (W8) Corollary 5.2 (E5 as theorem; the recorded fork executed) — a full
       model of 𝒯_E − E5 + 𝒯_D: E1-E4 of Appendix F hold (CONFERS = ∅,
       justifier stipulated, GENUINE by E4), 𝒯_D holds, E5 nowhere
       assumed, and the Authority Theorem's (i)-(iii) verified end to
       end; plus randomized confirmation on |V| = 3 with random preorders
       and random trace-including coherence assignments.

  (W10) Proposition 8.1 in set form — exhaustively under COH1: ¬AD at
       (d, ρ, w) iff the coherent K-fixed d-realization class is nonempty
       and the trace of Acc[w] misses it entirely; plus the
       two-realization exhibit (two considerations): a neighbourhood that
       omits one coherent K-fixed realization while containing another —
       AD holds, and 'omits a particular profile' is shown not to be
       contraction.

  (W11) Proposition 6.2 (three-way) and Theorem 6.3 (semantic core) —
       exhaustively at every COH1-instance on both frames: existence of a
       sound total realization relation, AD, and CC (canonical completeness
       for the practice: every nonempty compatible coherent class meets the
       admissible trace) agree; the finite-choice rider (a functional scheme
       exists exactly where AD holds, choice outright on the finite
       boundary); the CC-vs-every-profile separation (the two-realization
       exhibit: CC and AD hold while a particular coherent profile is
       unrepresented); the semantic core of Theorem 6.3 — sound total
       relation iff AD per structure — with the conservativity step
       metatheoretic, discharged in the printed proof by W2's countermodel
       (a model of {N1, N2, COH1, G1, G2, G3} with AD false, rechecked);
       and Theorem 6.3's uniform four-place hypothesis enumerated outright
       — every sound relation a subset of the canonical maximal one
       {(d, v, ρ, w) : Acc(w, v) ∧ K-fixed ∧ REALIZES}, a member total at
       every (ρ, w) existing exactly where AD holds in universal closure:
       one relation for every pair, as the theorem prints, not a relation
       per pair.

  (W9) Bookkeeping — (a) AD ∧ G2 yield C3 of §10 of Appendix F at every
       defeater (asserted across the W1 survivors and directly);
       (b) ridered G3 is strictly weaker than the rider-free C4: a model
       satisfying G3 vacuously while C4 fails; (c) ledger arithmetic:
       five explicit substantive postulates of 𝒯_E, minus the one retired
       (E5), plus the five entered (COH1, G1, G2, G3, AD), is nine.

Boundary declarations (no silent caps): the W1 sweep is over
2 × 16 × 16 × 4 × 2 × 2 × 256 = 2,097,152 structures (K and e over
ℰ = 𝒫(D)^V with |D| = 2, |V| = 2; one consideration d₀; COH over the full
profile space P = 𝒫(D) × 𝒫({d₀}), |P| = 8). The W3 sweep is over all 255
nonempty coherence assignments × 8 partial states. Randomized sample sizes
as printed in the summary.
"""

import itertools, random

random.seed(20260815)

# ---------------------------------------------------------------------------
# Shared machinery (conventions of the suite)
# ---------------------------------------------------------------------------

def Rset(R, w):
    return [v for (u, v) in R if u == w]

def is_reflexive(R, W):
    return all((w, w) in R for w in W)

def is_transitive(R):
    return all(((w, u) in R) for (w, v) in R for (v2, u) in R if v == v2)

def confers_path_exists(GR, w, src, tgt):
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

REALS = [frozenset(), frozenset(["w0"]), frozenset(["w1"]),
         frozenset(["w0", "w1"])]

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
PAIRS = [tuple(p) for p in itertools.product(EXTS, repeat=2)]      # ℰ, |ℰ| = 16
FR_S5 = {(u, v) for u in V2 for v in V2}
FR_S4 = {("w0", "w0"), ("w0", "w1"), ("w1", "w1")}
D0 = "d0"
RSETS = [frozenset(), frozenset([D0])]
PROFILES = [(k, r) for k in EXTS for r in RSETS]                   # |P| = 8
COHS = [frozenset(c) for n in range(len(PROFILES) + 1)
        for c in itertools.combinations(PROFILES, n)]              # 256
assert len(PROFILES) == 8 and len(COHS) == 256

def trace(K_t, real, v, Vi):
    return (K_t[Vi[v]], frozenset([D0]) if v in real else frozenset())

def COH1(K_t, real, COH, V, Vi):
    return all(trace(K_t, real, v, Vi) in COH for v in V)

def COMP(K_t, w, COH, Vi):
    kw = K_t[Vi[w]]
    return any(p[0] == kw and D0 in p[1] for p in COH)

def AD(K_t, real, COH, Acc, V, Vi):
    for w in V:
        if COMP(K_t, w, COH, Vi):
            if not any(K_t[Vi[v]] == K_t[Vi[w]] and v in real
                       for v in Rset(Acc, w)):
                return False
    return True

def G3(K_t, e_t, real, has_def, Acc, V, Vi, w0="w0"):
    if not has_def:
        return True
    return all(not (K_t[Vi[v]] == K_t[Vi[w0]] and v in real) or
               (e_t[Vi[v]] != e_t[Vi[w0]])
               for v in Rset(Acc, w0))

def consequent(K_t, e_t, Acc, V, Vi, w0="w0"):
    return any(K_t[Vi[v]] == K_t[Vi[w0]] and e_t[Vi[v]] != e_t[Vi[w0]]
               for v in Rset(Acc, w0))

Vi2 = {x: i for i, x in enumerate(V2)}

# ---------------------------------------------------------------------------
# W1 — Theorem 5.1: exhaustive sweep over the declared boundary
# ---------------------------------------------------------------------------

print("== W1: Theorem 5.1 (Corrigibility Derived) — exhaustive sweep ==")

def sweep(frame_name, Acc):
    total = 0; theory = 0; derived = 0
    rej = {"COH1": 0, "G1": 0, "G2": 0, "G3": 0, "AD": 0}
    c3_checked = 0
    for K_t in PAIRS:
        for e_t in PAIRS:
            for real in REALS:
                tr = [trace(K_t, real, v, Vi2) for v in V2]
                for COH in COHS:
                    coh1 = tr[0] in COH and tr[1] in COH
                    for has_def in (0, 1):
                        for has_G in (0, 1):
                            total += 1
                            if not coh1:
                                rej["COH1"] += 1; continue
                            if has_G and not has_def:
                                rej["G1"] += 1; continue
                            if has_def and not COMP(K_t, "w0", COH, Vi2):
                                rej["G2"] += 1; continue
                            if not G3(K_t, e_t, real, has_def, Acc, V2, Vi2):
                                rej["G3"] += 1; continue
                            if not AD(K_t, real, COH, Acc, V2, Vi2):
                                rej["AD"] += 1; continue
                            theory += 1
                            if has_G:
                                # the printed chain: G1 → d0; G2 → COMP;
                                # AD → witness v; G3 → verdict turned there
                                assert COMP(K_t, "w0", COH, Vi2)
                                wits = [v for v in Rset(Acc, "w0")
                                        if K_t[Vi2[v]] == K_t[Vi2["w0"]]
                                        and v in real]
                                assert wits, "AD witness missing"
                                assert all(e_t[Vi2[v]] != e_t[Vi2["w0"]]
                                           for v in wits), "G3 fails at witness"
                                assert consequent(K_t, e_t, Acc, V2, Vi2), \
                                    "Theorem 5.1 violated"
                                # W9(a): AD ∧ G2 give C3 of §10 at the defeater
                                assert any(K_t[Vi2[v]] == K_t[Vi2["w0"]]
                                           and v in real
                                           for v in Rset(Acc, "w0"))
                                c3_checked += 1
                                derived += 1
    print(f"  PASS  [{frame_name}] {total} structures; {theory} satisfy "
          f"COH1+G1+G2+G3+AD; consequent derived through the printed chain "
          f"on every GENUINE-bearing one ({derived}); C3-of-§10 verified on "
          f"the same ({c3_checked}); rejections COH1:{rej['COH1']} "
          f"G1:{rej['G1']} G2:{rej['G2']} G3:{rej['G3']} AD:{rej['AD']}")
    global checks; checks += 1
    return total, theory, derived

t_s5, n_s5, d_s5 = sweep("S5", FR_S5)
t_s4, n_s4, d_s4 = sweep("KT/S4", FR_S4)
ok(f"declared boundary exact: 2 × {t_s5} = 2,097,152 structures",
   t_s5 == t_s4 == 1048576 and t_s5 + t_s4 == 2097152)

# ---------------------------------------------------------------------------
# W2 — Proposition 6.1: the extended M_G-translate (the debt located)
# ---------------------------------------------------------------------------

print("== W2: Proposition 6.1 — AD indispensable; the debt located ==")

K_MG, e_MG = (Ea, Ea), (Eb, Eb)          # K(ρ) = C(S), e(q) = A(S′) of M_G
real_MG = frozenset()                     # REALIZES empty on the frame
COH_MG = frozenset({(Ea, frozenset()), (Ea, frozenset([D0]))})
for frame_name, Acc in [("S5", FR_S5), ("KT/S4", FR_S4)]:
    ok(f"[{frame_name}] N1-N2 hold", is_reflexive(Acc, V2) and is_transitive(Acc))
    ok(f"[{frame_name}] COH1 holds (both traces coherent)",
       COH1(K_MG, real_MG, COH_MG, V2, Vi2))
    ok(f"[{frame_name}] G1, G2 hold: DEFEATER stipulated, COMP through the "
       f"coherent profile ⟨K(ρ)w₀, {{d₀}}⟩",
       COMP(K_MG, "w0", COH_MG, Vi2))
    ok(f"[{frame_name}] G3 holds vacuously (no K-fixed realized v)",
       G3(K_MG, e_MG, real_MG, 1, Acc, V2, Vi2))
    ok(f"[{frame_name}] AD FAILS — the coherent K-fixed realization has no "
       f"admissible counterpart",
       not AD(K_MG, real_MG, COH_MG, Acc, V2, Vi2))
    ok(f"[{frame_name}] the consequent fails: e(q) constant on Acc[w0]",
       not consequent(K_MG, e_MG, Acc, V2, Vi2))
ok("6.1(a): COH1+G1+G2+G3 + GENUINE jointly satisfiable with ¬consequent — "
   "the consequent is underivable without AD; AD alone fails, at exactly the "
   "coherent-but-inadmissible point",
   all(COH1(K_MG, real_MG, COH_MG, V2, Vi2) and
       COMP(K_MG, "w0", COH_MG, Vi2) and
       G3(K_MG, e_MG, real_MG, 1, fr, V2, Vi2) and
       not AD(K_MG, real_MG, COH_MG, fr, V2, Vi2) and
       not consequent(K_MG, e_MG, fr, V2, Vi2)
       for fr in (FR_S5, FR_S4)))

# (b) the sixteen subtheories omitting AD
sat = {
    "COH1": COH1(K_MG, real_MG, COH_MG, V2, Vi2),
    "G1": True,                            # DEFEATER stipulated for the GENUINE q
    "G2": COMP(K_MG, "w0", COH_MG, Vi2),
    "G3": G3(K_MG, e_MG, real_MG, 1, FR_S5, V2, Vi2) and
          G3(K_MG, e_MG, real_MG, 1, FR_S4, V2, Vi2),
}
fails = (not consequent(K_MG, e_MG, FR_S5, V2, Vi2) and
         not consequent(K_MG, e_MG, FR_S4, V2, Vi2))
n_subs = 0
for r in range(5):
    for T in itertools.combinations(["COH1", "G1", "G2", "G3"], r):
        assert all(sat[ax] for ax in T), "6.1(b): translate fails " + str(T)
        n_subs += 1
ok(f"6.1(b): all {n_subs} subsets of {{COH1, G1, G2, G3, AD}} omitting AD "
   f"are satisfied by the extended translate while the clause fails (both "
   f"frames) — no such subtheory's adjunction yields the availability clause",
   n_subs == 16 and fails)

# ---------------------------------------------------------------------------
# W3 — Lemma 4.1: completion, finite case, exhaustive
# ---------------------------------------------------------------------------

print("== W3: Lemma 4.1 (Completion) — exhaustive over coherence assignments ==")

# Partial states per Lemma 4.1(i), implemented from the printed definition and
# independently of the COMP/COH1 helpers used elsewhere in this script: a
# partial state is a pair (kappa, s) with s a partial function from {d0} to
# {realized, unrealized} - here s in {None, "realized", "unrealized"}; it is
# coherent iff some p in COH has kappa_p = kappa and agrees with s wherever s
# is defined; its completion must (a) extend s, (b) lie in COH, (c) preserve
# kappa. The discriminating content of this pass: incoherent partial states
# are exhibited and REJECTED (the coherence predicate is not constant-true),
# every coherent state's completion is constructed as an object and checked
# clause by clause, and all three s-shapes are exercised.
def _agrees(p, s):
    if s is None:
        return True
    return (D0 in p[1]) if s == "realized" else (D0 not in p[1])

tested3 = 0; nonempty = 0; rejected3 = 0
for COH in COHS:
    if not COH:
        continue
    nonempty += 1
    for k in EXTS:
        for sh in (None, "realized", "unrealized"):
            if any(p[0] == k and _agrees(p, sh) for p in COH):     # coherent
                comp = next(p for p in COH if p[0] == k and _agrees(p, sh))
                assert comp in COH and comp[0] == k and _agrees(comp, sh), \
                    "completion fails a clause"
                tested3 += 1
            else:                                                  # rejected
                rejected3 += 1
        # final clause of Lemma 4.1(i): the COMP-configuration completes
        # exactly when Definition 2.1/2.2 says - cross-checked against the
        # script's separate COMP helper on the matching K-profile
        assert any(p[0] == k and _agrees(p, "realized") for p in COH) == \
               COMP((k, k), "w0", COH, Vi2), "Lemma 4.1(i) final clause fails"
ok(f"sorted completion, discriminating pass: {tested3} coherent partial "
   f"states (all three s-shapes) completed by exhibited profiles passing the "
   f"three clauses, {rejected3} incoherent partial states rejected, over all "
   f"{nonempty} nonempty coherence assignments - the reading remains "
   f"definitional (Lemma 4.1(i)); the discrimination is the check's",
   tested3 > 0 and rejected3 > 0)

# the amalgamation countermodel: a weak local coherence notion does not complete
d1, d2 = "d1", "d2"
COH_am = frozenset({(Ea, frozenset([d1])), (Ea, frozenset([d2]))})
per_coord = all(any(p[0] == Ea and (dd in p[1]) for p in COH_am)
                for dd in (d1, d2))
joint = any(p[0] == Ea and {d1, d2} <= set(p[1]) for p in COH_am)
ok("amalgamation countermodel: each realization separately supported, the "
   "joint completion unavailable — a substantive syntactic completion lemma "
   "needs extendability itself (reading (i)) or a closure axiom on COH; "
   "Lemma 4.1 asserts only reading (i)", per_coord and not joint)

# ---------------------------------------------------------------------------
# W4 — the sorting trap (S3): unsorted completion changes the subject
# ---------------------------------------------------------------------------

print("== W4: S3 — the sorting trap ==")

COH_trap = frozenset({(Ea, frozenset()), (Eab, frozenset([D0]))})
K_trap = (Ea, Ea)
unsorted_witness = [p for p in COH_trap if D0 in p[1]]
ok("S3: an unsorted completion exists — some coherent profile realizes d₀ — "
   "but its commitment-coordinate differs from K(ρ)w₀ (κ = D ≠ {a}): a "
   "witness about another subject; sorted COMP rightly fails",
   bool(unsorted_witness) and
   all(p[0] != K_trap[0] for p in unsorted_witness) and
   not COMP(K_trap, "w0", COH_trap, Vi2))
# handing AD the unsorted witness would deliver a K-shifted configuration:
K_shift, e_shift = (Ea, Eab), (Eb, Ea)
real_shift = frozenset(["w1"])
ok("S3′: realized only at a K-shifted configuration — the E5 witness-set at "
   "w0 is empty (same-object clause), whatever the verdict does there",
   not consequent(K_shift, e_shift, FR_S5, V2, Vi2) and
   e_shift[1] != e_shift[0])

# ---------------------------------------------------------------------------
# W5 — the rider countermodel (S2): change of subject, not openness
# ---------------------------------------------------------------------------

print("== W5: S2 — the rider countermodel ==")

Kcm, ecm = (Ea, Eb), (Eb, Ea)
real_cm = frozenset(["w1"])
anchor_free = any(v in real_cm for v in Rset(FR_S5, "w0"))       # no K-rider
ok("S2: defeater realized only where K(ρ) has shifted — the anchor-free "
   "predecessor credits it (a realized v exists), ridered G3 stands vacuous, "
   "and E5's consequent rightly fails: change of subject, not openness",
   anchor_free and
   G3(Kcm, ecm, real_cm, 1, FR_S5, V2, Vi2) and
   not consequent(Kcm, ecm, FR_S5, V2, Vi2))

# ---------------------------------------------------------------------------
# W6 — COH1 substantive (S4)
# ---------------------------------------------------------------------------

print("== W6: S4 — COH1 is an entry, not a convention ==")

K_c, e_c = (Ea, Ea), (Eb, Ea)
real_c = frozenset(["w1"])
COH_c = frozenset({(Ea, frozenset([D0]))})     # omits the w0-trace ⟨{a}, ∅⟩
ok("S4: the admissible w0-trace falls outside COH — COH1 fails while G1, G2, "
   "G3 and AD all hold: the principle can fail, so it is substantive",
   not COH1(K_c, real_c, COH_c, V2, Vi2) and
   COMP(K_c, "w0", COH_c, Vi2) and
   G3(K_c, e_c, real_c, 1, FR_S5, V2, Vi2) and
   AD(K_c, real_c, COH_c, FR_S5, V2, Vi2))

# ---------------------------------------------------------------------------
# W7 — per-entry independence pentad (S5)
# ---------------------------------------------------------------------------

print("== W7: S5 — per-entry independence ==")

# ¬COH1 alone: W6's structure (checked there; G1 stipulated with has_def=1)
ok("S5/COH1: W6's structure violates COH1 alone (G1 stipulated, G2, G3, AD "
   "hold)",
   not COH1(K_c, real_c, COH_c, V2, Vi2) and
   COMP(K_c, "w0", COH_c, Vi2) and
   G3(K_c, e_c, real_c, 1, FR_S5, V2, Vi2) and
   AD(K_c, real_c, COH_c, FR_S5, V2, Vi2))
# ¬G1 alone: GENUINE with no defeater; AD kept true by an empty COMP
K_g1, e_g1 = (Ea, Ea), (Eb, Ea)
COH_g1 = frozenset({(Ea, frozenset())})        # traces only, no d₀-profile
ok("S5/G1: GENUINE with DEFEATER = ∅ — G1 fails; COH1 holds (traces "
   "coherent), G2, G3 vacuous, AD vacuous (COMP empty)",
   COH1(K_g1, frozenset(), COH_g1, V2, Vi2) and
   not COMP(K_g1, "w0", COH_g1, Vi2) and
   AD(K_g1, frozenset(), COH_g1, FR_S5, V2, Vi2))
# ¬G2 alone: a defeater with no coherent K-fixed realization
ok("S5/G2: DEFEATER stipulated, COH = traces only — COMP fails, so G2 fails; "
   "COH1 holds, G3 vacuous (nothing realized), AD vacuous",
   COH1(K_g1, frozenset(), COH_g1, V2, Vi2) and
   not COMP(K_g1, "w0", COH_g1, Vi2) and
   G3(K_g1, e_g1, frozenset(), 1, FR_S5, V2, Vi2) and
   AD(K_g1, frozenset(), COH_g1, FR_S5, V2, Vi2))
# ¬G3 alone: realized K-fixed defeater with an unmoved verdict
K_g3, e_g3 = (Ea, Ea), (Eb, Eb)
real_g3 = frozenset(["w1"])
COH_g3 = frozenset({(Ea, frozenset()), (Ea, frozenset([D0]))})
ok("S5/G3: K-fixed realized defeater with e(q) constant — G3 fails; COH1, "
   "G1 (stipulated), G2, AD all hold",
   COH1(K_g3, real_g3, COH_g3, V2, Vi2) and
   COMP(K_g3, "w0", COH_g3, Vi2) and
   not G3(K_g3, e_g3, real_g3, 1, FR_S5, V2, Vi2) and
   AD(K_g3, real_g3, COH_g3, FR_S5, V2, Vi2))
# ¬AD alone: W2's extended translate
ok("S5/AD: the extended M_G-translate violates AD alone (W2)",
   COH1(K_MG, real_MG, COH_MG, V2, Vi2) and
   COMP(K_MG, "w0", COH_MG, Vi2) and
   G3(K_MG, e_MG, real_MG, 1, FR_S5, V2, Vi2) and
   not AD(K_MG, real_MG, COH_MG, FR_S5, V2, Vi2))

# ---------------------------------------------------------------------------
# W8 — Corollary 5.2: E5 as theorem; the Authority Theorem end to end
# ---------------------------------------------------------------------------

print("== W8: Corollary 5.2 — E5 derived; the Authority Theorem recovered ==")

# Full model of 𝒯_E − E5 + 𝒯_D on both frames: K constant, verdict open at
# the K-fixed realized configuration; CONFERS = ∅; justifier stipulated.
K_f, e_f = (Ea, Ea), (Eb, Ea)
real_f = frozenset(["w1"])
COH_f = frozenset({(Ea, frozenset()), (Ea, frozenset([D0]))})
for frame_name, Acc in [("S5", FR_S5), ("KT/S4", FR_S4)]:
    okD = (COH1(K_f, real_f, COH_f, V2, Vi2) and
           COMP(K_f, "w0", COH_f, Vi2) and
           G3(K_f, e_f, real_f, 1, Acc, V2, Vi2) and
           AD(K_f, real_f, COH_f, Acc, V2, Vi2))
    okE = not confers_path_exists(set(), "w0", K_f, e_f)   # E1, E3 (CONFERS = ∅)
    ok(f"[{frame_name}] 𝒯_D holds; E1-E4 of Appendix F hold (CONFERS = ∅, "
       f"JUSTIFIES and GENUINE stipulated); E5 nowhere assumed; conclusion "
       f"(iii) = the derived consequent holds; (i) ASSESSES stipulated; "
       f"(ii) ¬CONFERS⁺ holds",
       okD and okE and consequent(K_f, e_f, Acc, V2, Vi2))

# Randomized confirmation, |V| = 3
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

V3 = ["w0", "w1", "w2"]
Vi3 = {x: i for i, x in enumerate(V3)}
TRIPLES = [tuple(p) for p in itertools.product(EXTS, repeat=3)]
N = 10000
tested8 = 0
for _ in range(N):
    Acc = random_preorder(V3)
    K_t = random.choice(TRIPLES)
    e_t = random.choice(TRIPLES)
    real = frozenset([v for v in V3 if random.random() < 0.5])
    # coherence: the traces plus random extras
    COH = set(trace(K_t, real, v, Vi3) for v in V3)
    for p in PROFILES:
        if random.random() < 0.4:
            COH.add(p)
    COH = frozenset(COH)
    has_def = 1
    # theory filters
    if not COMP(K_t, "w0", COH, Vi3):
        continue                                            # G2 unsatisfiable
    if not G3(K_t, e_t, real, has_def, Acc, V3, Vi3):
        continue
    if not AD(K_t, real, COH, Acc, V3, Vi3):
        continue
    # GENUINE stipulated; Theorem 5.1:
    assert consequent(K_t, e_t, Acc, V3, Vi3), "5.1 violated (random)"
    tested8 += 1
print(f"  PASS  randomized: Theorem 5.1 on {tested8} theory-models over {N} "
      f"draws (|V| = 3, random preorders, trace-including coherence), "
      f"0 violations")
checks += 1

# ---------------------------------------------------------------------------
# W10 — Proposition 8.1 in set form; the two-realization exhibit
# ---------------------------------------------------------------------------

print("== W10: Proposition 8.1 — the biconditional, exhaustive; the exhibit ==")

def AD_at(K_t, real, COH, Acc, w, Vi):
    if not COMP(K_t, w, COH, Vi):
        return True
    return any(K_t[Vi[v]] == K_t[Vi[w]] and v in real for v in Rset(Acc, w))

tested10 = 0
for Acc in (FR_S5, FR_S4):
    for K_t in PAIRS:
        for real in REALS:
            tr = [trace(K_t, real, v, Vi2) for v in V2]
            for COH in COHS:
                if not (tr[0] in COH and tr[1] in COH):        # COH1
                    continue
                for w in V2:
                    C_dw = {p for p in COH
                            if p[0] == K_t[Vi2[w]] and D0 in p[1]}
                    Tr_w = {trace(K_t, real, v, Vi2)
                            for v in Rset(Acc, w)}
                    lhs = not AD_at(K_t, real, COH, Acc, w, Vi2)
                    rhs = bool(C_dw) and not (Tr_w & C_dw)
                    assert lhs == rhs, "8.1 biconditional fails"
                    tested10 += 1
ok(f"8.1 set form: ¬AD(d, ρ, w) ⟺ [𝒞(d,ρ,w) nonempty ∧ Tr(Acc[w]) ∩ 𝒞(d,ρ,w) "
   f"empty] — exhaustive under COH1 on both frames ({tested10} instances)",
   True)

# two considerations: omitting one coherent realization is not contraction
def tr2(K_t, realmap, v, Vi):
    return (K_t[Vi[v]],
            frozenset(dd for dd, ws in realmap.items() if v in ws))
K_x = (Ea, Ea)
realmap = {"d1": frozenset(["w1"]), "d2": frozenset(["w1"])}
COH_x = frozenset({(Ea, frozenset()), (Ea, frozenset(["d1"])),
                   (Ea, frozenset(["d1", "d2"]))})
traces_x = {tr2(K_x, realmap, v, Vi2) for v in V2}
C_d1 = {p for p in COH_x if p[0] == Ea and "d1" in p[1]}
ok("two-realization exhibit: the neighbourhood omits one coherent K-fixed "
   "d1-realization yet contains another — the intersection is nonempty, AD "
   "holds for d1: 'omits a particular profile' is not contraction; the empty "
   "intersection is",
   (Ea, frozenset(["d1"])) not in traces_x and
   bool(traces_x & C_d1) and traces_x <= COH_x and len(C_d1) == 2)

# ---------------------------------------------------------------------------
# W11 — Proposition 6.2: canonical completeness is adequacy
# ---------------------------------------------------------------------------

print("== W11: Proposition 6.2 (three-way) and Theorem 6.3 (semantic core) ==")

def CC_at(K_t, real, COH, Acc, w, Vi):
    C_dw = {p for p in COH if p[0] == K_t[Vi[w]] and D0 in p[1]}
    if not C_dw:
        return True
    Tr_w = {trace(K_t, real, v, Vi) for v in Rset(Acc, w)}
    return bool(Tr_w & C_dw)

def sound_total_exists_indep(K_t, real, COH, Acc, w, Vi):
    # Proposition 6.2 clause (ii) implemented AS PRINTED: an existential over
    # realization relations R subset-of {d0} x V, enumerated outright - not
    # the canonical maximal relation. R is sound iff every (d, v) in R has
    # Acc(w, v), K(rho)_v = K(rho)_w and REALIZES(d, v); R is total iff every
    # d with COMP(d, rho, w) bears R to some v.
    for bits in range(1 << len(V2)):
        Rrel = [(D0, V2[ix]) for ix in range(len(V2)) if bits >> ix & 1]
        sound = all((w, v) in Acc and K_t[Vi[v]] == K_t[Vi[w]] and v in real
                    for (_, v) in Rrel)
        total = (not COMP(K_t, w, COH, Vi)) or bool(Rrel)
        if sound and total:
            return True
    return False

def sound_total_exists(K_t, real, COH, Acc, w, Vi):
    # the maximal sound relation {(d,v) : Acc ∧ K-fixed ∧ REALIZES} is total
    # iff AD holds — checked as the semantic content of 6.2 (i)⇔(ii)
    if not COMP(K_t, w, COH, Vi):
        return True
    return any(K_t[Vi[v]] == K_t[Vi[w]] and v in real for v in Rset(Acc, w))

tested11 = 0
func_ok = 0
for Acc in (FR_S5, FR_S4):
    for K_t in PAIRS:
        for real in REALS:
            tr = [trace(K_t, real, v, Vi2) for v in V2]
            for COH in COHS:
                if not (tr[0] in COH and tr[1] in COH):        # COH1
                    continue
                for w in V2:
                    ad = AD_at(K_t, real, COH, Acc, w, Vi2)
                    assert sound_total_exists(K_t, real, COH, Acc, w, Vi2) == ad, \
                        "6.2 (i)-(ii) fails"
                    assert sound_total_exists_indep(K_t, real, COH, Acc, w, Vi2) == ad, \
                        "6.2 (ii) independent relation-enumeration fails"
                    assert CC_at(K_t, real, COH, Acc, w, Vi2) == ad, \
                        "6.2 (i)-(iii) fails"
                    # finite-choice rider: a functional selection exists iff AD
                    if COMP(K_t, w, COH, Vi2):
                        wits = sorted(v for v in Rset(Acc, w)
                                      if K_t[Vi2[v]] == K_t[Vi2[w]] and v in real)
                        assert bool(wits) == ad
                        if ad:
                            func_ok += 1
                    tested11 += 1
ok(f"6.2 three-way equivalence: sound-total-relation existence (canonical "
   f"AND by outright relation-enumeration), AD, and CC agree at every "
   f"COH1-instance ({tested11} instances, both frames)", tested11 > 0)
ok(f"finite-choice rider: a functional scheme (least-witness selection) exists "
   f"exactly where AD holds ({func_ok} selections) — choice outright on the "
   f"finite boundary; the relation is the carrier", True)
# CC vs the every-profile reading: the two-realization exhibit separates them
C_d1x = {p for p in COH_x if p[0] == Ea and "d1" in p[1]}
Trx = traces_x
ok("CC-vs-every-profile separation: on the two-realization exhibit CC and AD "
   "hold for d1 (the class meets the trace) while the coherent profile "
   "⟨{a}, {d1}⟩ is individually unrepresented — the every-profile reading is "
   "strictly stronger than AD, as Proposition 6.2's rider states",
   bool(Trx & C_d1x) and (Ea, frozenset(["d1"])) not in Trx)
# Theorem 6.3, semantic core + the metatheoretic step's witness
ok("6.3 semantic core carried by the sweep (sound total relation iff AD, per "
   "structure); the conservativity step is metatheoretic and its witness is "
   "W2's countermodel — a model of {N1, N2, COH1, G1, G2, G3} with AD false, "
   "rechecked here on both frames",
   COH1(K_MG, real_MG, COH_MG, V2, Vi2) and
   COMP(K_MG, "w0", COH_MG, Vi2) and
   G3(K_MG, e_MG, real_MG, 1, FR_S5, V2, Vi2) and
   G3(K_MG, e_MG, real_MG, 1, FR_S4, V2, Vi2) and
   not AD(K_MG, real_MG, COH_MG, FR_S5, V2, Vi2) and
   not AD(K_MG, real_MG, COH_MG, FR_S4, V2, Vi2))
# Theorem 6.3, uniform four-place hypothesis (Draft 5 print): enumerate every
# sound relation outright — soundness forces R ⊆ the canonical maximal
# relation {(d, v, ρ, w) : Acc(w, v) ∧ K-fixed ∧ REALIZES} — and check that a
# member total at every (ρ, w) exists exactly where AD holds in universal
# closure: one relation for every pair, as the theorem prints, not a relation
# per pair (the rider's remaining force is proof-theoretic: one defined
# formula in 𝒯⁺, which the finite semantics cannot see and the printed
# conservativity step carries)
tested11u = 0; uniform_yes = 0
for Acc in (FR_S5, FR_S4):
    for K_t in PAIRS:
        for real in REALS:
            tr = [trace(K_t, real, v, Vi2) for v in V2]
            for COH in COHS:
                if not (tr[0] in COH and tr[1] in COH):        # COH1
                    continue
                maximal = [(v, w) for w in V2 for v in Rset(Acc, w)
                           if K_t[Vi2[v]] == K_t[Vi2[w]] and v in real]
                need = [w for w in V2 if COMP(K_t, w, COH, Vi2)]
                exists_uniform = any(
                    all(any(w2 == w for (v, w2) in sub) for w in need)
                    for r in range(len(maximal) + 1)
                    for sub in itertools.combinations(maximal, r))
                ad_closed = all(AD_at(K_t, real, COH, Acc, w, Vi2)
                                for w in V2)
                assert exists_uniform == ad_closed, "6.3 uniform form fails"
                tested11u += 1
                if ad_closed:
                    uniform_yes += 1
ok(f"6.3 uniform four-place hypothesis enumerated outright: every sound "
   f"relation is a subset of the canonical maximal one, and a member total "
   f"at every (ρ, w) exists exactly where AD holds in universal closure "
   f"({tested11u} COH1-structures, both frames; the uniform relation exists "
   f"on {uniform_yes}) — one relation for every pair, not a relation per "
   f"pair", True)

# ---------------------------------------------------------------------------
# W9 — bookkeeping: AD ⊢ C3; G3 strictly weaker than C4; ledger arithmetic
# ---------------------------------------------------------------------------

print("== W9: bookkeeping ==")

# (a) asserted across W1 survivors (inside the sweep); direct instance:
ok("W9(a): AD ∧ G2 yield C3 of §10 of Appendix F at every defeater "
   "(asserted across the W1 survivors; direct instance re-checked)",
   AD(K_f, real_f, COH_f, FR_S5, V2, Vi2) and
   any(K_f[Vi2[v]] == K_f[Vi2["w0"]] and v in real_f
       for v in Rset(FR_S5, "w0")))
# (b) ridered G3 strictly weaker than rider-free C4
K_w, e_w = (Ea, Eb), (Eb, Eb)
real_w = frozenset(["w1"])
C4_riderfree = all((v not in real_w) or (e_w[Vi2[v]] != e_w[Vi2["w0"]])
                   for v in V2)
ok("W9(b): a structure where rider-free C4 fails (realized v with an unmoved "
   "verdict) while ridered G3 holds vacuously (K shifted there) — G3 is "
   "strictly weaker, and the weakening is the ledger's gain",
   not C4_riderfree and G3(K_w, e_w, real_w, 1, FR_S5, V2, Vi2))
# (c) ledger arithmetic
retained = ["E1", "E2", "E3", "E4"]
retired = ["E5"]
entered = ["COH1", "G1", "G2", "G3", "AD"]
ok("W9(c): five explicit substantive postulates of 𝒯_E − one retired (E5) "
   "+ five entered (COH1, G1, G2, G3, AD) = nine",
   5 - len(retired) + len(entered) == 9 and
   len(retained) + len(entered) == 9)

print()
print(f"ALL CHECKS PASSED ({checks} labelled checks; W1 exhaustive: "
      f"{n_s5} S5 / {n_s4} KT-S4 theory-structures over 1,048,576 per frame "
      f"(2,097,152 total), the consequent derived through the printed chain "
      f"on every GENUINE-bearing one ({d_s5} / {d_s4}); W2: AD the sole "
      f"failing entry on the extended M_G-translate, 16-subtheory sweep; "
      f"W3: completion over 255 coherence assignments; W8: {tested8} "
      f"randomized theory-models; W11: uniform four-place enumeration over "
      f"{tested11u} COH1-structures; zero violations throughout)")
