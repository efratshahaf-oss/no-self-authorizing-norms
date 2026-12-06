#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
verify_synthetic_premise_factorization.py — Mechanical verification for Appendix E:
The Factorization of the Synthetic Premise.

Companion to verify_core_apparatus.py / verify_nonremovability_and_dual_pertaining.py (same conventions:
pure Python, no dependencies, closed-world model constructions, assertions raise on
any violation, summary printed at the end).

Verifies, against the printed apparatus of Appendix A (Definitions A.1-A.4,
Axioms 1-3, Lemma A.3.1, Definitions E.1c-E.1d, Theorem E.1e, Postulates 1-3 of §I):

  (T1) Non-Grounding Corollary (chain form).
       JUDGMENT(x,S,w) → ∃S′[S′≠S ∧ PERTAINS(x,S′) ∧ ¬GR⁺_w(C(S),A(S′))]
       — randomized check over models with Tracking-satisfying GR relations:
       every NORMERR witness (Lemma A.3.1) is a ¬GR (and ¬GR⁺) witness,
       via the u = w instance of Postulate 2 (Tracking), Axiom 1, and
       anchored composition (Part 4).

  (T2) Grounding Separation Theorem — the model M_G, JUDGMENT_G stipulated
       at (x, S, w0): a verdict satisfying clauses (i), (ii) and the
       grounding-weakened clause
       (iii)_G  :=  ∃S′[S′≠S ∧ PERTAINS(x,S′) ∧ ¬GR⁺_w(C(S),A(S′))]
       while NORMERR fails at every v ∈ R[w] (anchored AND neighbourhood readings),
       RFIX and DFIX hold (CONST disjunct), diagnostic closure obtains,
       and global FIX fails (the space is not contracted).
       Checked on two frames (S5 and non-symmetric S4/KT preorder), with an
       exhaustive enumeration of GR expansions over a declared boundary.

  (T3) Constant-Ground Pricing (Proposition I.1b / Corollary I.1c):
       randomized check that a constant ground, under Tracking, forces CONST,
       hence DFIX through the CONST disjunct, hence ¬NORMERR throughout R[w],
       hence (by clause (iii), contraposed) no JUDGMENT.

  (T4) Review-driven checks (v2, 2026-08-14). (iii)_G is read in the chain form,
       ¬GR⁺_w(C(S),A(S′)) with GR⁺_w the transitive closure of GR(·,·,w):
       (a) the stipulated JUDGMENT_G-extension of M_G — Postulate 3_G discharged
           non-vacuously, A.4_G (necessary-condition reading) respected;
       (b) anchored composition: DET(Γ1,Γ2,w) ∧ DET(Γ2,Γ3,w) → DET(Γ1,Γ3,w),
           exhaustive over ℰ³ (|D|=2, |W|=3) on four frames, and chain⇒DET on
           randomized Tracking-filtered GR digraphs — the lemma behind the chain
           form of Corollary E.2.1;
       (c) the chain form of Corollary E.2.1 on randomized models (every A.3.1
           witness admits no finite GR-chain from C(S));
       (d) a mediated-bootstrap model — Θ-consistent two-step chain, blind to
           the direct-arc reading, correctly excluded by the chain reading;
       (e) the subclass reading of §E.4: a varying-ground and a FUNFIX
           countermodel, each satisfying (iii)_G while refusing NORMERR without
           being a constantly-grounded closure.

  (T5) Dual-theory satisfaction (v3, 2026-08-14 — Definition E.3.1 / Theorem
       E.3.2 as restated in draft 5): Θ names the printed theory, Postulates
       1-3 with Postulate 3 firing on JUDGMENT; Θ_G names the weakened theory,
       Postulates 1-2 with Postulate 3_G — the same schema with JUDGMENT_G in
       the antecedent, a distinct axiom. One structure, two theories: M_G ⊨ Θ
       with JUDGMENT = ∅ (Postulate 3 vacuous — no antecedent fires) and
       M_G ⊨ Θ_G with JUDGMENT_G = {(x,S,w0)} (Postulate 3_G non-vacuous,
       discharged through Γ*). Checked with one P3-checker applied to both
       extensions, on both frames of T2.

Boundary declarations (no silent caps): the exhaustive GR enumeration in T2 is
over expansions with at most one GR instance per world, targeting A(S′), grounds
drawn from the full extension space ℰ = 𝒫(D)^W (|ℰ| = 16 for |D| = 2, |W| = 2);
the randomized checks use the sample sizes printed in the summary.
"""

import itertools, random

random.seed(20260814)

# ---------------------------------------------------------------------------
# Core semantics (Definitions A.1-A.4, E.1c-E.1d; Postulates 1-3)
# ---------------------------------------------------------------------------

def Rset(R, w):
    return [v for (u, v) in R if u == w]

def is_reflexive(R, W):
    return all((w, w) in R for w in W)

def is_transitive(R):
    return all(((w, u) in R) for (w, v) in R for (v2, u) in R if v == v2)

def DET(R, Gamma, alpha, w):
    # Definition A.1:  ∀v: [R(w,v) ∧ Γw = Γv] → αw = αv
    return all(not (Gamma[v] == Gamma[w]) or (alpha[v] == alpha[w])
               for v in Rset(R, w))

def CONST(R, alpha, w):
    # Definition E.1c: ∀u ∈ R[w]: αu = αw
    return all(alpha[u] == alpha[w] for u in Rset(R, w))

def NORMERR(R, C, A, pertains, x, S, w, roles):
    # Definition A.3: ∃S′≠S: PERTAINS(x,S′) ∧ ∃v∈R[w]: C(S)w=C(S)v ∧ A(S′)w≠A(S′)v
    for Sp in roles:
        if Sp == S or (x, Sp) not in pertains:
            continue
        for v in Rset(R, w):
            if C[S][w] == C[S][v] and A[Sp][w] != A[Sp][v]:
                return True
    return False

def RFIX(R, C, A, pertains, x, S, w, roles):
    # Definition A.2″
    return all(DET(R, C[S], A[Sp], w)
               for Sp in roles if Sp != S and (x, Sp) in pertains)

def FIX(R, C, A, S, w, roles):
    # Definition A.2 (global: every role, S included)
    return all(DET(R, C[S], A[Sp], w) for Sp in roles)

def DFIX_via_CONST(R, C, A, pertains, x, S, w, roles):
    # Definition E.1d, CONST disjunct only (sufficient for DFIX)
    return all(CONST(R, A[Sp], w)
               for Sp in roles if Sp != S and (x, Sp) in pertains)

def POSS_NORMERR(R, C, A, pertains, x, S, w, roles):
    return any(NORMERR(R, C, A, pertains, x, S, v, roles) for v in Rset(R, w))

def ext_tuple(alpha, W):
    # A member of ℰ = 𝒫(D)^W as a hashable tuple of its values in world order.
    return tuple(alpha[w] for w in W)

def tracking_ok(R, W, Gamma_t, alpha_t, w, Widx):
    # Postulate 2 for one instance: ∀v,u ∈ R[w]: Γv=Γu → αv=αu
    Rw = Rset(R, w)
    return all(not (Gamma_t[Widx[v]] == Gamma_t[Widx[u]]) or
               (alpha_t[Widx[v]] == alpha_t[Widx[u]])
               for v in Rw for u in Rw)

def acyclic_at_w(GR, w):
    # Postulate 1 at w: no self-loops, no cycles among GR(·,·,w) instances.
    edges = [(g, a) for (g, a, wi) in GR if wi == w]
    if any(g == a for (g, a) in edges):
        return False
    nodes = set([g for g, _ in edges] + [a for _, a in edges])
    # DFS cycle detection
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

def gr_path_exists(GR, w, src_t, tgt_t):
    """GR⁺_w: a finite GR-chain of length ≥ 1 from src_t to tgt_t at world w."""
    edges = [(g, a) for (g, a, wi) in GR if wi == w]
    frontier, seen = [src_t], set()
    while frontier:
        n = frontier.pop()
        for (g, a) in edges:
            if g == n and a not in seen:
                if a == tgt_t:
                    return True
                seen.add(a); frontier.append(a)
    return False

checks = 0
def ok(label, cond):
    global checks
    assert cond, "FAILED: " + label
    checks += 1
    print("  PASS  " + label)

# ---------------------------------------------------------------------------
# Part 1 — T2: the model M_G (Grounding Separation)
# ---------------------------------------------------------------------------

print("== Part 1: Theorem (Grounding Separation) — the model M_G ==")

a, b = "a", "b"
D = frozenset([a, b])
E0, Ea, Eb, Eab = frozenset(), frozenset([a]), frozenset([b]), frozenset([a, b])

def run_MG(frame_name, R):
    print(f"-- frame: {frame_name} --")
    W = ["w0", "w1"]
    Widx = {w: i for i, w in enumerate(W)}
    roles = ["S", "Sp", "Spp"]          # S, S′, S″
    x = "x"
    C = {"S":  {"w0": Ea, "w1": Ea},    # C(S)  constant {a}
         "Sp": {"w0": E0, "w1": E0},    # closed-world completion
         "Spp": {"w0": E0, "w1": E0}}
    A = {"S":  {"w0": Ea, "w1": Ea},
         "Sp": {"w0": Eb, "w1": Eb},    # A(S′) constant {b} — sole pertaining authority
         "Spp": {"w0": Ea, "w1": Eb}}   # A(S″) varies — non-pertaining spectator
    pertains = {(x, "Sp")}              # PERTAINS(x, S′) only
    JUDGMENT_G = {(x, "S", "w0")}       # the stipulated extension; printed JUDGMENT = ∅
    JUDGMENT_printed = set()            # the printed explication: empty throughout M_G
    w0 = "w0"

    ok("Axiom 1 (reflexivity)", is_reflexive(R, W))
    ok("Axiom 2 (transitivity)", is_transitive(R))
    print("  note  Axiom 3 (local non-vacuity): VERDICT(x,S,w0) ∧ AIMNORM(x) are "
          "stipulated, not computed — they carry no semantics in this script")

    # 1. No framework-level error anywhere: anchored and neighbourhood readings both fail
    ok("¬NORMERR(x,S,v) at every v ∈ W",
       all(not NORMERR(R, C, A, pertains, x, "S", v, roles) for v in W))
    ok("¬POSS_w0(NORMERR) — even the weak clause of §D fails",
       not POSS_NORMERR(R, C, A, pertains, x, "S", w0, roles))

    # 2. Verdict-relative closure: RFIX, DFIX (CONST disjunct), diagnostic closure
    ok("RFIX(x,S,w0)", RFIX(R, C, A, pertains, x, "S", w0, roles))
    ok("CONST(S′,w0) — hence DFIX(x,S,w0) through the CONST disjunct",
       DFIX_via_CONST(R, C, A, pertains, x, "S", w0, roles))
    ok("Diagnostic closure (Theorem E.1e): ¬NORMERR at every v ∈ R[w0]",
       all(not NORMERR(R, C, A, pertains, x, "S", v, roles) for v in Rset(R, w0)))

    # 3. The space is not contracted: global FIX fails through the spectator S″
    ok("¬DET(C(S),A(S″),w0) — authority-variation exists in W",
       not DET(R, C["S"], A["Spp"], w0))
    ok("¬FIX(S,w0) — the verdict is no artifact of a contracted space",
       not FIX(R, C, A, "S", w0, roles))

    # 4. The designated grounding expansion: GR = {(Γ*, A(S′), w) : w ∈ W},  Γ* = D constant
    CS_t  = ext_tuple(C["S"], W)        # ({a},{a})
    ASp_t = ext_tuple(A["Sp"], W)       # ({b},{b})
    Gstar = (Eab, Eab)                  # Γ* constant {a,b}: ≠ A(S′), ≠ C(S), ≠ D∖A(S′)
    GR = {(Gstar, ASp_t, "w0"), (Gstar, ASp_t, "w1")}
    ok("Γ* ≠ A(S′), Γ* ≠ C(S), Γ* ≠ D∖A(S′) (no I.3-style degeneracy)",
       Gstar != ASp_t and Gstar != CS_t and Gstar != (D - Eb, D - Eb))
    ok("Postulate 1 (acyclicity) holds at every w",
       all(acyclic_at_w(GR, w) for w in W))
    ok("Postulate 2 (Tracking) holds for every GR instance",
       all(tracking_ok(R, W, g, al, w, Widx) for (g, al, w) in GR))
    for (xj, Sj, wj) in JUDGMENT_G:     # Postulate 3_G on the stipulated extension
        for (x2, Sp2) in pertains:
            assert x2 != xj or any(al == ext_tuple(A[Sp2], W) and w == wj
                                   for (_, al, w) in GR), "Postulate 3_G violated"
    ok("Postulate 3_G discharged non-vacuously through stipulated JUDGMENT_G(x,S,w0)",
       len(JUDGMENT_G) > 0 and any(al == ASp_t and w == "w0" for (_, al, w) in GR))
    # T5 (v3): the dual-theory satisfaction of Theorem E.3.2, Definition E.3.1.
    # One P3-checker, two extensions: Postulate 3 as printed is the schema read
    # on JUDGMENT; Postulate 3_G is the same schema read on JUDGMENT_G — a
    # distinct axiom, Θ = P1 ∧ P2 ∧ P3, Θ_G = P1 ∧ P2 ∧ P3_G.
    def P3_on(J_ext):
        return all(any(al == ext_tuple(A[Sp2], W) and w == wj
                       for (_, al, w) in GR)
                   for (xj, Sj, wj) in J_ext
                   for (x2, Sp2) in pertains if x2 == xj)
    ok("Θ: printed Postulate 3 holds vacuously — JUDGMENT = ∅, no antecedent fires",
       len(JUDGMENT_printed) == 0 and P3_on(JUDGMENT_printed))
    ok("Θ_G: Postulate 3_G holds non-vacuously — JUDGMENT_G = {(x,S,w0)}",
       len(JUDGMENT_G) > 0 and P3_on(JUDGMENT_G))
    ok("M_G ⊨ Θ and M_G ⊨ Θ_G simultaneously (P1, P2 shared; dual P3 as above)",
       all(acyclic_at_w(GR, w) for w in W) and
       all(tracking_ok(R, W, g, al, w, Widx) for (g, al, w) in GR) and
       P3_on(JUDGMENT_printed) and P3_on(JUDGMENT_G))
    # Bridge identity (review round 2): the printed bridge JUDGMENT ∧ (iii)_G →
    # NORMERR is only vacuously true in M_G (JUDGMENT = ∅); the falsified bridge
    # is the weakened theory's, JUDGMENT_G ∧ (iii)_G → NORMERR (≡ JUDGMENT_G →
    # NORMERR by A.4_G), refuted at the stipulated (x, S, w0).
    iiiG_holds_w0 = (CS_t, ASp_t, "w0") not in GR and \
                    not gr_path_exists(GR, "w0", CS_t, ASp_t)
    ok("printed bridge has no non-vacuous instance in M_G (JUDGMENT = ∅)",
       len(JUDGMENT_printed) == 0)
    ok("weakened bridge JUDGMENT_G ∧ (iii)_G → NORMERR falsified at (x,S,w0)",
       (x, "S", "w0") in JUDGMENT_G and iiiG_holds_w0 and
       not NORMERR(R, C, A, pertains, x, "S", "w0", roles))

    # 5. The grounding-weakened clause (iii)_G holds; anchored clause (iii) fails
    ok("(iii)_G (chain reading): S′≠S ∧ PERTAINS(x,S′) ∧ ¬GR⁺_w0(C(S),A(S′))",
       (CS_t, ASp_t, "w0") not in GR and not gr_path_exists(GR, "w0", CS_t, ASp_t))
    ok("¬GR⁺_w0(C(S),A(S′)) is not forced by the postulates: the direct-arc "
       "expansion and a mediated two-step expansion both satisfy Postulates 1-2",
       acyclic_at_w(GR | {(CS_t, ASp_t, "w0")}, "w0") and
       tracking_ok(R, W, CS_t, ASp_t, "w0", Widx) and
       all(acyclic_at_w(GR | {(CS_t, Gstar, "w0")}, w) for w in W) and
       tracking_ok(R, W, CS_t, Gstar, "w0", Widx))
    ok("clause (iii) fails: JUDGMENT(x,S,w0) is inconsistent with Definition A.4",
       not NORMERR(R, C, A, pertains, x, "S", w0, roles))

    # 6. Exhaustive enumeration of GR expansions over the declared boundary:
    #    at most one instance per world, target A(S′), ground ranging over all of ℰ.
    exts = [tuple(pair) for pair in itertools.product([E0, Ea, Eb, Eab], repeat=2)]
    assert len(exts) == 16
    theta_ok = 0; theta_ok_sep = 0; total = 0
    for g0 in [None] + exts:
        for g1 in [None] + exts:
            total += 1
            GRe = set()
            if g0 is not None: GRe.add((g0, ASp_t, "w0"))
            if g1 is not None: GRe.add((g1, ASp_t, "w1"))
            p1 = all(acyclic_at_w(GRe, w) for w in W)
            p2 = all(tracking_ok(R, W, g, al, w, Widx) for (g, al, w) in GRe)
            p3g = any(al == ASp_t and w == "w0" for (_, al, w) in GRe)  # JUDGMENT_G at w0
            if p1 and p2 and p3g:
                theta_ok += 1
                if (CS_t, ASp_t, "w0") not in GRe:
                    theta_ok_sep += 1
                # within the boundary every instance targets A(S′), so the only
                # possible C(S)-chain is the direct arc: counts invariant under
                # the chain reading
                assert ((CS_t, ASp_t, "w0") in GRe) == \
                       gr_path_exists(GRe, "w0", CS_t, ASp_t)
            # NORMERR is GR-independent: unchanged under every expansion
            assert not NORMERR(R, C, A, pertains, x, "S", "w0", roles)
    ok(f"exhaustive over {total} GR expansions (≤1 instance/world, ground ∈ ℰ, |ℰ|=16): "
       f"NORMERR false under every expansion", True)
    ok(f"Θ_G-satisfying expansions: {theta_ok} (expected 15×16 = 240)", theta_ok == 240)
    ok(f"of these, expansions witnessing (iii)_G — the separation: {theta_ok_sep} "
       f"(expected 14×16 = 224)", theta_ok_sep == 224)

R_S5 = {(u, v) for u in ["w0", "w1"] for v in ["w0", "w1"]}
run_MG("S5 (R = W×W)", R_S5)
R_S4 = {("w0", "w0"), ("w0", "w1"), ("w1", "w1")}
run_MG("KT/S4 preorder (non-symmetric)", R_S4)

# ---------------------------------------------------------------------------
# Part 2 — T1: Non-Grounding Corollary, randomized over models
# ---------------------------------------------------------------------------

print("== Part 2: T1 (Non-Grounding Corollary) — randomized check ==")

def random_preorder(W):
    R = {(w, w) for w in W}
    for (u, v) in itertools.permutations(W, 2):
        if random.random() < 0.5:
            R.add((u, v))
    changed = True                      # transitive closure
    while changed:
        changed = False
        for (u, v) in list(R):
            for (v2, z) in list(R):
                if v == v2 and (u, z) not in R:
                    R.add((u, z)); changed = True
    return R

def random_ext(W):
    return {w: frozenset(s) for w, s in
            zip(W, [random.choice([E0, Ea, Eb, Eab]) for _ in W])}

N1 = 10000
tested_witnesses = 0
for trial in range(N1):
    W = ["w0", "w1", "w2"]
    Widx = {w: i for i, w in enumerate(W)}
    R = random_preorder(W)
    roles = ["S", "S1", "S2"]
    C = {r: random_ext(W) for r in roles}
    A = {r: random_ext(W) for r in roles}
    x = "x"
    pertains = {(x, r) for r in roles if random.random() < 0.7}
    # random GR, filtered to satisfy Postulates 1-2 (the Θ hypothesis of T1)
    exts16 = [tuple(p) for p in itertools.product([E0, Ea, Eb, Eab], repeat=3)]
    GR = set()
    for _ in range(random.randint(0, 6)):
        g = random.choice(exts16)
        target_role = random.choice(roles)
        al = ext_tuple(A[target_role], W)
        w = random.choice(W)
        inst = (g, al, w)
        if tracking_ok(R, W, g, al, w, Widx) and acyclic_at_w(GR | {inst}, w):
            GR.add(inst)
    # T1: wherever NORMERR holds, some pertaining S′≠S has ¬DET and ¬GR(C(S),A(S′),w)
    for S in roles:
        for w in W:
            if NORMERR(R, C, A, pertains, x, S, w, roles):
                found = False
                for Sp in roles:
                    if Sp == S or (x, Sp) not in pertains:
                        continue
                    if not DET(R, C[S], A[Sp], w):
                        # Tracking (u = w instance, Axiom 1) ⇒ this witness is ¬GR
                        inst = (ext_tuple(C[S], W), ext_tuple(A[Sp], W), w)
                        assert inst not in GR, "T1 violated: GR instance without DET"
                        assert not gr_path_exists(GR, w, inst[0], inst[1]), \
                            "T1 (chain form) violated: GR-chain without DET"
                        found = True
                assert found, "T1 violated: NORMERR without a ¬GR witness"
                tested_witnesses += 1
print(f"  PASS  T1 (chain form included) on {N1} random models (Tracking-filtered "
      f"GR): {tested_witnesses} NORMERR instances tested, 0 violations")
checks += 1

# ---------------------------------------------------------------------------
# Part 3 — T3: Constant-Ground Pricing (Proposition I.1b / Corollary I.1c)
# ---------------------------------------------------------------------------

print("== Part 3: T3 (Constant-Ground Pricing) — randomized check ==")

N3 = 4000
priced = 0; tracking_rejected = 0
for trial in range(N3):
    W = ["w0", "w1", "w2"]
    Widx = {w: i for i, w in enumerate(W)}
    R = random_preorder(W)
    roles = ["S", "S1", "S2"]
    C = {r: random_ext(W) for r in roles}
    A = {r: random_ext(W) for r in roles}
    x = "x"; w0 = "w0"
    pertaining = [r for r in roles if r != "S"]
    pertains = {(x, r) for r in pertaining}
    # ground every pertaining authority in a CONSTANT ground
    grounds = {r: random.choice([E0, Ea, Eb, Eab]) for r in pertaining}
    GR = {((grounds[r],) * len(W), ext_tuple(A[r], W), w0) for r in pertaining}
    if not all(tracking_ok(R, W, g, al, w, Widx) for (g, al, w) in GR):
        tracking_rejected += 1          # Postulate 2 excludes the expansion outright
        continue
    # Antecedent holds: constant grounds + Tracking. Corollary I.1c consequences:
    for r in pertaining:
        assert CONST(R, A[r], w0), "I.1b violated: constant ground without CONST"
    assert DFIX_via_CONST(R, C, A, pertains, x, "S", w0, roles), "I.1c: DFIX fails"
    for v in Rset(R, w0):
        assert not NORMERR(R, C, A, pertains, x, "S", v, roles), \
            "I.1c violated: NORMERR under constant grounds"
    # clause (iii), contraposed: JUDGMENT(x,S,w0) inconsistent with Definition A.4
    priced += 1
print(f"  PASS  I.1b/I.1c on {N3} random draws: {priced} constant-ground expansions "
      f"priced (CONST ⇒ DFIX ⇒ closure ⇒ no JUDGMENT), "
      f"{tracking_rejected} rejected by Tracking (target varies), 0 violations")
checks += 1


# ---------------------------------------------------------------------------
# Part 4 — T4: review-driven checks (v2): chain reading, stipulation, subclass
# ---------------------------------------------------------------------------

print("== Part 4: T4 — chain reading, composition, and §E.4 subclass checks ==")

def DET_t(R, W, Widx, g_t, a_t, w):
    return all(not (g_t[Widx[v]] == g_t[Widx[w]]) or (a_t[Widx[v]] == a_t[Widx[w]])
               for v in Rset(R, w))

W3 = ["w0", "w1", "w2"]; Widx3 = {w: i for i, w in enumerate(W3)}
frames4 = {
    "S5":        {(u, v) for u in W3 for v in W3},
    "chain":     {("w0","w0"),("w1","w1"),("w2","w2"),("w0","w1"),("w1","w2"),("w0","w2")},
    "fork":      {("w0","w0"),("w1","w1"),("w2","w2"),("w0","w1"),("w0","w2")},
    "reflexive": {("w0","w0"),("w1","w1"),("w2","w2")},
}
exts3 = [t for t in itertools.product([E0, Ea, Eb, Eab], repeat=3)]
assert len(exts3) == 64

# (b) anchored composition — exhaustive
tested4 = 0
for fname, R in frames4.items():
    for g1 in exts3:
        for g2 in exts3:
            d12 = {w: DET_t(R, W3, Widx3, g1, g2, w) for w in W3}
            for g3 in exts3:
                for w in W3:
                    if d12[w] and DET_t(R, W3, Widx3, g2, g3, w):
                        assert DET_t(R, W3, Widx3, g1, g3, w), "DET composition fails"
                        tested4 += 1
ok(f"anchored composition DET∘DET→DET, exhaustive over ℰ³ on 4 frames "
   f"({tested4} composable instances)", True)

# (b′) chain ⇒ DET on randomized Tracking-filtered GR digraphs
Nc = 4000; chain_pairs = 0
for trial in range(Nc):
    R = random_preorder(W3)
    GRc = set()
    for _ in range(random.randint(2, 8)):
        g = random.choice(exts3); al = random.choice(exts3); w = random.choice(W3)
        if g != al and tracking_ok(R, W3, g, al, w, Widx3) \
           and acyclic_at_w(GRc | {(g, al, w)}, w):
            GRc.add((g, al, w))
    nodes = {t for (g, al, w) in GRc for t in (g, al)}
    for w in W3:
        for s4 in nodes:
            for t4 in nodes:
                if s4 != t4 and gr_path_exists(GRc, w, s4, t4):
                    assert DET_t(R, W3, Widx3, s4, t4, w), "chain without DET"
                    chain_pairs += 1
ok(f"every finite GR-chain yields DET(source,target,w): {Nc} random digraphs, "
   f"{chain_pairs} chain-connected pairs", True)

# (d) mediated-bootstrap model: Θ-consistent, direct-arc-blind, chain-excluded
W2m = ["w0", "w1"]; Widx2m = {w: i for i, w in enumerate(W2m)}
R5m = {(u, v) for u in W2m for v in W2m}
CSm, ASm, Gm = (Ea, Ea), (Eb, Eb), (Eab, Eab)
GRm = {(CSm, Gm, "w0"), (Gm, ASm, "w0"), (CSm, Gm, "w1"), (Gm, ASm, "w1")}
ok("mediated bootstrap: Postulates 1-2 hold, no direct arc, yet a two-step "
   "chain grounds A(S′) in C(S) — excluded by the chain reading, not the direct one",
   all(acyclic_at_w(GRm, w) for w in W2m) and
   all(tracking_ok(R5m, W2m, g, al, w, Widx2m) for (g, al, w) in GRm) and
   (CSm, ASm, "w0") not in GRm and gr_path_exists(GRm, "w0", CSm, ASm))

# (e) §E.4 subclass: varying-ground countermodel (constant target)
Cv = {"S": {"w0": Ea, "w1": Ea}, "Sp": {"w0": E0, "w1": E0}, "Spp": {"w0": E0, "w1": E0}}
Av = {"S": {"w0": Ea, "w1": Ea}, "Sp": {"w0": Eb, "w1": Eb}, "Spp": {"w0": Ea, "w1": Eb}}
pertv = {("x", "Sp")}
Gvar = (Ea, Eab)
GRv = {(Gvar, (Eb, Eb), "w0"), (Gvar, (Eb, Eb), "w1")}
rolesv = ["S", "Sp", "Spp"]
ok("varying-ground countermodel: Θ_G holds (P1, P2, P3_G non-vacuous under "
   "stipulated JUDGMENT_G), (iii)_G holds in the chain reading, NORMERR fails "
   "throughout, and the sole pertaining authority has no constant ground",
   all(acyclic_at_w(GRv, w) for w in W2m) and
   all(tracking_ok(R5m, W2m, g, al, w, Widx2m) for (g, al, w) in GRv) and
   any(al == (Eb, Eb) and w == "w0" for (_, al, w) in GRv) and
   (Cv["S"]["w0"], Cv["S"]["w1"]) == (Ea, Ea) and
   not gr_path_exists(GRv, "w0", (Ea, Ea), (Eb, Eb)) and
   all(not NORMERR(R5m, Cv, Av, pertv, "x", "S", v, rolesv) for v in W2m) and
   all(g[0] != g[1] for (g, al, w) in GRv if al == (Eb, Eb)))

# (e′) FUNFIX countermodel: closure without CONST and without constant grounds
R5f = {(u, v) for u in W3 for v in W3}
Cf = {"S": {"w0": Ea, "w1": Eb, "w2": Ea},
      "Sp": {w: E0 for w in W3}, "Spp": {w: E0 for w in W3}}
Ff = {Ea: Eb, Eb: Eab, E0: E0, Eab: Eab}
Af = {"S": {w: Cf["S"][w] for w in W3},
      "Sp": {w: Ff[Cf["S"][w]] for w in W3},
      "Spp": {w: E0 for w in W3}}
pertf = {("x", "Sp")}
ASf_t = ext_tuple(Af["Sp"], W3); CSf_t = ext_tuple(Cf["S"], W3)
Gf = (Eab, Ea, Eab)
GRf = {(Gf, ASf_t, "w0")}
ok("FUNFIX countermodel: A(S′) = F(C(S)) pointwise with C(S) recurring, "
   "¬CONST(S′,w0), NORMERR fails throughout, Postulates 1-2 hold, (iii)_G holds "
   "in the chain reading, and neither the ground nor the authority is constant",
   all(Af["Sp"][w] == Ff[Cf["S"][w]] for w in W3) and
   Cf["S"]["w0"] == Cf["S"]["w2"] and
   not CONST(R5f, Af["Sp"], "w0") and
   all(not NORMERR(R5f, Cf, Af, pertf, "x", "S", v, ["S", "Sp", "Spp"]) for v in W3) and
   acyclic_at_w(GRf, "w0") and tracking_ok(R5f, W3, Gf, ASf_t, "w0", Widx3) and
   not gr_path_exists(GRf, "w0", CSf_t, ASf_t) and
   Gf[0] != Gf[1])

# (a)+(factorization) the implication-level equivalence, exhaustive
cnt = 0
for J, G, Nn in itertools.product([False, True], repeat=3):
    if Nn and not G:
        continue                       # background: NORMERR → (iii)_G (E.2.1 direction)
    assert (((not J) or Nn) ==
            ((((not J) or G)) and ((not (J and G)) or Nn))), "factorization fails"
    cnt += 1
for J, I4, G, Nn in itertools.product([False, True], repeat=4):
    if Nn and not G:
        continue
    assert (((not J) or (I4 and Nn)) ==
            ((((not J) or (I4 and G))) and ((not (J and I4 and G)) or Nn))), \
        "full-form factorization fails"
    cnt += 1
ok(f"implication-level factorization: (J→N) ⟺ (J→G) ∧ (J∧G→N) given N→G, "
   f"also with clauses (i)-(ii) folded in ({cnt} admissible valuations)", True)

print()
print(f"ALL CHECKS PASSED ({checks} labelled checks; "
      f"T1: {tested_witnesses} witnesses over {N1} models; "
      f"T3: {priced} priced / {tracking_rejected} Tracking-rejected over {N3} draws; "
      f"T2: exhaustive 289-expansion sweep on two frames (counts invariant under "
      f"the chain reading); T5: dual-theory satisfaction Θ / Θ_G on both frames; "
      f"T4: composition exhaustive on 4 frames, chain form of "
      f"E.2.1, mediated-bootstrap exclusion, §E.4 subclass countermodels — "
      f"zero violations)")
