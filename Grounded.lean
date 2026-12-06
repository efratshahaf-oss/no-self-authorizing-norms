import Entitlement
/-!
# No Self-Authorizing Norms (v154) — Appendix A, §H–§I, and Appendix E, §E.2–E.4
## The grounded apparatus Θ, judgment undefinability, and the Grounding Separation

Builds on `DiagnosticClosure` (Appendix A core) and reuses `Entitlement.SigGR`
— the grounded vocabulary: `Sig` extended by `GR : ℰ → ℰ → W → Prop` and by
the separate predicate `JUDGMENT_G` of Definition E.3.1 — together with
`GRPlus` (GR⁺), `IIIG` ((iii)_G) and `ExplicationG`.

Faithfulness conventions (in addition to those of the two earlier files):

* Postulate 1 is formalized as irreflexivity of GR⁺ at every configuration
  (`P1`); the printed pairwise-distinct form is `P1_paper`, and `P1 ↔ P1_paper`
  is proved by the generic cycle lemmas of the `Cycles` section (the paper's
  own remark: "a cycle with a repeated term contains a shorter cycle").
* Postulate 2 (Tracking) is stated as printed: ∀ v, u ∈ R[w].
* §H's "condition formulable in the determination reduct" is rendered
  semantically: *any* function `Φ : Reduct … → Prop` of the reduct structure
  — Proposition H.2's notion of a determination-grounded condition. What is
  verified is H.1 and the semantic core of H.2 (`reduct_invariant`: a
  condition given as a function of the reduct takes the same value on
  structures with the same reduct). H.2's closure argument — that every
  well-founded iteration of explicit definition, implicit definition,
  reduct-determined operators and higher-order quantification stays within
  that class — is not formalized; assigning the printed extension classes to
  the semantic core remains metatheoretic.
* Representation of 𝒫(D) where the complement matters:
    – I.2(ii): `Fin 3`, the complement D∖A(S′) replaced by a pointwise-
      distinct, exactly covarying recoding of A(S′) (what the proof uses);
    – I.3, constructive half: `D → Bool`, genuine pointwise complement;
    – I.3, non-removability: `Bool`, for the one-element domain D = {d}.
  Elsewhere `P` stays abstract, coded by `Fin n` in finite models (distinct
  numerals, distinct extensions).
* Coverage of §I: Propositions I.1b, I.2(i)–(iii), I.3 (both halves), I.4
  (all four expansions), I.7, I.8, I.9, and the third claim of I.5 (the
  first is Postulate 1 itself; the claim about maximal chains being infinite
  or terminating ungrounded is not formalized — no notion of maximal chain
  is defined here).
* Frames of the finite models are parametric in `Acc` on two configurations,
  with reflexivity / transitivity / Acc(w₀, w₁) assumed only where a step
  consumes them.
-/

namespace Grounded

open DiagnosticClosure Entitlement

variable {W S V P : Type}

/-! ## Generic cycle lemmas (for Postulate 1's two forms) -/

section Cycles
variable {α : Type} (r : α → α → Prop)

/-- Chains of r-steps along a list. -/
def RChain : List α → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => r a b ∧ RChain (b :: rest)

/-- Transitive closure (chains of length ≥ 1). -/
inductive RPlus : α → α → Prop
  | base {a b} : r a b → RPlus a b
  | step {a b c} : r a b → RPlus b c → RPlus a c

theorem rchain_suffix : ∀ (l₁ l₂ : List α), RChain r (l₁ ++ l₂) → RChain r l₂
  | [], _, h => h
  | [_], l₂, h => by
    cases l₂ with
    | nil => trivial
    | cons _ _ => exact h.2
  | _ :: _ :: l, l₂, h => rchain_suffix (_ :: l) l₂ h.2

theorem rchain_prefix : ∀ (l : List α) (b : α) (l' : List α),
    RChain r (l ++ b :: l') → RChain r (l ++ [b])
  | [], _, _, _ => trivial
  | [_], _, _, h => ⟨h.1, trivial⟩
  | _ :: d :: l, b, l', h => ⟨h.1, rchain_prefix (d :: l) b l' h.2⟩

theorem rplus_chain {a b : α} (h : RPlus r a b) : ∃ l, RChain r (a :: l ++ [b]) := by
  induction h with
  | base h => exact ⟨[], h, trivial⟩
  | step h _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨_ :: l, h, hl⟩

theorem chain_rplus : ∀ (a : α) (l : List α) (b : α), RChain r (a :: l ++ [b]) → RPlus r a b
  | _, [], _, h => RPlus.base h.1
  | _, c :: l, b, h => RPlus.step h.1 (chain_rplus c l b h.2)

theorem not_nodup_split : ∀ (p : List α), ¬ p.Nodup →
    ∃ (xs : List α) (a : α) (ys zs : List α), p = xs ++ a :: ys ++ a :: zs
  | [], h => absurd List.nodup_nil h
  | a :: rest, h => by
    by_cases hmem : a ∈ rest
    · obtain ⟨ys, zs, hr⟩ := List.append_of_mem hmem
      exact ⟨[], a, ys, zs, by rw [hr]; rfl⟩
    · have hrest : ¬ rest.Nodup := fun hn => h (List.nodup_cons.2 ⟨hmem, hn⟩)
      obtain ⟨xs, b, ys, zs, hr⟩ := not_nodup_split rest hrest
      exact ⟨a :: xs, b, ys, zs, by rw [hr]; rfl⟩

theorem simple_cycle : ∀ (n : Nat) (a : α) (rest : List α),
    (a :: rest).length ≤ n → RChain r (a :: rest ++ [a]) →
    ∃ (a' : α) (rest' : List α), (a' :: rest').Nodup ∧ RChain r (a' :: rest' ++ [a'])
  | 0, _, _, hlen, _ => absurd hlen (by simp)
  | n + 1, a, rest, hlen, hc => by
    by_cases hnd : (a :: rest).Nodup
    · exact ⟨a, rest, hnd, hc⟩
    · obtain ⟨xs, b, ys, zs, hp⟩ := not_nodup_split (a :: rest) hnd
      have hc' : RChain r (b :: ys ++ [b]) := by
        have h1 : RChain r ((xs ++ b :: ys) ++ b :: (zs ++ [a])) := by
          have : a :: rest ++ [a] = (xs ++ b :: ys) ++ b :: (zs ++ [a]) := by
            rw [hp]; simp
          rw [← this]; exact hc
        have h2 := rchain_prefix r (xs ++ b :: ys) b (zs ++ [a]) h1
        have h3 : (xs ++ b :: ys) ++ [b] = xs ++ (b :: ys ++ [b]) := by simp
        rw [h3] at h2
        exact rchain_suffix r xs _ h2
      have hlen' : (b :: ys).length ≤ n := by
        have : (a :: rest).length = xs.length + ys.length + zs.length + 2 := by
          rw [hp]; simp; omega
        simp at this hlen ⊢; omega
      exact simple_cycle n b ys hlen' hc'

/-- Irreflexivity of the closure ⟺ no simple cycle. -/
theorem irrefl_iff_no_simple_cycle :
    (∀ a, ¬ RPlus r a a) ↔
    (∀ (a : α) (rest : List α), (a :: rest).Nodup → ¬ RChain r (a :: rest ++ [a])) := by
  constructor
  · intro h a rest _ hc; exact h a (chain_rplus r a rest a hc)
  · intro h a hp
    obtain ⟨l, hl⟩ := rplus_chain r hp
    obtain ⟨a', rest', hnd, hc'⟩ := simple_cycle r (a :: l).length a l (Nat.le_refl _) hl
    exact h a' rest' hnd hc'

end Cycles

/-! ## §I: the postulates Θ -/

section Postulates
variable (M : SigGR W S V P)

/-- GRPlus agrees with the generic closure of GR(·,·,w). -/
theorem grPlus_iff_rplus (w : W) (Γ α : W → P) :
    GRPlus M w Γ α ↔ RPlus (fun Γ α => M.GR Γ α w) Γ α := by
  constructor
  · intro h; induction h with
    | base h => exact RPlus.base h
    | step h _ ih => exact RPlus.step h ih
  · intro h; induction h with
    | base h => exact GRPlus.base h
    | step h _ ih => exact GRPlus.step h ih

theorem grPlus_src {M : SigGR W S V P} {w : W} {Γ α : W → P}
    (h : GRPlus M w Γ α) : ∃ β, M.GR Γ β w := by
  cases h with
  | base h => exact ⟨_, h⟩
  | step h _ => exact ⟨_, h⟩

theorem no_chain_of_no_edge_gr {M : SigGR W S V P} {w : W} {Γ : W → P}
    (h : ∀ β, ¬ M.GR Γ β w) : ∀ α, ¬ GRPlus M w Γ α :=
  fun _ hc => let ⟨β, hβ⟩ := grPlus_src hc; h β hβ

/-- Postulate 1 (No Self-Grounding), closure form. -/
def P1 : Prop := ∀ w Γ, ¬ GRPlus M w Γ Γ
/-- Postulate 1 as printed. -/
def P1_paper : Prop := ∀ w (Γ : W → P) (rest : List (W → P)),
  (Γ :: rest).Nodup → ¬ RChain (fun Γ α => M.GR Γ α w) (Γ :: rest ++ [Γ])

theorem P1_iff_P1_paper : P1 M ↔ P1_paper M := by
  constructor
  · intro h w
    exact (irrefl_iff_no_simple_cycle _).1 (fun Γ hc => h w Γ ((grPlus_iff_rplus M w Γ Γ).2 hc))
  · intro h w Γ hc
    exact (irrefl_iff_no_simple_cycle _).2 (h w) Γ ((grPlus_iff_rplus M w Γ Γ).1 hc)

/-- Postulate 2 (Tracking). -/
def P2 : Prop := ∀ Γ α w, M.GR Γ α w → ∀ v u, M.R w v → M.R w u → Γ v = Γ u → α v = α u
/-- Postulate 3 (Answerability). -/
def P3 : Prop := ∀ x s w s', M.JUDGMENT x s w → M.PERTAINS x s' → ∃ Γ, M.GR Γ (M.A s') w
/-- Postulate 3_G (Definition E.3.1). -/
def P3G : Prop := ∀ x s w s', M.JUDGMENT_G x s w → M.PERTAINS x s' → ∃ Γ, M.GR Γ (M.A s') w

def Theta : Prop := P1 M ∧ P2 M ∧ P3 M
def ThetaG : Prop := P1 M ∧ P2 M ∧ P3G M

/-- Remark under Postulate 2: with reflexivity, Tracking entails anchored DET. -/
theorem tracking_det (hrefl : Reflexive M.toSig) (h2 : P2 M) {Γ α : W → P} {w : W}
    (hg : M.GR Γ α w) : DET M.toSig Γ α w :=
  fun v hv hΓ => h2 Γ α w hg w v (hrefl w) hv hΓ

/-- Anchored composition of DET (used in Corollary E.2.1's chain form). -/
theorem det_trans {M' : Sig W S V P} {Γ₁ Γ₂ Γ₃ : W → P} {w : W}
    (h12 : DET M' Γ₁ Γ₂ w) (h23 : DET M' Γ₂ Γ₃ w) : DET M' Γ₁ Γ₃ w :=
  fun v hv h1 => h23 v hv (h12 v hv h1)

/-- A GR⁺-chain at w yields anchored DET of its target on its ground. -/
theorem grPlus_det (hrefl : Reflexive M.toSig) (h2 : P2 M) {Γ α : W → P} {w : W}
    (h : GRPlus M w Γ α) : DET M.toSig Γ α w := by
  induction h with
  | base h => exact tracking_det M hrefl h2 h
  | step h _ ih => exact det_trans (tracking_det M hrefl h2 h) ih

/-- Corollary E.2.1 (Non-Grounding): in the grounded apparatus with Axiom 1
and Postulate 2, judgment entails (iii)_G, in chain form. -/
theorem cor_E_2_1 (hrefl : Reflexive M.toSig) (h2 : P2 M) (hA4 : ExplicationA4 M.toSig)
    (x : V) (s : S) (w : W) : M.JUDGMENT x s w → IIIG M x s w := by
  intro hj
  obtain ⟨s', hne, hp, hnd⟩ := cor_E_1a M.toSig hA4 x s w hj
  exact ⟨s', hne, hp, fun hg => hnd (grPlus_det M hrefl h2 hg)⟩

/-- Proposition I.1b (Constant-Ground Closure), first half: pairwise constancy. -/
theorem prop_I_1b (h2 : P2 M) {Γ α : W → P} {w : W} (hg : M.GR Γ α w)
    (hc : ∀ v u, M.R w v → M.R w u → Γ v = Γ u) :
    ∀ v u, M.R w v → M.R w u → α v = α u :=
  fun v u hv hu => h2 Γ α w hg v u hv hu (hc v u hv hu)

/-- Proposition I.1b, second half: with reflexivity, CONST(S′, w). -/
theorem prop_I_1b_const (hrefl : Reflexive M.toSig) (h2 : P2 M) {Γ : W → P} {s' : S} {w : W}
    (hg : M.GR Γ (M.A s') w) (hc : ∀ v u, M.R w v → M.R w u → Γ v = Γ u) :
    CONST M.toSig s' w :=
  fun u hu => prop_I_1b M h2 hg hc u w hu (hrefl w)

/-- Corollary I.1c = Corollary E.4.1 (Constant-Ground Pricing): if every
pertaining authority distinct from S is grounded at w in an extension constant
throughout R[w], then DFIX(x, S, w), ¬NORMERR(x, S, w) (Axiom 1 alone), and
¬JUDGMENT(x, S, w) under Definition A.4. -/
theorem cor_I_1c (hrefl : Reflexive M.toSig) (h2 : P2 M) (x : V) (s : S) (w : W)
    (hgr : ∀ s', s' ≠ s → M.PERTAINS x s' →
      ∃ Γ, M.GR Γ (M.A s') w ∧ ∀ v u, M.R w v → M.R w u → Γ v = Γ u) :
    DFIX M.toSig x s w ∧ ¬ NORMERR M.toSig x s w ∧
    (ExplicationA4 M.toSig → ¬ M.JUDGMENT x s w) := by
  have hd : DFIX M.toSig x s w := by
    intro s' ⟨hne, hp⟩
    obtain ⟨Γ, hg, hc⟩ := hgr s' hne hp
    exact Or.inr (prop_I_1b_const M hrefl h2 hg hc)
  have hn := lemma_E_1e_b M.toSig hrefl x s w hd
  exact ⟨hd, hn, fun hA4 hj => hn (hA4 x s w hj).2.2⟩

/-- Proposition I.2 (i): the anomie reading of a judgment-configuration —
GR(·, A(S′), w) empty for a pertaining S′ — falsifies Θ (at Postulate 3). -/
theorem prop_I_2_i (x : V) (s : S) (w : W) (s' : S)
    (hj : M.JUDGMENT x s w) (hp : M.PERTAINS x s') (hempty : ∀ Γ, ¬ M.GR Γ (M.A s') w) :
    ¬ Theta M :=
  fun ⟨_, _, h3⟩ => let ⟨Γ, hg⟩ := h3 x s w s' hj hp; hempty Γ hg

/-- Proposition I.2 (iii): a Θ-model leaves no judgment-configuration on its
anomie reading. -/
theorem prop_I_2_iii (hΘ : Theta M) (x : V) (s : S) (w : W) (s' : S)
    (hj : M.JUDGMENT x s w) (hp : M.PERTAINS x s') : ∃ Γ, M.GR Γ (M.A s') w :=
  hΘ.2.2 x s w s' hj hp

/-- Proposition I.5, third claim: in a Θ-model no pertaining authority of a
judgment-configuration is an ungrounded terminal extension. (The first claim
is Postulate 1 itself.) -/
theorem prop_I_5 (hΘ : Theta M) (x : V) (s : S) (w : W) (s' : S)
    (hj : M.JUDGMENT x s w) (hp : M.PERTAINS x s') : ¬ ∀ Γ, ¬ M.GR Γ (M.A s') w :=
  fun h => let ⟨Γ, hg⟩ := hΘ.2.2 x s w s' hj hp; h Γ hg

/-- Proposition I.8 (No Internal Certificate): RFIX(x, S, w) → ¬JUDGMENT(x, S, w). -/
theorem prop_I_8 (hA4 : ExplicationA4 M.toSig) (x : V) (s : S) (w : W) :
    RFIX M.toSig x s w → ¬ M.JUDGMENT x s w :=
  fun hr hj => (normerr_iff_not_rfix M.toSig x s w).1 (hA4 x s w hj).2.2 hr

/-- Definition I.6 (Within-Standard Correction) of S₂ to S₁ at w w.r.t. x. -/
def WSC (x : V) (s₁ s₂ : S) (w : W) : Prop :=
  (∃ Sg, M.GR Sg (M.A s₁) w ∧ M.GR Sg (M.A s₂) w) ∧
  (M.PERTAINS x s₂ ∧ ¬ DET M.toSig (M.C s₁) (M.A s₂) w) ∧
  M.A s₂ w ≠ M.A s₁ w

/-- Correction-completeness at w (Proposition I.9). -/
def CorrectionComplete (w : W) : Prop :=
  ∀ x s₁ s'', M.JUDGMENT x s₁ w → M.PERTAINS x s'' →
    (∃ Sg, M.GR Sg (M.A s₁) w ∧ M.GR Sg (M.A s'') w) → M.A s'' w ≠ M.A s₁ w →
    ∃ s₂, WSC M x s₁ s₂ w ∧ M.A s₂ w = M.A s'' w

end Postulates

/-! ## §H: judgment undefinability and reading indistinguishability -/

section Anomie

/-- The determination reduct: (W, R, C, A, VERDICT, AIMNORM, PERTAINS). -/
structure Reduct (W S V P : Type) where
  R        : W → W → Prop
  C        : S → W → P
  A        : S → W → P
  PERTAINS : V → S → Prop
  VERDICT  : V → S → W → Prop
  AIMNORM  : V → Prop

def reductOf (M : SigGR W S V P) : Reduct W S V P :=
  ⟨M.R, M.C, M.A, M.PERTAINS, M.VERDICT, M.AIMNORM⟩

/-- Proposition H.2's closure, in semantic form: any condition whose value is a
function of the reduct alone takes the same value on any two structures with
the same reduct. -/
theorem reduct_invariant (Φ : Reduct W S V P → Prop) (M M' : SigGR W S V P)
    (h : reductOf M = reductOf M') : Φ (reductOf M) ↔ Φ (reductOf M') := by rw [h]

/-- A(S′) = ({α}, {β}) coded (1, 2), and its recoding Σ = (2, 1). -/
def aS' : Fin 2 → Fin 3 := fun w => if w = 0 then 1 else 2
def sgm : Fin 2 → Fin 3 := fun w => if w = 0 then 2 else 1
theorem aS'_01 : aS' 0 ≠ aS' 1 := by decide
theorem sgm_ne_aS' : sgm ≠ aS' := fun h => absurd (congrFun h 0) (by decide)
theorem aS'_of_sgm : ∀ v u : Fin 2, sgm v = sgm u → aS' v = aS' u := by decide

/-- The shared reduct ℜ⁺ of §H (= the reduct of M₀ of Theorem F.1), with
JUDGMENT and GR supplied as parameters: J the truth-value of
JUDGMENT(x, S, w₀), `grounded` whether GR(·, A(S′), w₀) is non-empty
(the answerability reading) or empty (the anomie reading). -/
def Rplus (Acc : Fin 2 → Fin 2 → Prop) (J grounded : Prop) : SigGR (Fin 2) Role Verd (Fin 3) where
  R := Acc
  C := fun _ _ => 0
  A := fun s => if s = 1 then aS' else fun _ => 0
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ s w => s = 0 ∧ w = 0 ∧ J
  -- the answerability reading grounds A(S′) at w₀ in its recoding Σ
  GR := fun Γ α w => grounded ∧ w = 0 ∧ Γ = sgm ∧ α = aS'
  JUDGMENT_G := fun _ _ _ => False

/-- The three readings: M_ans = (ℜ⁺, J = 1, answerability), M⁻_anom = (ℜ⁺, J = 0, anomie),
M⁺_anom = (ℜ⁺, J = 1, anomie). All three share the reduct. -/
theorem three_readings_share_reduct (Acc : Fin 2 → Fin 2 → Prop) :
    reductOf (Rplus Acc True True) = reductOf (Rplus Acc False False) ∧
    reductOf (Rplus Acc True True) = reductOf (Rplus Acc True False) := ⟨rfl, rfl⟩

/-- Proposition H.1 (a) (Judgment Undefinability): no condition of the
determination reduct — no function of the reduct at all, per H.2 — defines
JUDGMENT: M_ans and M⁻_anom share the reduct and differ on JUDGMENT(x, S, w₀). -/
theorem prop_H_1a (Acc : Fin 2 → Fin 2 → Prop) :
    ¬ ∃ Φ : Reduct (Fin 2) Role Verd (Fin 3) → Prop,
        (Φ (reductOf (Rplus Acc True True)) ↔ (Rplus Acc True True).JUDGMENT 0 0 0) ∧
        (Φ (reductOf (Rplus Acc False False)) ↔ (Rplus Acc False False).JUDGMENT 0 0 0) := by
  rintro ⟨Φ, h1, h2⟩
  have hinv := reduct_invariant Φ (Rplus Acc True True) (Rplus Acc False False) rfl
  have hj : (Rplus Acc True True).JUDGMENT 0 0 0 := ⟨rfl, rfl, trivial⟩
  have : (Rplus Acc False False).JUDGMENT 0 0 0 := h2.1 (hinv.1 (h1.2 hj))
  exact this.2.2

/-- Proposition H.1 (b) (Reading Indistinguishability): no condition of the
reduct separates M_ans from M⁺_anom — they share the reduct and JUDGMENT, and
differ only in whether A(S′) is grounded at w₀. -/
theorem prop_H_1b (Acc : Fin 2 → Fin 2 → Prop) :
    (∀ Φ : Reduct (Fin 2) Role Verd (Fin 3) → Prop,
        Φ (reductOf (Rplus Acc True True)) ↔ Φ (reductOf (Rplus Acc True False))) ∧
    ((Rplus Acc True True).JUDGMENT 0 0 0 ↔ (Rplus Acc True False).JUDGMENT 0 0 0) ∧
    (∃ Γ, (Rplus Acc True True).GR Γ ((Rplus Acc True True).A 1) 0) ∧
    (∀ Γ, ¬ (Rplus Acc True False).GR Γ ((Rplus Acc True False).A 1) 0) := by
  refine ⟨fun Φ => reduct_invariant Φ _ _ rfl, Iff.rfl, ⟨sgm, trivial, rfl, rfl, rfl⟩, ?_⟩
  rintro Γ ⟨h, _⟩; exact h

/-- Proposition I.2 (ii) (Selection, satisfiability): M_ans — M₀ expanded by a
grounding of A(S′) at w₀ in a pointwise-distinct recoding Σ of A(S′) — satisfies
Definition A.4 with JUDGMENT(x, S, w₀), and Θ. The recoding stands for the
complement D∖A(S′) of the printed proof: with 𝒫(D) abstract, what the proof
uses of the complement is exactly pointwise distinctness and exact covariation
(the Remark on Surrogates: a notational recoding, not a standard in kind). -/
theorem prop_I_2_ii (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    let M := Rplus Acc True True
    ExplicationA4 M.toSig ∧ M.JUDGMENT 0 0 0 ∧ Theta M := by
  intro M
  have hn : NORMERR M.toSig 0 0 0 :=
    ⟨1, by decide, rfl, 1, h01, rfl, aS'_01⟩
  refine ⟨?_, ⟨rfl, rfl, trivial⟩, ?_, ?_, ?_⟩
  · intro x s w ⟨hs, hw, _⟩
    subst hs; subst hw
    exact ⟨⟨rfl, rfl⟩, trivial, by rcases x with ⟨_, _⟩; exact hn⟩
  · -- P1: the sole instance is Σ → A(S′) with Σ ≠ A(S′); Σ is grounded by nothing
    intro w Γ hc
    have key : ∀ Γ α, GRPlus M w Γ α → Γ = sgm ∧ α = aS' := by
      intro Γ α h
      induction h with
      | base h => exact ⟨h.2.2.1, h.2.2.2⟩
      | step h _ ih =>
        obtain ⟨h3, _⟩ := ih
        rw [h.2.2.2] at h3
        exact (sgm_ne_aS' h3.symm).elim
    obtain ⟨h1, h2⟩ := key Γ Γ hc
    rw [h1] at h2
    exact sgm_ne_aS' h2
  · -- P2: Σ covaries exactly with A(S′)
    rintro Γ α w ⟨_, hw, hΓ, hα⟩ v u _ _ hvu
    subst hw; subst hΓ; subst hα
    exact aS'_of_sgm v u hvu
  · -- P3: A(S′) is grounded at w₀, the only judgment configuration
    rintro x s w s' ⟨hs, hw, _⟩ hp
    subst hs; subst hw
    have hs' : s' = 1 := hp
    subst hs'
    exact ⟨sgm, trivial, rfl, rfl, rfl⟩

end Anomie

/-! ## Proposition I.3: determination-silence and its non-removable proviso -/

section Silence

/-- The pointwise complement on 𝒫(D) represented as `D → Bool`. -/
def complP {D : Type} (f : D → Bool) : D → Bool := fun d => ! f d
def compl {D : Type} (α : W → D → Bool) : W → D → Bool := fun w => complP (α w)

theorem complP_injective {D : Type} (f g : D → Bool) (h : complP f = complP g) : f = g := by
  funext d
  have := congrFun h d
  simp [complP] at this
  exact this

theorem complP_ne {D : Type} [Inhabited D] (f : D → Bool) : complP f ≠ f := by
  intro h
  have := congrFun h default
  simp [complP] at this

/-- s′ is a pertaining authority at some judgment-configuration at w. -/
def PertAt (M : Sig W S V P) (s' : S) (w : W) : Prop :=
  ∃ x s, M.JUDGMENT x s w ∧ M.PERTAINS x s'

/-- Proposition I.3 (Determination-Silence), constructive half: every base
model over 𝒫(D) = D → Bool, D non-empty, satisfying the non-degeneracy
proviso expands to a model of Θ by grounding each pertaining authority in
its complement, and the expansion leaves the reduct untouched. The proviso as
formalized compares extensions on all of W (not their restrictions to R[w]),
between authorities pertaining at judgment-configurations at the same w;
this local-in-w form suffices because a GR-chain stays at one w. -/
def complExpansion {D : Type} (M : Sig W S V (D → Bool)) : SigGR W S V (D → Bool) :=
  { M with
    GR := fun Γ α w => ∃ x s s', M.JUDGMENT x s w ∧ M.PERTAINS x s' ∧
                        α = M.A s' ∧ Γ = compl (M.A s'),
    JUDGMENT_G := fun _ _ _ => False }

theorem prop_I_3 {D : Type} [Inhabited D] (M : Sig W S V (D → Bool))
    (proviso : ∀ w s' s'', PertAt M s' w → PertAt M s'' w → M.A s' ≠ compl (M.A s'')) :
    Theta (complExpansion M) ∧ (complExpansion M).toSig = M := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
  · -- P1: every chain has length one, and no extension is its own complement
    intro w Γ hc
    have key : ∀ Γ α, GRPlus (complExpansion M) w Γ α →
        ∃ x s s', M.JUDGMENT x s w ∧ M.PERTAINS x s' ∧ α = M.A s' ∧ Γ = compl (M.A s') := by
      intro Γ α h
      induction h with
      | base h => exact h
      | step h _ ih =>
        obtain ⟨x, s, s', hj, hp, hβ, _⟩ := h
        obtain ⟨x', t, s'', hj', hp', _, hβ'⟩ := ih
        exact absurd (hβ.symm.trans hβ')
          (proviso w s' s'' ⟨x, s, hj, hp⟩ ⟨x', t, hj', hp'⟩)
    obtain ⟨x, s, s', _, _, h1, h2⟩ := key Γ Γ hc
    rw [h1] at h2
    exact complP_ne (M.A s' w) (congrFun h2.symm w)
  · -- P2: the complement covaries exactly with its target
    rintro Γ α w ⟨x, s, s', _, _, hα, hΓ⟩ v u _ _ hvu
    subst hα; subst hΓ
    exact complP_injective _ _ hvu
  · -- P3: by construction
    intro x s w s' hj hp
    exact ⟨compl (M.A s'), x, s, s', hj, hp, rfl, rfl⟩

/-- The non-removability model of Proposition I.3: D = {d} (𝒫(D) ≅ Bool),
W = {w₀, w₁}, R total; S₁, S₂ pertain to the judgment x of S at w₀, with
A(S₁) = (∅, {d}) and A(S₂) its complement. Roles: 0 = S, 1 = S₁, 2 = S₂. -/
def Mprov : Sig (Fin 2) (Fin 3) Verd Bool where
  R := fun _ _ => True
  C := fun _ _ => false
  A := fun s w => if s = 1 then decide (w = 1) else if s = 2 then decide (w = 0) else false
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1 ∨ s = 2
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ s w => s = 0 ∧ w = 0

/-- Any Γ : Fin 2 → Bool separating w₀ from w₁ is one of the two authority-extensions. -/
theorem sep_dichotomy (Γ : Fin 2 → Bool) (h : Γ 0 ≠ Γ 1) :
    Γ = Mprov.A 1 ∨ Γ = Mprov.A 2 := by
  have hA1 : Mprov.A 1 = fun w => decide (w = 1) := rfl
  have hA2 : Mprov.A 2 = fun w => decide (w = 0) := rfl
  rw [hA1, hA2]
  rcases hΓ0 : Γ 0 with _ | _ <;> rcases hΓ1 : Γ 1 with _ | _
  · exact absurd (hΓ0.trans hΓ1.symm) h
  · left; funext w; rcases w with ⟨_ | _ | _, hw⟩
    · exact hΓ0
    · exact hΓ1
    · omega
  · right; funext w; rcases w with ⟨_ | _ | _, hw⟩
    · exact hΓ0
    · exact hΓ1
    · omega
  · exact absurd (hΓ0.trans hΓ1.symm) h

/-- Proposition I.3, non-removability: the base model Mprov satisfies
Definition A.4 with JUDGMENT(x, S, w₀), yet admits no expansion by any GR
satisfying Θ. -/
theorem prop_I_3_nonremovable :
    ExplicationA4 Mprov ∧ Mprov.JUDGMENT 0 0 0 ∧
    ∀ GR : (Fin 2 → Bool) → (Fin 2 → Bool) → Fin 2 → Prop,
      ¬ Theta { Mprov with GR := GR, JUDGMENT_G := fun _ _ _ => False } := by
  have hn : NORMERR Mprov 0 0 0 :=
    ⟨1, by decide, Or.inl rfl, 1, trivial, rfl, by decide⟩
  refine ⟨?_, ⟨rfl, rfl⟩, ?_⟩
  · intro x s w ⟨hs, hw⟩
    subst hs; subst hw
    exact ⟨⟨rfl, rfl⟩, trivial, by rcases x with ⟨_, _⟩; exact hn⟩
  · intro GR ⟨p1, p2, p3⟩
    -- grounds for both pertaining authorities at w₀
    obtain ⟨Γ₁, hg1⟩ := p3 0 0 0 1 ⟨rfl, rfl⟩ (Or.inl rfl)
    obtain ⟨Γ₂, hg2⟩ := p3 0 0 0 2 ⟨rfl, rfl⟩ (Or.inr rfl)
    have hg1' : GR Γ₁ (Mprov.A 1) 0 := hg1
    have hg2' : GR Γ₂ (Mprov.A 2) 0 := hg2
    -- Tracking forces each ground to separate w₀ from w₁
    have h1 : Γ₁ 0 ≠ Γ₁ 1 := fun h =>
      absurd (p2 Γ₁ (Mprov.A 1) 0 hg1' 0 1 trivial trivial h) (by decide)
    have h2 : Γ₂ 0 ≠ Γ₂ 1 := fun h =>
      absurd (p2 Γ₂ (Mprov.A 2) 0 hg2' 0 1 trivial trivial h) (by decide)
    -- the first instance of Postulate 1 excludes self-grounding; what remains is the 2-cycle
    rcases sep_dichotomy Γ₁ h1 with e1 | e1
    · rw [← e1] at hg1'; exact p1 0 Γ₁ (GRPlus.base hg1')
    rcases sep_dichotomy Γ₂ h2 with e2 | e2
    · rw [e1] at hg1'; rw [e2] at hg2'
      exact p1 0 (Mprov.A 2) (GRPlus.step hg1' (GRPlus.base hg2'))
    · rw [← e2] at hg2'; exact p1 0 Γ₂ (GRPlus.base hg2')

end Silence

/-! ## Proposition I.4: minimality — three defective expansions of M⁺ -/

section Minimality

/-- M⁺ (the reduct ℜ⁺ with JUDGMENT = 1) expanded by a given GR. -/
def Mplus (Acc : Fin 2 → Fin 2 → Prop) (GR : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) → Fin 2 → Prop) :
    SigGR (Fin 2) Role Verd (Fin 3) :=
  { (M_F1 : Sig (Fin 2) Role Verd (Fin 3)) with R := Acc, GR := GR, JUDGMENT_G := fun _ _ _ => False }

/-- R1a at (x, S′, w₀): a grounding witness for the pertaining authority. -/
def R1a (M : SigGR (Fin 2) Role Verd (Fin 3)) : Prop := ∃ Γ, M.GR Γ (M.A 1) 0

/-- Drop Postulate 3: GR = ∅ satisfies Postulates 1–2 vacuously, R1a fails. -/
theorem prop_I_4_drop3 (Acc : Fin 2 → Fin 2 → Prop) :
    let M := Mplus Acc (fun _ _ _ => False)
    P1 M ∧ P2 M ∧ ¬ R1a M ∧ ¬ P3 M := by
  intro M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w Γ hc; cases hc with
    | base h => exact h
    | step h _ => exact h
  · intro Γ α w h; exact h.elim
  · rintro ⟨_, h⟩; exact h
  · intro p3; obtain ⟨_, h⟩ := p3 0 0 0 1 ⟨rfl, rfl⟩ rfl; exact h

/-- Drop the first instance of Postulate 1: GR = {(A(S′), A(S′), w₀)}. R1a holds,
Tracking holds identically, Postulate 3 holds, but the witness is circular. -/
theorem prop_I_4_drop1 (Acc : Fin 2 → Fin 2 → Prop) :
    let M := Mplus Acc (fun Γ α w => w = 0 ∧ Γ = M_F1.A 1 ∧ α = M_F1.A 1)
    R1a M ∧ P2 M ∧ P3 M ∧ ¬ P1 M := by
  intro M
  refine ⟨⟨_, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro Γ α w ⟨_, hΓ, hα⟩ v u _ _ h; subst hΓ; subst hα; exact h
  · rintro x s w s' ⟨hs, hw⟩ hp
    subst hs; subst hw
    have : s' = 1 := hp
    subst this
    exact ⟨_, rfl, rfl, rfl⟩
  · intro p1; exact p1 0 (M_F1.A 1) (GRPlus.base ⟨rfl, rfl, rfl⟩)

/-- Drop Postulate 2: GR = {(Γ*, A(S′), w₀)} with Γ* constant and ≠ A(S′). R1a
and Postulate 1 hold, Postulate 3 holds, but Tracking fails at (w₀, w₁). -/
theorem prop_I_4_drop2 (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) (h00 : Acc 0 0) :
    let M := Mplus Acc (fun Γ α w => w = 0 ∧ Γ = (fun _ => 0) ∧ α = M_F1.A 1)
    R1a M ∧ P1 M ∧ P3 M ∧ ¬ P2 M := by
  intro M
  refine ⟨⟨_, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro w Γ hc
    have key : ∀ Γ α, GRPlus M w Γ α → Γ = (fun _ => 0) ∧ α = M_F1.A 1 := by
      intro Γ α h
      induction h with
      | base h => exact ⟨h.2.1, h.2.2⟩
      | step h _ ih =>
        obtain ⟨h3, _⟩ := ih
        rw [h.2.2] at h3
        exact absurd (congrFun h3 0) (by decide)
    obtain ⟨h1, h2⟩ := key Γ Γ hc
    rw [h1] at h2
    exact absurd (congrFun h2 0) (by decide)
  · rintro x s w s' ⟨hs, hw⟩ hp
    subst hs; subst hw
    have : s' = 1 := hp
    subst this
    exact ⟨_, rfl, rfl, rfl⟩
  · intro p2
    have := p2 (fun _ => 0) (M_F1.A 1) 0 ⟨rfl, rfl, rfl⟩ 0 1 h00 h01 rfl
    exact absurd this (by decide)

/-- Drop the higher instances of Postulate 1: two pertaining roles S′, S″ with
varying, pairwise distinct authority-extensions, each grounding the other at
w₀. Roles: 0 = S, 1 = S′, 2 = S″; A(S′) = (1, 2), A(S″) = (3, 4). -/
def A1c : Fin 2 → Fin 5 := fun v => if v = 0 then 1 else 2
def A2c : Fin 2 → Fin 5 := fun v => if v = 0 then 3 else 4

def Mcyc (Acc : Fin 2 → Fin 2 → Prop) : SigGR (Fin 2) (Fin 3) Verd (Fin 5) where
  R := Acc
  C := fun _ _ => 0
  A := fun s => if s = 1 then A1c else if s = 2 then A2c else fun _ => 0
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1 ∨ s = 2
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ s w => s = 0 ∧ w = 0
  GR := fun Γ α w => w = 0 ∧ ((Γ = A2c ∧ α = A1c) ∨ (Γ = A1c ∧ α = A2c))
  JUDGMENT_G := fun _ _ _ => False

theorem A1c_sep : ∀ v u : Fin 2, A1c v = A1c u → v = u := by decide
theorem A2c_sep : ∀ v u : Fin 2, A2c v = A2c u → v = u := by decide
theorem A1c_ne_A2c : A1c ≠ A2c := fun h => absurd (congrFun h 0) (by decide)

theorem prop_I_4_dropHigher (Acc : Fin 2 → Fin 2 → Prop) :
    let M := Mcyc Acc
    (∃ Γ, M.GR Γ (M.A 1) 0) ∧ (∃ Γ, M.GR Γ (M.A 2) 0) ∧
    (∀ w Γ, ¬ M.GR Γ Γ w) ∧ P2 M ∧ P3 M ∧ ¬ P1 M := by
  intro M
  refine ⟨⟨A2c, rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨A1c, rfl, Or.inr ⟨rfl, rfl⟩⟩, ?_, ?_, ?_, ?_⟩
  · rintro w Γ ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact A1c_ne_A2c (h2.symm.trans h1)
    · exact A1c_ne_A2c (h1.symm.trans h2)
  · -- Tracking: each ground separates w₀ from w₁, so the antecedent fires only on the diagonal
    rintro Γ α w ⟨_, ⟨hΓ, hα⟩ | ⟨hΓ, hα⟩⟩ v u _ _ hvu <;> subst hΓ <;> subst hα
    · rw [A2c_sep v u hvu]
    · rw [A1c_sep v u hvu]
  · rintro x s w s' ⟨hs, hw⟩ hp
    subst hs; subst hw
    rcases hp with h | h <;> subst h
    · exact ⟨A2c, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨A1c, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · intro p1
    exact p1 0 A2c (GRPlus.step ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩ (GRPlus.base ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩))

end Minimality

/-! ## Propositions I.7 and I.9: within-standard correction -/

section Correction

/-- MW (Proposition I.7). Roles: 0 = S₁, 1 = S₂. P: C(S₁) = 0, A(S₁) = 1 constant,
A(S₂) = (2, 3), Σ = (4, 5). GR = {(Σ, A(S₁), w₀), (Σ, A(S₂), w₀)}. -/
def aS2 : Fin 2 → Fin 6 := fun w => if w = 0 then 2 else 3
def sgW : Fin 2 → Fin 6 := fun w => if w = 0 then 4 else 5
theorem aS2_01 : aS2 0 ≠ aS2 1 := by decide
theorem sgW_sep : ∀ v u : Fin 2, sgW v = sgW u → v = u := by decide
theorem sgW_ne_aS2 : sgW ≠ aS2 := fun h => absurd (congrFun h 0) (by decide)
theorem sgW_ne_c1 : sgW ≠ (fun _ => 1) := fun h => absurd (congrFun h 0) (by decide)

def MW (Acc : Fin 2 → Fin 2 → Prop) : SigGR (Fin 2) Role Verd (Fin 6) where
  R := Acc
  C := fun _ _ => 0
  A := fun s => if s = 1 then aS2 else fun _ => 1
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ s w => s = 0 ∧ w = 0
  GR := fun Γ α w => w = 0 ∧ Γ = sgW ∧ (α = (fun _ => 1) ∨ α = aS2)
  JUDGMENT_G := fun _ _ _ => False

/-- Proposition I.7 (Stability of the Third Form): MW satisfies Definition A.4
with JUDGMENT(x, S₁, w₀), Θ, and within-standard correction of S₂ to S₁ at w₀. -/
theorem prop_I_7 (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    let M := MW Acc
    ExplicationA4 M.toSig ∧ M.JUDGMENT 0 0 0 ∧ Theta M ∧ WSC M 0 0 1 0 := by
  intro M
  have hn : NORMERR M.toSig 0 0 0 := ⟨1, by decide, rfl, 1, h01, rfl, aS2_01⟩
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x s w ⟨hs, hw⟩
    subst hs; subst hw
    exact ⟨⟨rfl, rfl⟩, trivial, by rcases x with ⟨_, _⟩; exact hn⟩
  · -- P1: Σ is grounded by nothing, and Σ is never a target
    intro w Γ hc
    have hsrc : ∀ Γ α, GRPlus M w Γ α → Γ = sgW := by
      intro Γ α h
      induction h with
      | base h => exact h.2.1
      | step h _ _ => exact h.2.1
    have htgt : ∀ Γ α, GRPlus M w Γ α → α = (fun _ => 1) ∨ α = aS2 := by
      intro Γ α h
      induction h with
      | base h => exact h.2.2
      | step _ _ ih => exact ih
    have h1 := hsrc Γ Γ hc
    subst h1
    rcases htgt _ _ hc with h | h
    · exact sgW_ne_c1 h
    · exact sgW_ne_aS2 h
  · -- P2: Σ separates the configurations, so the antecedent fires only on the diagonal
    rintro Γ α w ⟨_, hΓ, _⟩ v u _ _ hvu
    subst hΓ
    rw [sgW_sep v u hvu]
  · rintro x s w s' ⟨hs, hw⟩ hp
    subst hs; subst hw
    have : s' = 1 := hp
    subst this
    exact ⟨sgW, rfl, rfl, Or.inr rfl⟩
  · refine ⟨⟨sgW, ⟨rfl, rfl, Or.inl rfl⟩, ⟨rfl, rfl, Or.inr rfl⟩⟩, ⟨rfl, ?_⟩,
            (by decide : aS2 0 ≠ 1)⟩
    intro hd
    exact aS2_01 (hd 1 h01 rfl)

/-- MW is correction-complete at w₀. -/
theorem MW_complete (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    CorrectionComplete (MW Acc) 0 := by
  rintro x s₁ s'' ⟨hs, _⟩ hp _ _
  subst hs
  have : s'' = 1 := hp
  subst this
  exact ⟨1, (prop_I_7 Acc h01).2.2.2, rfl⟩

/-- M⊥ (Proposition I.9). Roles: 0 = S₁, 1 = S″, 2 = S‴. P: C(S₁) = 0, A(S₁) = 1,
A(S″) = 2 constant; A(S‴) = (3, 4); Σ = 5 constant; Σ′ = (6, 7).
GR = {(Σ, A(S₁), w₀), (Σ, A(S″), w₀), (Σ′, A(S‴), w₀)}. -/
def aS3 : Fin 2 → Fin 8 := fun w => if w = 0 then 3 else 4
def sgB : Fin 2 → Fin 8 := fun w => if w = 0 then 6 else 7
theorem aS3_01 : aS3 0 ≠ aS3 1 := by decide
theorem sgB_sep : ∀ v u : Fin 2, sgB v = sgB u → v = u := by decide

def Mbot (Acc : Fin 2 → Fin 2 → Prop) : SigGR (Fin 2) (Fin 3) Verd (Fin 8) where
  R := Acc
  C := fun _ _ => 0
  A := fun s => if s = 0 then (fun _ => 1) else if s = 1 then (fun _ => 2) else aS3
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1 ∨ s = 2
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ s w => s = 0 ∧ w = 0
  GR := fun Γ α w => w = 0 ∧ ((Γ = (fun _ => 5) ∧ (α = (fun _ => 1) ∨ α = (fun _ => 2))) ∨
                              (Γ = sgB ∧ α = aS3))
  JUDGMENT_G := fun _ _ _ => False

theorem c5_ne_c1 : (fun _ : Fin 2 => (5 : Fin 8)) ≠ (fun _ => 1) := fun h => absurd (congrFun h 0) (by decide)
theorem c5_ne_c2 : (fun _ : Fin 2 => (5 : Fin 8)) ≠ (fun _ => 2) := fun h => absurd (congrFun h 0) (by decide)
theorem c5_ne_aS3 : (fun _ : Fin 2 => (5 : Fin 8)) ≠ aS3 := fun h => absurd (congrFun h 0) (by decide)
theorem sgB_ne_c1 : sgB ≠ (fun _ => 1) := fun h => absurd (congrFun h 0) (by decide)
theorem sgB_ne_c2 : sgB ≠ (fun _ => 2) := fun h => absurd (congrFun h 0) (by decide)
theorem sgB_ne_aS3 : sgB ≠ aS3 := fun h => absurd (congrFun h 0) (by decide)

/-- Proposition I.9 (Independence of Correction-Completeness): M⊥ satisfies
Definition A.4 with JUDGMENT(x, S₁, w₀) and Θ, yet is not correction-complete
at w₀ — the within-standard deviation of S″ from S₁ has no corrector. With
MW (correction-complete, `MW_complete`), neither completeness nor its negation
follows from Definitions A.1–A.4, Axioms 1–3 and Θ. -/
theorem prop_I_9 (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    let M := Mbot Acc
    ExplicationA4 M.toSig ∧ M.JUDGMENT 0 0 0 ∧ Theta M ∧ ¬ CorrectionComplete M 0 := by
  intro M
  have hn : NORMERR M.toSig 0 0 0 := ⟨2, by decide, Or.inr rfl, 1, h01, rfl, aS3_01⟩
  -- no ground is itself grounded
  have hsrc : ∀ w Γ α, GRPlus M w Γ α → Γ = (fun _ => 5) ∨ Γ = sgB := by
    intro w Γ α h
    induction h with
    | base h => rcases h.2 with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact Or.inl h1
                · exact Or.inr h1
    | step h _ ih =>
      rcases h.2 with ⟨_, h2 | h2⟩ | ⟨_, h2⟩ <;> rw [h2] at ih <;> rcases ih with ih | ih
      · exact (c5_ne_c1 ih.symm).elim
      · exact (sgB_ne_c1 ih.symm).elim
      · exact (c5_ne_c2 ih.symm).elim
      · exact (sgB_ne_c2 ih.symm).elim
      · exact (c5_ne_aS3 ih.symm).elim
      · exact (sgB_ne_aS3 ih.symm).elim
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x s w ⟨hs, hw⟩
    subst hs; subst hw
    exact ⟨⟨rfl, rfl⟩, trivial, by rcases x with ⟨_, _⟩; exact hn⟩
  · -- P1
    intro w Γ hc
    have hΓ := hsrc w Γ Γ hc
    -- a cycle Γ → … → Γ needs Γ to be a target; targets are A(S₁), A(S″), A(S‴)
    have htgt : ∀ Γ α, GRPlus M w Γ α → α = (fun _ => 1) ∨ α = (fun _ => 2) ∨ α = aS3 := by
      intro Γ α h
      induction h with
      | base h => rcases h.2 with ⟨_, h2 | h2⟩ | ⟨_, h2⟩
                  · exact Or.inl h2
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr h2)
      | step _ _ ih => exact ih
    rcases hΓ with hΓ | hΓ <;> rcases htgt Γ Γ hc with h | h | h <;> rw [hΓ] at h
    · exact c5_ne_c1 h
    · exact c5_ne_c2 h
    · exact c5_ne_aS3 h
    · exact sgB_ne_c1 h
    · exact sgB_ne_c2 h
    · exact sgB_ne_aS3 h
  · -- P2: constant ground with constant targets; Σ′ separates the configurations
    rintro Γ α w ⟨_, ⟨hΓ, h2 | h2⟩ | ⟨hΓ, h2⟩⟩ v u _ _ hvu <;> subst hΓ <;> subst h2
    · rfl
    · rfl
    · rw [sgB_sep v u hvu]
  · -- P3
    rintro x s w s' ⟨hs, hw⟩ hp
    subst hs; subst hw
    rcases hp with h | h <;> subst h
    · exact ⟨fun _ => 5, rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩
    · exact ⟨sgB, rfl, Or.inr ⟨rfl, rfl⟩⟩
  · -- incompleteness: S₁ against S″, no corrector
    intro hcc
    obtain ⟨s₂, ⟨⟨Sg, hg1, hg2⟩, ⟨_, hnd⟩, hdev⟩, heq⟩ :=
      hcc 0 0 1 ⟨rfl, rfl⟩ (Or.inl rfl)
        ⟨fun _ => 5, ⟨rfl, Or.inl ⟨rfl, Or.inl rfl⟩⟩, ⟨rfl, Or.inl ⟨rfl, Or.inr rfl⟩⟩⟩
        (by decide : (2 : Fin 8) ≠ 1)
    -- s₂ ∈ {S₁, S″, S‴}: S₁ fails deviation, S″ fails non-fixation, S‴ fails the value
    have hs3 : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by decide
    rcases hs3 s₂ with hs | hs | hs <;> subst hs
    · exact hdev rfl
    · exact hnd (fun v _ _ => rfl)
    · exact absurd heq (by decide : aS3 0 ≠ 2)

end Correction

/-! ## Theorem E.3.2 (Grounding Separation): the model M_G -/

section Separation

/-- M_G. Roles: 0 = S, 1 = S′, 2 = S″. P: 0 = {a}, 1 = {b}, 2 = {a, b} = Γ*.
C(S) = {a} constant; A(S′) = {b} constant; A(S″) = ({a}, {b}); Γ* constant.
GR = {(Γ*, A(S′), w) : every w}. x pertains to S′ only. JUDGMENT empty;
JUDGMENT_G(x, S, w₀) stipulated. -/
def aS'' : Fin 2 → Fin 3 := fun w => if w = 0 then 0 else 1
theorem aS''_01 : aS'' 0 ≠ aS'' 1 := by decide
theorem gs_ne_c1 : (fun _ : Fin 2 => (2 : Fin 3)) ≠ (fun _ => 1) := fun h => absurd (congrFun h 0) (by decide)
theorem c0_ne_gs : (fun _ : Fin 2 => (0 : Fin 3)) ≠ (fun _ => 2) := fun h => absurd (congrFun h 0) (by decide)
theorem c0_ne_c1 : (fun _ : Fin 2 => (0 : Fin 3)) ≠ (fun _ => 1) := fun h => absurd (congrFun h 0) (by decide)

def MG (Acc : Fin 2 → Fin 2 → Prop) : SigGR (Fin 2) (Fin 3) Verd (Fin 3) where
  R := Acc
  C := fun _ _ => 0
  A := fun s => if s = 1 then (fun _ => 1) else if s = 2 then aS'' else fun _ => 0
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ _ _ => False
  GR := fun Γ α _ => Γ = (fun _ => 2) ∧ α = (fun _ => 1)
  JUDGMENT_G := fun _ s w => s = 0 ∧ w = 0

/-- M_G expanded by the further instance (C(S), A(S′), w₀) (step 6). -/
def MG_exp (Acc : Fin 2 → Fin 2 → Prop) : SigGR (Fin 2) (Fin 3) Verd (Fin 3) :=
  { MG Acc with GR := fun Γ α w => (MG Acc).GR Γ α w ∨ (w = 0 ∧ Γ = (fun _ => 0) ∧ α = (fun _ => 1)) }

/-- M_G with the printed JUDGMENT reinterpreted by J (step 7). -/
def MG_J (Acc : Fin 2 → Fin 2 → Prop) (J : Verd → Fin 3 → Fin 2 → Prop) : SigGR (Fin 2) (Fin 3) Verd (Fin 3) :=
  { MG Acc with JUDGMENT := J }

/-- Theorem E.3.2 (Grounding Separation), steps 2–7 on M_G, for every frame on
two configurations with Acc(w₀, w₁). Transitivity is consumed only where the
proof follows the printed route through Theorem E.1e (step 3); on this
particular model it is dispensable, since step 2 already establishes
¬NORMERR at every configuration with no frame condition. -/
theorem thm_E_3_2 (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1)
    (htrans : ∀ w v u, Acc w v → Acc v u → Acc w u) :
    let M := MG Acc
    -- step 2: no framework-level error anywhere, neither anchored nor neighbourhood-wide
    (∀ v, ¬ NORMERR M.toSig 0 0 v) ∧ ¬ POSS M.toSig 0 (fun v => NORMERR M.toSig 0 0 v) ∧
    -- step 3: closure
    DET M.toSig (M.C 0) (M.A 1) 0 ∧ RFIX M.toSig 0 0 0 ∧ CONST M.toSig 1 0 ∧ DFIX M.toSig 0 0 0 ∧
    (∀ v, Acc 0 v → ¬ NORMERR M.toSig 0 0 v) ∧
    -- step 4: the space is not contracted
    ¬ DET M.toSig (M.C 0) (M.A 2) 0 ∧ ¬ FIX M.toSig 0 0 ∧
    -- step 5: Θ and Θ_G at once
    Theta M ∧ ThetaG M ∧
    -- step 6: (iii)_G, not forced by the postulates
    ¬ GRPlus M 0 (M.C 0) (M.A 1) ∧ IIIG M 0 0 0 ∧
    (P1 (MG_exp Acc) ∧ P2 (MG_exp Acc)) ∧
    -- step 7: separation
    ExplicationA4 M.toSig ∧ M.JUDGMENT_G 0 0 0 ∧ ExplicationG M ∧
    (∀ J, ExplicationA4 (MG_J Acc J).toSig → ¬ J 0 0 0) := by
  intro M
  have hnorm : ∀ v, ¬ NORMERR M.toSig 0 0 v := by
    rintro v ⟨s', _, hp, z, _, _, hA⟩
    have : s' = 1 := hp
    subst this
    exact hA rfl
  have hgr : ∀ w α, ¬ GRPlus M w (fun _ => 0) α := by
    intro w
    apply no_chain_of_no_edge_gr
    rintro β ⟨h, _⟩
    exact c0_ne_gs h
  have hdfix : DFIX M.toSig 0 0 0 := fun s' ⟨_, hp⟩ => by
    have : s' = 1 := hp
    subst this
    exact Or.inr (fun _ _ => rfl)
  refine ⟨hnorm, fun ⟨v, _, h⟩ => hnorm v h, fun _ _ _ => rfl, fun s' ⟨_, hp⟩ => ?_,
          fun _ _ => rfl, hdfix, thm_E_1e' M.toSig htrans 0 0 0 hdfix, ?_, ?_, ⟨?_, ?_, ?_⟩,
          ⟨?_, ?_, ?_⟩, hgr 0 _, ⟨1, by decide, rfl, hgr 0 _⟩, ⟨?_, ?_⟩,
          fun _ _ _ h => h.elim, ⟨rfl, rfl⟩, ?_, ?_⟩
  · have : s' = 1 := hp
    subst this
    exact fun _ _ _ => rfl
  · intro hd; exact aS''_01 (hd 1 h01 rfl)
  · intro hf; exact aS''_01 (hf 2 1 h01 rfl)
  · -- P1 of M_G: the sole instance is Γ* → A(S′), and A(S′) grounds nothing
    intro w Γ hc
    have key : ∀ Γ α, GRPlus M w Γ α → Γ = (fun _ => 2) ∧ α = (fun _ => 1) := by
      intro Γ α h
      induction h with
      | base h => exact h
      | step h _ ih => rw [h.2] at ih; exact (gs_ne_c1 ih.1.symm).elim
    obtain ⟨h1, h2⟩ := key Γ Γ hc
    rw [h1] at h2
    exact gs_ne_c1 h2
  · rintro Γ α w ⟨hΓ, hα⟩ v u _ _ _; subst hα; rfl
  · intro x s w s' hj; exact hj.elim
  · -- Θ_G shares P1, P2
    intro w Γ hc
    have key : ∀ Γ α, GRPlus M w Γ α → Γ = (fun _ => 2) ∧ α = (fun _ => 1) := by
      intro Γ α h
      induction h with
      | base h => exact h
      | step h _ ih => rw [h.2] at ih; exact (gs_ne_c1 ih.1.symm).elim
    obtain ⟨h1, h2⟩ := key Γ Γ hc
    rw [h1] at h2
    exact gs_ne_c1 h2
  · rintro Γ α w ⟨hΓ, hα⟩ v u _ _ _; subst hα; rfl
  · rintro x s w s' ⟨hs, hw⟩ hp
    subst hs; subst hw
    have : s' = 1 := hp
    subst this
    exact ⟨fun _ => 2, rfl, rfl⟩
  · -- the expansion by (C(S), A(S′), w₀) still satisfies P1: both grounds are constants ≠ A(S′)
    intro w Γ hc
    have key : ∀ Γ α, GRPlus (MG_exp Acc) w Γ α →
        (Γ = (fun _ => 2) ∨ Γ = (fun _ => 0)) ∧ α = (fun _ => 1) := by
      intro Γ α h
      induction h with
      | base h => rcases h with ⟨h1, h2⟩ | ⟨_, h1, h2⟩
                  · exact ⟨Or.inl h1, h2⟩
                  · exact ⟨Or.inr h1, h2⟩
      | @step _ β _ h _ ih =>
        have hβ : β = (fun _ : Fin 2 => (1 : Fin 3)) := by
          rcases h with ⟨_, h2⟩ | ⟨_, _, h2⟩ <;> exact h2
        rw [hβ] at ih
        rcases ih.1 with h3 | h3
        · exact (gs_ne_c1 h3.symm).elim
        · exact (c0_ne_c1 h3.symm).elim
    obtain ⟨h1 | h1, h2⟩ := key Γ Γ hc <;> rw [h1] at h2
    · exact gs_ne_c1 h2
    · exact c0_ne_c1 h2
  · -- and P2: every ground and every target is constant
    rintro Γ α w (⟨_, hα⟩ | ⟨_, _, hα⟩) v u _ _ _ <;> subst hα <;> rfl
  · -- ExplicationG: the stipulated JUDGMENT_G respects (i), (ii), (iii)_G
    intro x s w ⟨hs, hw⟩
    subst hs; subst hw
    exact ⟨⟨rfl, rfl⟩, trivial, 1, by decide, rfl, hgr 0 _⟩
  · -- under Definition A.4 as printed, no reinterpretation makes (x, S, w₀) a judgment
    intro J hA4 hj
    exact hnorm 0 (hA4 0 0 0 hj).2.2

/-- The weakened bridge JUDGMENT_G ∧ (iii)_G → NORMERR is falsified at (x, S, w₀) in M_G. -/
theorem weakened_bridge_fails (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1)
    (htrans : ∀ w v u, Acc w v → Acc v u → Acc w u) :
    (MG Acc).JUDGMENT_G 0 0 0 ∧ IIIG (MG Acc) 0 0 0 ∧ ¬ NORMERR (MG Acc).toSig 0 0 0 := by
  obtain ⟨hn, _, _, _, _, _, _, _, _, _, _, _, hiii, _⟩ := thm_E_3_2 Acc h01 htrans
  exact ⟨⟨rfl, rfl⟩, hiii, hn 0⟩

end Separation

end Grounded
