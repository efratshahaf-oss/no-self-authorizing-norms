import Entitlement
/-!
# No Self-Authorizing Norms (v154) — Appendix G
## The Canonical Realization of Defeaters: the defeat theory 𝒯_D in Lean 4

Builds on `Entitlement` (𝒯_E, Postulates E1–E5, Theorem 4.1).

Faithfulness conventions:

* `TD` extends `TE` by the sort of considerations `Cons` (a type parameter),
  the primitives `DEFEATER : Cons → Pos → Role → V → Prop`,
  `REALIZES : Cons → V → Prop`, and the coherence primitive `COH` on
  assessment-profiles. Δ(d) and C2 of Appendix F, §10 are not part of the
  signature, as §2 states. The signature is wider than the printed one: §2
  admits ASSESSES, JUSTIFIES and CONFERS into 𝒯_D only at Corollary 5.2,
  whereas inheritance from `TE` places them in the structure from the start.
  This is a shared-signature convenience for the cross-file results. The
  defeat theory's internal results — everything except the junction with
  𝒯_E (Corollary 5.2, `S1_reduct_TE`, `prop_6_1b_full`) — consume neither
  those fields nor any of E1–E4, and each theorem's hypotheses show what it
  uses.
* `lemma_4_1_i_comp` carries `[DecidableEq Cons]`, an implementation
  assumption needed only to write the one-point partial state
  ⟨κ₀, d ↦ realized⟩ as a function.
* Proposition 6.2's rider on choice: `finite_functional_scheme` is the
  general finite-choice lemma (any total relation over `Fin n` admits a
  functional witness scheme, by induction, with no choice axiom);
  `functional_scheme_finite` applies it to a sound total realization
  relation over finitely many considerations with decidable compatibility;
  `functional_scheme_classical` is the general case by `Classical.choice`.
* The two-realization exhibit establishes AD and CC at the pair (ρ, w₀)
  (`ADat`, `CC`), which is what Propositions 6.2 and 8.1 need; it does not
  assert the globally quantified `AD`.
* A profile is `⟨κ, r⟩` with `κ : P` (the commitment-value; 𝒫(D) abstracted
  as before) and `r : Cons → Prop` (the realization-set). The verdict
  coordinate is absent, as §2 requires. The trace π_ρ(v) is
  `⟨K ρ v, fun d => REALIZES d v⟩`.
* COMP, 𝒞_{d,ρ,w} (`CanonClass`), the admissible trace Tr_ρ(Acc[w])
  (`TraceAt`), COH1, G1, G2, G3 and AD are as printed. Frame axioms N1–N2
  are never built in and are consumed nowhere in this appendix's own
  results (Theorem 5.1, Remark "What the proof uses").
* Theorem 6.3 is a statement about theories and conservative extensions; its
  formal core is proved (`thm_6_3_core`: a uniform sound total realization
  relation yields AD) together with its model-theoretic content
  (`no_sound_total_in_S1`: the structure of Proposition 6.1 admits no sound
  total relation). The conservativity clause itself is metatheoretic and not
  formalized.
* Lemma 4.1: reading (i) is formalized as the bookkeeping it is stated to be;
  reading (ii) by the amalgamation countermodel.
* Finite models: V = Fin 2, one role, one position, considerations `Fin n`,
  P coded by `Fin n`; frames parametric in `Acc` with Acc(w₀, w₁) where used.
-/

namespace Defeat

open Entitlement

/-- An assessment-profile ⟨κ, r⟩. -/
structure Profile (P Cons : Type) where
  κ : P
  r : Cons → Prop

structure TD (V P Role Pos Cons : Type) extends TE V P Role Pos where
  DEFEATER : Cons → Pos → Role → V → Prop
  REALIZES : Cons → V → Prop
  COH      : Profile P Cons → Prop

variable {V P Role Pos Cons : Type}

section Defs
variable (T : TD V P Role Pos Cons)

/-- The trace π_ρ(v). -/
def trace (ρ : Role) (v : V) : Profile P Cons := ⟨T.K ρ v, fun d => T.REALIZES d v⟩

/-- Definition 2.1 (Compatibility). -/
def COMP (d : Cons) (ρ : Role) (w : V) : Prop :=
  ∃ p, T.COH p ∧ p.κ = T.K ρ w ∧ p.r d

/-- Definition 2.2: 𝒞_{d,ρ,w}, the canonical realizations of d under K(ρ)_w. -/
def CanonClass (d : Cons) (ρ : Role) (w : V) (p : Profile P Cons) : Prop :=
  T.COH p ∧ p.κ = T.K ρ w ∧ p.r d

/-- The admissible trace Tr_ρ(Acc[w]). -/
def TraceAt (ρ : Role) (w : V) (p : Profile P Cons) : Prop :=
  ∃ v, T.Acc w v ∧ p = trace T ρ v

theorem comp_iff_canon_nonempty (d : Cons) (ρ : Role) (w : V) :
    COMP T d ρ w ↔ ∃ p, CanonClass T d ρ w p := Iff.rfl

/-- (COH1) Trace coherence. -/
def COH1 : Prop := ∀ ρ v, T.COH (trace T ρ v)
/-- (G1) Exposure. -/
def G1 : Prop := ∀ q ρ w, T.GENUINE q ρ w → ∃ d, T.DEFEATER d q ρ w
/-- (G2) Liveness. -/
def G2 : Prop := ∀ d q ρ w, T.DEFEATER d q ρ w → COMP T d ρ w
/-- (G3) Anchored upset. -/
def G3 : Prop := ∀ d q ρ w v, T.DEFEATER d q ρ w → T.Acc w v → T.K ρ v = T.K ρ w →
  T.REALIZES d v → T.e q v ≠ T.e q w
/-- (AD) Adequacy, the sole modal-existence entry. -/
def AD : Prop := ∀ d ρ w, COMP T d ρ w →
  ∃ v, T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v
/-- AD at a pair (ρ, w). -/
def ADat (ρ : Role) (w : V) : Prop := ∀ d, COMP T d ρ w →
  ∃ v, T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v

/-- C3 of Appendix F, §10, in the present vocabulary. -/
def C3' : Prop := ∀ d q ρ w, T.DEFEATER d q ρ w →
  ∃ v, T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v
/-- C4 of Appendix F, §10 (rider-free). -/
def C4' : Prop := ∀ d q ρ w v, T.DEFEATER d q ρ w → T.REALIZES d v → T.e q v ≠ T.e q w
/-- The anchor-free predecessor of AD: realization at some admissible configuration. -/
def AD_anchorfree : Prop := ∀ d ρ w, COMP T d ρ w → ∃ v, T.Acc w v ∧ T.REALIZES d v

end Defs

/-! ## §5 The Corrigibility Theorem -/

section Corrigibility
variable (T : TD V P Role Pos Cons)

/-- Theorem 5.1 (Corrigibility Derived). Uses G1, G2, AD, G3 and nothing else —
not COH1, not the frame axioms. -/
theorem thm_5_1 (g1 : G1 T) (g2 : G2 T) (ad : AD T) (g3 : G3 T)
    (q : Pos) (ρ : Role) (w : V) (hg : T.GENUINE q ρ w) : Open T.toTE q ρ w := by
  obtain ⟨d, hd⟩ := g1 q ρ w hg
  obtain ⟨v, hv, hK, hr⟩ := ad d ρ w (g2 d q ρ w hd)
  exact ⟨v, hv, hK, g3 d q ρ w v hd hv hK hr⟩

/-- Corollary 5.2, first half: E5 is a theorem of 𝒯_D. -/
theorem cor_5_2_E5 (g1 : G1 T) (g2 : G2 T) (ad : AD T) (g3 : G3 T) : E5 T.toTE :=
  fun q ρ w hg => thm_5_1 T g1 g2 ad g3 q ρ w hg

/-- Corollary 5.2, second half: in 𝒯_E − E5 + 𝒯_D the Authority Theorem holds
verbatim (E2, E3, E4 and Theorem 5.1). -/
theorem cor_5_2 (h2 : E2 T.toTE) (h3 : E3 T.toTE) (h4 : E4 T.toTE)
    (g1 : G1 T) (g2 : G2 T) (ad : AD T) (g3 : G3 T)
    (ρ : Role) (w : V) (hN : T.NSTAND ρ w) (hE : T.ENT ρ w) : Concl T.toTE ρ w :=
  thm_4_1 T.toTE h2 h3 h4 (cor_5_2_E5 T g1 g2 ad g3) ρ w hN hE

/-- §9: AD together with G2 entails C3 of Appendix F, §10. -/
theorem AD_G2_imp_C3 (g2 : G2 T) (ad : AD T) : C3' T :=
  fun d q ρ w hd => ad d ρ w (g2 d q ρ w hd)

/-- §9: G3 is weaker than C4 — C4 entails G3. (Strictness: `G3_not_C4` below.) -/
theorem C4_imp_G3 (c4 : C4' T) : G3 T :=
  fun d q ρ w v hd _ _ hr => c4 d q ρ w v hd hr

end Corrigibility

/-! ## §4 The Completion Lemma -/

section Completion
variable (T : TD V P Role Pos Cons)

/-- A partial state: commitment-value κ₀ with a partial realization function. -/
def Agrees (p : Profile P Cons) (s : Cons → Option Bool) : Prop :=
  ∀ d b, s d = some b → (p.r d ↔ b = true)

/-- Coherence of a partial state ⟨κ₀, s⟩ (Lemma 4.1 (i)). -/
def PartialCoherent (κ₀ : P) (s : Cons → Option Bool) : Prop :=
  ∃ p, T.COH p ∧ p.κ = κ₀ ∧ Agrees p s

/-- Lemma 4.1 (i), completion: every coherent partial state extends to a full
coherent profile with the same commitment-coordinate — the witness of its
coherence is the completion (bookkeeping, as the paper says). -/
theorem lemma_4_1_i_completion (κ₀ : P) (s : Cons → Option Bool) :
    PartialCoherent T κ₀ s ↔ ∃ p, T.COH p ∧ p.κ = κ₀ ∧ Agrees p s := Iff.rfl

/-- Lemma 4.1 (i): the COMP-configuration ⟨K(ρ)_w, d ↦ realized⟩ completes
exactly when Definition 2.1 says it does. -/
theorem lemma_4_1_i_comp [DecidableEq Cons] (d : Cons) (ρ : Role) (w : V) :
    COMP T d ρ w ↔
    PartialCoherent T (T.K ρ w) (fun d' => if d' = d then some true else none) := by
  constructor
  · rintro ⟨p, hc, hκ, hr⟩
    refine ⟨p, hc, hκ, ?_⟩
    intro d' b hs
    by_cases h : d' = d
    · subst h
      simp at hs
      subst hs
      exact ⟨fun _ => rfl, fun _ => hr⟩
    · simp [h] at hs
  · rintro ⟨p, hc, hκ, ha⟩
    refine ⟨p, hc, hκ, ?_⟩
    exact (ha d true (by simp)).2 rfl

/-- Lemma 4.1 (ii), the amalgamation countermodel: a coherence assignment that
supports each of two realizations separately and their conjunction not at all,
so that any local (coordinate-wise) notion of coherence fails completion.
Considerations: Fin 2; commitment-values: Unit. -/
def COH_amalg : Profile Unit (Fin 2) → Prop :=
  fun p => (p.r 0 ∧ ¬ p.r 1) ∨ (¬ p.r 0 ∧ p.r 1) ∨ (¬ p.r 0 ∧ ¬ p.r 1)

theorem lemma_4_1_ii :
    COH_amalg ⟨(), fun d => d = 0⟩ ∧ COH_amalg ⟨(), fun d => d = 1⟩ ∧
    ¬ COH_amalg ⟨(), fun _ => True⟩ := by
  refine ⟨Or.inl ⟨rfl, by decide⟩, Or.inr (Or.inl ⟨by decide, rfl⟩), ?_⟩
  rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h trivial

end Completion

/-! ## §6 The debt located: Propositions 6.1, 6.2, Theorem 6.3 (core), Proposition 8.1 -/

section Debt
variable (T : TD V P Role Pos Cons)

/-- A sound realization relation for (ρ, w) (Proposition 6.2). -/
def SoundRel (R : Cons → V → Prop) (ρ : Role) (w : V) : Prop :=
  ∀ d v, R d v → T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v
/-- Totality. -/
def TotalRel (R : Cons → V → Prop) (ρ : Role) (w : V) : Prop :=
  ∀ d, COMP T d ρ w → ∃ v, R d v
/-- CC(ρ, w): canonical completeness — every nonempty compatible coherent class
meets the admissible trace. -/
def CC (ρ : Role) (w : V) : Prop :=
  ∀ d, (∃ p, CanonClass T d ρ w p) → ∃ p, TraceAt T ρ w p ∧ CanonClass T d ρ w p

/-- Proposition 6.2, (i) ⟺ (ii). -/
theorem prop_6_2_i_ii (ρ : Role) (w : V) :
    ADat T ρ w ↔ ∃ R, SoundRel T R ρ w ∧ TotalRel T R ρ w := by
  constructor
  · intro ad
    refine ⟨fun d v => T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v, fun _ _ h => h, ?_⟩
    intro d hc; exact ad d hc
  · rintro ⟨R, hs, ht⟩ d hc
    obtain ⟨v, hv⟩ := ht d hc
    exact ⟨v, hs d v hv⟩

/-- Finite choice, choice-free: over `Fin n`, a total relation admits a
functional witness scheme, by induction on n. -/
theorem finite_functional_scheme {X : Type} :
    ∀ (n : Nat) (R : Fin n → X → Prop), (∀ d, ∃ x, R d x) → ∃ f : Fin n → X, ∀ d, R d (f d)
  | 0, _, _ => ⟨fun d => d.elim0, fun d => d.elim0⟩
  | n + 1, R, h => by
    obtain ⟨x0, hx0⟩ := h 0
    obtain ⟨g, hg⟩ := finite_functional_scheme n (fun d => R d.succ) (fun d => h d.succ)
    refine ⟨fun d => Fin.cases x0 g d, ?_⟩
    intro d
    refine Fin.cases ?_ ?_ d
    · exact hx0
    · intro i; exact hg i

/-- Proposition 6.2, rider on choice, finite case: with finitely many
considerations and decidable compatibility, a sound total realization
relation yields a functional scheme — a function selecting, for each
compatible consideration, an admissible K-fixed realization — with no appeal
to choice. -/
theorem functional_scheme_finite {n : Nat} (T : TD V P Role Pos (Fin n))
    (ρ : Role) (w : V) [DecidablePred fun d => COMP T d ρ w]
    (R : Fin n → V → Prop) (hs : SoundRel T R ρ w) (ht : TotalRel T R ρ w) :
    ∃ f : Fin n → Option V, ∀ d, COMP T d ρ w →
      ∃ v, f d = some v ∧ T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v := by
  have h : ∀ d, ∃ o : Option V, COMP T d ρ w →
      ∃ v, o = some v ∧ T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v := by
    intro d
    by_cases hc : COMP T d ρ w
    · obtain ⟨v, hv⟩ := ht d hc
      exact ⟨some v, fun _ => ⟨v, rfl, hs d v hv⟩⟩
    · exact ⟨none, fun h => (hc h).elim⟩
  exact finite_functional_scheme n _ h

/-- Proposition 6.2, rider on choice, general case: by `Classical.choice`. -/
theorem functional_scheme_classical (T : TD V P Role Pos Cons) (ρ : Role) (w : V)
    (R : Cons → V → Prop) (hs : SoundRel T R ρ w) (ht : TotalRel T R ρ w) :
    ∃ f : Cons → Option V, ∀ d, COMP T d ρ w →
      ∃ v, f d = some v ∧ T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v := by
  classical
  refine ⟨fun d => if hc : COMP T d ρ w then some (Classical.choose (ht d hc)) else none, ?_⟩
  intro d hc
  refine ⟨Classical.choose (ht d hc), by simp [hc], hs d _ (Classical.choose_spec (ht d hc))⟩

/-- Proposition 6.2, (i) ⟺ (iii) given COH1. -/
theorem prop_6_2_i_iii (hcoh : COH1 T) (ρ : Role) (w : V) : ADat T ρ w ↔ CC T ρ w := by
  constructor
  · intro ad d ⟨p, hp⟩
    obtain ⟨v, hv, hK, hr⟩ := ad d ⟨p, hp⟩
    exact ⟨trace T ρ v, ⟨v, hv, rfl⟩, hcoh ρ v, hK, hr⟩
  · intro cc d hc
    obtain ⟨p, ⟨v, hv, hpv⟩, _, hκ, hr⟩ := cc d hc
    subst hpv
    exact ⟨v, hv, hκ, hr⟩

/-- Theorem 6.3, formal core: a uniform sound total realization relation
yields AD in its universal closure. -/
theorem thm_6_3_core (R : Cons → V → Role → V → Prop)
    (hs : ∀ ρ w d v, R d v ρ w → T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v)
    (ht : ∀ ρ w d, COMP T d ρ w → ∃ v, R d v ρ w) : AD T := by
  intro d ρ w hc
  obtain ⟨v, hv⟩ := ht ρ w d hc
  exact ⟨v, hs ρ w d v hv⟩

/-- Proposition 8.1 (Contraction Classified), given COH1: AD fails at (d, ρ, w)
iff 𝒞_{d,ρ,w} ≠ ∅ and Tr_ρ(Acc[w]) ∩ 𝒞_{d,ρ,w} = ∅. -/
theorem prop_8_1 (hcoh : COH1 T) (d : Cons) (ρ : Role) (w : V) :
    ¬ (COMP T d ρ w → ∃ v, T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.REALIZES d v) ↔
    ((∃ p, CanonClass T d ρ w p) ∧ ¬ ∃ p, TraceAt T ρ w p ∧ CanonClass T d ρ w p) := by
  constructor
  · intro h
    have hc : COMP T d ρ w := by
      apply Classical.byContradiction
      intro hnc; exact h (fun hc => (hnc hc).elim)
    refine ⟨hc, ?_⟩
    rintro ⟨p, ⟨v, hv, hpv⟩, _, hκ, hr⟩
    subst hpv
    exact h (fun _ => ⟨v, hv, hκ, hr⟩)
  · rintro ⟨hne, hint⟩ h
    obtain ⟨v, hv, hK, hr⟩ := h hne
    exact hint ⟨trace T ρ v, ⟨v, hv, rfl⟩, hcoh ρ v, hK, hr⟩

end Debt

/-! ## §7 Separation models -/

section Models

/-- Base 𝒯_E data shared by the models: K constant {a} = 0, e constant {b} = 1
(varied where a model needs it), GENUINE at w₀. -/
abbrev C2 := Fin 2

/-- S1 (Proposition 6.1 (a)): the M_G-translate extended by one live defeater
d₀ at w₀; COH = traces ∪ {⟨K(ρ)_{w₀}, {d₀}⟩}; REALIZES empty. -/
def S1 (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 1
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False
  DEFEATER := fun _ _ _ w => w = 0
  REALIZES := fun _ _ => False
  COH := fun p => p = ⟨0, fun _ => False⟩ ∨ (p.κ = 0 ∧ p.r ())

/-- Proposition 6.1 (a) via S1: COH1, G1, G2, G3 and GENUINE(q, ρ, w₀) hold;
the consequent fails, and AD fails — at exactly the coherent-but-inadmissible
point ⟨K(ρ)_{w₀}, {d₀}⟩. -/
theorem prop_6_1a (Acc : Fin 2 → Fin 2 → Prop) :
    let T := S1 Acc
    COH1 T ∧ G1 T ∧ G2 T ∧ G3 T ∧ T.GENUINE () () 0 ∧
    ¬ Open T.toTE () () 0 ∧ COMP T () () 0 ∧ ¬ AD T := by
  intro T
  have hcomp : COMP T () () 0 := ⟨⟨0, fun _ => True⟩, Or.inr ⟨rfl, trivial⟩, rfl, trivial⟩
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, hcomp, ?_⟩
  · intro ρ v; exact Or.inl rfl
  · intro q ρ w hg; exact ⟨(), hg⟩
  · intro d q ρ w hd
    have hw : w = 0 := hd
    subst hw
    exact hcomp
  · intro d q ρ w v _ _ _ hr; exact hr.elim
  · rintro ⟨v, _, _, hne⟩; exact hne rfl
  · intro ad
    obtain ⟨v, _, _, hr⟩ := ad () () 0 hcomp
    exact hr

/-- Proposition 6.1 (b): every axiomatic subtheory over the printed list
{COH1, G1, G2, G3, AD} omitting AD is satisfied by S1 while the clause fails. -/
def EntryList (T : TD V P Role Pos Cons) : Fin 5 → Prop
  | 0 => COH1 T | 1 => G1 T | 2 => G2 T | 3 => G3 T | 4 => AD T

theorem prop_6_1b (Acc : Fin 2 → Fin 2 → Prop) (sel : Fin 5 → Bool) (h5 : sel 4 = false) :
    (∀ i, sel i = true → EntryList (S1 Acc) i) ∧ ¬ Open (S1 Acc).toTE () () 0 := by
  obtain ⟨c, g1, g2, g3, _, hopen, _, _⟩ := prop_6_1a Acc
  refine ⟨?_, hopen⟩
  intro i hi
  match i with
  | 0 => exact c
  | 1 => exact g1
  | 2 => exact g2
  | 3 => exact g3
  | 4 => rw [h5] at hi; exact absurd hi (by decide)

/-- The 𝒯_E-reduct of S1 satisfies E1–E4 (CONFERS empty; the justifier at w₀
is genuine), so S1 is a model of 𝒯_E − E5 and Proposition 6.1 (b) speaks to
adjunctions to that theory. N1–N2 are frame conditions on the parameter Acc. -/
theorem S1_reduct_TE (Acc : Fin 2 → Fin 2 → Prop) :
    E1 (S1 Acc).toTE ∧ E2 (S1 Acc).toTE ∧ E3 (S1 Acc).toTE ∧ E4 (S1 Acc).toTE := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w Γ hc; obtain ⟨_, h⟩ := confersPlus_src hc; exact h
  · rintro ρ w ⟨hE, _⟩; exact ⟨(), hE⟩
  · intro q ρ w hj; exact ⟨hj, no_chain_of_no_edge (fun _ h => h) _⟩
  · intro q ρ w hj; exact hj

/-- Proposition 6.1 (b), packaged: the 𝒯_E-reduct of S1 satisfies E1–E4 for
every Acc — so that whenever Acc satisfies N1–N2, S1 is a model of 𝒯_E − E5 —
S1 satisfies every AD-free subtheory over the printed list, and the
availability clause fails. No frame condition is assumed in the statement. -/
theorem prop_6_1b_full (Acc : Fin 2 → Fin 2 → Prop) (sel : Fin 5 → Bool) (h5 : sel 4 = false) :
    (E1 (S1 Acc).toTE ∧ E2 (S1 Acc).toTE ∧ E3 (S1 Acc).toTE ∧ E4 (S1 Acc).toTE) ∧
    (∀ i, sel i = true → EntryList (S1 Acc) i) ∧ ¬ Open (S1 Acc).toTE () () 0 :=
  ⟨S1_reduct_TE Acc, prop_6_1b Acc sel h5⟩

/-- Theorem 6.3, model-theoretic content: the structure of Proposition 6.1
admits no sound total realization relation at (ρ, w₀). -/
theorem no_sound_total_in_S1 (Acc : Fin 2 → Fin 2 → Prop) :
    ¬ ∃ R, SoundRel (S1 Acc) R () 0 ∧ TotalRel (S1 Acc) R () 0 := by
  intro h
  have := (prop_6_2_i_ii (S1 Acc) () 0).2 h
  obtain ⟨_, _, _, _, _, _, hcomp, _⟩ := prop_6_1a Acc
  obtain ⟨v, _, _, hr⟩ := this () hcomp
  exact hr

/-- S2 (the riders convicted): K(ρ) shifts at the sole realizing configuration
w₁ ({a} at w₀, {b} at w₁); e(q) held constant. G1, G2, G3 and COH1 hold, the
anchor-free AD holds (the realization is credited), the consequent fails —
and AD as printed fails, its K-rider refusing the shifted realization. -/
def Ksh : Fin 2 → Fin 3 := fun w => if w = 0 then 0 else 1
theorem Ksh_01 : Ksh 1 ≠ Ksh 0 := by decide

def S2 (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit Unit where
  Acc := Acc
  K := fun _ => Ksh
  e := fun _ _ => 2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False
  DEFEATER := fun _ _ _ w => w = 0
  REALIZES := fun _ v => v = 1
  COH := fun p => (∃ v, p = ⟨Ksh v, fun _ => v = 1⟩) ∨ (p.κ = Ksh 0 ∧ p.r ())

theorem S2_sep (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) (h11 : Acc 1 1) :
    let T := S2 Acc
    COH1 T ∧ G1 T ∧ G2 T ∧ G3 T ∧ AD_anchorfree T ∧ T.GENUINE () () 0 ∧
    ¬ Open T.toTE () () 0 ∧ ¬ AD T := by
  intro T
  have hcomp : COMP T () () 0 := ⟨⟨Ksh 0, fun _ => True⟩, Or.inr ⟨rfl, trivial⟩, rfl, trivial⟩
  refine ⟨fun ρ v => Or.inl ⟨v, rfl⟩, fun q ρ w hg => ⟨(), hg⟩, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro d q ρ w hd
    have hw : w = 0 := hd
    subst hw
    exact hcomp
  · -- G3 vacuous: the only realization is at w₁, where K has shifted
    intro d q ρ w v hd _ hK hr
    have hw : w = 0 := hd
    have hv : v = 1 := hr
    subst hw; subst hv
    exact absurd hK Ksh_01
  · -- anchor-free AD: w₁ realizes d and is accessible from either configuration
    intro d ρ w _
    have hw2 : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
    rcases hw2 w with hw | hw <;> subst hw
    · exact ⟨1, h01, rfl⟩
    · exact ⟨1, h11, rfl⟩
  · rintro ⟨v, _, _, hne⟩; exact hne rfl
  · intro ad
    obtain ⟨v, _, hK, hr⟩ := ad () () 0 hcomp
    have hv : v = 1 := hr
    subst hv
    exact Ksh_01 hK

/-- §9: G3 is strictly weaker than C4. The exhibit is S2: DEFEATER at w₀,
REALIZES at w₁ with K shifted and e(q) constant — G3 holds (vacuously, its
K-rider unmet), rider-free C4 fails. -/
theorem G3_not_C4 (Acc : Fin 2 → Fin 2 → Prop) : G3 (S2 Acc) ∧ ¬ C4' (S2 Acc) := by
  refine ⟨?_, ?_⟩
  · intro d q ρ w v hd _ hK hr
    have hw : w = 0 := hd
    have hv : v = 1 := hr
    subst hw; subst hv
    exact absurd hK Ksh_01
  · intro c4
    exact c4 () () () 0 1 rfl rfl rfl

/-- S3 (the sorting trap): the sole d₀-realizing coherent profile carries
κ = 1 ≠ K(ρ)_{w₀} = 0. Sorted COMP fails; an unsorted compatibility — some
coherent profile realizing d₀, commitment-coordinate unconstrained — holds. -/
def S3 (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False
  DEFEATER := fun _ _ _ _ => False
  REALIZES := fun _ _ => False
  COH := fun p => (p.κ = 0 ∧ ¬ p.r ()) ∨ (p.κ = 1 ∧ p.r ())

theorem S3_sorting_trap (Acc : Fin 2 → Fin 2 → Prop) :
    ¬ COMP (S3 Acc) () () 0 ∧ (∃ p, (S3 Acc).COH p ∧ p.r ()) ∧ COH1 (S3 Acc) := by
  refine ⟨?_, ⟨⟨1, fun _ => True⟩, Or.inr ⟨rfl, trivial⟩, trivial⟩, fun _ _ => Or.inl ⟨rfl, id⟩⟩
  rintro ⟨p, hc | hc, hκ, hr⟩
  · exact hc.2 hr
  · have : (1 : Fin 3) = 0 := hc.1.symm.trans hκ
    exact absurd this (by decide)

/-- S4 (COH1 substantive): the admissible trace at w₀, ⟨K(ρ)_{w₀}, ∅⟩, falls
outside COH (which admits only d₀-realizing profiles), while G1, G2, G3 and
AD hold. -/
def S4 (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ w => if w = 0 then 1 else 2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False
  DEFEATER := fun _ _ _ w => w = 0
  REALIZES := fun _ v => v = 1
  COH := fun p => p.κ = 0 ∧ p.r ()      -- the trace at w₀, ⟨0, ∅⟩, is disowned; the trace at w₁ is admitted

def eS4 : Fin 2 → Fin 3 := fun w => if w = 0 then 1 else 2
theorem eS4_10 : eS4 1 ≠ eS4 0 := by decide

theorem S4_sep (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) (h11 : Acc 1 1) :
    let T := S4 Acc
    G1 T ∧ G2 T ∧ G3 T ∧ AD T ∧ ¬ COH1 T := by
  intro T
  refine ⟨fun q ρ w hg => ⟨(), hg⟩, ?_, ?_, ?_, ?_⟩
  · intro d q ρ w hd
    exact ⟨⟨0, fun _ => True⟩, ⟨rfl, trivial⟩, rfl, trivial⟩
  · intro d q ρ w v hd _ _ hr
    have hw : w = 0 := hd
    have hv : v = 1 := hr
    subst hw; subst hv
    exact eS4_10
  · intro d ρ w _
    -- K is constant, and w₁ realizes d: accessible from w₀ by Acc(w₀,w₁), from w₁ by Acc(w₁,w₁)
    have hw2 : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
    rcases hw2 w with hw | hw <;> subst hw
    · exact ⟨1, h01, rfl, rfl⟩
    · exact ⟨1, h11, rfl, rfl⟩
  · intro hcoh
    have h : (0 : Fin 2) = 1 := (hcoh () 0).2
    exact absurd h (by decide)

/-! ### S5 (per-entry independence): the three remaining entries -/

/-- ¬G1: GENUINE at w₀ with no defeater; COH = traces, REALIZES empty. -/
def S5_G1 (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 1
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False
  DEFEATER := fun _ _ _ _ => False
  REALIZES := fun _ _ => False
  COH := fun p => p = ⟨0, fun _ => False⟩

theorem S5_G1_sep (Acc : Fin 2 → Fin 2 → Prop) :
    let T := S5_G1 Acc
    COH1 T ∧ G2 T ∧ G3 T ∧ AD T ∧ ¬ G1 T := by
  intro T
  refine ⟨fun _ _ => rfl, fun _ _ _ _ h => h.elim, fun _ _ _ _ _ h => h.elim, ?_, ?_⟩
  · rintro d ρ w ⟨p, hp, _, hr⟩
    subst hp
    exact hr.elim
  · intro g1
    obtain ⟨_, h⟩ := g1 () () 0 rfl
    exact h

/-- ¬G2: a defeater at w₀ with no coherent realization; COH = traces, REALIZES empty. -/
def S5_G2 (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit Unit :=
  { S5_G1 Acc with DEFEATER := fun _ _ _ w => w = 0 }

theorem S5_G2_sep (Acc : Fin 2 → Fin 2 → Prop) :
    let T := S5_G2 Acc
    COH1 T ∧ G1 T ∧ G3 T ∧ AD T ∧ ¬ G2 T := by
  intro T
  refine ⟨fun _ _ => rfl, fun q ρ w hg => ⟨(), hg⟩, fun _ _ _ _ _ _ _ _ h => h.elim, ?_, ?_⟩
  · rintro d ρ w ⟨p, hp, _, hr⟩
    subst hp
    exact hr.elim
  · intro g2
    obtain ⟨p, hp, _, hr⟩ := g2 () () () 0 rfl
    subst hp
    exact hr

/-- ¬G3: a defeater at w₀ realized at w₁ with K fixed and the verdict unturned. -/
def S5_G3 (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 1
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False
  DEFEATER := fun _ _ _ w => w = 0
  REALIZES := fun _ v => v = 1
  COH := fun p => ∃ v : Fin 2, p = ⟨0, fun _ => v = 1⟩

theorem S5_G3_sep (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) (h11 : Acc 1 1) :
    let T := S5_G3 Acc
    COH1 T ∧ G1 T ∧ G2 T ∧ AD T ∧ ¬ G3 T := by
  intro T
  refine ⟨fun _ v => ⟨v, rfl⟩, fun q ρ w hg => ⟨(), hg⟩, ?_, ?_, ?_⟩
  · intro d q ρ w _
    exact ⟨⟨0, fun _ => (1 : Fin 2) = 1⟩, ⟨1, rfl⟩, rfl, rfl⟩
  · intro d ρ w _
    have hw2 : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
    rcases hw2 w with hw | hw <;> subst hw
    · exact ⟨1, h01, rfl, rfl⟩
    · exact ⟨1, h11, rfl, rfl⟩
  · intro g3
    exact g3 () () () 0 1 rfl h01 rfl rfl rfl

/-- S5 (Per-entry independence), assembled: for each of COH1, G1, G2, G3, AD a
model of the other four violating it (COH1 ↦ S4, AD ↦ S1). -/
theorem S5_independence (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) (h11 : Acc 1 1) :
    (G1 (S4 Acc) ∧ G2 (S4 Acc) ∧ G3 (S4 Acc) ∧ AD (S4 Acc) ∧ ¬ COH1 (S4 Acc)) ∧
    (COH1 (S5_G1 Acc) ∧ G2 (S5_G1 Acc) ∧ G3 (S5_G1 Acc) ∧ AD (S5_G1 Acc) ∧ ¬ G1 (S5_G1 Acc)) ∧
    (COH1 (S5_G2 Acc) ∧ G1 (S5_G2 Acc) ∧ G3 (S5_G2 Acc) ∧ AD (S5_G2 Acc) ∧ ¬ G2 (S5_G2 Acc)) ∧
    (COH1 (S5_G3 Acc) ∧ G1 (S5_G3 Acc) ∧ G2 (S5_G3 Acc) ∧ AD (S5_G3 Acc) ∧ ¬ G3 (S5_G3 Acc)) ∧
    (COH1 (S1 Acc) ∧ G1 (S1 Acc) ∧ G2 (S1 Acc) ∧ G3 (S1 Acc) ∧ ¬ AD (S1 Acc)) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := S4_sep Acc h01 h11
  obtain ⟨b1, b2, b3, b4, b5⟩ := S5_G1_sep Acc
  obtain ⟨c1, c2, c3, c4, c5⟩ := S5_G2_sep Acc
  obtain ⟨d1, d2, d3, d4, d5⟩ := S5_G3_sep Acc h01 h11
  obtain ⟨e1, e2, e3, e4, _, _, _, e5⟩ := prop_6_1a Acc
  exact ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5⟩, ⟨c1, c2, c3, c4, c5⟩,
         ⟨d1, d2, d3, d4, d5⟩, ⟨e1, e2, e3, e4, e5⟩⟩

/-! ### The two-realization exhibit (Proposition 6.2's second rider, Proposition 8.1) -/

/-- Two considerations d₀, d₁, both realized at w₁ under fixed K; COH = traces ∪
{⟨K, {d₀}⟩}. 𝒞_{d₀,ρ,w₀} holds two coherent realizations of d₀ — the trace
⟨K, {d₀, d₁}⟩ and the non-trace ⟨K, {d₀}⟩ — so AD and CC hold (the class as a
whole meets the trace) while per-profile representation fails. -/
def TwoReal (Acc : Fin 2 → Fin 2 → Prop) : TD (Fin 2) (Fin 3) Unit Unit (Fin 2) where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 1
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False
  DEFEATER := fun _ _ _ w => w = 0
  REALIZES := fun _ v => v = 1
  COH := fun p => (∃ v : Fin 2, p = ⟨0, fun _ => v = 1⟩) ∨ p = ⟨0, fun d => d = 0⟩

theorem two_realization_exhibit (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    let T := TwoReal Acc
    COH1 T ∧ ADat T () 0 ∧ CC T () 0 ∧
    ∃ p, CanonClass T 0 () 0 p ∧ ¬ TraceAt T () 0 p := by
  intro T
  have hcoh : COH1 T := fun _ v => Or.inl ⟨v, rfl⟩
  have had : ADat T () 0 := fun d _ => ⟨1, h01, rfl, rfl⟩
  refine ⟨hcoh, had, (prop_6_2_i_iii T hcoh () 0).1 had, ⟨0, fun d => d = 0⟩, ⟨Or.inr rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨v, _, hpv⟩
  -- the non-trace profile ⟨0, {d₀}⟩ is no trace: traces realize d₀ and d₁ together
  have h := congrArg Profile.r hpv
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [trace] at h0 h1
  -- h0 : v = 1 ; h1 : ¬ v = 1
  exact h1 h0

end Models

end Defeat
