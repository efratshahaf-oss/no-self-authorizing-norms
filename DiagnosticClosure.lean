/-!
# No Self-Authorizing Norms: The Diagnostic Closure Theorem (v154)
## Appendix A, core — a Lean 4 formalization

Faithfulness conventions (the only part a human reader has to audit):

* `W`  — configurations (§A.1).   `R : W → W → Prop` — accessibility.
  Reflexivity and transitivity (Axioms 1–2) are NOT built into the signature;
  they are taken as explicit hypotheses exactly where the paper uses them,
  so each theorem below shows which frame axiom it consumes.
* `S`  — sort of roles (§A.2).     `V` — sort of verdicts.
* `P`  — stands for 𝒫(D). The core definitions formalized in this file
  (A.1–A.4, E.1b–E.1d) use 𝒫(D) only through equality/inequality of
  extensions, so 𝒫(D) is abstracted as an arbitrary type `P`; the results
  proved for every `P` hold in particular for `P := D → Prop`. Appendix A
  also defines a pointwise complement (§A.2), used later in the appendix;
  that structure is not needed by anything proved here and is not modelled.
  World-indexed extensions ℰ = 𝒫(D)^W are `W → P`.
* `W` is not required to be non-empty (§A.1 requires it). Every pointed
  result below takes a `w : W` as argument, and the universal results are
  vacuously true on an empty `W`, so the relaxation adds no strength.
* `C A : S → W → P` — commitment and authority functions.
* `F : S → S → P → P` — the architectural function F_{S,S'} of the
  Remark "Signature extension for FUNFIX" (a primitive of the model, fixed
  once, never world-indexed and never existentially quantified).
* `PERTAINS : V → S → Prop` carries no configuration index (§A.3).
* `JUDGMENT` is primitive; Definition A.4 is a hypothesis `ExplicationA4`,
  not a definition, so that Theorem D.1 can vary it.

Core Lean 4 only (no Mathlib). Classical logic is used, as in the paper's
"many-sorted classical metalanguage".
-/

namespace DiagnosticClosure



/-- The signature of Appendix A, §A.1–A.3, plus F of Definition E.1b. -/
structure Sig (W S V P : Type) where
  R        : W → W → Prop
  C        : S → W → P
  A        : S → W → P
  F        : S → S → P → P
  PERTAINS : V → S → Prop
  VERDICT  : V → S → W → Prop
  AIMNORM  : V → Prop
  JUDGMENT : V → S → W → Prop

variable {W S V P : Type}

/-- Axiom 1. -/
def Reflexive (M : Sig W S V P) : Prop := ∀ w, M.R w w
/-- Axiom 2. -/
def Transitive (M : Sig W S V P) : Prop := ∀ w v u, M.R w v → M.R v u → M.R w u

section Definitions
variable (M : Sig W S V P)

/-- Definition A.1 (Determination), anchored at `w`. -/
def DET (Γ α : W → P) (w : W) : Prop :=
  ∀ v, M.R w v → Γ w = Γ v → α w = α v

/-- Definition A.2 (Fixing). -/
def FIX (s : S) (w : W) : Prop := ∀ s', DET M (M.C s) (M.A s') w

/-- Definition A.2′ (Self-Authorization). -/
def SELFAUTH (s : S) (w : W) : Prop := DET M (M.C s) (M.A s) w

/-- Definition A.2″ (Verdict-Relative Fixation). -/
def RFIX (x : V) (s : S) (w : W) : Prop :=
  ∀ s', (s' ≠ s ∧ M.PERTAINS x s') → DET M (M.C s) (M.A s') w

/-- Definition A.3 (Normative Error). -/
def NORMERR (x : V) (s : S) (w : W) : Prop :=
  ∃ s', s' ≠ s ∧ M.PERTAINS x s' ∧
    ∃ v, M.R w v ∧ M.C s w = M.C s v ∧ M.A s' w ≠ M.A s' v

/-- Definition (POSS), §A.4. -/
def POSS (w : W) (φ : W → Prop) : Prop := ∃ v, M.R w v ∧ φ v

/-- Definition A.4 (explication condition on JUDGMENT), anchored form. -/
def ExplicationA4 : Prop :=
  ∀ x s w, M.JUDGMENT x s w → (M.VERDICT x s w ∧ M.AIMNORM x ∧ NORMERR M x s w)

/-- The weak alternative to clause (iii) discussed in §D. -/
def ExplicationWeak : Prop :=
  ∀ x s w, M.JUDGMENT x s w →
    (M.VERDICT x s w ∧ M.AIMNORM x ∧ POSS M w (fun v => NORMERR M x s v))

/-- Definition E.1b (Functional Authority-Fixation). -/
def FUNFIX (s s' : S) (w : W) : Prop :=
  ∀ u, M.R w u → M.A s' u = M.F s s' (M.C s u)

/-- Definition E.1c (Authority Constancy). -/
def CONST (s' : S) (w : W) : Prop :=
  ∀ u, M.R w u → M.A s' u = M.A s' w

/-- Definition E.1d (Diagnostic Fixation). -/
def DFIX (x : V) (s : S) (w : W) : Prop :=
  ∀ s', (s' ≠ s ∧ M.PERTAINS x s') → (FUNFIX M s s' w ∨ CONST M s' w)

end Definitions

/-! ## Appendix A, §B–C: the analytic core -/

section Core
variable (M : Sig W S V P)

/-- Lemma A.3.1 (Equivalence). -/
theorem lemma_A_3_1 (x : V) (s : S) (w : W) :
    NORMERR M x s w ↔
      ∃ s', s' ≠ s ∧ M.PERTAINS x s' ∧ ¬ DET M (M.C s) (M.A s') w := by
  constructor
  · rintro ⟨s', hne, hp, v, hR, hC, hA⟩
    exact ⟨s', hne, hp, fun h => hA (h v hR hC)⟩
  · rintro ⟨s', hne, hp, hnd⟩
    refine ⟨s', hne, hp, ?_⟩
    apply Classical.byContradiction
    intro hcon
    apply hnd
    intro v hR hC
    apply Classical.byContradiction
    intro hA
    exact hcon ⟨v, hR, hC, hA⟩

/-- Definition A.3, stated equivalence: NORMERR ⟺ ¬RFIX. -/
theorem normerr_iff_not_rfix (x : V) (s : S) (w : W) :
    NORMERR M x s w ↔ ¬ RFIX M x s w := by
  rw [lemma_A_3_1]
  constructor
  · rintro ⟨s', hne, hp, hnd⟩ hr
    exact hnd (hr s' ⟨hne, hp⟩)
  · intro hnr
    apply Classical.byContradiction
    intro hno
    apply hnr
    intro s' ⟨hne, hp⟩
    apply Classical.byContradiction
    intro hnd
    exact hno ⟨s', hne, hp, hnd⟩

/-- Remark after A.2″: FIX(S,w) → RFIX(x,S,w) (S' ranges over all roles in FIX). -/
theorem fix_imp_rfix (x : V) (s : S) (w : W) : FIX M s w → RFIX M x s w :=
  fun h s' _ => h s'

/-- Remark after A.2″: FIX(S,w) → SELF-AUTH(S,w). -/
theorem fix_imp_selfauth (s : S) (w : W) : FIX M s w → SELFAUTH M s w :=
  fun h => h s

/-- Consequence (TR) / Lemma TR.1: NORMERR(x,S,w) → ¬FIX(S,w). -/
theorem TR (x : V) (s : S) (w : W) : NORMERR M x s w → ¬ FIX M s w := by
  intro h hf
  exact (normerr_iff_not_rfix M x s w).1 h (fix_imp_rfix M x s w hf)

/-- Proposition A.2.1 (Diachronic Closure). Uses Axiom 1 (reflexivity) only. -/
theorem prop_A_2_1 (hrefl : Reflexive M) (s₁ s₂ : S) (w : W) (f : P → P)
    (hf : ∀ v, M.R w v → M.A s₂ v = f (M.C s₁ v)) :
    DET M (M.C s₁) (M.A s₂) w ∧
    ∀ x, ¬ (s₂ ≠ s₁ ∧ M.PERTAINS x s₂ ∧
            ∃ v, M.R w v ∧ M.C s₁ w = M.C s₁ v ∧ M.A s₂ w ≠ M.A s₂ v) := by
  have hdet : DET M (M.C s₁) (M.A s₂) w := by
    intro v hR hC
    rw [hf w (hrefl w), hf v hR, hC]
  refine ⟨hdet, ?_⟩
  rintro x ⟨_, _, v, hR, hC, hA⟩
  exact hA (hdet v hR hC)

end Core

/-! ## Appendix A, §E: explication lemma, pertaining witness, sole-supplier closure -/

section Explication
variable (M : Sig W S V P)

/-- Lemma E.1 (Explication Lemma), first half. No frame condition. -/
theorem lemma_E_1a (hA4 : ExplicationA4 M) (x : V) (s : S) (w : W) :
    M.JUDGMENT x s w → ¬ RFIX M x s w :=
  fun hj => (normerr_iff_not_rfix M x s w).1 (hA4 x s w hj).2.2

/-- Lemma E.1, second half: ¬RFIX(x,S,w) → ¬FIX(S,w). -/
theorem lemma_E_1b (x : V) (s : S) (w : W) : ¬ RFIX M x s w → ¬ FIX M s w :=
  fun hnr hf => hnr (fix_imp_rfix M x s w hf)

/-- Corollary E.1a (Pertaining Witness). -/
theorem cor_E_1a (hA4 : ExplicationA4 M) (x : V) (s : S) (w : W) :
    M.JUDGMENT x s w →
      ∃ s', s' ≠ s ∧ M.PERTAINS x s' ∧ ¬ DET M (M.C s) (M.A s') w :=
  fun hj => (lemma_A_3_1 M x s w).1 (hA4 x s w hj).2.2

/-- Corollary E.1a′ (Sole-Supplier Closure): if no role other than S pertains
to x, then ¬NORMERR at every configuration, hence ¬JUDGMENT. -/
theorem cor_E_1a' (hA4 : ExplicationA4 M) (x : V) (s : S)
    (hsole : ∀ s', M.PERTAINS x s' → s' = s) :
    (∀ w, ¬ NORMERR M x s w) ∧ (∀ w, ¬ M.JUDGMENT x s w) := by
  have hne : ∀ w, ¬ NORMERR M x s w := by
    rintro w ⟨s', hne, hp, _⟩
    exact hne (hsole s' hp)
  exact ⟨hne, fun w hj => hne w (hA4 x s w hj).2.2⟩

end Explication

/-! ## Appendix A, §D: strength of clause (iii) -/

section Strength
variable (M : Sig W S V P)

/-- Proposition D.2 (Commitment-Constancy Collapse). Uses Axioms 1 and 2. -/
theorem prop_D_2 (hrefl : Reflexive M) (htrans : Transitive M)
    (x : V) (s : S) (w : W)
    (hconst : ∀ v, M.R w v → M.C s v = M.C s w) :
    POSS M w (fun v => NORMERR M x s v) ↔ NORMERR M x s w := by
  constructor
  · rintro ⟨v, hwv, s', hne, hp, z, hvz, hCvz, hAvz⟩
    have hwz : M.R w z := htrans w v z hwv hvz
    refine ⟨s', hne, hp, ?_⟩
    by_cases hAwv : M.A s' w = M.A s' v
    · -- then A(S')w = A(S')v ≠ A(S')z, so z witnesses
      exact ⟨z, hwz, (hconst z hwz).symm, fun h => hAvz (hAwv.symm.trans h)⟩
    · exact ⟨v, hwv, (hconst v hwv).symm, hAwv⟩
  · intro h
    exact ⟨w, hrefl w, h⟩

end Strength

/-! ## Appendix A, §E: the Diagnostic Closure Theorem -/

section Closure
variable (M : Sig W S V P)

/-- Lemma E.1e(b) (Anchored Diagnostic Closure). Uses Axiom 1 only. -/
theorem lemma_E_1e_b (hrefl : Reflexive M) (x : V) (s : S) (w : W) :
    DFIX M x s w → ¬ NORMERR M x s w := by
  rintro hd ⟨s', hne, hp, z, hwz, hC, hA⟩
  rcases hd s' ⟨hne, hp⟩ with hfun | hcon
  · apply hA
    rw [hfun w (hrefl w), hfun z hwz, hC]
  · exact hA (hcon z hwz).symm

/-- Lemma E.1e(a) (Heredity of Diagnostic Fixation). Uses Axiom 2 only. -/
theorem lemma_E_1e_a (htrans : Transitive M) (x : V) (s : S) (w v : W)
    (hwv : M.R w v) : DFIX M x s w → DFIX M x s v := by
  intro hd s' hs'
  rcases hd s' hs' with hfun | hcon
  · exact Or.inl (fun u hvu => hfun u (htrans w v u hwv hvu))
  · refine Or.inr (fun u hvu => ?_)
    rw [hcon u (htrans w v u hwv hvu), hcon v hwv]

/-- Theorem E.1e (Diagnostic Closure Theorem), direct proof.
Uses Axiom 2 (transitivity) only — reflexivity is not consumed,
exactly as the Remark "Two proof routes" claims. -/
theorem thm_E_1e (htrans : Transitive M) (x : V) (s : S) (w : W) :
    DFIX M x s w → ¬ POSS M w (fun v => NORMERR M x s v) := by
  rintro hd ⟨v, hwv, s', hne, hp, z, hvz, hC, hA⟩
  have hwz : M.R w z := htrans w v z hwv hvz
  rcases hd s' ⟨hne, hp⟩ with hfun | hcon
  · apply hA
    rw [hfun v hwv, hfun z hwz, hC]
  · apply hA
    rw [hcon v hwv, hcon z hwz]

/-- Theorem E.1e, equivalent ∀-form: DFIX(x,S,w) → ∀ v ∈ R[w], ¬NORMERR(x,S,v). -/
theorem thm_E_1e' (htrans : Transitive M) (x : V) (s : S) (w : W) :
    DFIX M x s w → ∀ v, M.R w v → ¬ NORMERR M x s v :=
  fun hd v hwv hn => thm_E_1e M htrans x s w hd ⟨v, hwv, hn⟩

/-- Corollary E.1f: with reflexivity the anchored instance is a special case. -/
theorem cor_E_1f (hrefl : Reflexive M) (htrans : Transitive M)
    (x : V) (s : S) (w : W) :
    DFIX M x s w → ¬ POSS M w (fun v => NORMERR M x s v) ∧ ¬ NORMERR M x s w :=
  fun hd => ⟨thm_E_1e M htrans x s w hd,
             thm_E_1e' M htrans x s w hd w (hrefl w)⟩

end Closure

/-! ## Finite countermodels and consistency (Appendix A, §C, §D, §F, §G)

The paper's closed-world convention: sorts comprise exactly the named
elements; unspecified extensions are constant; unlisted instances of
VERDICT / AIMNORM / PERTAINS are false; distinct names denote distinct
elements. 𝒫(D)-values are represented by elements of `Fin n`; distinct
numerals stand for distinct extensions ({a} ≠ {b}, {α} ≠ {β} ≠ {γ}).
All claims are discharged by `decide` — exhaustive evaluation, checked by
the Lean kernel.
-/

section Models

/-- Role names: 0 = S, 1 = S′. Verdict name: 0 = x. -/
abbrev Role := Fin 2
abbrev Verd := Fin 1

/-- The 2-world reflexive-transitive frame w₀ → w₁ used by C.2 and F.1. -/
def R2 : Fin 2 → Fin 2 → Prop := fun w v => w = v ∨ (w = 0 ∧ v = 1)

instance : DecidableRel R2 := fun w v => inferInstanceAs (Decidable (w = v ∨ (w = 0 ∧ v = 1)))

/-- Proposition C.2's model: C(S) constant, A(S) constant, A(S′) varies,
x pertains only to S. -/
def M_C2 : Sig (Fin 2) Role Verd (Fin 3) where
  R := R2
  C := fun _ _ => 0                       -- C(S) = C(S′) = {a}, constant
  A := fun s w => if s = 1 then (if w = 0 then 1 else 2) else 0
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 0            -- only S pertains
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ _ _ => False

instance (w v) : Decidable (M_C2.R w v) := inferInstanceAs (Decidable (R2 w v))
instance (x s) : Decidable (M_C2.PERTAINS x s) := inferInstanceAs (Decidable (s = 0))

/-- Proposition C.2 (Converse Failure): ¬FIX(S, w₀) but ¬NORMERR(x, S, w₀).
Discharged by exhaustive evaluation (`decide`). -/
theorem prop_C_2 : ¬ FIX M_C2 0 0 ∧ ¬ NORMERR M_C2 0 0 0 := by
  unfold FIX DET NORMERR; decide

/-- Theorem F.1's model M₀: C(S) constant, A(S′) varies, x pertains to S′,
JUDGMENT(x, S, w₀) holds. -/
def M_F1 : Sig (Fin 2) Role Verd (Fin 3) where
  R := R2
  C := fun _ _ => 0
  A := fun s w => if s = 1 then (if w = 0 then 1 else 2) else 0
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ s w => s = 0 ∧ w = 0

instance (w v) : Decidable (M_F1.R w v) := inferInstanceAs (Decidable (R2 w v))
instance (x s) : Decidable (M_F1.PERTAINS x s) := inferInstanceAs (Decidable (s = 1))

/-- Theorem F.1 (Consistency): Definition A.4 is satisfied in M₀ with a
nonempty JUDGMENT extension; NORMERR and ¬FIX hold at w₀. -/
theorem thm_F_1 :
    ExplicationA4 M_F1 ∧ M_F1.JUDGMENT 0 0 0 ∧
    NORMERR M_F1 0 0 0 ∧ ¬ FIX M_F1 0 0 := by
  have hn : NORMERR M_F1 0 0 0 := by unfold NORMERR; decide
  refine ⟨?_, ⟨rfl, rfl⟩, hn, TR M_F1 0 0 0 hn⟩
  intro x s w hj
  obtain ⟨hs, hw⟩ := hj
  subst hs; subst hw
  exact ⟨⟨rfl, rfl⟩, trivial, by
    rcases x with ⟨_, _⟩
    exact hn⟩

/-- Theorem D.1's model M⁻: W = {w, v, u} = {0,1,2}, R(w,v), R(w,u), R(v,u);
C(S)_w = {a}, C(S)_v = C(S)_u = {b}; A(S′) = {α},{β},{γ} pairwise distinct. -/
def R3 : Fin 3 → Fin 3 → Prop := fun w v => w = v ∨ w.val < v.val
instance : DecidableRel R3 := fun w v => inferInstanceAs (Decidable (w = v ∨ w.val < v.val))

def M_Dminus : Sig (Fin 3) Role Verd (Fin 5) where
  R := R3
  C := fun s w => if s = 0 then (if w = 0 then 0 else 1) else 0
  A := fun s w => if s = 1 then ⟨2 + w.val, by omega⟩ else 0   -- {α},{β},{γ} = 2,3,4
  F := fun _ _ p => p
  PERTAINS := fun _ s => s = 1
  VERDICT := fun _ s w => s = 0 ∧ w = 0
  AIMNORM := fun _ => True
  JUDGMENT := fun _ s w => s = 0 ∧ w = 0

instance (w v) : Decidable (M_Dminus.R w v) := inferInstanceAs (Decidable (R3 w v))
instance (x s) : Decidable (M_Dminus.PERTAINS x s) := inferInstanceAs (Decidable (s = 1))

theorem M_Dminus_frame : Reflexive M_Dminus ∧ Transitive M_Dminus := by
  constructor
  · intro w; exact Or.inl rfl
  · intro w v u h1 h2
    show w = u ∨ w.val < u.val
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (h1.trans h2)
    · exact Or.inr (h1 ▸ h2)
    · exact Or.inr (h2 ▸ h1)
    · exact Or.inr (Nat.lt_trans h1 h2)

/-- Theorem D.1 / Proposition G.1, the five verification steps on M⁻:
1. NORMERR(x,S,v); 2. ¬NORMERR(x,S,w); 3. POSS_w(NORMERR); 5. FIX(S,w);
and the two explication verdicts: the weak clause admits JUDGMENT(x,S,w),
the anchored clause does not. -/
theorem thm_D_1 :
    NORMERR M_Dminus 0 0 1 ∧
    ¬ NORMERR M_Dminus 0 0 0 ∧
    POSS M_Dminus 0 (fun v => NORMERR M_Dminus 0 0 v) ∧
    FIX M_Dminus 0 0 ∧
    ExplicationWeak M_Dminus ∧
    ¬ ExplicationA4 M_Dminus := by
  have h1 : NORMERR M_Dminus 0 0 1 := by unfold NORMERR; decide
  have h2 : ¬ NORMERR M_Dminus 0 0 0 := by unfold NORMERR; decide
  have h5 : FIX M_Dminus 0 0 := by unfold FIX DET; decide
  refine ⟨h1, h2, ⟨1, Or.inr (by decide), h1⟩, h5, ?_, ?_⟩
  · intro x s w ⟨hs, hw⟩
    subst hs; subst hw
    exact ⟨⟨rfl, rfl⟩, trivial, ⟨1, Or.inr (by decide), h1⟩⟩
  · intro hA4
    exact h2 (hA4 0 0 0 ⟨rfl, rfl⟩).2.2

end Models

end DiagnosticClosure
