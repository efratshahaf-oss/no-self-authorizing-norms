import DiagnosticClosure
/-!
# No Self-Authorizing Norms (v154) — Appendix F
## The Authority-First Grounding: the entitlement theory 𝒯_E in Lean 4

Faithfulness conventions:

* `V` — configurations, `Acc : V → V → Prop`. Axioms N1 (reflexive) and
  N2 (transitive) are explicit hypotheses, never built in; each theorem
  shows which it consumes (Theorem 4.1 consumes neither).
* `Role` — issuing roles ρ; `Pos` — assessment-positions q. Two Lean types,
  hence disjoint sorts, as §2 requires.
* `P` — stands for 𝒫(D), abstracted as in the Appendix A file; extensions
  ℰ = 𝒫(D)^V are `V → P`. `K : Role → V → P`, `e : Pos → V → P`.
* `CONFERS : (V → P) → (V → P) → V → Prop` takes extensions as relata (§2).
  `ConfersPlus T w Γ α` is CONFERS⁺_w(Γ, α): conferral through any finite
  chain of length ≥ 1, defined inductively.
* GENUINE → ASSESSES is "analytic for the predicate" (§2); it is recorded
  as the constraint `GA`, on a par with the postulates, so that its use can
  be tracked. Nothing below consumes it except S4-style classification.
* Postulate E1 is formalized as irreflexivity of CONFERS⁺ at each
  configuration (`E1`). The paper's printed form — no cycle Γ₁ → … → Γₙ → Γ₁
  over pairwise-distinct Γ₁…Γₙ, n ≥ 1 — is `E1_paper`; `E1 ↔ E1_paper` is
  proved (`E1_iff_E1_paper`), the converse by simple-cycle extraction.
  Theorem 4.1 does not use E1.
* The separation models (§5, §7) live on the two-configuration sort
  V = Fin 2 and are parametric in the accessibility relation: each is proved
  for every Acc on two configurations (with Acc(w₀, w₁) assumed where the
  model needs it), which covers the paper's S5 and KT/S4 frames and every
  other two-configuration frame; it is not a quantification over frames of
  arbitrary size.
* `P` in the separation models: `0` stands for {a}, `1` for {b},
  `2` for {a, b}; distinct numerals are distinct extensions.
* Axioms (as `#print axioms` reports them): Theorem 4.1, Corollary 4.1a,
  Observation 10.1 and the successor theorem use none. The general
  representation theorem uses `propext` and `Quot.sound` (the latter through
  `funext`, for equality of extensions); this is not a use of classical
  logic. The Refusal Pentad and simple-cycle extraction use
  `Classical.choice` (case analysis on undecided propositions).
-/

namespace Entitlement

structure TE (V P Role Pos : Type) where
  Acc       : V → V → Prop
  K         : Role → V → P
  e         : Pos → V → P
  ISSUES    : Role → V → Prop
  NSTAND    : Role → V → Prop
  ENT       : Role → V → Prop
  EFFECTIVE : Role → V → Prop
  ASSESSES  : Pos → Role → V → Prop
  GENUINE   : Pos → Role → V → Prop
  JUSTIFIES : Pos → Role → V → Prop
  CONFERS   : (V → P) → (V → P) → V → Prop

variable {V P Role Pos : Type}

/-- CONFERS⁺_w: conferral through a finite chain of length ≥ 1. -/
inductive ConfersPlus (T : TE V P Role Pos) (w : V) : (V → P) → (V → P) → Prop
  | base {Γ α} : T.CONFERS Γ α w → ConfersPlus T w Γ α
  | step {Γ β α} : T.CONFERS Γ β w → ConfersPlus T w β α → ConfersPlus T w Γ α

section Postulates
variable (T : TE V P Role Pos)

/-- Axiom N1. -/
def N1 : Prop := ∀ w, T.Acc w w
/-- Axiom N2. -/
def N2 : Prop := ∀ w v u, T.Acc w v → T.Acc v u → T.Acc w u
/-- GENUINE → ASSESSES, analytic for the predicate (§2). -/
def GA : Prop := ∀ q ρ w, T.GENUINE q ρ w → T.ASSESSES q ρ w

/-- Postulate E1 (No Self-Conferral), closure form: CONFERS⁺ is irreflexive
at every configuration. -/
def E1 : Prop := ∀ w Γ, ¬ ConfersPlus T w Γ Γ

/-- A chain Γ₀ → Γ₁ → … → Γₙ of CONFERS-steps at `w`, given as a list. -/
def Chain (w : V) : List (V → P) → Prop
  | [] => True
  | [_] => True
  | Γ :: Δ :: rest => T.CONFERS Γ Δ w ∧ Chain w (Δ :: rest)

/-- Postulate E1 as printed: for pairwise distinct Γ₁…Γₙ (n ≥ 1), no cycle
Γ₁ → … → Γₙ → Γ₁, i.e. no CONFERS-chain along the list Γ₁ :: … :: Γₙ :: [Γ₁]. -/
def E1_paper : Prop :=
  ∀ w (Γ : V → P) (rest : List (V → P)),
    (Γ :: rest).Nodup → ¬ Chain T w (Γ :: rest ++ [Γ])

/-- Postulate E2 (Entitlement Is Justified Standing). -/
def E2 : Prop := ∀ ρ w, T.ENT ρ w ∧ T.NSTAND ρ w → ∃ q, T.JUSTIFIES q ρ w
/-- Postulate E3 (Non-Bootstrapping), chain form. -/
def E3 : Prop := ∀ q ρ w, T.JUSTIFIES q ρ w →
  T.ASSESSES q ρ w ∧ ¬ ConfersPlus T w (T.K ρ) (T.e q)
/-- Postulate E4 (Only Assessment Justifies). -/
def E4 : Prop := ∀ q ρ w, T.JUSTIFIES q ρ w → T.GENUINE q ρ w
/-- The consequent of E5: verdict-openness under fixed commitments, anchored at w. -/
def Open (q : Pos) (ρ : Role) (w : V) : Prop :=
  ∃ v, T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ T.e q v ≠ T.e q w
/-- Postulate E5 (Authority-Corrigibility). -/
def E5 : Prop := ∀ q ρ w, T.GENUINE q ρ w → Open T q ρ w

/-- The conclusion of Theorem 4.1 for (ρ, w): a position with (i)–(iii). -/
def Concl (ρ : Role) (w : V) : Prop :=
  ∃ q, T.ASSESSES q ρ w ∧ ¬ ConfersPlus T w (T.K ρ) (T.e q) ∧ Open T q ρ w

end Postulates

/-! ## §3–§4 -/

section Theory
variable (T : TE V P Role Pos)

/-! ### E1: closure form ⟺ printed form -/

theorem chain_suffix {w : V} : ∀ (l₁ l₂ : List (V → P)), Chain T w (l₁ ++ l₂) → Chain T w l₂
  | [], _, h => h
  | [_], l₂, h => by
    cases l₂ with
    | nil => trivial
    | cons _ _ => exact h.2
  | _ :: _ :: l, l₂, h => chain_suffix (_ :: l) l₂ h.2

theorem chain_prefix {w : V} : ∀ (l : List (V → P)) (b : V → P) (l' : List (V → P)),
    Chain T w (l ++ b :: l') → Chain T w (l ++ [b])
  | [], _, _, _ => trivial
  | [_], _, _, h => ⟨h.1, trivial⟩
  | _ :: d :: l, b, l', h => ⟨h.1, chain_prefix (d :: l) b l' h.2⟩

/-- A CONFERS⁺-chain is a list chain. -/
theorem confersPlus_chain {w : V} {Γ α : V → P} (h : ConfersPlus T w Γ α) :
    ∃ l, Chain T w (Γ :: l ++ [α]) := by
  induction h with
  | base h => exact ⟨[], h, trivial⟩
  | step h _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨_ :: l, h, hl⟩

/-- A list chain is a CONFERS⁺-chain. -/
theorem chain_confersPlus {w : V} : ∀ (Γ : V → P) (l : List (V → P)) (α : V → P),
    Chain T w (Γ :: l ++ [α]) → ConfersPlus T w Γ α
  | _, [], _, h => ConfersPlus.base h.1
  | _, β :: l, α, h => ConfersPlus.step h.1 (chain_confersPlus β l α h.2)

/-- A list that is not Nodup contains a repeated element. -/
theorem not_nodup_split : ∀ (p : List (V → P)), ¬ p.Nodup →
    ∃ (xs : List (V → P)) (a : V → P) (ys zs : List (V → P)), p = xs ++ a :: ys ++ a :: zs
  | [], h => absurd List.nodup_nil h
  | a :: rest, h => by
    by_cases hmem : a ∈ rest
    · obtain ⟨ys, zs, hr⟩ := List.append_of_mem hmem
      exact ⟨[], a, ys, zs, by rw [hr]; rfl⟩
    · have hrest : ¬ rest.Nodup := fun hn => h (List.nodup_cons.2 ⟨hmem, hn⟩)
      obtain ⟨xs, b, ys, zs, hr⟩ := not_nodup_split rest hrest
      exact ⟨a :: xs, b, ys, zs, by rw [hr]; rfl⟩

/-- Simple-cycle extraction: every closed CONFERS-walk contains a closed walk
on pairwise-distinct nodes. Induction on a bound for the walk's length. -/
theorem simple_cycle {w : V} : ∀ (n : Nat) (Γ : V → P) (rest : List (V → P)),
    (Γ :: rest).length ≤ n → Chain T w (Γ :: rest ++ [Γ]) →
    ∃ (Γ' : V → P) (rest' : List (V → P)), (Γ' :: rest').Nodup ∧ Chain T w (Γ' :: rest' ++ [Γ'])
  | 0, _, _, hlen, _ => absurd hlen (by simp)
  | n + 1, Γ, rest, hlen, hc => by
    by_cases hnd : (Γ :: rest).Nodup
    · exact ⟨Γ, rest, hnd, hc⟩
    · obtain ⟨xs, a, ys, zs, hp⟩ := not_nodup_split (Γ :: rest) hnd
      -- the sub-walk a :: ys ++ [a] is a shorter closed walk
      have hc' : Chain T w (a :: ys ++ [a]) := by
        have h1 : Chain T w ((xs ++ a :: ys) ++ a :: (zs ++ [Γ])) := by
          have : Γ :: rest ++ [Γ] = (xs ++ a :: ys) ++ a :: (zs ++ [Γ]) := by
            rw [hp]; simp
          rw [← this]; exact hc
        have h2 := chain_prefix T (xs ++ a :: ys) a (zs ++ [Γ]) h1
        have h3 : (xs ++ a :: ys) ++ [a] = xs ++ (a :: ys ++ [a]) := by simp
        rw [h3] at h2
        exact chain_suffix T xs _ h2
      have hlen' : (a :: ys).length ≤ n := by
        have : (Γ :: rest).length = xs.length + ys.length + zs.length + 2 := by
          rw [hp]; simp; omega
        simp at this hlen ⊢; omega
      exact simple_cycle n a ys hlen' hc'

/-- Closure form of E1 implies the printed form. -/
theorem E1_imp_E1_paper (h : E1 T) : E1_paper T := by
  intro w Γ rest _ hc
  exact h w Γ (chain_confersPlus T Γ rest Γ hc)

/-- Printed form of E1 implies the closure form (simple-cycle extraction). -/
theorem E1_paper_imp_E1 (h : E1_paper T) : E1 T := by
  intro w Γ hc
  obtain ⟨l, hl⟩ := confersPlus_chain T hc
  obtain ⟨Γ', rest', hnd, hc'⟩ := simple_cycle T (Γ :: l).length Γ l (Nat.le_refl _) hl
  exact h w Γ' rest' hnd hc'

theorem E1_iff_E1_paper : E1 T ↔ E1_paper T :=
  ⟨E1_imp_E1_paper T, E1_paper_imp_E1 T⟩

/-- Theorem 4.1 (Authority Theorem). Uses E2, E3, E4, E5 and nothing else:
not E1, not N1/N2, not GA, not ISSUES — exactly the Remark "What the proof uses". -/
theorem thm_4_1 (h2 : E2 T) (h3 : E3 T) (h4 : E4 T) (h5 : E5 T)
    (ρ : Role) (w : V) (hN : T.NSTAND ρ w) (hE : T.ENT ρ w) : Concl T ρ w := by
  obtain ⟨q, hj⟩ := h2 ρ w ⟨hE, hN⟩
  obtain ⟨hA, hC⟩ := h3 q ρ w hj
  exact ⟨q, hA, hC, h5 q ρ w (h4 q ρ w hj)⟩

/-- Corollary 4.1a (No Final Self-Source): it is not the case that every
standing-assessment of ρ at w is conferred by K(ρ) or verdict-closed on Acc[w].
ISSUES is carried in the antecedent as printed; the proof does not touch it. -/
theorem cor_4_1a (h2 : E2 T) (h3 : E3 T) (h4 : E4 T) (h5 : E5 T)
    (ρ : Role) (w : V) (_hI : T.ISSUES ρ w) (hN : T.NSTAND ρ w) (hE : T.ENT ρ w) :
    ¬ ∀ q, T.ASSESSES q ρ w →
        (ConfersPlus T w (T.K ρ) (T.e q) ∨
         ∀ v, T.Acc w v → T.K ρ v = T.K ρ w → T.e q v = T.e q w) := by
  intro hall
  obtain ⟨q, hA, hC, v, hv, hK, he⟩ := thm_4_1 T h2 h3 h4 h5 ρ w hN hE
  rcases hall q hA with h | h
  · exact hC h
  · exact he (h v hv hK)

/-- Proposition 4.2 (Refusal Pentad). Pure logic: no postulate assumed. -/
theorem prop_4_2 (ρ : Role) (w : V) (hrefuse : ¬ Concl T ρ w) :
    (¬ T.NSTAND ρ w ∨ ¬ T.ENT ρ w) ∨
    (T.NSTAND ρ w ∧ T.ENT ρ w ∧ ¬ ∃ q, T.JUSTIFIES q ρ w) ∨
    (∃ q, T.JUSTIFIES q ρ w ∧ (¬ T.ASSESSES q ρ w ∨ ConfersPlus T w (T.K ρ) (T.e q))) ∨
    (∃ q, T.JUSTIFIES q ρ w ∧ ¬ T.GENUINE q ρ w) ∨
    (∃ q, T.GENUINE q ρ w ∧ ¬ Open T q ρ w) := by
  by_cases hN : T.NSTAND ρ w
  · by_cases hE : T.ENT ρ w
    · by_cases hJ : ∃ q, T.JUSTIFIES q ρ w
      · obtain ⟨q, hj⟩ := hJ
        by_cases hA : T.ASSESSES q ρ w
        · by_cases hC : ConfersPlus T w (T.K ρ) (T.e q)
          · exact Or.inr (Or.inr (Or.inl ⟨q, hj, Or.inr hC⟩))
          · by_cases hG : T.GENUINE q ρ w
            · by_cases hO : Open T q ρ w
              · exact absurd ⟨q, hA, hC, hO⟩ hrefuse
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hG, hO⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨q, hj, hG⟩)))
        · exact Or.inr (Or.inr (Or.inl ⟨q, hj, Or.inl hA⟩))
      · exact Or.inr (Or.inl ⟨hN, hE, hJ⟩)
    · exact Or.inl (Or.inr hE)
  · exact Or.inl (Or.inl hN)

end Theory

/-! ## §6 The Representation: σ into the grounded vocabulary of Appendix A -/

section Representation
open DiagnosticClosure

/-- The grounded vocabulary of Appendix A extended by the grounding relation GR
of §I (extensions as relata, configuration-indexed). Only GR and its chain
closure GR⁺ are needed here; Tracking and the other postulates of Θ are not
imposed, as RP2 states. -/
structure SigGR (W S V P : Type) extends Sig W S V P where
  GR : (W → P) → (W → P) → W → Prop
  /-- The grounding-weakened judgment predicate of Definition E.3.1, kept
  distinct from the printed JUDGMENT. -/
  JUDGMENT_G : V → S → W → Prop

/-- GR⁺_w: grounding through a finite chain of length ≥ 1. -/
inductive GRPlus {W S V' P : Type} (M : SigGR W S V' P) (w : W) : (W → P) → (W → P) → Prop
  | base {Γ α} : M.GR Γ α w → GRPlus M w Γ α
  | step {Γ β α} : M.GR Γ β w → GRPlus M w β α → GRPlus M w Γ α

/-- The anti-circularity component (iii)_G of Appendix E, §E.1: some role
distinct from S and pertaining to x whose authority is not grounded, directly
or through any finite chain, in C(S). -/
def IIIG {W S V' P : Type} (M : SigGR W S V' P) (x : V') (s : S) (w : W) : Prop :=
  ∃ s', s' ≠ s ∧ M.PERTAINS x s' ∧ ¬ GRPlus M w (M.C s) (M.A s')

/-- Definition E.3.1: the explication condition on JUDGMENT_G — Definition A.4
with clause (iii) replaced by (iii)_G, clauses (i)–(ii) unchanged. -/
def ExplicationG {W S V' P : Type} (M : SigGR W S V' P) : Prop :=
  ∀ x s w, M.JUDGMENT_G x s w → (M.VERDICT x s w ∧ M.AIMNORM x ∧ IIIG M x s w)

variable (T : TE V P Role Pos)

/-- Posits RP1–RP2, stated for an arbitrary image structure `M` over an
arbitrary verdict sort `V'`, with `i : Role → S` and `j : Pos → S` the two
components of σ on the sorts.
RP1: a position assessing ρ's standing at w maps to a role distinct from
σ(ρ) and pertaining to every verdict of σ(ρ) at w.
RP2: frame to frame, K to C, e to A, CONFERS to GR (pointwise). -/
structure Posits {S V' : Type} (M : SigGR V S V' P) (i : Role → S) (j : Pos → S) : Prop where
  rp1 : ∀ q ρ w x, T.ASSESSES q ρ w → M.VERDICT x (i ρ) w →
          j q ≠ i ρ ∧ M.PERTAINS x (j q)
  rp2_R : ∀ w v, M.R w v ↔ T.Acc w v
  rp2_C : ∀ ρ w, M.C (i ρ) w = T.K ρ w
  rp2_A : ∀ q w, M.A (j q) w = T.e q w
  rp2_GR : ∀ Γ α w, M.GR Γ α w ↔ T.CONFERS Γ α w

/-- Under RP2, chains correspond: GR⁺ in the image is CONFERS⁺ in 𝒯_E. -/
theorem grPlus_iff_confersPlus {S V' : Type} {M : SigGR V S V' P} {i j}
    (hp : Posits T M i j) (w : V) (Γ α : V → P) :
    GRPlus M w Γ α ↔ ConfersPlus T w Γ α := by
  constructor
  · intro h
    induction h with
    | base h => exact ConfersPlus.base ((hp.rp2_GR _ _ _).1 h)
    | step h _ ih => exact ConfersPlus.step ((hp.rp2_GR _ _ _).1 h) ih
  · intro h
    induction h with
    | base h => exact GRPlus.base ((hp.rp2_GR _ _ _).2 h)
    | step h _ ih => exact GRPlus.step ((hp.rp2_GR _ _ _).2 h) ih

/-- Theorem 6.1 (Representation), general form: for any image structure and
maps satisfying RP1–RP2, any 𝒯_E-model with NSTAND(ρ, w) ∧ ENT(ρ, w), and any
verdict x of S = σ(ρ) at w, a single witness S′ carries all four conjuncts —
non-grounding in the image's own GR⁺ and anchored authority-variation —
whence NORMERR(x, S, w) by Definition A.3. Uses E2–E5 only. -/
theorem thm_6_1_general {S V' : Type} (M : SigGR V S V' P) (i : Role → S) (j : Pos → S)
    (hp : Posits T M i j)
    (h2 : E2 T) (h3 : E3 T) (h4 : E4 T) (h5 : E5 T)
    (ρ : Role) (w : V) (hN : T.NSTAND ρ w) (hE : T.ENT ρ w)
    (x : V') (hx : M.VERDICT x (i ρ) w) :
    (∃ s', s' ≠ i ρ ∧ M.PERTAINS x s' ∧
        ¬ GRPlus M w (M.C (i ρ)) (M.A s') ∧
        ∃ v, M.R w v ∧ M.C (i ρ) v = M.C (i ρ) w ∧ M.A s' v ≠ M.A s' w) ∧
    NORMERR M.toSig x (i ρ) w := by
  obtain ⟨q, hA, hC, v, hv, hK, he⟩ := thm_4_1 T h2 h3 h4 h5 ρ w hN hE
  obtain ⟨hne, hpert⟩ := hp.rp1 q ρ w x hA hx
  have hCK : M.C (i ρ) = T.K ρ := funext (fun u => hp.rp2_C ρ u)
  have hAe : M.A (j q) = T.e q := funext (fun u => hp.rp2_A q u)
  have hR : M.R w v := (hp.rp2_R w v).2 hv
  have hgr : ¬ GRPlus M w (M.C (i ρ)) (M.A (j q)) := by
    rw [hCK, hAe, grPlus_iff_confersPlus T hp]; exact hC
  have hCv : M.C (i ρ) v = M.C (i ρ) w := by rw [hCK]; exact hK
  have hAv : M.A (j q) v ≠ M.A (j q) w := by rw [hAe]; exact he
  refine ⟨⟨j q, hne, hpert, hgr, v, hR, hCv, hAv⟩, ?_⟩
  exact ⟨j q, hne, hpert, v, hR, hCv.symm, fun h => hAv h.symm⟩

/-- A concrete completion of σ, exhibited to show the posits are satisfiable.
Roles of the image: issuing roles (`Sum.inl ρ`) and positions read as roles
(`Sum.inr q`). Verdicts are indexed by issuing roles, and VERDICT is tied to
ISSUES — a choice of this example only; `thm_6_1_general` takes the verdict
as a hypothesis and assumes no such bridge (Remark "ISSUES retired from the
antecedent"). PERTAINS(x, S_q) := q assesses the issuer of x at some
configuration — one configuration-free completion satisfying RP1, not RP1's
full content (RP1 is an implication, and admits further pertaining roles);
pertinence is defined for assessment-positions only, as in the printed M_G,
so that no issuing role pertains to a verdict. Both JUDGMENT and JUDGMENT_G
are empty here. -/
def sigma : SigGR V (Role ⊕ Pos) Role P where
  R := T.Acc
  C := fun s w => match s with
    | Sum.inl ρ => T.K ρ w
    | Sum.inr q => T.e q w
  A := fun s w => match s with
    | Sum.inl ρ => T.K ρ w
    | Sum.inr q => T.e q w
  F := fun _ _ p => p
  PERTAINS := fun x s => match s with
    | Sum.inl _ => False
    | Sum.inr q => ∃ w, T.ASSESSES q x w
  VERDICT := fun x s w => s = Sum.inl x ∧ T.ISSUES x w
  AIMNORM := fun x => ∃ w, T.NSTAND x w
  JUDGMENT := fun _ _ _ => False
  GR := T.CONFERS
  JUDGMENT_G := fun _ _ _ => False

theorem sigma_posits : Posits T (sigma T) Sum.inl Sum.inr where
  rp1 := fun q ρ w x hA hx => by
    have hx' : (Sum.inl ρ : Role ⊕ Pos) = Sum.inl x ∧ T.ISSUES x w := hx
    have hρx : ρ = x := Sum.inl.inj hx'.1
    subst hρx
    exact ⟨(by intro h; cases h), show ∃ u, T.ASSESSES q ρ u from ⟨w, hA⟩⟩
  rp2_R := fun _ _ => Iff.rfl
  rp2_C := fun _ _ => rfl
  rp2_A := fun _ _ => rfl
  rp2_GR := fun _ _ _ => Iff.rfl

/-- Theorem 6.1 on the concrete completion, as an instance of the general form. -/
theorem thm_6_1 (h2 : E2 T) (h3 : E3 T) (h4 : E4 T) (h5 : E5 T)
    (ρ : Role) (w : V) (hN : T.NSTAND ρ w) (hE : T.ENT ρ w) (hI : T.ISSUES ρ w) :
    (∃ s', s' ≠ Sum.inl ρ ∧ (sigma T).PERTAINS ρ s' ∧
        ¬ GRPlus (sigma T) w ((sigma T).C (Sum.inl ρ)) ((sigma T).A s') ∧
        ∃ v, T.Acc w v ∧ (sigma T).C (Sum.inl ρ) v = (sigma T).C (Sum.inl ρ) w ∧
              (sigma T).A s' v ≠ (sigma T).A s' w) ∧
    NORMERR (sigma T).toSig ρ (Sum.inl ρ) w :=
  thm_6_1_general T (sigma T) Sum.inl Sum.inr (sigma_posits T) h2 h3 h4 h5 ρ w hN hE ρ ⟨rfl, hI⟩

end Representation

/-! ## §10 Observation 10.1: corrigibility from defeasibility -/

section Defeat
variable (T : TE V P Role Pos) {Def : Type}

structure DefeatExt (T : TE V P Role Pos) (Def : Type) where
  DEFEATER : Def → Pos → Role → V → Prop
  Δ        : Def → V → P
  REALIZES : Def → V → Prop

variable (Dx : DefeatExt T Def)

def C1 : Prop := ∀ q ρ w, T.JUSTIFIES q ρ w → ∃ d, Dx.DEFEATER d q ρ w
def C2 : Prop := ∀ d q ρ w, Dx.DEFEATER d q ρ w → ¬ ConfersPlus T w (T.K ρ) (Dx.Δ d)
def C3 : Prop := ∀ d q ρ w, Dx.DEFEATER d q ρ w →
  ∃ v, T.Acc w v ∧ T.K ρ v = T.K ρ w ∧ Dx.REALIZES d v
def C4 : Prop := ∀ d q ρ w v, Dx.DEFEATER d q ρ w → Dx.REALIZES d v → T.e q v ≠ T.e q w

/-- Observation 10.1: from C1, C3, C4 alone, every justifying position is
verdict-open under fixed commitments (E5's consequent). C2 is not consumed. -/
theorem obs_10_1 (h1 : C1 T Dx) (h3 : C3 T Dx) (h4 : C4 T Dx)
    (q : Pos) (ρ : Role) (w : V) (hj : T.JUSTIFIES q ρ w) : Open T q ρ w := by
  obtain ⟨d, hd⟩ := h1 q ρ w hj
  obtain ⟨v, hv, hK, hr⟩ := h3 d q ρ w hd
  exact ⟨v, hv, hK, h4 d q ρ w v hd hr⟩

/-- The Authority Theorem in the successor theory {E2, E3, C1, C3, C4}:
E4 and E5 retired, conclusion verbatim. -/
theorem thm_4_1_successor (h2 : E2 T) (h3 : E3 T)
    (c1 : C1 T Dx) (c3 : C3 T Dx) (c4 : C4 T Dx)
    (ρ : Role) (w : V) (hN : T.NSTAND ρ w) (hE : T.ENT ρ w) : Concl T ρ w := by
  obtain ⟨q, hj⟩ := h2 ρ w ⟨hE, hN⟩
  obtain ⟨hA, hC⟩ := h3 q ρ w hj
  exact ⟨q, hA, hC, obs_10_1 T Dx c1 c3 c4 q ρ w hj⟩

end Defeat

/-! ## §5, §7: separation models

Each model is stated for an arbitrary frame `Acc` on V = {w₀, w₁} = {0, 1}
satisfying whatever the model needs (at most: Acc(w₀, w₁)), so the results
cover the S5 and the non-symmetric KT/S4 frame of the paper alike, and
every other frame. One issuing role (`Unit`) and one position (`Unit`)
unless stated. Closed-world: everything not listed is false. -/

section Models

/-- A CONFERS⁺-chain from Γ at w exists only if a CONFERS-edge leaves Γ at w. -/
theorem confersPlus_src {T : TE V P Role Pos} {w : V} {Γ α : V → P}
    (h : ConfersPlus T w Γ α) : ∃ β, T.CONFERS Γ β w := by
  cases h with
  | base h => exact ⟨_, h⟩
  | step h _ => exact ⟨_, h⟩

/-- If no edge leaves Γ, no chain does. -/
theorem no_chain_of_no_edge {T : TE V P Role Pos} {w : V} {Γ : V → P}
    (h : ∀ β, ¬ T.CONFERS Γ β w) : ∀ α, ¬ ConfersPlus T w Γ α :=
  fun _ hc => let ⟨β, hβ⟩ := confersPlus_src hc; h β hβ

/-- Helper: `K = fun _ => 0` differs from any extension taking the value 1 at 0. -/
theorem const0_ne_e (f : Fin 2 → Fin 3) (hf : f 0 = 1) : (fun _ : Fin 2 => (0 : Fin 3)) ≠ f := by
  intro h
  have := congrFun h 0
  rw [hf] at this
  exact absurd this (by decide)

/-! ### S1 = the M_G-translate (Proposition 5.1): E1–E4 and the antecedent
hold, conclusion (iii) fails. K constant {a}; e constant {b}; CONFERS is the
Γ*-expansion: a single instance Γ* → e(q) with Γ* ∉ {K, e}. -/

def gstar : Fin 2 → Fin 3 := fun _ => 2

def S1 (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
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
  CONFERS := fun Γ α _ => Γ = gstar ∧ α = (fun _ => 1)

theorem S1_no_chain_from_K (Acc) (w : Fin 2) :
    ∀ α, ¬ ConfersPlus (S1 Acc) w (fun _ => 0) α := by
  apply no_chain_of_no_edge
  rintro β ⟨h, _⟩
  have := congrFun h 0
  exact absurd this (by decide)

/-- Proposition 5.1 (a), via S1: N1, N2 (given), E1, E2, E3, E4, GA and the
antecedent all hold, while (iii) — and hence E5 — fails. -/
theorem prop_5_1a (Acc : Fin 2 → Fin 2 → Prop) :
    E1 (S1 Acc) ∧ E2 (S1 Acc) ∧ E3 (S1 Acc) ∧ E4 (S1 Acc) ∧ GA (S1 Acc) ∧
    (S1 Acc).NSTAND () 0 ∧ (S1 Acc).ENT () 0 ∧
    ¬ Open (S1 Acc) () () 0 ∧ ¬ E5 (S1 Acc) := by
  have hopen : ¬ Open (S1 Acc) () () 0 := by
    rintro ⟨v, _, _, hne⟩; exact hne rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl, rfl, hopen, fun h5 => hopen (h5 () () 0 rfl)⟩
  · -- E1: the only edge is Γ* → e, and e has no outgoing edge, so no cycle
    intro w Γ hc
    -- any chain from Γ starts with an edge Γ → (fun _ => 1); the chain ends at Γ,
    -- so Γ = fun _ => 1 or the chain continues from (fun _ => 1), impossible
    have key : ∀ Γ α, ConfersPlus (S1 Acc) w Γ α → Γ = gstar ∧ α = (fun _ => 1) := by
      intro Γ α h
      induction h with
      | base h => exact h
      | step h hc ih =>
        obtain ⟨_, h2⟩ := h
        obtain ⟨h3, _⟩ := ih
        rw [h2] at h3
        exact absurd (congrFun h3 0) (by decide)
    obtain ⟨h1, h2⟩ := key Γ Γ hc
    rw [h1] at h2
    exact absurd (congrFun h2 0) (by decide)
  · rintro ρ w ⟨hE, _⟩; exact ⟨(), hE⟩
  · intro q ρ w hj; exact ⟨hj, S1_no_chain_from_K Acc w _⟩
  · intro q ρ w hj; exact hj
  · intro q ρ w hg; exact hg

/-- Proposition 5.1 (b): every axiomatic subtheory over N1–N2 drawn from
{E1,…,E5} that omits E5 is satisfied by the translate S1 while the
availability clause fails there — so no such subtheory entails it.
Subtheories are selections `sel : Fin 5 → Bool` over the printed list. -/
def PostulateList (T : TE V P Role Pos) : Fin 5 → Prop
  | 0 => E1 T | 1 => E2 T | 2 => E3 T | 3 => E4 T | 4 => E5 T

theorem prop_5_1b (Acc : Fin 2 → Fin 2 → Prop) (sel : Fin 5 → Bool) (h5 : sel 4 = false) :
    (∀ i, sel i = true → PostulateList (S1 Acc) i) ∧ ¬ Open (S1 Acc) () () 0 := by
  obtain ⟨e1, e2, e3, e4, _, _, _, hopen, _⟩ := prop_5_1a Acc
  refine ⟨?_, hopen⟩
  intro i hi
  match i with
  | 0 => exact e1
  | 1 => exact e2
  | 2 => exact e3
  | 3 => exact e4
  | 4 => rw [h5] at hi; exact absurd hi (by decide)

/-! ### S2 (E3 indispensable): K constant {a}, e open ({b} at w₀, {a} at w₁),
CONFERS = {(K, e, w)}. E1, E2, E4, E5 hold (E5 needs Acc(w₀,w₁)); E3 fails at
its conferral conjunct; conclusion (ii) fails. -/

def eS2 : Fin 2 → Fin 3 := fun w => if w = 0 then 1 else 0

def S2 (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ => eS2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun Γ α _ => Γ = (fun _ => 0) ∧ α = eS2

theorem S2_sep (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    E1 (S2 Acc) ∧ E2 (S2 Acc) ∧ E4 (S2 Acc) ∧ E5 (S2 Acc) ∧ GA (S2 Acc) ∧
    ¬ E3 (S2 Acc) ∧ (S2 Acc).ASSESSES () () 0 ∧
    ConfersPlus (S2 Acc) 0 ((S2 Acc).K ()) ((S2 Acc).e ()) := by
  have hKe : (fun _ : Fin 2 => (0 : Fin 3)) ≠ eS2 := const0_ne_e eS2 rfl
  have key : ∀ w Γ α, ConfersPlus (S2 Acc) w Γ α → Γ = (fun _ => 0) ∧ α = eS2 := by
    intro w Γ α h
    induction h with
    | base h => exact h
    | step h _ ih =>
      obtain ⟨_, h2⟩ := h
      obtain ⟨h3, _⟩ := ih
      rw [h2] at h3
      exact absurd h3.symm hKe
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ConfersPlus.base ⟨rfl, rfl⟩⟩
  · intro w Γ hc
    obtain ⟨h1, h2⟩ := key w Γ Γ hc
    rw [h1] at h2
    exact hKe h2
  · rintro ρ w ⟨hE, _⟩; exact ⟨(), hE⟩
  · intro q ρ w hj; exact hj
  · intro q ρ w hg
    have hw : w = 0 := hg
    subst hw
    exact ⟨1, h01, rfl, (by decide : eS2 1 ≠ eS2 0)⟩
  · intro q ρ w hg; exact hg
  · intro h3
    exact (h3 () () 0 rfl).2 (ConfersPlus.base ⟨rfl, rfl⟩)

/-! ### S3 (E2 is where bruteness exits): ENT, NSTAND at w₀; ASSESSES empty. -/

def S3 (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 1
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ _ => False
  GENUINE := fun _ _ _ => False
  JUSTIFIES := fun _ _ _ => False
  CONFERS := fun _ _ _ => False

theorem S3_sep (Acc : Fin 2 → Fin 2 → Prop) :
    E1 (S3 Acc) ∧ E3 (S3 Acc) ∧ E4 (S3 Acc) ∧ E5 (S3 Acc) ∧ GA (S3 Acc) ∧
    ¬ E2 (S3 Acc) ∧ ¬ Concl (S3 Acc) () 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w Γ hc; obtain ⟨_, h⟩ := confersPlus_src hc; exact h
  · intro q ρ w hj; exact hj.elim
  · intro q ρ w hj; exact hj.elim
  · intro q ρ w hg; exact hg.elim
  · intro q ρ w hg; exact hg.elim
  · intro h2; obtain ⟨_, hj⟩ := h2 () 0 ⟨rfl, rfl⟩; exact hj
  · rintro ⟨_, hA, _⟩; exact hA

/-! ### S5, remaining entries: E1-violating two-cycle Γ* ⇄ e(q), and an
E4-violating accompanist (JUSTIFIES without GENUINE). -/

def S5_E1 (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ => eS2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun Γ α _ => (Γ = gstar ∧ α = eS2) ∨ (Γ = eS2 ∧ α = gstar)

theorem S5_E1_sep (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    E2 (S5_E1 Acc) ∧ E3 (S5_E1 Acc) ∧ E4 (S5_E1 Acc) ∧ E5 (S5_E1 Acc) ∧ GA (S5_E1 Acc) ∧
    ¬ E1 (S5_E1 Acc) := by
  have hK : ∀ w α, ¬ ConfersPlus (S5_E1 Acc) w (fun _ => 0) α := by
    intro w
    apply no_chain_of_no_edge
    rintro β (⟨h, _⟩ | ⟨h, _⟩)
    · exact absurd (congrFun h 0) (by decide)
    · exact absurd (congrFun h 0) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ρ w ⟨hE, _⟩; exact ⟨(), hE⟩
  · intro q ρ w hj; exact ⟨hj, hK w _⟩
  · intro q ρ w hj; exact hj
  · intro q ρ w hg
    have hw : w = 0 := hg
    subst hw
    exact ⟨1, h01, rfl, (by decide : eS2 1 ≠ eS2 0)⟩
  · intro q ρ w hg; exact hg
  · intro h1
    exact h1 0 gstar (ConfersPlus.step (Or.inl ⟨rfl, rfl⟩) (ConfersPlus.base (Or.inr ⟨rfl, rfl⟩)))

def S5_E4 (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 1
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ _ => False
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False

theorem S5_E4_sep (Acc : Fin 2 → Fin 2 → Prop) :
    E1 (S5_E4 Acc) ∧ E2 (S5_E4 Acc) ∧ E3 (S5_E4 Acc) ∧ E5 (S5_E4 Acc) ∧ GA (S5_E4 Acc) ∧
    ¬ E4 (S5_E4 Acc) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w Γ hc; obtain ⟨_, h⟩ := confersPlus_src hc; exact h
  · rintro ρ w ⟨hE, _⟩; exact ⟨(), hE⟩
  · intro q ρ w hj; exact ⟨hj, no_chain_of_no_edge (fun _ h => h) _⟩
  · intro q ρ w hg; exact hg.elim
  · intro q ρ w hg; exact hg.elim
  · intro h4; exact h4 () () 0 rfl

/-- S5 (Per-postulate independence), assembled: for each of E1–E5 a model of
the other four (and GA) violating it. E2 ↦ S3, E3 ↦ S2, E5 ↦ S1. -/
theorem S5_independence (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    (E2 (S5_E1 Acc) ∧ E3 (S5_E1 Acc) ∧ E4 (S5_E1 Acc) ∧ E5 (S5_E1 Acc) ∧ ¬ E1 (S5_E1 Acc)) ∧
    (E1 (S3 Acc) ∧ E3 (S3 Acc) ∧ E4 (S3 Acc) ∧ E5 (S3 Acc) ∧ ¬ E2 (S3 Acc)) ∧
    (E1 (S2 Acc) ∧ E2 (S2 Acc) ∧ E4 (S2 Acc) ∧ E5 (S2 Acc) ∧ ¬ E3 (S2 Acc)) ∧
    (E1 (S5_E4 Acc) ∧ E2 (S5_E4 Acc) ∧ E3 (S5_E4 Acc) ∧ E5 (S5_E4 Acc) ∧ ¬ E4 (S5_E4 Acc)) ∧
    (E1 (S1 Acc) ∧ E2 (S1 Acc) ∧ E3 (S1 Acc) ∧ E4 (S1 Acc) ∧ ¬ E5 (S1 Acc)) := by
  obtain ⟨a2, a3, a4, a5, _, a1⟩ := S5_E1_sep Acc h01
  obtain ⟨b1, b3, b4, b5, _, b2, _⟩ := S3_sep Acc
  obtain ⟨c1, c2, c4, c5, _, c3, _, _⟩ := S2_sep Acc h01
  obtain ⟨d1, d2, d3, d5, _, d4⟩ := S5_E4_sep Acc
  obtain ⟨f1, f2, f3, f4, _, _, _, _, f5⟩ := prop_5_1a Acc
  exact ⟨⟨a2, a3, a4, a5, a1⟩, ⟨b1, b3, b4, b5, b2⟩, ⟨c1, c2, c4, c5, c3⟩,
         ⟨d1, d2, d3, d5, d4⟩, ⟨f1, f2, f3, f4, f5⟩⟩

/-! ### Proposition 3.1 (Authority Is Not Power): two model pairs. -/

/-- A full 𝒯_E-model (all of E1–E5, GA) with EFFECTIVE and ENT both true at w₀:
S2's data with EFFECTIVE set, CONFERS emptied. -/
def P1 (Acc : Fin 2 → Fin 2 → Prop) (eff ent : Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ => eS2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0 ∧ ent
  EFFECTIVE := fun _ w => w = 0 ∧ eff
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ w => w = 0
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False

theorem P1_model (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) (eff ent : Prop) :
    E1 (P1 Acc eff ent) ∧ E2 (P1 Acc eff ent) ∧ E3 (P1 Acc eff ent) ∧
    E4 (P1 Acc eff ent) ∧ E5 (P1 Acc eff ent) ∧ GA (P1 Acc eff ent) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w Γ hc; obtain ⟨_, h⟩ := confersPlus_src hc; exact h
  · rintro ρ w ⟨⟨hE, _⟩, _⟩; exact ⟨(), hE⟩
  · intro q ρ w hj; exact ⟨hj, no_chain_of_no_edge (fun _ h => h) _⟩
  · intro q ρ w hj; exact hj
  · intro q ρ w hg
    have hw : w = 0 := hg
    subst hw
    exact ⟨1, h01, rfl, (by decide : eS2 1 ≠ eS2 0)⟩
  · intro q ρ w hg; exact hg

/-- Proposition 3.1: four 𝒯_E-models realizing every combination of
EFFECTIVE and ENT at w₀; hence neither EFFECTIVE → ENT nor ENT → EFFECTIVE
is valid in 𝒯_E. -/
theorem prop_3_1 (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    ((P1 Acc True False).EFFECTIVE () 0 ∧ ¬ (P1 Acc True False).ENT () 0) ∧
    ((P1 Acc True True).EFFECTIVE () 0 ∧ (P1 Acc True True).ENT () 0) ∧
    (¬ (P1 Acc False True).EFFECTIVE () 0 ∧ (P1 Acc False True).ENT () 0) ∧
    (∀ eff ent, E1 (P1 Acc eff ent) ∧ E2 (P1 Acc eff ent) ∧ E3 (P1 Acc eff ent) ∧
        E4 (P1 Acc eff ent) ∧ E5 (P1 Acc eff ent)) := by
  refine ⟨⟨⟨rfl, trivial⟩, fun h => h.2⟩, ⟨⟨rfl, trivial⟩, ⟨rfl, trivial⟩⟩,
          ⟨fun h => h.2, ⟨rfl, trivial⟩⟩, ?_⟩
  intro eff ent
  obtain ⟨a, b, c, d, e, _⟩ := P1_model Acc h01 eff ent
  exact ⟨a, b, c, d, e⟩

end Models

/-! ## §8 The necessary-standard realist; Corollary 6.1a's RP3 pair; §10's countermodel -/

section RealistAndRP3
open DiagnosticClosure

variable (T : TE V P Role Pos)

/-- Verdict-closure at w: every position's verdict is constant across the
configurations admissible from w at which K(ρ) stands. -/
def VerdictClosed (ρ : Role) (w : V) : Prop :=
  ∀ q v, T.Acc w v → T.K ρ v = T.K ρ w → T.e q v = T.e q w

/-- §8, verdict-necessity, as a theorem for every 𝒯_E-model: where no
position's verdict on ρ's standing can admissibly differ at w, three
consequences follow cumulatively — E5 unseats genuineness at every position,
E4 then unseats justification at every position, and E2 then negates the
antecedent (given NSTAND, this is ¬ENT). Uses E2, E4, E5 (E3 is not
consumed). The theorem says what follows when E2, E4 and E5 are *kept*; the
paper's classification of the realist's options — branch (5), bruteness,
the exempt anchor — sorts responses that *refuse* one of them, and is not
what this theorem states. -/
theorem realist_verdict_necessity (h2 : E2 T) (h4 : E4 T) (h5 : E5 T)
    (ρ : Role) (w : V) (hcl : VerdictClosed T ρ w) :
    (∀ q, ¬ T.GENUINE q ρ w) ∧ (∀ q, ¬ T.JUSTIFIES q ρ w) ∧ ¬ (T.NSTAND ρ w ∧ T.ENT ρ w) := by
  have hG : ∀ q, ¬ T.GENUINE q ρ w := by
    rintro q hg
    obtain ⟨v, hv, hK, he⟩ := h5 q ρ w hg
    exact he (hcl q v hv hK)
  have hJ : ∀ q, ¬ T.JUSTIFIES q ρ w := fun q hj => hG q (h4 q ρ w hj)
  exact ⟨hG, hJ, fun ⟨hN, hE⟩ => let ⟨q, hj⟩ := h2 ρ w ⟨hE, hN⟩; hJ q hj⟩

/-- §8, object-necessity is costless: a full 𝒯_E-model (P1 with EFFECTIVE and
ENT) in which a designated standard-extension is constant throughout V while
the assessor's verdict is open, and antecedent and conclusion both hold at w₀.
𝒯_E's signature carries no standard-extension — which is the point: E5
constrains e(q), not the standard. -/
theorem realist_object_necessity (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    ∃ std : Fin 2 → Fin 3, (∀ v u, std v = std u) ∧
      (P1 Acc True True).NSTAND () 0 ∧ (P1 Acc True True).ENT () 0 ∧
      Concl (P1 Acc True True) () 0 := by
  obtain ⟨_, e2, e3, e4, e5, _⟩ := P1_model Acc h01 True True
  exact ⟨fun _ => 2, fun _ _ => rfl, rfl, ⟨rfl, trivial⟩,
         thm_4_1 _ e2 e3 e4 e5 () 0 rfl ⟨rfl, trivial⟩⟩

/-- RP3 pair (b): adding ENT to the M_G-translate contradicts E2–E5, since its
verdict is constant. Instance of `realist_verdict_necessity` on S1. -/
theorem rp3_b (Acc : Fin 2 → Fin 2 → Prop) :
    ¬ (E2 (S1 Acc) ∧ E4 (S1 Acc) ∧ E5 (S1 Acc)) := by
  rintro ⟨e2, e4, e5⟩
  have hcl : VerdictClosed (S1 Acc) () 0 := fun _ _ _ _ => rfl
  exact (realist_verdict_necessity (S1 Acc) e2 e4 e5 () 0 hcl).2.2 ⟨rfl, rfl⟩

/-- σ with a stipulated JUDGMENT_G-extension on the image; the printed
JUDGMENT stays empty. -/
def sigmaG (J : Role → (Role ⊕ Pos) → V → Prop) : SigGR V (Role ⊕ Pos) Role P :=
  { sigma T with JUDGMENT_G := J }

theorem sigmaG_posits (J : Role → (Role ⊕ Pos) → V → Prop) :
    Posits T (sigmaG T J) Sum.inl Sum.inr where
  rp1 := fun q ρ w x hA hx => by
    have hx' : (Sum.inl ρ : Role ⊕ Pos) = Sum.inl x ∧ T.ISSUES x w := hx
    have hρx : ρ = x := Sum.inl.inj hx'.1
    subst hρx
    exact ⟨(by intro h; cases h), show ∃ u, T.ASSESSES q ρ u from ⟨w, hA⟩⟩
  rp2_R := fun _ _ => Iff.rfl
  rp2_C := fun _ _ => rfl
  rp2_A := fun _ _ => rfl
  rp2_GR := fun _ _ _ => Iff.rfl

/-- The M_G-translate with ¬ENT: S1's frame and extensions, ENT, GENUINE and
JUSTIFIES emptied; ASSESSES kept at w₀ so that the position pertains. -/
def S1_noENT (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ _ => 1
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ _ => False
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ _ => False
  JUSTIFIES := fun _ _ _ => False
  CONFERS := fun Γ α _ => Γ = gstar ∧ α = (fun _ => 1)

/-- The JUDGMENT_G-image stipulated on the translate: x = () is a
JUDGMENT_G of S = σ(ρ) at w₀. -/
def J_MG : Unit → (Unit ⊕ Unit) → Fin 2 → Prop := fun _ s w => s = Sum.inl () ∧ w = 0

/-- RP3 pair (a): with ¬ENT, the translate is a full 𝒯_E-model (E1–E5); its
image under RP1–RP2 keeps the printed JUDGMENT empty (Definition A.4 holds
vacuously), carries JUDGMENT_G(x, S, w₀) with the weakened explication
condition of Definition E.3.1 verified (clauses (i), (ii), (iii)_G), and
non-grounding from the fixed issuer's commitments holds for every target
role — ∀ S′, ¬GR⁺_{w₀}(C(S), A(S′)) — whence (iii)_G through the pertaining
witness S_q; yet NORMERR(x, S, w₀) fails in the image.
Hence the weakened bridge JUDGMENT_G ∧ (iii)_G → NORMERR is not derivable
from 𝒯_E and RP1–RP2 without RP3. -/
theorem rp3_a (Acc : Fin 2 → Fin 2 → Prop) :
    let M := sigmaG (S1_noENT Acc) J_MG
    (E1 (S1_noENT Acc) ∧ E2 (S1_noENT Acc) ∧ E3 (S1_noENT Acc) ∧
     E4 (S1_noENT Acc) ∧ E5 (S1_noENT Acc) ∧ GA (S1_noENT Acc)) ∧
    ¬ (S1_noENT Acc).ENT () 0 ∧
    Posits (S1_noENT Acc) M Sum.inl Sum.inr ∧
    ExplicationA4 M.toSig ∧
    M.JUDGMENT_G () (Sum.inl ()) 0 ∧ ExplicationG M ∧
    (∀ s', ¬ GRPlus M 0 (M.C (Sum.inl ())) (M.A s')) ∧
    ¬ NORMERR M.toSig () (Sum.inl ()) 0 := by
  intro M
  have hnoK : ∀ w α, ¬ ConfersPlus (S1_noENT Acc) w (fun _ => 0) α := by
    intro w
    apply no_chain_of_no_edge
    rintro β ⟨h, _⟩
    exact absurd (congrFun h 0) (by decide)
  have hgr : ∀ s', ¬ GRPlus M 0 (M.C (Sum.inl ())) (M.A s') := by
    intro s' h
    have := (grPlus_iff_confersPlus (S1_noENT Acc) (sigmaG_posits _ J_MG) 0 _ _).1 h
    exact hnoK 0 _ this
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => h, sigmaG_posits _ _,
          fun _ _ _ h => h.elim, ⟨rfl, rfl⟩, ?_, hgr, ?_⟩
  · -- E1: as for S1
    intro w Γ hc
    have key : ∀ Γ α, ConfersPlus (S1_noENT Acc) w Γ α → Γ = gstar ∧ α = (fun _ => 1) := by
      intro Γ α h
      induction h with
      | base h => exact h
      | step h hc ih =>
        obtain ⟨_, h2⟩ := h
        obtain ⟨h3, _⟩ := ih
        rw [h2] at h3
        exact absurd (congrFun h3 0) (by decide)
    obtain ⟨h1, h2⟩ := key Γ Γ hc
    rw [h1] at h2
    exact absurd (congrFun h2 0) (by decide)
  · rintro ρ w ⟨hE, _⟩; exact hE.elim
  · intro q ρ w hj; exact hj.elim
  · intro q ρ w hj; exact hj.elim
  · intro q ρ w hg; exact hg.elim
  · intro q ρ w hg; exact hg.elim
  · -- ExplicationG: the stipulated JUDGMENT_G respects clauses (i), (ii), (iii)_G
    intro x s w hj
    have hj' : s = Sum.inl () ∧ w = 0 := hj
    obtain ⟨hs, hw⟩ := hj'
    subst hs; subst hw
    refine ⟨⟨rfl, rfl⟩, ⟨0, rfl⟩, Sum.inr (), (by intro h; cases h),
            show ∃ u, (S1_noENT Acc).ASSESSES () () u from ⟨0, rfl⟩, hgr _⟩
  · -- ¬NORMERR: the only pertaining role is S_q, whose verdict is constant
    rintro ⟨s', _, hp, v, _, _, hA⟩
    rcases s' with _ | _
    · exact hp
    · exact hA rfl

end RealistAndRP3

/-! ## §10: the anchor-free predecessor principles and their countermodel -/

section AnchorFree
open DiagnosticClosure

variable (T : TE V P Role Pos) {Def : Type} (Dx : DefeatExt T Def)

/-- The anchor-free predecessor of C3: realization at *some* admissible
configuration, nothing held fixed. -/
def C3_anchorfree : Prop := ∀ d q ρ w, Dx.DEFEATER d q ρ w → ∃ v, T.Acc w v ∧ Dx.REALIZES d v

/-- Single-defeater extension for the two-configuration countermodel:
one defeater, active at w₀ only, realized at w₁ only. -/
def Dx_cm (T : TE (Fin 2) (Fin 3) Unit Unit) (Δ : Fin 2 → Fin 3) : DefeatExt T Unit where
  DEFEATER := fun _ _ _ w => w = 0
  Δ := fun _ => Δ
  REALIZES := fun _ v => v = 1

/-- The §10 countermodel: K(ρ) shifts at w₁ ({a} at w₀, {b} at w₁), e(q) differs
there too ({b}, {a}); the defeater is realized only at w₁. -/
def Kcm : Fin 2 → Fin 3 := fun w => if w = 0 then 0 else 1

theorem Kcm_anchor : ∀ v : Fin 2, Kcm v = Kcm 0 → v = 0 := by decide

def T_cm (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ => Kcm
  e := fun _ => eS2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ _ => False
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False

/-- The countermodel against the anchor-free predecessors: C1 and the anchored
C4 hold, the anchor-free C3 holds (realization at w₁), even the anchored upset
e(q)_{w₁} ≠ e(q)_{w₀} holds — yet E5's consequent fails at w₀ for the
justifying position: the defeater is realized only where K(ρ) has shifted, a
change of subject, not an openness of verdict. The rider on C3 is therefore
load-bearing: Observation 10.1 fails for the predecessors. -/
theorem anchorfree_countermodel (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    let T := T_cm Acc
    let Dx := Dx_cm T (fun _ => 1)
    C1 T Dx ∧ C3_anchorfree T Dx ∧ C4 T Dx ∧
    T.JUSTIFIES () () 0 ∧ Dx.DEFEATER () () () 0 ∧ Dx.REALIZES () 1 ∧
    T.e () 1 ≠ T.e () 0 ∧
    ¬ Open T () () 0 ∧ ¬ C3 T Dx := by
  intro T Dx
  have hopen : ¬ Open T () () 0 := by
    rintro ⟨v, _, hK, he⟩
    -- K agrees with K at w₀ only at w₀ itself, where e agrees
    have hv : v = 0 := Kcm_anchor v hK
    subst hv
    exact he rfl
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, (by decide : eS2 1 ≠ eS2 0), hopen, ?_⟩
  · intro q ρ w hj; exact ⟨(), hj⟩
  · intro d q ρ w hd
    have hw : w = 0 := hd
    subst hw
    exact ⟨1, h01, rfl⟩
  · intro d q ρ w v hd hr
    have hw : w = 0 := hd
    have hv : v = 1 := hr
    subst hw; subst hv
    exact (by decide : eS2 1 ≠ eS2 0)
  · intro c3
    obtain ⟨v, hv, hK, hr⟩ := c3 () () () 0 rfl
    have hv1 : v = 1 := hr
    subst hv1
    exact absurd hK (by decide : Kcm 1 ≠ Kcm 0)

/-- Satisfiability of the successor list: a full model of {N1–N2, E1–E3, C1–C4}
with a justifier at w₀ — K constant {a}, e(q) = ({b}, {a}), Δ(d) = {b}
constant, REALIZES = {w₁}, CONFERS empty. The successor theory is not
vacuously discharged, and Observation 10.1 fires in it. -/
def T_full (Acc : Fin 2 → Fin 2 → Prop) : TE (Fin 2) (Fin 3) Unit Unit where
  Acc := Acc
  K := fun _ _ => 0
  e := fun _ => eS2
  ISSUES := fun _ w => w = 0
  NSTAND := fun _ w => w = 0
  ENT := fun _ w => w = 0
  EFFECTIVE := fun _ _ => False
  ASSESSES := fun _ _ w => w = 0
  GENUINE := fun _ _ _ => False
  JUSTIFIES := fun _ _ w => w = 0
  CONFERS := fun _ _ _ => False

theorem successor_satisfiable (Acc : Fin 2 → Fin 2 → Prop) (h01 : Acc 0 1) :
    let T := T_full Acc
    let Dx := Dx_cm T (fun _ => 1)
    E1 T ∧ E2 T ∧ E3 T ∧ C1 T Dx ∧ C2 T Dx ∧ C3 T Dx ∧ C4 T Dx ∧
    T.JUSTIFIES () () 0 ∧ Open T () () 0 ∧ Concl T () 0 := by
  intro T Dx
  have c1 : C1 T Dx := fun q ρ w hj => ⟨(), hj⟩
  have c3 : C3 T Dx := by
    intro d q ρ w hd
    have hw : w = 0 := hd
    subst hw
    exact ⟨1, h01, rfl, rfl⟩
  have c4 : C4 T Dx := by
    intro d q ρ w v hd hr
    have hw : w = 0 := hd
    have hv : v = 1 := hr
    subst hw; subst hv
    exact (by decide : eS2 1 ≠ eS2 0)
  have e2 : E2 T := by rintro ρ w ⟨hE, _⟩; exact ⟨(), hE⟩
  have e3 : E3 T := fun q ρ w hj => ⟨hj, no_chain_of_no_edge (fun _ h => h) _⟩
  refine ⟨?_, e2, e3, c1, ?_, c3, c4, rfl, obs_10_1 T Dx c1 c3 c4 () () 0 rfl,
          thm_4_1_successor T Dx e2 e3 c1 c3 c4 () 0 rfl rfl⟩
  · intro w Γ hc; obtain ⟨_, h⟩ := confersPlus_src hc; exact h
  · intro d q ρ w _; exact no_chain_of_no_edge (fun _ h => h) _

end AnchorFree

end Entitlement
