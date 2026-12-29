/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseSeamInsertion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm

/-!
# The coarse quadratic row of lem:terminal-common-perturbation along a chamber curve

The first row of the table of the proof of lem:terminal-common-perturbation (QED3.tex 31a47c5
l.14924–14936): "integrate eq:interacting-coarse-first along the segment …; its block-entry sum is
at most `C_K e_*^{1-ε} ℓ_*³/2`; four spin components and `a_2²` give the first row". Here at the
carrier's physical coarse operator `D_k = coarseOperatorC` along a chamber curve
`u ↦ (z e^{u c}, ψ e^{u d})` (the segment `s 𝒜⁰ + c_θ + C`, l.14871–14882, in link variables):

* `Matrix.sum_sum_norm_le_mul_sum_sum_blockMajorant`: the entry sum of a matrix is at most `c`
  times the total of its block majorant when the row blocks have at most `c` rows (the step "four
  spin components", l.14928: the block majorant is the `ℓ^∞` operator norm of a block);
* `AffineSignedPerm.sum_sum_blockMajorant_coarseOperatorC_sub_le_of_terminalInput`: the integrated
  coarse derivative bound, `∑_{y, y'} |D(T) - D(0)|(y, y') ≤ C_K' ε |P|`, `C_K' = 1328 𝒮²`
  (eq:interacting-coarse-first l.17473–17479 integrated along the segment, l.14924–14927);
* `AffineSignedPerm.weightedCoeffNorm_gaussianForm_coarseOperatorC_sub_le_of_terminalInput`: the
  row, `‖⟨Ψ̄, (D(T) - D(0)) Ψ⟩‖_a ≤ 4 a² C_K' ε |P|`.

WEAKER than the print, first: REDUCTIONS on ONE premise, the terminal input at the base of the
segment (`F` invertible with `‖F⁻¹‖_ω ≤ 𝒮`, eq:interacting-terminal-input l.17409–17413), as
`AffineSignedPerm.insertionBounds_coarseOperatorC_of_terminalInput`, whose segment discharge is
re-run here to the total sum; `C_K' = 1328 𝒮²` for the proof's `C_K = 226 𝒮²`; the curve data
(charges `|c| ≤ η ε` on the blocks of `P`, phase direction `|d| ≤ (3/2) ε` on `P`, `θ h ≤ 8`, the
phase bounds) and `146 ε 𝒮 ≤ 1/2` are hypotheses. At `|P| ≤ ℓ³` (the print's `|P_{𝒜⁰}| ≤ ℓ_*³`,
l.14925), `a = a_2` and `ε ≤ e_*^{1-ε}/2` the row is the print's `2 C_K C_0⁻² e_*^{1/2+ε} ℓ_*³`
with `C_K'` (`AbelianGauge.termStop_interaction_le`).

## References

* QED3.tex 31a47c5: l.14871–14892, l.14899–14938, l.17409–17413, l.17473–17479, l.17712–17726.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac ExteriorAlgebra
open scoped NNReal

namespace Matrix

variable {m n Y R : Type*} [Fintype m] [Fintype n] [Fintype Y] [DecidableEq Y]
  [SeminormedAddCommGroup R]

/-- **The entry sum is at most `c` times the total of the block majorant** when every row block
`{a | p a = y}` has at most `c` rows: `∑_{a, b} ‖A a b‖ ≤ c ∑_{y, y'} |A|(y, y')`, with the block
majorant `|A|(y, y') = max_{p a = y} ∑_{q b = y'} ‖A a b‖` (`Matrix.blockMajorant`, the `ℓ^∞`
operator norm of the block). For coarse spinors with four components this is the step "four spin
components" of the proof of lem:terminal-common-perturbation (QED3.tex 31a47c5 l.14886–14887,
l.14928). -/
theorem sum_sum_norm_le_mul_sum_sum_blockMajorant (p : m → Y) (q : n → Y) {c : ℕ}
    (hc : ∀ y, #{a | p a = y} ≤ c) (A : Matrix m n R) :
    ∑ a, ∑ b, ‖A a b‖ ≤ c * ∑ y, ∑ y', blockMajorant p q A y y' := by
  have hrow (a : m) : ∑ b, ‖A a b‖ ≤ ∑ y', blockMajorant p q A (p a) y' := by
    rw [← sum_fiberwise_of_maps_to (fun b _ ↦ mem_univ (q b)) (fun b ↦ ‖A a b‖)]
    exact sum_le_sum fun y' _ ↦ sum_norm_le_blockMajorant p q A rfl y'
  calc ∑ a, ∑ b, ‖A a b‖ ≤ ∑ a, ∑ y', blockMajorant p q A (p a) y' :=
        sum_le_sum fun a _ ↦ hrow a
    _ = ∑ y, ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ y', blockMajorant p q A (p a) y' :=
        (sum_fiberwise_of_maps_to (fun a _ ↦ mem_univ (p a)) _).symm
    _ = ∑ y, (#{a | p a = y} : ℝ) * ∑ y', blockMajorant p q A y y' := by
        refine sum_congr rfl fun y _ ↦ ?_
        calc ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ y', blockMajorant p q A (p a) y'
            = ∑ a ∈ univ.filter (fun a ↦ p a = y), ∑ y', blockMajorant p q A y y' :=
              sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]
          _ = _ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ y, (c : ℝ) * ∑ y', blockMajorant p q A y y' :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (by exact_mod_cast hc y)
          (sum_nonneg fun _ _ ↦ blockMajorant_nonneg _ _ _ _ _)
    _ = c * ∑ y, ∑ y', blockMajorant p q A y y' := by rw [mul_sum]

end Matrix

namespace AffineSignedPerm

section Curve

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)

/-- **The integrated coarse derivative bound along a chamber curve** (QED3.tex 31a47c5, proof of
lem:terminal-common-perturbation l.14924–14927: eq:interacting-coarse-first l.17473–17479
integrated along the segment, with eq:interacting-enlarged-inverse l.17687–17696 on the segment).
REDUCTION, NOT the source statement. PREMISE, named first: the terminal input at the base
connection, `F(z, ψ)` invertible with `‖F(z, ψ)⁻¹‖_ω ≤ 𝒮` (eq:interacting-terminal-input
l.17409–17413). Weaker than the print, first: `C_K' = 1328 𝒮²` for the proof's `C_K = 226 𝒮²`;
the curve data and `146 ε 𝒮 ≤ 1/2` are hypotheses. Along the segment `u ∈ [0, 1]` of the curve
`u ↦ (z e^{u c}, ψ e^{u d})` whose charges and phase direction live on the blocks of `P`, with the
local data of `blockMajorant_terminalFineMapsDeriv_coarseCurve_le`, weights `ω ≥ 1`, at most one on
the diagonal, submultiplicative and at most `e` across a neighbour, at most six neighbours,
`0 ≤ b ≤ 1` and `𝒮 ≥ 1`: for `T ∈ [0, 1]` the total of the block majorant of `D(T) - D(0)` is at
most `1328 𝒮² ε |P|` (the print: `∑_{y,y'} |∂_B D_k(A)|(y, y') ≤ C_K ε_B |P_B|`, l.14889–14891). -/
theorem sum_sum_blockMajorant_coarseOperatorC_sub_le_of_terminalInput
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {η b μ : ℝ} (hη : 0 < η) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B}
    {ε θ h 𝔦 : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β x.1 ∈ P ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ} (d : X → ℂ) (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if β x ∈ P then 1 else 0))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x
        (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮) (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ε * 𝒮 ≤ 1 / 2) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    ∑ y, ∑ y', blockMajorant (Prod.fst : B × s → B) Prod.fst
      (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) -
        coarseOperatorC p γ w ρ β η b μ z ψ) y y' ≤ 1328 * 𝒮 ^ 2 * ε * #P := by
  have hηne : η ≠ 0 := hη.ne'
  have hd1 : ∀ x, ‖d x‖ ≤ 3 / 2 * ε := fun x ↦ (hd x).trans
    (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
  have hdη : ∀ x, η * ‖d x‖ ≤ 3 / 2 * (η * ε) := fun x ↦
    calc η * ‖d x‖ ≤ η * (3 / 2 * ε) := mul_le_mul_of_nonneg_left (hd1 x) hη.le
      _ = 3 / 2 * (η * ε) := by ring
  have hsm : 146 * (η * ε) * 𝒮 ≤ η / 2 :=
    calc 146 * (η * ε) * 𝒮 = η * (146 * ε * 𝒮) := by ring
      _ ≤ η * (1 / 2) := mul_le_mul_of_nonneg_left hsmall hη.le
      _ = η / 2 := by ring
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l))
          (ψ * U t)).det ∧
      (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
        (blockedOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (t * c l)) (ψ * U t))⁻¹ :
          ℝ) ≤ 2 * 𝒮 := fun t ht ↦
    isUnit_det_and_blockMajorantNorm_inv_blockedOperatorC_le_of_segment p γ w ρ β η b μ hw hη
      hb0 hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn (εc := η * ε) (mul_nonneg hη.le hε) hθ hh hθh
      h𝔦 hcε hhop ψ d hU hdη hz hψ hψ' (by linarith) hF hS hsm ht
  have hR : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℂ ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (u * c l)))
      (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c) (t : ℂ) := fun t _ ↦ by
    open scoped Matrix.Norms.Elementwise in
    exact (hasDerivAt_chamberDiracC_mul_exp p γ w ρ _ z c t).const_smul ((η : ℂ)⁻¹)
  have hQ : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℂ ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) (t : ℂ) := fun t _ ↦
    hasDerivAt_blockAverageUnits_mul_exp (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)
      (fun v ↦ d v.1) (u := fun r v ↦ U r v.1) (fun r v ↦ hU r v.1) t
  have hQ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt
      (fun u : ℂ ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
      (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))) (t : ℂ) := fun t _ ↦
    hasDerivAt_blockLiftUnits_mul_exp (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)
      (fun v ↦ d v.1) (u := fun r v ↦ U r v.1) (fun r v ↦ hU r v.1) t
  have hF' : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (terminalFineMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)) b).det := fun t ht ↦ by
    have h := (hseg t ht).1
    rw [blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hηne] at h
    exact h
  have hS' : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalPropagatorMaps
        (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)) b) : ℝ) ≤ 2 * 𝒮 := fun t ht ↦ by
    have h := (hseg t (Set.Ico_subset_Icc_self ht)).2
    rw [blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hηne] at h
    exact h
  have hpt : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ y y' : B, blockMajorant
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)))) y y' ≤
      ε * ((if y = y' then 15 else 0) + (if nbr y y' then 8 else 0)) *
        (if y ∈ P ∧ y' ∈ P then 1 else 0) := fun t ht y y' ↦
    blockMajorant_terminalFineMapsDeriv_coarseCurve_le p γ w ρ β hη hb0 hb1 hnbr hε hθ hh hθh h𝔦
      hcP hcε hhop (hz t (Set.Ico_subset_Icc_self ht)) (ψ * U t)
      (hψ t (Set.Ico_subset_Icc_self ht)) (hψ' t (Set.Ico_subset_Icc_self ht)) d hd y y'
  have hFBs : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∑ y, ∑ y', blockMajorant
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
      (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1))
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)))) y y' ≤ 146 * ε * #P := fun t ht ↦
    ChamberDirac.sum_sum_blockMajorant_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) hnbr6 hε (hpt t ht)
  have h32 := ChamberDirac.exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ v : X × SignedPerm (Fin (n + 1)), ‖((ψ * U t) v.1 : ℂ)‖
      ≤ 3 / 2 :=
    fun t ht v ↦ (hψ t (Set.Ico_subset_Icc_self ht) v.1).trans h32
  have hψ32' : ∀ t ∈ Set.Ico (0 : ℝ) 1, ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖((((ψ * U t) v.1)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 :=
    fun t ht v ↦ (hψ' t (Set.Ico_subset_Icc_self ht) v.1).trans h32
  have hdP : ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖d v.1‖ ≤ 3 / 2 * ε * (if β v.1 ∈ P then 1 else 0) := fun v ↦ hd v.1
  have h0 : (fun l ↦ z l * Complex.exp (0 * c l)) = z := funext fun l ↦ by simp
  have hU0 : ψ * U 0 = ψ := funext fun x ↦ Units.ext (by simp [hU])
  have hD0 : terminalCoarseMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (0 * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U 0) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U 0) v.1)) b = coarseOperatorC p γ w ρ β η b μ z ψ := by
    rw [h0, hU0, coarseOperatorC_eq_terminalCoarseMaps p γ w ρ β η b μ hw hηne z ψ]
  have hDT : terminalCoarseMaps
      (((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp ((T : ℂ) * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (T : ℂ)) v.1))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (T : ℂ)) v.1)) b =
        coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) :=
    (coarseOperatorC_eq_terminalCoarseMaps p γ w ρ β η b μ hw hηne _ _).symm
  have key := ChamberDirac.sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
    (Prod.fst : B × s → B) hw1 hwm
    (R := fun u : ℂ ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (fun l ↦ z l * Complex.exp (u * c l)))
    (Q := fun u : ℂ ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
    (Q' := fun u : ℂ ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U u) v.1))
    (R₁ := fun t : ℝ ↦ ((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ
        (fun l ↦ z l * Complex.exp ((t : ℂ) * c l)) c)
    (Q₁ := fun t : ℝ ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1) *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1)
    (Q'₁ := fun t : ℝ ↦ -((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U (t : ℂ)) v.1)))
    (b := b) hR hQ hQ' hb0 hb1 h𝒮 hε (P := P) hF' hS'
    (fun t ht ↦ blockMajorantNorm_blockAverageUnits_le (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) hwd
      (fun v ↦ (ψ * U t) v.1) (by norm_num) (hψ32 t ht))
    (fun t ht ↦ blockMajorantNorm_blockLiftUnits_le (s := s)
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) hwd
      (fun v ↦ (ψ * U t) v.1) (by norm_num) (hψ32' t ht))
    hFBs
    (fun t ht ↦ ChamberDirac.sum_sum_blockMajorant_le_of_diag fun y y' ↦
      (blockMajorant_blockAverageUnits_mul_diagonal_le
          (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U t) v.1)
        (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) (hψ32 t ht) hdP y y'
          (s := s)).trans_eq (by ring))
    (fun t ht ↦ ChamberDirac.sum_sum_blockMajorant_le_of_diag fun y' y ↦ by
      rw [blockMajorant_neg]
      exact (blockMajorant_diagonal_mul_blockLiftUnits_le
          (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U t) v.1)
        (fun v ↦ d v.1) (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) (hψ32' t ht) hdP y' y
          (s := s)).trans_eq (by ring))
    hT
  rw [← hD0, ← hDT]
  exact key

/-- **The coarse quadratic row of lem:terminal-common-perturbation along a chamber curve**
(QED3.tex 31a47c5, the first row of the table l.14935–14936, its derivation l.14924–14928).
REDUCTION, NOT the source statement. PREMISE, named first: the terminal input at the base
connection, `F(z, ψ)` invertible with `‖F(z, ψ)⁻¹‖_ω ≤ 𝒮` (eq:interacting-terminal-input
l.17409–17413). Weaker than the print, first: `C_K' = 1328 𝒮²` for the proof's `C_K = 226 𝒮²`;
the curve data and `146 ε 𝒮 ≤ 1/2` are hypotheses; at most four spin components. In the setting
of `sum_sum_blockMajorant_coarseOperatorC_sub_le_of_terminalInput`, at every constant weight
`a ≥ 0` the quadratic form of `D(T) - D(0)` has coefficient norm at most `4 a² C_K' ε |P|` ("four
spin components and `a_2²`", l.14928). -/
theorem weightedCoeffNorm_gaussianForm_coarseOperatorC_sub_le_of_terminalInput
    [LinearOrder (B × s)]
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) {η b μ : ℝ} (hη : 0 < η) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B → B → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hwm : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    (hs : Fintype.card s ≤ 4) {c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B}
    {ε θ h 𝔦 : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β x.1 ∈ P ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ η * ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U : ℂ → X → ℂˣ} (d : X → ℂ) (hU : ∀ r x, (U r x : ℂ) = Complex.exp (r * d x))
    (hd : ∀ x, ‖d x‖ ≤ 3 / 2 * ε * (if β x ∈ P then 1 else 0))
    {z : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x
        (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖((ψ * U t) x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖((((ψ * U t) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮) (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ε * 𝒮 ≤ 1 / 2) {a : ℝ} (ha : 0 ≤ a) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (fun _ ↦ a)
        (gaussianForm (coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l))
          (ψ * U T) - coarseOperatorC p γ w ρ β η b μ z ψ)) ≤
      4 * a ^ 2 * (1328 * 𝒮 ^ 2 * ε * #P) := by
  have hsum := sum_sum_blockMajorant_coarseOperatorC_sub_le_of_terminalInput p γ w ρ β hw hη hb0
    hb1 hnbr hnbr6 hnbr6' hw1 hwd hwm hwn hε hθ hh hθh h𝔦 hcP hcε hhop ψ d hU hd hz hψ hψ' h𝒮
    hF hS hsmall hT
  set M := coarseOperatorC p γ w ρ β η b μ (fun l ↦ z l * Complex.exp (T * c l)) (ψ * U T) -
    coarseOperatorC p γ w ρ β η b μ z ψ
  have hfib : ∀ y : B, #{a : B × s | a.1 = y} ≤ 4 := fun y ↦ by
    refine (card_le_card_of_injOn Prod.snd (by intro a _; simp) ?_).trans
      ((card_univ (α := s)).trans_le hs)
    intro a ha a' ha' h
    exact Prod.ext ((mem_filter.1 (mem_coe.1 ha)).2.trans (mem_filter.1 (mem_coe.1 ha')).2.symm) h
  have hent := Matrix.sum_sum_norm_le_mul_sum_sum_blockMajorant (Prod.fst : B × s → B) Prod.fst
    hfib M
  push_cast at hent
  have h1 := weightedCoeffNorm_gaussianForm_le M (w := fun _ ↦ a) (fun _ ↦ ha)
  have h2 : ∑ i, ∑ j, ‖M i j‖ * (a * a) = (∑ i, ∑ j, ‖M i j‖) * a ^ 2 := by
    simp only [sq, Finset.sum_mul]
  have h3 : (∑ i, ∑ j, ‖M i j‖) * a ^ 2 ≤ 4 * a ^ 2 * (1328 * 𝒮 ^ 2 * ε * #P) := by
    calc (∑ i, ∑ j, ‖M i j‖) * a ^ 2
        ≤ (4 * ∑ y, ∑ y', blockMajorant Prod.fst Prod.fst M y y') * a ^ 2 :=
          mul_le_mul_of_nonneg_right hent (sq_nonneg a)
      _ ≤ (4 * (1328 * 𝒮 ^ 2 * ε * #P)) * a ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num))
            (sq_nonneg a)
      _ = 4 * a ^ 2 * (1328 * 𝒮 ^ 2 * ε * #P) := by ring
  exact h1.trans (h2.le.trans h3)

end Curve

end AffineSignedPerm
