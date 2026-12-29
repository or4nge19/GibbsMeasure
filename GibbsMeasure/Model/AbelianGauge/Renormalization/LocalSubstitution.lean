/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityLegs
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.RowSubstitutionNorm

/-!
# The local substitution of the unit generators

[NL1, eq:rg-step-local-substitution] ([RN1, Theorem B (iii)]): for the unit generators over `Y`,
`sub_{Y,B} Ψ = T_Y^{(1)}(B) ψ + T_Y^{(2)}(B) χ` and `sub_{Y,B} Ψ̄ = T̄_Y^{(1)} ψ̄ + T̄_Y^{(2)} χ̄`;
the ordinary and pair generators are fixed. The pair columns of `T_Y^{(2)}` are the boundary pairs
`(x, x^{(3)})` of the last bond: the column `(x, α)` of `T_Y^{(2)}` is the coefficient of the
Hölder leg `χ((x, x^{(3)}), α)`.

* `substitutionRows p T₁ T₂`: the rows on the generators `FirstLeg` of the first localization; at a
  unit label `a` they are `T₁ a` on the ordinary legs and `T₂ a` on the boundary pairs.
* `localSubstitution p U T₁ T₂ T̄₁ T̄₂`: the algebra homomorphism of the substitution of the unit
  labels `U` (`ExteriorAlgebra.substRows`, both bars), the exterior map of its generator map
  `localSubstitutionMap`.
* `weightedCoeffNorm_localSubstitution_le` ([NL1, eq:rg-step-substitution-bound]): if the four row
  families have coefficient sums at most `C_T` at `U` and `C_T (h₁ + h₂) ≤ w₃`, the substitution
  does not increase the norm of the weights `legWeight w₃ h₁ h₂` of the first localization. With
  `w₃ = C_T h_{k,1}` and `(h₁, h₂) = h / 2` this is NLM1's "the reconstruction substitution costs
  no norm, since `C_T (h_{k,1} + h_{k,2}) / 2 ≤ w₃`"
  (`weightedCoeffNorm_localSubstitution_le_firstWeights`), the premise `hsub` of
  `weightedCoeffNorm_weakenedFirstActivity_le`.
* `reconstructionSubstitution` (`sub_{Y,B}` at level `k`, the exterior map of its generator map
  `reconstructionSubstitutionMap`): the unit labels over `Y` (`unitLabelsOver`), the rows
  `T_Y^{(1)}`, `T_Y^{(2)}` at the nested phases of the complex connection `A`, and the barred rows
  `C⁻¹ T_Y(-A) C`;
  `weightedCoeffNorm_reconstructionSubstitution_le` discharges the row sums by `C_T` ([RN1,
  Proposition 7.1], `sum_norm_reconstructionInC_nestedPhase_le_constant` and its companions).

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3.4
  (eq:rg-step-local-substitution, eq:rg-step-substitution-bound) and §5.4.
* [RN1] *Relevant extraction and normalized contraction* (`RNM1.tex`), Theorem B (iii).
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra AffineSignedPerm

namespace AbelianGauge.Extraction

variable {N sc : ℕ} {s B₁ : Type*}

/-- **The rows of the local substitution** on the generators of the first localization: at the
unit label `a`, `T₁ a` on the ordinary legs and `T₂ a (x, α)` on the boundary pair
`((x, x^{(3)}), α)`; the other entries vanish. -/
def substitutionRows (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ :=
  Matrix.of fun j k ↦ Sum.elim (fun a ↦ Sum.elim (fun _ ↦ 0) (Sum.elim (fun c ↦ T₁ a c)
    fun πα : HolderPair N sc × s ↦
      if πα.1.1.2 = chamberNeighbor p πα.1.1.1 (Fin.last 3) then T₂ a (πα.1.1.1, πα.2) else 0) k)
    (fun _ ↦ 0) j

variable [NeZero N] [Fintype s] [Fintype B₁]

/-- **The generator map of the local substitution** ([NL1, eq:rg-step-local-substitution]): the
unit labels `U` go to the rows `T₁, T₂`, their bars to `T̄₁, T̄₂`; the other generators are
fixed. -/
def localSubstitutionMap [DecidableEq (FirstLeg N sc s B₁)] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (U : Finset (B₁ × s)) (T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) :=
  pairMap (substRows (U.map Function.Embedding.inl) (substitutionRows p T₁ T₂))
    (substRows (U.map Function.Embedding.inl) (substitutionRows p T₁b T₂b))

/-- **The local substitution** `sub_{Y,B}` ([NL1, eq:rg-step-local-substitution]) of the unit
labels `U`, with the unbarred rows `T₁, T₂` and the barred rows `T̄₁, T̄₂`: the algebra map of
`localSubstitutionMap`. -/
def localSubstitution [DecidableEq (FirstLeg N sc s B₁)] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (U : Finset (B₁ × s)) (T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ) :
    ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ) :=
  ExteriorAlgebra.map (localSubstitutionMap p U T₁ T₂ T₁b T₂b)

/-- **The weighted row sum of the substitution rows**: at a unit label, the ordinary legs carry
the weight `h₁` and the boundary pairs `h₂`, and distinct boundary pairs have distinct first
sites, so `∑_k |T a k| w(k) ≤ h₁ ∑ |T₁ a| + h₂ ∑ |T₂ a|`. -/
theorem sum_norm_substitutionRows_mul_legWeight_le (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (T₁ T₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) {w₃ h₁ h₂ : ℝ} (hh₂ : 0 ≤ h₂)
    (a : B₁ × s) (c : Fin 2) :
    ∑ k, ‖substitutionRows (sc := sc) p T₁ T₂ (Sum.inl a) k‖ *
        legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁) w₃ h₁ h₂ (toLex (k, c)) ≤
      h₁ * ∑ x, ‖T₁ a x‖ + h₂ * ∑ x, ‖T₂ a x‖ := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h0 : ∑ k : B₁ × s, ‖substitutionRows (sc := sc) p T₁ T₂ (Sum.inl a) (Sum.inl k)‖ *
      legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁) w₃ h₁ h₂ (toLex (Sum.inl k, c)) = 0 :=
    sum_eq_zero fun k _ ↦ by simp [substitutionRows]
  have h1 : ∑ x : ChamberSite N × s, ‖substitutionRows (sc := sc) p T₁ T₂ (Sum.inl a)
      (Sum.inr (Sum.inl x))‖ * legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁) w₃ h₁ h₂
        (toLex (Sum.inr (Sum.inl x), c)) = h₁ * ∑ x, ‖T₁ a x‖ := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    simp only [substitutionRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, legWeight,
      activityLegWeight, ofLex_toLex]
    ring
  -- the boundary pairs inject into the chamber sites by their first site
  have h2 : ∑ πα : HolderPair N sc × s, ‖substitutionRows (sc := sc) p T₁ T₂ (Sum.inl a)
      (Sum.inr (Sum.inr πα))‖ * legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁) w₃ h₁ h₂
        (toLex (Sum.inr (Sum.inr πα), c)) ≤ h₂ * ∑ x, ‖T₂ a x‖ := by
    have key : ∀ πα : HolderPair N sc × s, ‖substitutionRows (sc := sc) p T₁ T₂ (Sum.inl a)
        (Sum.inr (Sum.inr πα))‖ * legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁) w₃ h₁ h₂
          (toLex (Sum.inr (Sum.inr πα), c)) =
        if πα.1.1.2 = chamberNeighbor p πα.1.1.1 (Fin.last 3) then
          ‖T₂ a (πα.1.1.1, πα.2)‖ * h₂ else 0 := fun πα ↦ by
      simp only [substitutionRows, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, legWeight,
        activityLegWeight, ofLex_toLex]
      split_ifs <;> simp
    rw [sum_congr rfl fun πα _ ↦ key πα, ← sum_filter, mul_sum]
    refine sum_le_sum_of_injOn (fun πα : HolderPair N sc × s ↦ (πα.1.1.1, πα.2)) ?_
      (subset_univ _) (fun _ _ ↦ (mul_comm _ _).le) fun _ _ _ ↦ by positivity
    intro πα hπα πα' hπα' h
    rw [Finset.mem_coe, Finset.mem_filter] at hπα hπα'
    obtain ⟨⟨⟨x, y⟩, hxy⟩, α⟩ := πα
    obtain ⟨⟨⟨x', y'⟩, hxy'⟩, α'⟩ := πα'
    simp only [Prod.mk.injEq] at h hπα hπα'
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, rfl⟩ := hπα
    obtain ⟨-, rfl⟩ := hπα'
    rfl
  rw [h0, h1, zero_add]
  exact add_le_add le_rfl h2

/-- **The local substitution costs no norm** ([NL1, eq:rg-step-substitution-bound]): if the rows
`T₁, T₂, T̄₁, T̄₂` at the unit labels `U` have coefficient sums at most `C_T` and
`C_T (h₁ + h₂) ≤ w₃`, then `‖sub_{Y,B} F‖ ≤ ‖F‖` in the weights `legWeight w₃ h₁ h₂`. -/
theorem weightedCoeffNorm_localSubstitution_le [LinearOrder (FirstLeg N sc s B₁)]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (U : Finset (B₁ × s))
    {T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ} {CT : ℝ}
    (hT₁ : ∀ a ∈ U, ∑ x, ‖T₁ a x‖ ≤ CT) (hT₂ : ∀ a ∈ U, ∑ x, ‖T₂ a x‖ ≤ CT)
    (hT₁b : ∀ a ∈ U, ∑ x, ‖T₁b a x‖ ≤ CT) (hT₂b : ∀ a ∈ U, ∑ x, ‖T₂b a x‖ ≤ CT)
    {w₃ h₁ h₂ : ℝ} (hw₃ : 0 ≤ w₃) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hw : CT * (h₁ + h₂) ≤ w₃)
    (F : ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2)) (legWeight w₃ h₁ h₂)
        (localSubstitution p U T₁ T₂ T₁b T₂b F) ≤
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2)) (legWeight w₃ h₁ h₂) F := by
  have hrow : ∀ (S₁ S₂ : Matrix (B₁ × s) (ChamberSite N × s) ℂ) (c : Fin 2),
      (∀ a ∈ U, ∑ x, ‖S₁ a x‖ ≤ CT) → (∀ a ∈ U, ∑ x, ‖S₂ a x‖ ≤ CT) →
      ∀ j ∈ U.map Function.Embedding.inl, ∑ k, ‖substitutionRows (sc := sc) p S₁ S₂ j k‖ *
        legWeight w₃ h₁ h₂ (toLex (k, c)) ≤ legWeight w₃ h₁ h₂ (toLex (j, c)) := by
    intro S₁ S₂ c h₁S h₂S j hj
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hj
    refine (sum_norm_substitutionRows_mul_legWeight_le p S₁ S₂ hh₂ a c).trans ?_
    simp only [legWeight, ofLex_toLex, Function.Embedding.inl_apply, Sum.elim_inl]
    have e₁ := mul_le_mul_of_nonneg_left (h₁S a ha) hh₁
    have e₂ := mul_le_mul_of_nonneg_left (h₂S a ha) hh₂
    linarith
  refine weightedCoeffNorm_map_pairMap_substRows_le _ _ _ (legWeight_nonneg hw₃ hh₁ hh₂)
    (hrow T₁ T₂ 0 hT₁ hT₂) (hrow T₁b T₂b 1 hT₁b hT₂b) (fun _ _ _ ↦ le_rfl) F

/-- **The substitution costs no norm at the weights of the first localization** (NLM1 §5.4): with
`w₃ = C_T e^{-1/4}` on the unit labels and `h / 2 = (e^{-1/4} / 2, e^{-1/4+ε} / 2)` on the legs,
`C_T (h_{k,1} + h_{k,2}) / 2 ≤ w₃` for `0 < e ≤ 1`, `ε ≥ 0`. This is the premise `hsub` of
`weightedCoeffNorm_weakenedFirstActivity_le` for `sub_{Y,B}` with rows of sums at most `C_T`. -/
theorem weightedCoeffNorm_localSubstitution_le_firstWeights [LinearOrder (FirstLeg N sc s B₁)]
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (U : Finset (B₁ × s))
    {T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ} {CT : ℝ} (hCT : 0 ≤ CT)
    (hT₁ : ∀ a ∈ U, ∑ x, ‖T₁ a x‖ ≤ CT) (hT₂ : ∀ a ∈ U, ∑ x, ‖T₂ a x‖ ≤ CT)
    (hT₁b : ∀ a ∈ U, ∑ x, ‖T₁b a x‖ ≤ CT) (hT₂b : ∀ a ∈ U, ∑ x, ‖T₂b a x‖ ≤ CT)
    {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (F : ExteriorAlgebra ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2))
        (localSubstitution p U T₁ T₂ T₁b T₂b F) ≤
      weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg N sc s B₁ ×ₗ Fin 2))
        (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2) (e ^ (-1 / 4 + ε) / 2)) F := by
  have h₁ : 0 < e ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos he _
  have h₂ : 0 < e ^ (-1 / 4 + ε) := Real.rpow_pos_of_pos he _
  have h₂₁ : e ^ (-1 / 4 + ε) ≤ e ^ (-1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  refine weightedCoeffNorm_localSubstitution_le p U hT₁ hT₂ hT₁b hT₂b (by positivity)
    (by positivity) (by positivity) ?_ F
  nlinarith

section Reconstruction

open EuclideanSpace LatticeGauge AffineSignedPerm

variable {L k N' : ℕ} [NeZero L] [NeZero N'] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (2 + 1) → ℤ) →+ (Fin (2 + 1) → ZMod (L ^ k * N'))}
  {γ : Fin (2 + 1) → Matrix s s ℂ} {w : Fin (2 + 2) → ℝ} {ρ : ℝ}

/-- **The unit labels over `Y`**: the labels `(b, β)` of the blocks of side `L^k` all of whose
fine sites lie in `Y`. -/
def unitLabelsOver (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] :
    Finset ((Fin (2 + 1) → ZMod N') × s) :=
  univ.filter fun a ↦ ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y

variable (p γ w ρ) in
/-- **The generator map of `sub_{Y,B}` at level `k`** ([NL1, eq:rg-step-local-substitution]): the
unit labels over `Y` go to the reconstruction rows `T_Y^{(1)}`, `T_Y^{(2)}` at the nested phases
of the complex connection `A` (block side `L^k`, mesh `L^{-k}`, `b`, `μ`, Hölder scale `h`), their
bars to the barred rows `C⁻¹ T_Y(-A) C`. -/
def reconstructionSubstitutionMap {sc : ℕ}
    [DecidableEq (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (C C' : Matrix s s ℂ)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ) :
    (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ) :=
  localSubstitutionMap p (unitLabelsOver Y)
    (reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ (expLinkC q A)
      (nestedPhase p q A))
    (reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
      (nestedPhase p q A))
    (barRow C C' (reconstructionInC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b μ
      (expLinkC q (-A)) (nestedPhase p q (-A))))
    (barRow C C' (reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N') Y ((L : ℝ) ^ k)⁻¹ b h
      (nestedPhase p q (-A))))

variable (p γ w ρ) in
/-- **`sub_{Y,B}` at level `k`** ([NL1, eq:rg-step-local-substitution]): the algebra map of
`reconstructionSubstitutionMap`, i.e. `localSubstitution` at the unit labels over `Y` and the
reconstruction rows. -/
def reconstructionSubstitution {sc : ℕ}
    [DecidableEq (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (C C' : Matrix s s ℂ)
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] (b μ h q : ℝ)
    (A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ) :
    ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ) :=
  ExteriorAlgebra.map (reconstructionSubstitutionMap (sc := sc) p γ w ρ C C' Y b μ h q A)

/-- **`sub_{Y,B}` costs no norm at the weights of the first localization** ([NL1,
eq:rg-step-substitution-bound] with [RN1, Proposition 7.1]): for a Hermitian Clifford family of at
most four-dimensional spin matrices, `|w₃| ≤ 6`, `|ρ| ≤ 1`, the imaginary-part and curvature
bounds `𝔦, q_d ≤ 1` of `A`, `b ≥ b₀ > 0`, `0 ≤ μ ≤ 1`, `|h| ≤ 1` and charge-conjugation matrices
with row sums at most `1`, the rows have sums at most `C_T = reconstructionRowConstant L b₀`, and
`‖sub_{Y,B} F‖ ≤ ‖F‖` in the weights `(C_T e^{-1/4}; e^{-1/4} / 2, e^{-1/4+ε} / 2)`. -/
theorem weightedCoeffNorm_reconstructionSubstitution_le {sc : ℕ}
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N'))] (C C' : Matrix s s ℂ)
    (hC' : ∀ α, ∑ β, ‖C' α β‖ ≤ 1) (hC : ∀ α, ∑ β, ‖C α β‖ ≤ 1)
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hL : Odd L) (hL1 : 1 < L) (hN' : 1 < N')
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hs : Fintype.card s ≤ 4)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ : |ρ| ≤ 1)
    {A : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 1 → ℂ} {q 𝔦 qd : ℝ}
    (h𝔦0 : 0 ≤ 𝔦) (h𝔦1 : 𝔦 ≤ 1) (hqd0 : 0 ≤ qd) (hqd1 : qd ≤ 1)
    (hIm : ∀ l, ‖q * (A l).im‖ ≤ 𝔦 / (L : ℝ) ^ k)
    (hA : ∀ P : CubicalCell (Fin (2 + 1) → ZMod (L ^ k * N')) (Fin (2 + 1)) 2,
      ‖(q : ℂ) * CubicalCochain.coboundary (fun ν ↦ p (Pi.single ν 1)) 1 A P‖ ≤
        qd / (L : ℝ) ^ (2 * k))
    (Y : Set (Fin (2 + 1) → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)] {b μ h b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : b₀ ≤ b) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hh : |h| ≤ 1)
    {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (F : ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2 → ℂ)) :
    weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2))
        (legWeight (reconstructionRowConstant L b₀ * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2)
          (e ^ (-1 / 4 + ε) / 2))
        (reconstructionSubstitution p γ w ρ C C' Y b μ h q A F) ≤
      weightedCoeffNorm
        (Pi.basisFun ℂ (FirstLeg (L ^ k * N') sc s (Fin (2 + 1) → ZMod N') ×ₗ Fin 2))
        (legWeight (reconstructionRowConstant L b₀ * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ) / 2)
          (e ^ (-1 / 4 + ε) / 2)) F := by
  have hM : 0 ≤ reconstructionRowConstant L b₀ := by
    unfold reconstructionRowConstant
    have := (Real.exp_pos 6).le
    have := (Real.exp_pos 1).le
    have := (Real.exp_pos (3 / 2)).le
    have : 0 ≤ b₀⁻¹ := inv_nonneg.2 hb₀.le
    positivity
  have hEY : ∀ a ∈ unitLabelsOver (s := s) Y, ∀ c, torusCoarse (L ^ k) N' c = a.1 → c ∈ Y :=
    fun a ha ↦ (mem_filter.1 ha).2
  exact weightedCoeffNorm_localSubstitution_le_firstWeights p _ hM
    (fun a ha ↦ sum_norm_reconstructionInC_nestedPhase_le_constant hp hL hL1 hN' hw hγ hγγ hs hw3
      hρ h𝔦0 h𝔦1 hqd0 hqd1 hIm hA Y hb₀ hb hμ0 hμ1 a (hEY a ha))
    (fun a ha ↦ sum_norm_reconstructionOutC_nestedPhase_le_constant hp hL hγ hγγ hs hw3 hρ h𝔦0
      h𝔦1 hIm Y hb₀ hb hh a (hEY a ha))
    (fun a ha ↦ sum_norm_barRow_reconstructionInC_nestedPhase_le_constant C C' hC' hC hp hL hL1
      hN' hw hγ hγγ hs hw3 hρ h𝔦0 h𝔦1 hqd0 hqd1 hIm hA Y hb₀ hb hμ0 hμ1 a (hEY a ha))
    (fun a ha ↦ sum_norm_barRow_reconstructionOutC_nestedPhase_le_constant C C' hC' hC hp hL hγ
      hγγ hs hw3 hρ h𝔦0 h𝔦1 hIm Y hb₀ hb hh a (hEY a ha)) he he1 hε F

end Reconstruction

end AbelianGauge.Extraction
