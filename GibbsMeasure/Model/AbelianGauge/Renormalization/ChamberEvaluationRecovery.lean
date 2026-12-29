/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationLocal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationTransport
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarMeanFieldRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionTranspose
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerGeometry

/-!
# The reconstruction identity of the evaluation maps at the step

Route step B2 of thm:rgnl-current-step (QED3.tex 31a47c5 l.12789–12794: "The reconstruction left
inverse gives, on every local first expression, `ev_1 sub_{Y,B} = ev_f`. This follows on the `Ψ`
generators from `T_k(B) H_k(B) = 1` and on the old generators from their definition"), with
l.10918–10928 (the local substitution under evaluation) and l.9064–9089 (the two rows and the
local identity). The print's condition "`χ = δ_{α,B} ψ` on these boundary pairs" holds for its
`ev_1`, `ev_f` by the definition of `H_k^#` (l.11379–11383, l.10625–10628); at the carrier it is
the matching `chamberPairQuotient_lastBond` of two Hölder conventions at the boundary pairs.

* `AbelianGauge.neg_smul_chamberGamma_mul_mul_smul`: RN1's charge conjugation `𝖢 = i γ₂` in
  conjugation form, `𝖢⁻¹ γ_μ 𝖢 = -γ_μᵀ`; `barRow_reconstructionInC_chamberGamma`,
  `barRow_reconstructionOutC_chamberGamma`: the barred rows of the substitution are the rows of the
  transposed representation `-γᵀ`.
* `AbelianGauge.barRow_reconstruction_mul_barMeanFieldC_eq_one`: the barred recovery
  `(T̄^{(1)} + T̄^{(2)} δ̄) H̄_k = 1` at the reversed connection, from `T_k H_k = 1` of `-γᵀ`
  (`barMeanFieldC_eq_meanFieldC`, `transpose_blockedOperatorC`).
* `AbelianGauge.pairMap_reconstructionSubstitutionMap_chamberPairQuotient`: the row identity `hR`
  at the chamber data, for every connection `B` at which `F_∞(B)` is invertible.
* `AbelianGauge.secondEvaluation_reconstructionSubstitutionMap_chamber`: hence the reconstruction
  identity of the evaluation maps on `loc Y` at such `B` (the premise `hrec` of
  `map_sum_finiteActivity_eq`, with `secondEvaluation_reconstructionSubstitution_eq_of_mem_map`).
* `AbelianGauge.exists_chargeCeiling_secondEvaluation_reconstructionSubstitution_chamberStep`:
  `hrec` at the background `𝒯 + A_χ` of the step, a THEOREM in the frame of route step B1, with
  `F_∞(𝒯 + A_χ)` invertible by INV-k (`exists_chargeCeiling_isUnit_det_chamberStep`).
* `AbelianGauge.cubeIndex_torusCoarse`: the cube map `cubeIndex M K` of the coarse sites satisfies
  the data condition `hcube` of the theorem at the step's sides.

## References

* QED3.tex 31a47c5: l.9064–9089, l.10612–10641, l.10888–10928, l.11376–11408, l.12789–12794.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra
open scoped Kronecker

namespace AbelianGauge

open Function CubicalCell ChamberDirac AffineSignedPerm Extraction LatticeGauge
  LatticeGauge.Abelian

/-- `𝖢⁻¹ 𝖢 = 1` for RN1's charge conjugation `𝖢 = i γ₂`, `𝖢⁻¹ = -i γ₂`. -/
theorem neg_smul_chamberGamma_mul_smul :
    -(Complex.I • chamberGamma 1) * (Complex.I • chamberGamma 1) = 1 := by
  rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    chamberGamma_mul_self, neg_one_smul, neg_neg]

/-- **RN1's charge conjugation in conjugation form**: for `𝖢 = i γ₂` (`𝖢⁻¹ = -i γ₂`),
`𝖢⁻¹ γ_μ 𝖢 = -γ_μᵀ` (`chargeConj_mul_chamberGamma_mul_transpose` and `γ_μᵀ γ_μᵀ = 1`). -/
theorem neg_smul_chamberGamma_mul_mul_smul (μ : Fin 3) :
    -(Complex.I • chamberGamma 1) * chamberGamma μ * (Complex.I • chamberGamma 1) =
      -(chamberGamma μ)ᵀ := by
  have h := chargeConj_mul_chamberGamma_mul_transpose μ
  rw [neg_smul] at h
  have ht : (chamberGamma μ)ᵀ * (chamberGamma μ)ᵀ = 1 := by
    rw [← transpose_mul, chamberGamma_mul_self, transpose_one]
  calc -(Complex.I • chamberGamma 1) * chamberGamma μ * (Complex.I • chamberGamma 1)
      = -(Complex.I • chamberGamma 1) * chamberGamma μ * (Complex.I • chamberGamma 1) *
          ((chamberGamma μ)ᵀ * (chamberGamma μ)ᵀ) := by rw [ht, Matrix.mul_one]
    _ = -(chamberGamma μ)ᵀ := by rw [← Matrix.mul_assoc, h, Matrix.neg_mul, Matrix.one_mul]

section Barred

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {B : Type*} [DecidableEq B]
  [Fintype B] (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ : ℝ) (β : X → B) (Y : Set X)
  [DecidablePred (· ∈ Y)] (η b μ h : ℝ)

/-- **The barred first row is the first row of the transposed representation**: with RN1's
charge conjugation `𝖢 = i γ₂`, `𝖢⁻¹ T^{(1)}(γ) 𝖢 = T^{(1)}(-γᵀ)`. -/
theorem barRow_reconstructionInC_chamberGamma (z : CubicalCell X (Fin 3) 1 → ℂ) (ψ : X → ℂˣ) :
    barRow (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (reconstructionInC p chamberGamma w ρ β Y η b μ z ψ) =
      reconstructionInC p (fun ν ↦ -(chamberGamma ν)ᵀ) w ρ β Y η b μ z ψ := by
  rw [barRow, spinConj_reconstructionInC p chamberGamma w ρ β Y η b μ
    neg_smul_chamberGamma_mul_smul z ψ]
  congr 1
  funext ν
  exact neg_smul_chamberGamma_mul_mul_smul ν

/-- **The barred second row is the second row of the transposed representation**. -/
theorem barRow_reconstructionOutC_chamberGamma (ψ : X → ℂˣ) :
    barRow (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (reconstructionOutC p chamberGamma w ρ β Y η b h ψ) =
      reconstructionOutC p (fun ν ↦ -(chamberGamma ν)ᵀ) w ρ β Y η b h ψ := by
  rw [barRow, spinConj_reconstructionOutC p chamberGamma w ρ β Y η b h
    neg_smul_chamberGamma_mul_smul ψ]
  congr 1
  funext ν
  exact neg_smul_chamberGamma_mul_mul_smul ν

/-- **The barred recovery** (QED3.tex 31a47c5 l.10918–10926, "and the barred relation";
[RN1, thm:reconstruction (iv)] barred): at the reversed connection `z⁻¹` and phases `ψ⁻¹`, the
barred rows `𝖢⁻¹ T^{(i)} 𝖢` of the substitution and the Hölder quotient of `z⁻¹` recover the
barred field map `H̄_k(z, ψ)` wherever `F_∞(z, ψ)` is invertible: `H̄_k` is the field map of the
transposed representation `-γᵀ` at `(z⁻¹, ψ⁻¹)` (`barMeanFieldC_eq_meanFieldC`), and so is the
barred row; `F_∞` of `-γᵀ` at `(z⁻¹, ψ⁻¹)` is the transpose of `F_∞(z, ψ)`. -/
theorem barRow_reconstruction_mul_barMeanFieldC_eq_one
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hβ : Surjective β) (hb : b ≠ 0) (hh : h ≠ 0)
    (z : CubicalCell X (Fin 3) 1 → ℂ) (ψ : X → ℂˣ)
    (hF : IsUnit (blockedOperatorC p chamberGamma w ρ β η b μ z ψ).det) :
    (barRow (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
          (reconstructionInC p chamberGamma w ρ β Y η b μ z⁻¹ ψ⁻¹) +
        barRow (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
          (reconstructionOutC p chamberGamma w ρ β Y η b h ψ⁻¹) * holderQuotientC p h z⁻¹) *
      barMeanFieldC p chamberGamma w ρ β η b μ z ψ = 1 := by
  rw [barRow_reconstructionInC_chamberGamma, barRow_reconstructionOutC_chamberGamma,
    barMeanFieldC_eq_meanFieldC p chamberGamma w ρ β η b μ z ψ hw]
  refine reconstructionInC_add_reconstructionOutC_mul_meanFieldC p _ w ρ β Y η b μ h z⁻¹ ψ⁻¹ hβ
    hb hh ?_
  rw [← transpose_blockedOperatorC p chamberGamma w ρ β η b μ z ψ hw, det_transpose]
  exact hF

end Barred

/-- A chamber site is not its neighbour across the last bond (the bond reverses the sign
`r.left (r.right 0)`). -/
theorem ne_chamberNeighbor_last {X : Type*} [AddCommGroup X] (p : (Fin 3 → ℤ) →+ X)
    (x : X × SignedPerm (Fin 3)) : x ≠ chamberNeighbor p x (Fin.last 3) := by
  intro h
  have h2 := congrArg (fun y : X × SignedPerm (Fin 3) ↦ y.2.left (x.2.right 0)) h
  simp only [chamberNeighbor_snd] at h2
  rw [left_mul_wallReflection_last_right] at h2
  rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h' | h' <;> rw [h'] at h2
  · exact absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) h2) (by norm_num)
  · rw [neg_neg] at h2
    exact absurd (congrArg (fun u : ℤˣ ↦ (u : ℤ)) h2) (by norm_num)

/-- The nested phases of the reversed connection are the inverse phases. -/
theorem nestedPhase_neg {L k N' : ℕ} [NeZero L] [NeZero N']
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N'))) (q : ℝ)
    (A : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) :
    nestedPhase p q (-A) = (nestedPhase p q A)⁻¹ := by
  funext c
  simp only [nestedPhase, expPhaseC_neg, Pi.inv_apply]

/-- The link field of the reversed connection is the inverse link field. -/
theorem linkPhaseC_neg {n : ℕ} {X : Type*} (q : ℝ)
    (B : LatticeLink X (Fin (n + 1)) → ℂ) : linkPhaseC q (-B) = (linkPhaseC q B)⁻¹ := by
  funext b
  simp only [linkPhaseC, Pi.neg_apply, Pi.inv_apply, mul_neg, Complex.exp_neg]

/-- **The cube map of the coarse sites** (the data condition `hcube`): the cubes of side `M` of
the coarse sites of `(ℤ/ℓN')³` are the cubes of side `ℓ M` of the fine sites. -/
theorem cubeIndex_torusCoarse {ι : Type*} {ℓ N' M K : ℕ} [NeZero ℓ] [NeZero N']
    (x : ι → ZMod (ℓ * N')) :
    cubeIndex M K (EuclideanSpace.torusCoarse ℓ N' x) = cubeIndex (ℓ * M) K x := by
  funext μ
  simp only [cubeIndex, EuclideanSpace.torusCoarse]
  rw [ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (x μ))), Nat.div_div_eq_div_mul]

/-- **The row identity `hR` at the chamber data** (QED3.tex 31a47c5 l.10918–10928 and
l.12789–12794): on the torus `(ℤ/L^k N')³`, `T = L^k N' ≥ 3`, cubes of side `sc ≥ 1`, for the
chamber spinors (`γ = chamberGamma`, balanced weights `w`, `𝖢 = i γ₂`), `b ≠ 0`, the Hölder scale
`η_k^α = (1/L^k)^α` and a connection `B` at which `F_∞(B)` is invertible: the evaluation of the old
legs `R = fromCols 0 (evalMatrix H_k(B) δ_B)`, `R̄ = fromCols 0 (evalMatrix H̄_k(B) δ_{-B})`
(`δ = chamberPairQuotient`) after the reconstruction substitution `sub_{Y,B}` is the unit reading
`fromCols 1 0` plus `R` on the span of the unit labels over `Y` and the old legs. The unbarred
identity is `T_Y^{(1)} + T_Y^{(2)} δ = T_k` with `T_k H_k = 1`
(`reconstructionInC_add_reconstructionOutC_mul_meanFieldC`), matched at the boundary pairs by
`chamberPairQuotient_lastBond`; the barred one is
`barRow_reconstruction_mul_barMeanFieldC_eq_one`. -/
theorem pairMap_reconstructionSubstitutionMap_chamberPairQuotient {L k N' sc : ℕ} [NeZero L]
    [NeZero N'] [LinearOrder (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N'))]
    (hT : 3 ≤ L ^ k * N') (hsc : 1 ≤ sc) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ) {b : ℝ} (hb : b ≠ 0) (μ q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
      (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
      (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (Y : Set (Fin 3 → ZMod (L ^ k * N'))) [DecidablePred (· ∈ Y)]
    {A : Set (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N'))}
    (hA : ∀ a, Sum.inl a ∈ A → a ∈ unitLabelsOver Y)
    {v : FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ A) :
    pairMap (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α B)))
        (fromCols 0 (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α (-B))))
        (reconstructionSubstitutionMap (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) Y b μ
          ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) q (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) v) =
      pairMap (fromCols 1 0) (fromCols 1 0) v +
        pairMap (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α B)))
          (fromCols 0 (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
            (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
            (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α (-B))))
          v := by
  have hβ : Surjective (EuclideanSpace.torusCoarse (ι := Fin 3) (L ^ k) N') :=
    torusCoarse_surjective
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ = ((L : ℝ) ^ k)⁻¹ := by rw [Nat.cast_pow]
  have hL0 : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hh : (1 / ((L ^ k : ℕ) : ℝ)) ^ α ≠ 0 := (Real.rpow_pos_of_pos (by positivity) α).ne'
  have hpair : ∀ x : ChamberSite (L ^ k * N'),
      x ≠ chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3) ∧
        ZMod.torusSupDist x.1 (chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3)).1 ≤
          sc := fun x ↦
    ⟨ne_chamberNeighbor_last _ x, (torusSupDist_chamberNeighbor_last_le_one hT x).trans hsc⟩
  have hF' : IsUnit (blockedOperatorC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
      (EuclideanSpace.torusCoarse (L ^ k) N') ((L : ℝ) ^ k)⁻¹ b μ (linkPhaseC q B)
      (chamberSitePhase L k q B)).det := by
    rw [← torusBlockIndex_siteCast_rfl_eq_torusCoarse, ← hη]
    exact hF
  rw [reconstructionSubstitutionMap]
  refine pairMap_localSubstitutionMap_eq_of_mul_eq_one (ZMod.torusCast (L ^ k * N')) _ _ _ _ _ _
    _ _ _ (holderQuotientC (ZMod.torusCast (L ^ k * N')) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α)
      (linkPhaseC q B))
    (holderQuotientC (ZMod.torusCast (L ^ k * N')) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α)
      (linkPhaseC q (-B))) hpair
    (fun y ↦ chamberPairQuotient_lastBond L k sc hT q α B y.1 (hpair y.1) y.2)
    (fun y ↦ chamberPairQuotient_lastBond L k sc hT q α (-B) y.1 (hpair y.1) y.2) ?_ ?_ hA hv
  · rw [torusBlockIndex_siteCast_rfl_eq_torusCoarse, hη]
    exact reconstructionInC_add_reconstructionOutC_mul_meanFieldC _ _ w ρ _ Y _ b μ _ _ _ hβ hb
      hh hF'
  · rw [torusBlockIndex_siteCast_rfl_eq_torusCoarse, hη, expLinkC_neg, nestedPhase_neg,
      linkPhaseC_neg]
    exact barRow_reconstruction_mul_barMeanFieldC_eq_one _ w ρ _ Y _ b μ _ hw hβ hb hh _ _ hF'

/-- **The reconstruction identity of the evaluation maps at the chamber data** (QED3.tex 31a47c5
l.12789–12794, the premise `hrec` of `map_sum_finiteActivity_eq` at lane C9's second
localization): under the hypotheses of `pairMap_reconstructionSubstitutionMap_chamberPairQuotient`
and for a cube map `cube` of the coarse sites with `cube ∘ torusCoarse = cubeIndex sc K`, on
`loc Y` (the images under `map inr` of the elements whose unit labels lie over `Y`) the evaluation
with the unit insertion `Φ₀` after the reconstruction substitution `sub_{Y,B}` is the evaluation
with the insertion `Φ`: at `(Φ₀, Φ) = (Ψ^c, Ψ^f)` this is `ev_1 ∘ sub_{Y,B} = ev_f` (label L5 of
`secondEvaluation`: the identity holds on the local first expressions only, as printed). -/
theorem secondEvaluation_reconstructionSubstitutionMap_chamber {L k N' K sc : ℕ} [NeZero L]
    [NeZero N'] [LinearOrder (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N'))]
    (hT : 3 ≤ L ^ k * N') (hsc : 1 ≤ sc) {w : Fin 4 → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ) {b : ℝ} (hb : b ≠ 0) (μ q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
      (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
      (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K)
    (hcube : ∀ x, cube (EuclideanSpace.torusCoarse (L ^ k) N' x) = cubeIndex sc K x)
    {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ₀ Φ : (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
    (Y : Finset (Fin 3 → ZMod K))
    {x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))}
    (hx : x ∈ Submodule.map (ExteriorAlgebra.map (LinearMap.inr ℂ
        (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
        (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))).toLinearMap
      (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) | cube v.1 ∈ Y} ∪
        Set.range Sum.inr)).toSubmodule) :
    secondEvaluation Φ₀ Φ (fromCols 1 0) (fromCols 1 0)
        (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α B)))
        (fromCols 0 (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α (-B))))
        (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id
          (reconstructionSubstitutionMap (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
            (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            {x | cubeIndex sc K x ∈ Y} b μ ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) q
            (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)))) x) =
      secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
        (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α B)))
        (fromCols 0 (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * N')) chamberGamma w ρ
          (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹ b μ
          (linkPhaseC q B) (chamberSitePhase L k q B)) (chamberPairQuotient L k sc q α (-B))))
        x := by
  refine secondEvaluation_reconstructionSubstitution_eq_of_mem_map (γ := chamberGamma) (w := w)
    (ρ := ρ) (p := ZMod.torusCast (L ^ k * N')) (β₁ := EuclideanSpace.torusCoarse (L ^ k) N')
    (q := q) cube hcube (fun _ ↦ rfl) Φ₀ Φ _ _ _ _ b μ _ _ Y (fun v hv ↦ ?_) hx
  refine pairMap_reconstructionSubstitutionMap_chamberPairQuotient hT hsc hw ρ hb μ q α B hF _
    (fun a ha ↦ ?_) hv
  have hu : cube a.1 ∈ Y := by
    rcases ha with ⟨u, hu, hua⟩ | ⟨l, hl⟩
    · rw [← Sum.inl_injective hua]
      exact hu
    · exact (Sum.inr_ne_inl hl).elim
  simp only [unitLabelsOver, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq]
  intro c hc
  rw [← hcube c, hc]
  exact hu

/-- **`hrec` at the background of the step, a theorem** (route step B2 of thm:rgnl-current-step,
QED3.tex 31a47c5 l.12789–12794 at the background `B = 𝒯 + A_χ`, l.10612–10641): for `ρ > 0`, odd
`L` with `L^{3/4} ≥ 8/3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and the block basis `b` there are a charge
ceiling `ē₀ > 0` and a cube threshold `M₀` (uniform in the level, as the print needs,
l.6250–6252; also uniform in the side `M ≥ M₀`, which is more than the print's order, where `M` is
fixed before `ē₀`) such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, side `M ≥ 9`
(`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, `A' ∈ Dom_{k+1}`, `𝒞' ∈ 𝔛_{k+1}` at the
charge `L^{1/2} q`, printed mass `μ = L^k m₀ ∈ [0, 1]`, character `α_χ`, cube map `cube` with
`cube ∘ torusCoarse = cubeIndex (L^k M) (L K')` (`cubeIndex_torusCoarse`: `cube = cubeIndex M`),
insertions `Φ₀`, `Φ` and polymer `Y`: on `loc Y` the evaluation `secondEvaluation Φ₀ Φ` with the
readings `R`, `R̄` at `𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ` (lane C9-B's order) after
the reconstruction substitution `sub_{Y, 𝒯 + A_χ}` (chamber data of the chain: `𝖢 = i γ₂`,
`b_k`, the printed mass `L^k m₀`, the Hölder scale `(1/L^k)^α`) is `secondEvaluation Φ Φ`. At
`(Φ₀, Φ) = (Ψ^c, Ψ^f)`: `ev_1 ∘ sub_{Y,B} = ev_f` on the local first expressions. No premise
beyond the frame: `F_∞(𝒯 + A_χ)` is invertible by INV-k. -/
theorem exists_chargeCeiling_secondEvaluation_reconstructionSubstitution_chamberStep {ρ : ℝ}
    (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → 9 ≤ M → 13 ≤ K' → L ∣ M →
      Odd (M / L) → 4 * L < M → M₀ ≤ M →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ μ m₀ : ℝ, μ = (L : ℝ) ^ k * m₀ → 0 ≤ μ → μ ≤ 1 →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        (cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod (L * K')),
        (∀ x, cube (EuclideanSpace.torusCoarse (L ^ k) (L * (M * K')) x) =
          cubeIndex (L ^ k * M) (L * K') x) →
      ∀ (E : Type*) [AddCommGroup E] [Module ℂ E]
        (Φ₀ Φ : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) × E)
        (Y : Finset (Fin 3 → ZMod (L * K')))
        (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))),
      x ∈ Submodule.map (ExteriorAlgebra.map (LinearMap.inr ℂ
          (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))).toLinearMap
        (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2) |
          cube v.1 ∈ Y} ∪ Set.range Sum.inr)).toSubmodule →
      secondEvaluation Φ₀ Φ (fromCols 1 0) (fromCols 1 0)
          (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K'))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
            (chamberPairQuotient L k (L ^ k * M) q α
              ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))))
          (fromCols 0 (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K'))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
            (chamberPairQuotient L k (L ^ k * M) q α
              (-((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))))
          (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id
            (reconstructionSubstitutionMap (ZMod.torusCast (L ^ k * (L * (M * K'))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (Complex.I • chamberGamma 1)
              (-(Complex.I • chamberGamma 1)) {x | cubeIndex (L ^ k * M) (L * K') x ∈ Y}
              (blockPenaltyCoeff L k) (((L ^ k : ℕ) : ℝ) * m₀) ((1 / ((L ^ k : ℕ) : ℝ)) ^ α) q
              (fun c ↦ ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
                (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                  chamberSeamField (L ^ k * (L * (M * K'))) αχ)
                (LatticeLink.equivCubicalCell.symm c)))) x) =
        secondEvaluation Φ Φ (fromCols 1 0) (fromCols 1 0)
          (fromCols 0 (evalMatrix (meanFieldC (ZMod.torusCast (L ^ k * (L * (M * K'))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
            (chamberPairQuotient L k (L ^ k * M) q α
              ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))))
          (fromCols 0 (evalMatrix (barMeanFieldC (ZMod.torusCast (L ^ k * (L * (M * K'))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x))
            ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ))
            (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
                chamberPhotonField L (k + 1) (M * K')
                  (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))
            (chamberPairQuotient L k (L ^ k * M) q α
              (-((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) (M * K')
                (show L ^ k * (L * (M * K')) = L ^ (k + 1) * (M * K') by ring) A' +
              (connectionScale L (L ^ k) (M * K') (C', 0)).1 +
                chamberSeamField (L ^ k * (L * (M * K'))) αχ)))))
          x := by
  have hγ : ∀ μ, (chamberGamma μ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  obtain ⟨ē₀, hē₀, M₀, H⟩ := exists_chargeCeiling_isUnit_det_chamberStep hγ
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) sum_smul_bondDirection_standard
    standardWeights_pos hρ L hL hL38 hε hε' hα0 hα1 bE
  refine ⟨ē₀, hē₀, M₀, fun q hq hqē M k K' _ _ hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' μ m₀ hμ
    hμ0 hμ1 αχ _ cube hcube E _ _ Φ₀ Φ Y x hx ↦ ?_⟩
  have hF := (H q hq hqē M k K' hk hM hK' hLM hodd h4L hM₀ A' hA' C' hC' αχ μ hμ0 hμ1).1
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast three_le_of_odd_of_le_rpow hL hL38
  have hL1 : (1 : ℝ) < L := by linarith
  have hb : blockPenaltyCoeff L k ≠ 0 :=
    (lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1))
      (sub_le_blockPenaltyCoeff hL1 hk)).ne'
  have hT : 3 ≤ L ^ k * (L * (M * K')) :=
    calc 3 ≤ M := by omega
      _ ≤ M * K' := Nat.le_mul_of_pos_right M (NeZero.pos K')
      _ ≤ L * (M * K') := Nat.le_mul_of_pos_left _ (NeZero.pos L)
      _ ≤ L ^ k * (L * (M * K')) := Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) k)
  have hμ' : ((L ^ k : ℕ) : ℝ) * m₀ = μ := by rw [hμ]; push_cast; ring
  rw [hμ']
  exact secondEvaluation_reconstructionSubstitutionMap_chamber hT
    (Nat.pos_of_ne_zero (NeZero.ne _)) sum_smul_bondDirection_standard ρ hb μ q α _ hF cube hcube
    Φ₀ Φ Y hx

end AbelianGauge
