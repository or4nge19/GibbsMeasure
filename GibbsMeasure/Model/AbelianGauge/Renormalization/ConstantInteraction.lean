/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantDisc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivitySum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseCovariance

/-!
# Reconstructed interactions about constant torus connections

The actual contour mean fields control the sum of the coarse quadratic change, normalized
mass pairing, and substituted polymer activities. A common constant for the two Grassmann
legs precedes the mesh, volume, and holonomies. The mass contribution cancels the fine-site
and chamber multiplicities, and the polymer count supplies a coarse-volume bound.
For even activities and positive reference mass, the normalized Berezin remainder is at most
`exp R - 1`, where `R` is the explicit sum of these three estimates; it is at most `2 R` when
`R ≤ 1`. The covariance bound is derived from the real coarse operator.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac LatticeGauge ExteriorAlgebra
open AbelianGauge AbelianGauge.Extraction

namespace AffineSignedPerm

/-- A mesh-independent disc controls the complete reconstructed interaction. Both legs are
actual mean fields; their contraction bounds follow from the constant-connection theorem.
The activity estimate and numerical weight comparisons imply an explicit norm bound `R` and,
for even activities and positive reference mass, the normalized Berezin remainder bounds. -/
theorem exists_constant_contour_interaction_bounds
    {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin 2 → Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ}
    (hγ : ∀ q ν, (γ q ν).IsHermitian)
    (hγγ : ∀ q ν ξ, γ q ν * γ q ξ + γ q ξ * γ q ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl : ℝ} (hbl : 0 < bl) :
    ∃ K ≥ 1, ∀ (L : ℕ) [NeZero L], Odd L →
      ∀ (k J : ℕ) [NeZero J] [LinearOrder ((Fin 3 → ZMod J) × s)]
      [LinearOrder (((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s)]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin 2 → Fin 3 → ℝ) (μ b : ℝ), 0 ≤ μ → μ ≤ 1 → bl ≤ b → b ≤ 1 →
      ∀ ε : ℝ, 0 < ε →
      ∀ A : Fin 2 → LatticeLink (Fin 3 → ZMod (L ^ k * J)) (Fin 3) → ℝ,
      (∀ q l, ‖A q l‖ ≤ ε / (L : ℝ) ^ k) →
      ∀ a : ℝ, 0 ≤ a → ∀ t : ℂ, t ∈ ball (0 : ℂ) (292 * ε * K)⁻¹ →
      let β := torusBlockIndex (L ^ k) J (ι := Fin 3)
      let η : ℝ := (L ^ k : ℕ)⁻¹
      let z := fun q l ↦ (constantLink (fun ν ↦ θ q ν / (L ^ k : ℕ)) l : ℂ)
      let c := fun q l ↦ Complex.I *
        (A q ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ)
      let ψ := fun q x ↦ Circle.toUnits (Circle.exp
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ q l.dir / (L ^ k : ℕ))))
      let U := fun q u x ↦ Units.mk0 (Complex.exp (u * (Complex.I *
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ)) (A q) : ℂ))))
          (Complex.exp_ne_zero _)
      let H := fun q u ↦ meanFieldC p (γ q) w ρ β η b μ
        (fun l ↦ z q l * Complex.exp (u * c q l)) (ψ q * U q u)
      let D := fun u ↦ (b : ℂ) •
        (1 : Matrix ((Fin 3 → ZMod J) × s) ((Fin 3 → ZMod J) × s) ℂ) -
        (b : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3) ↦ β v.1)
          (fun v ↦ (ψ 0 * U 0 u) v.1) * H 0 u)
      ∀ (Y : Finset (Fin 3 → ZMod J)) (𝒮 : Finset (Finset (Fin 3 → ZMod J))),
      (∀ X ∈ 𝒮, X ⊆ Y ∧ X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod J)).induce (X : Set _)).Connected) →
      ∀ (Ω : Type*) (dom : Set Ω)
      (E : Finset (Fin 3 → ZMod J) → Ω → ExteriorAlgebra ℂ
        ((((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s) ×ₗ Fin 2 → ℂ))
      (κ B h : ℝ), Polymer.decay₀ ≤ κ → 0 ≤ B → 3 * b * K * a ≤ h →
      activityNorm (fun _ ↦ h) κ (Polymer.size J) dom E ≤ ENNReal.ofReal B →
      ∀ ζ ∈ dom, ∀ m : ℂ,
      let W := gaussianForm (D t - D 0) +
        ExteriorAlgebra.map (pairMap (H 0 t)ᵀ (H 1 t)ᵀ)
          (gaussianForm (@diagonal _ ℂ LinearOrder.toDecidableEq _ fun _ ↦
            m / (((L ^ k : ℕ) : ℂ) ^ 3 * Fintype.card (SignedPerm (Fin 3)))) +
            ∑ X ∈ 𝒮, E X ζ)
      let R := 584 * Fintype.card ((Fin 3 → ZMod J) × s) * a ^ 2 *
          (b + 9 / 2 * b ^ 2 * K) * ε * K * ‖t‖ +
        Fintype.card s * (J : ℝ) ^ 3 * ‖m‖ * (3 * b * K * a) ^ 2 +
        B * Polymer.count₀ * Y.card
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a) W
        ≤ R ∧
      ∀ (hμpos : 0 < μ) (ha1 : 1 ≤ a),
      Fintype.card s * (J : ℝ) ^ 3 * (b⁻¹ + μ⁻¹) ≤ a →
      ∀ (hEven : ∀ X ∈ 𝒮, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)),
      letI : Fact (∀ _ : ((Fin 3 → ZMod J) × s) ×ₗ Fin 2, 0 < a) :=
        ⟨fun _ ↦ zero_lt_one.trans_le ha1⟩
      let V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2))
          (fun _ ↦ a) := ⟨W, by
        apply Subalgebra.add_mem
        · exact mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)
        · apply map_mem_even
          exact Subalgebra.add_mem _
            (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _))
            (Subalgebra.sum_mem _ hEven)⟩
      let r := ‖berezin (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (D 0)) * WeightedEven.val _ _ (NormedSpace.exp V)) /
          (D 0).det - 1‖
      r ≤ Real.exp R - 1 ∧ (R ≤ 1 → r ≤ 2 * R) := by
  classical
  have hex (q : Fin 2) := exists_meanFieldC_constant_contour_disc_bounds
    (n := 2) (by omega) (by omega) (hγ q) (hγγ q) hw hρ hw0 hbl
  choose K hK hbound using hex
  let K' := max (K 0) (K 1)
  have hKK (q : Fin 2) : K q ≤ K' := by
    fin_cases q
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hK' : 1 ≤ K' := (hK 0).trans (hKK 0)
  refine ⟨K', hK', ?_⟩
  intro L _ hL k J _ _ _ p hp θ μ b hμ hμ1 hb hb1 ε hε A hA a ha t ht
    β η z c ψ U H D Y 𝒮 h𝒮 Ω dom E κ B h hκ hB hh hE ζ hζ m W R
  have hb0 : 0 ≤ b := (hbl.trans_le hb).le
  have hK0 : 0 ≤ K' := zero_le_one.trans hK'
  have hK00 : 0 ≤ K 0 := zero_le_one.trans (hK 0)
  have htq (q : Fin 2) : t ∈ ball (0 : ℂ) (292 * ε * K q)⁻¹ := by
    apply (ball_subset_ball ?_) ht
    exact inv_anti₀ (by have := hK q; positivity)
      (mul_le_mul_of_nonneg_left (hKK q) (by positivity))
  have hd (q : Fin 2) := hbound q L hL k J p hp (θ q) μ b hμ hμ1 hb hb1 ε hε
    (A q) (hA q) a ha t (htq q)
  have hrow (q : Fin 2) (i) : ∑ j, ‖H q t i j‖ ≤ 3 * b * K' :=
    (hd q).2.1 i |>.trans (mul_le_mul_of_nonneg_left (hKK q) (by positivity))
  have hcol (q : Fin 2) (i) : ∑ j, ‖(H q t)ᵀ j i‖ * a ≤ 3 * b * K' * a := by
    simpa only [transpose_apply, ← sum_mul] using mul_le_mul_of_nonneg_right (hrow q i) ha
  have hint := weightedCoeffNorm_map_massForm_add_sum_le_count₀
    (H 0 t)ᵀ (H 1 t)ᵀ E Y 𝒮 h𝒮 hκ hB (by positivity) hh (fun _ ↦ ha) hE
    (hcol 0) (hcol 1) hζ m
  have hquad : weightedCoeffNorm
      (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2))
      (fun _ ↦ a) (gaussianForm (D t - D 0)) ≤
      584 * Fintype.card ((Fin 3 → ZMod J) × s) * a ^ 2 *
        (b + 9 / 2 * b ^ 2 * K') * ε * K' * ‖t‖ := by
    refine (hd 0).2.2.trans ?_
    gcongr <;> exact hKK 0
  have hnorm : weightedCoeffNorm
      (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a) W ≤ R :=
    ((weightedCoeffNorm_add_le (fun _ ↦ ha) _ _).trans
      (add_le_add hquad hint)).trans_eq (add_assoc _ _ _).symm
  refine ⟨hnorm, ?_⟩
  intro hμpos ha1 hcov hEven V r
  let : Fact (∀ _ : ((Fin 3 → ZMod J) × s) ×ₗ Fin 2, 0 < a) :=
    ⟨fun _ ↦ zero_lt_one.trans_le ha1⟩
  let φ := fun x : Fin 3 → ZMod (L ^ k * J) ↦ Circle.exp
    (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
      (fun l ↦ θ 0 l.dir / (L ^ k : ℕ)))
  have hV : ‖V‖ ≤ R := hnorm
  have hgauss := norm_berezin_torusMeanField_mul_exp_div_det_sub_one_le
    p (γ 0) w ρ (constantLink (fun ν ↦ θ 0 ν / (L ^ k : ℕ))) φ
    (hbl.trans_le hb) hμpos (hγ 0) hρ.le (fun i ↦ (hw0 i).le) hw ha1 hcov V
  have hD0 : D 0 = (b : ℂ) • 1 - (b : ℂ) •
      (blockAverage (s := s)
        (fun v : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3) ↦ β v.1)
        (fun v ↦ φ v.1) * meanField p (γ 0) w ρ
          (constantLink (fun ν ↦ θ 0 ν / (L ^ k : ℕ))) β φ η b μ) := by
    have hU : U 0 0 = 1 := by
      ext x
      simp [U]
    simp only [D, H, hU, mul_one, zero_mul, Complex.exp_zero,
      meanField, blockAverage, ψ, φ, z]
  have hr : r ≤ Real.exp R - 1 := by
    have h := hgauss.trans (sub_le_sub_right (Real.exp_le_exp.mpr hV) 1)
    simpa only [r, hD0] using h
  exact ⟨hr, fun hsmall ↦ hr.trans
    (Real.exp_sub_one_le_two_mul ((norm_nonneg V).trans hV) hsmall)⟩

end AffineSignedPerm
