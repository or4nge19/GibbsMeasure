/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantHolderDisc
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivitySum
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseCovariance
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Interactions with field and Hölder generators

The contour mean fields substitute for ψ and barred ψ; their transported Hölder quotients
substitute for χ and barred χ. Separate field and Hölder weights control all mixed monomials
on the existing exterior algebra over the sum of the site and pair indices. The resulting
interaction and normalized Berezin remainder are bounded by coarse volume, with no pair-count
factor. The mass form uses only the field generators and retains its fine-measure cancellation.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac LatticeGauge ExteriorAlgebra
open AbelianGauge AbelianGauge.Extraction

namespace AffineSignedPerm

/-- The actual contour substitutions of field and Hölder generators control the full
interaction, including arbitrary mixed activities. The two generator species have separate
weights. Neither the number of pairs nor the fine volume enters the activity bound. -/
theorem exists_constant_contour_holder_interaction_bounds
    {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin 2 → Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ α : ℝ}
    (hγ : ∀ q ν, (γ q ν).IsHermitian)
    (hγγ : ∀ q ν ξ, γ q ν * γ q ξ + γ q ξ * γ q ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl : ℝ} (hbl : 0 < bl)
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ K ≥ 1, ∃ C ≥ 0, ∀ (L : ℕ) [NeZero L], Odd L →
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
      ∀ (Q : Type*) [Fintype Q]
      [LinearOrder ((((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s) ⊕ (Q × s))]
      (fst snd : Q → (Fin 3 → ℤ) × SignedPerm (Fin 3)),
      (∀ q, max ‖(fst q).1 - (snd q).1‖ 1 ≤ (L ^ k : ℕ)) →
      let δ := fun r ↦ Matrix.holderQuotient (s := s)
        (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2))
        (fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (L ^ k : ℕ)) ^ α)
        (fun q ↦ (Circle.exp (∑ ν, θ r ν / (L ^ k : ℕ) *
          ((snd q).1 ν - (fst q).1 ν)) : ℂ) * Complex.exp (t * (Complex.I *
            (Abelian.contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p (fst q).1)
              ((snd q).1 - (fst q).1) (A r) : ℂ))))
      let P := fun r ↦ fromCols (H r t)ᵀ (δ r * H r t)ᵀ
      ∀ (Y : Finset (Fin 3 → ZMod J)) (𝒮 : Finset (Finset (Fin 3 → ZMod J))),
      (∀ X ∈ 𝒮, X ⊆ Y ∧ X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod J)).induce (X : Set _)).Connected) →
      ∀ (Ω : Type*) (dom : Set Ω)
      (E : Finset (Fin 3 → ZMod J) → Ω → ExteriorAlgebra ℂ
        (((((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
      (κ B hψ hχ : ℝ), Polymer.decay₀ ≤ κ → 0 ≤ B →
      3 * b * K * a ≤ hψ → b * C * a ≤ hχ →
      activityNorm (fun g ↦ Sum.elim (fun _ ↦ hψ) (fun _ ↦ hχ) (ofLex g).1)
        κ (Polymer.size J) dom E ≤ ENNReal.ofReal B →
      ∀ ζ ∈ dom, ∀ m : ℂ,
      let W := gaussianForm (D t - D 0) +
        ExteriorAlgebra.map (pairMap (H 0 t)ᵀ (H 1 t)ᵀ)
          (gaussianForm (@diagonal _ ℂ LinearOrder.toDecidableEq _ fun _ ↦
            m / (((L ^ k : ℕ) : ℂ) ^ 3 * Fintype.card (SignedPerm (Fin 3))))) +
        ExteriorAlgebra.map (pairMap (P 0) (P 1)) (∑ X ∈ 𝒮, E X ζ)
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
        · apply Subalgebra.add_mem
          · exact mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)
          · exact map_mem_even _
              (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _))
        · exact map_mem_even _ (Subalgebra.sum_mem _ hEven)⟩
      let r := ‖berezin (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (D 0)) * WeightedEven.val _ _ (NormedSpace.exp V)) /
          (D 0).det - 1‖
      r ≤ Real.exp R - 1 ∧ (R ≤ 1 → r ≤ 2 * R) := by
  classical
  have hex (q : Fin 2) := exists_meanFieldC_constant_contour_disc_bounds
    (n := 2) (by omega) (by omega) (hγ q) (hγγ q) hw hρ hw0 hbl
  choose K hK hbound using hex
  have hexχ (q : Fin 2) := exists_sum_norm_holderQuotient_mul_meanFieldC_constant_contour_le
    (hγ q) (hγγ q) hw hρ hw0 hbl hα0 hα1
  choose Kχ hKχ C hC hholder using hexχ
  let K' := max (max (K 0) (K 1)) (max (Kχ 0) (Kχ 1))
  let C' := max (C 0) (C 1)
  have hKK (q : Fin 2) : K q ≤ K' := by
    apply le_trans _ (le_max_left _ _)
    fin_cases q
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hKKχ (q : Fin 2) : Kχ q ≤ K' := by
    apply le_trans _ (le_max_right _ _)
    fin_cases q
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hCC (q : Fin 2) : C q ≤ C' := by
    fin_cases q
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hK' : 1 ≤ K' := (hK 0).trans (hKK 0)
  have hC' : 0 ≤ C' := (hC 0).trans (hCC 0)
  refine ⟨K', hK', C', hC', ?_⟩
  intro L _ hL k J _ _ _ p hp θ μ b hμ hμ1 hb hb1 ε hε A hA a ha t ht
    β η z c ψ U H D Q _ _ fst snd hshort δ P Y 𝒮 h𝒮 Ω dom E κ B hψ hχ
    hκ hB hhψ hhχ hE ζ hζ m W R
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
  have htqχ (q : Fin 2) : t ∈ ball (0 : ℂ) (292 * ε * Kχ q)⁻¹ := by
    apply (ball_subset_ball ?_) ht
    exact inv_anti₀ (by have := hKχ q; positivity)
      (mul_le_mul_of_nonneg_left (hKKχ q) (by positivity))
  have hrowχ (r : Fin 2) (q : Q × s) : ∑ j, ‖(δ r * H r t) q j‖ ≤ b * C' :=
    (hholder r L hL k J p hp (θ r) μ b hμ hμ1 hb hb1 ε hε (A r) (hA r) t
      (htqχ r) fst snd q (hshort q.1)).trans
        (mul_le_mul_of_nonneg_left (hCC r) hb0)
  have hcolχ (r : Fin 2) (q : Q × s) :
      ∑ j, ‖(δ r * H r t)ᵀ j q‖ * a ≤ b * C' * a := by
    simpa only [transpose_apply, ← sum_mul] using
      mul_le_mul_of_nonneg_right (hrowχ r q) ha
  let weights : (((((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s) ⊕
      (Q × s)) ×ₗ Fin 2) → ℝ :=
    fun g ↦ Sum.elim (fun _ ↦ hψ) (fun _ ↦ hχ) (ofLex g).1
  have hcols (r : Fin 2) (i) : ∑ j, ‖P r j i‖ * a ≤ weights (toLex (i, r)) := by
    cases i with
    | inl i => exact (hcol r i).trans hhψ
    | inr q => exact (hcolχ r q).trans hhχ
  have hactivity : weightedCoeffNorm
      (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a)
      (ExteriorAlgebra.map (pairMap (P 0) (P 1)) (∑ X ∈ 𝒮, E X ζ)) ≤
        B * Polymer.count₀ * Y.card := by
    rw [map_sum]
    calc
      _ ≤ ∑ X ∈ 𝒮, weightedCoeffNorm
          (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a)
          (ExteriorAlgebra.map (pairMap (P 0) (P 1)) (E X ζ)) :=
        weightedCoeffNorm_sum_le (fun _ ↦ ha) _ _
      _ ≤ ∑ X ∈ 𝒮, B * Real.exp (-κ * Polymer.size J X) := by
        apply sum_le_sum
        intro X _
        exact (weightedCoeffNorm_map_pairMap_le (P 0) (P 1) (fun _ ↦ ha)
          (hcols 0) (hcols 1) _).trans ((activityNorm_le_iff hB).mp hE X ζ hζ)
      _ = B * ∑ X ∈ 𝒮, Real.exp (-κ * Polymer.size J X) := (mul_sum _ _ _).symm
      _ ≤ B * (Polymer.count₀ * Y.card) := mul_le_mul_of_nonneg_left
        (Polymer.sum_exp_neg_mul_size_le_mul_card Y 𝒮 h𝒮 hκ) hB
      _ = _ := (mul_assoc _ _ _).symm
  have hmass := weightedCoeffNorm_map_massForm_torus_le (H 0 t)ᵀ (H 1 t)ᵀ m
    (by positivity : 0 ≤ 3 * b * K' * a) (fun _ ↦ ha) (hcol 0) (hcol 1)
  have hquad : weightedCoeffNorm
      (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2))
      (fun _ ↦ a) (gaussianForm (D t - D 0)) ≤
      584 * Fintype.card ((Fin 3 → ZMod J) × s) * a ^ 2 *
        (b + 9 / 2 * b ^ 2 * K') * ε * K' * ‖t‖ := by
    refine (hd 0).2.2.trans ?_
    gcongr <;> exact hKK 0
  have hnorm : weightedCoeffNorm
      (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a) W ≤ R :=
    (weightedCoeffNorm_add_le (fun _ ↦ ha) _ _).trans
      (add_le_add ((weightedCoeffNorm_add_le (fun _ ↦ ha) _ _).trans
        (add_le_add hquad hmass)) hactivity)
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
