/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalInsertionAmplification

/-!
# The a priori bound of the polynomials on the diagonal tori

QED3.tex 31a47c5:3756–3768 (eq:diag-polynomial-apriori): "Apply the coordinate bound to each
`Y_a`, absorb the extra character and use amplification. For any fixed box `B₀` there are
constants `C_P`, `k_P` and a volume threshold with
`sup_{supp β ⊂ B₀} |μ_i^t(φ_β P)| ≤ C_P γ_{t,i}(k_P)`, `t ≥ 0`", from the normal form
eq:diag-polynomial-normal-form (:3725–3730) `Z_T[Φ P] = ∑_a b_a Z_T[Φ φ_{β_a} Y_a]`.

* `AbelianGauge.character_smul_mem_boxObs`, `character_smul_mem_boxObsEven`: **`𝒢(B)` and
  `𝒢^{ev}(B)` are closed under the curvature characters** `φ_β = e^{i⟨β, dÂ⟩}` with `supp β` in
  the plaquettes of `B` (locality: the faces of a plaquette of `B` are links of `B`; the gauge
  equation: `d ∘ d = 0`; the growth: `|φ_β| = 1`; evenness: a scalar factor);
  `AbelianGauge.exp_pairing_mem_boxObsEven`: the exponential moments `e^{⟨β, F⟩}` of a box are in
  `𝒢^{ev}(B)` (the admissibility clause of eq:diag-tilted-domination, :3384–3388; the theorem
  eq:diag-tilted-domination itself is `diag_tilted_domination`, DiagonalTiltedDomination).
* `AbelianGauge.integrable_berezin_smul_coverTwist_liftRead`,
  `chamberFunctional_smul_coverTwist_liftRead_sum`: **linearity of `μ_i^t` on the
  `𝒢^{ev}(B)` integrands** of a box embedded in the torus, with a bounded measurable bosonic
  factor (the growth eq:slab-box-growth gives the integrability of every reading).
* `AbelianGauge.diag_amplification_character`: **the single-term step** ("absorb the extra
  character and use amplification"): for `G ∈ 𝒢^{ev}(B)` with the coordinate bound `C` in `B`,
  `sup_{supp β ⊂ B} |μ_i^t(φ_β G)| ≤ C γ_{t,i}(k)` (thm:diag-amplification at `φ_β G`,
  `CoordinateBound.character`).
* `AbelianGauge.diag_polynomial_apriori_of_normalForm`: **reduction of eq:diag-polynomial-apriori
  to eq:diag-polynomial-normal-form** (NOT the source statement): if an integrand `P` has, on the
  tori `D_i` in the presentation of `μ_i^t`, the normal form
  `Z[Φ(F) P] = ∑_a b_a Z[Φ(F) φ_{β_a} Y_a]` for every bounded measurable bosonic factor `Φ(F)` (a
  function of the field strength, :3657), with `Y_a ∈ 𝒢^{ev}(B)` of coordinate bounds `C_a` in one
  box `B` containing the supports of the `β_a` and `B₀`, then
  `sup_{supp β ⊂ B₀} |μ_i^t(φ_β P)| ≤ (∑_a |b_a| C_a) γ_{t,i}(k)`, with the threshold and `k` of
  thm:diag-amplification at the radius of `B` (the source's `k_P`). The normal form on `D_i`
  (:3720–3754) is `diag_polynomial_normalForm`, the coordinate bounds
  `C_a = 2^{|S_a|/2} ‖X'_{Y_a}‖` of its terms `Y_a = G'_{X'_{Y_a}} ∈ 𝒫₁(c)` (:3522, transported)
  are `twoLayer_coordinateBound`, and the assembled eq:diag-polynomial-apriori is
  `diag_polynomial_apriori` (all three in DiagonalPolynomialNormalForm, which imports this file).

## References

* [QED3] `QED3/QED3.tex` (31a47c5), §subsec:diag-two-layers, eq:diag-polynomial-normal-form,
  eq:diag-polynomial-apriori.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge RandomField

namespace AbelianGauge

/-! ### The curvature characters of a box -/

section Character

variable {n : ℕ} {s : Type*} [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **`𝒢(B)` is closed under the curvature characters of `B`** (QED3.tex 31a47c5:3756–3757,
"absorb the extra character"): for `G ∈ 𝒢(B)` and real `β` on a finite set `P` of plaquettes of
`B`, `Â ↦ e^{i⟨β, dÂ⟩} G(Â) ∈ 𝒢(B)`. The character reads only the faces of the plaquettes of `B`,
which are links of `B` (`coboundary_eq_of_eqOn_boxCells`); it is gauge invariant (`d ∘ d = 0`),
measurable (`measurable_coboundary_eval`) and of modulus one. -/
theorem character_smul_mem_boxObs {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (P : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)))
    (hP : ∀ σ ∈ P, cellSet σ ⊆ cube y ρ)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) :
    (fun Â ↦ Complex.exp ((∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
      Complex.I) • G Â) ∈ boxObs s r y ρ := by
  obtain ⟨hl, hs, hm, hg, C, ε, hC, hε, hb⟩ := hG
  have hloc : ∀ Â Â' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ,
      (∀ b ∈ cellsIn (cube y ρ) 1, Â b = Â' b) →
      ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ =
        ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â' σ := by
    intro Â Â' h
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσ' : σ ∈ cellsIn (cube y ρ) (1 + 1) := hP σ hσ
    rw [cellsIn_cube_eq_boxCells] at hσ'
    rw [coboundary_eq_of_eqOn_boxCells (fun b hb ↦ h b (by rwa [cellsIn_cube_eq_boxCells])) hσ']
  have hgauge : ∀ (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) Â,
      ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1
        (Â - coboundary (fun i ↦ Pi.single i 1) 0 l) σ =
        ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ := by
    intro l Â
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_sub, Pi.sub_apply, coboundary_coboundary, Pi.zero_apply, sub_zero]
  have hφm : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ ↦
      Complex.exp ((∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
        Complex.I) :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (Finset.measurable_sum _
      fun σ _ ↦ measurable_const.mul (measurable_coboundary_eval _ σ))).mul_const _)
  refine ⟨fun Â Â' h ↦ ?_, fun Â Ψ h ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_, C, ε, hC, hε,
    fun Â Ψ ↦ ?_⟩
  · simp only [hloc Â Â' h, hl Â Â' h]
  · simp only [map_smul, hs Â Ψ h, smul_zero]
  · simp only [map_smul, smul_eq_mul]
    exact hφm.mul (hm Ψ)
  · simp only [map_smul, smul_eq_mul, hgauge l Â, mul_assoc, hg l Â Ψ]
  · simp only [map_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hb Â Ψ

/-- **`𝒢^{ev}(B)` is closed under the curvature characters of `B`**
(`character_smul_mem_boxObs`; a scalar factor keeps the even part). -/
theorem character_smul_mem_boxObsEven {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y ρ)
    (P : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)))
    (hP : ∀ σ ∈ P, cellSet σ ⊆ cube y ρ)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) :
    (fun Â ↦ Complex.exp ((∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) *
      Complex.I) • G Â) ∈ boxObsEven s r y ρ :=
  ⟨character_smul_mem_boxObs hG.1 P hP β, Submodule.mem_pi.2 fun Â _ ↦
    Submodule.smul_mem _ _ (Submodule.mem_pi.1 hG.2 Â (Set.mem_univ _))⟩

/-- **The exponential moments of a box are even local observables** (QED3.tex 31a47c5:3384–3388,
the admissibility clause of eq:diag-tilted-domination: "`G = e^{⟨β,F⟩}` supported in `B` … is an
admissible local integrand, since `⟨β,F⟩ ≤ ‖β‖² + ¼ ∑_{supp β} F_σ²`"): for real `β` on a finite
set `P` of plaquettes of `B`, `Â ↦ e^{⟨β, dÂ⟩} · 1 ∈ 𝒢^{ev}(B)`, with the growth constants
`C = e^{‖β‖²}`, `‖β‖² = ∑_{σ ∈ P} β_σ²`, and `ε = 1/4`. -/
theorem exp_pairing_mem_boxObsEven {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    (P : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1)))
    (hP : ∀ σ ∈ P, cellSet σ ⊆ cube y ρ)
    (β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) :
    (fun Â ↦ algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
      (Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℂ)) ∈
        boxObsEven s r y ρ := by
  obtain ⟨⟨-, h1s, -, h1g, -⟩, -⟩ := one_mem_boxObsEven (s := s) r y ρ
  have hcoeff : ∀ (a : ℂ) Ψ, coverCoeff Ψ (algebraMap ℂ (ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) a) =
      a * coverCoeff Ψ 1 := fun a Ψ ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
  have hloc : ∀ Â Â' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ,
      (∀ b ∈ cellsIn (cube y ρ) 1, Â b = Â' b) →
      ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ =
        ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â' σ := by
    intro Â Â' h
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσ' : σ ∈ cellsIn (cube y ρ) (1 + 1) := hP σ hσ
    rw [cellsIn_cube_eq_boxCells] at hσ'
    rw [coboundary_eq_of_eqOn_boxCells (fun b hb ↦ h b (by rwa [cellsIn_cube_eq_boxCells])) hσ']
  have hgauge : ∀ (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ) Â,
      ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1
        (Â - coboundary (fun i ↦ Pi.single i 1) 0 l) σ =
        ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ := by
    intro l Â
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_sub, Pi.sub_apply, coboundary_coboundary, Pi.zero_apply, sub_zero]
  have hm : Measurable fun Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ ↦
      ((Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (Real.measurable_exp.comp (Finset.measurable_sum _
      fun σ _ ↦ measurable_const.mul (measurable_coboundary_eval _ σ)))
  have hfin : (cellsIn (cube y ρ) (1 + 1)).Finite := by
    rw [cellsIn_cube_eq_boxCells]
    exact finite_boxCells_coordFrame _ _ _
  have hle : ∀ Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ,
      ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ ≤ ∑ σ ∈ P, β σ ^ 2 + 1 / 4 *
        ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 := by
    intro Â
    have h1 : ∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ ≤
        ∑ σ ∈ P, (β σ ^ 2 + 1 / 4 * coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2) :=
      Finset.sum_le_sum fun σ _ ↦ by
        nlinarith [sq_nonneg (β σ - coboundary (fun i ↦ Pi.single i 1) 1 Â σ / 2)]
    have h2 : ∑ σ ∈ P, coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 ≤
        ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 := by
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun σ hσ ↦ hfin.mem_toFinset.2 (hP σ hσ))
        fun _ _ _ ↦ sq_nonneg _
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    linarith
  refine ⟨⟨fun Â Â' h ↦ by simp only [hloc Â Â' h], fun Â Ψ h ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_,
    Real.exp (∑ σ ∈ P, β σ ^ 2), 1 / 4, (Real.exp_pos _).le, by norm_num, fun Â Ψ ↦ ?_⟩,
    Submodule.mem_pi.2 fun Â _ ↦ Subalgebra.algebraMap_mem _ _⟩
  · have h0 := h1s Â Ψ h
    simp only [Pi.one_apply] at h0
    simp only [hcoeff, h0, mul_zero]
  · simp only [hcoeff]
    exact hm.mul measurable_const
  · have h1 := h1g l Â Ψ
    simp only [Pi.one_apply] at h1
    simp only [hcoeff, hgauge l Â]
    rw [mul_assoc, h1]
  · have hc1 : ‖coverCoeff Ψ (1 : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))‖ ≤ 1 := by
      rw [coverCoeff_one]
      split_ifs <;> simp
    simp only [hcoeff]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) *
          ‖coverCoeff Ψ (1 : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))‖ ≤
          Real.exp (∑ σ ∈ P, β σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ) :=
        mul_le_of_le_one_right (Real.exp_pos _).le hc1
      _ ≤ Real.exp (∑ σ ∈ P, β σ ^ 2 + 1 / 4 * ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1),
          coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2) := Real.exp_le_exp.2 (hle Â)
      _ = Real.exp (∑ σ ∈ P, β σ ^ 2) * Real.exp ((1 / 2 - 1 / 4) * ∑ᶠ σ ∈
          cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring

end Character

/-! ### Linearity of the functionals on the box observables -/

section Linearity

variable {n : ℕ} {s X : Type*} [Fintype s] [DecidableEq s] [AddCommGroup X] [Fintype X]
  [DecidableEq X] [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

omit [Fintype s] [DecidableEq s] [Fintype X] [DecidableEq X] in
/-- **A diagonal map of unit weights keeps `𝒢(B)`** (`coverCoeff_map_coverScale`: it multiplies
the coefficient `a_Ψ` by `∏_{q ∈ Ψ} w q`, of modulus one). -/
theorem map_coverScale_mem_boxObs {w : CoverGen n s → ℂ} (hw : ∀ q, ‖w q‖ = 1) {r : ℝ}
    {y : Fin (n + 1) → ℝ} {ρ : ℝ} {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ) :
    (fun Â ↦ ExteriorAlgebra.map (coverScale w) (G Â)) ∈ boxObs s r y ρ := by
  obtain ⟨hl, hs, hm, hg, C, ε, hC, hε, hb⟩ := hG
  refine ⟨fun Â Â' h ↦ by simp only [hl Â Â' h], fun Â Ψ h ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_,
    C, ε, hC, hε, fun Â Ψ ↦ ?_⟩
  · simp only [coverCoeff_map_coverScale, hs Â Ψ h, mul_zero]
  · simp only [coverCoeff_map_coverScale]
    exact measurable_const.mul (hm Ψ)
  · simp only [coverCoeff_map_coverScale, mul_assoc, hg l Â Ψ]
  · simp only [coverCoeff_map_coverScale, norm_mul, norm_prod, hw, Finset.prod_const_one,
      one_mul]
    exact hb Â Ψ

omit [Fintype s] [DecidableEq s] [Fintype X] [DecidableEq X] in
/-- **A diagonal map of unit weights keeps `𝒢^{ev}(B)`.** -/
theorem map_coverScale_mem_boxObsEven {w : CoverGen n s → ℂ} (hw : ∀ q, ‖w q‖ = 1) {r : ℝ}
    {y : Fin (n + 1) → ℝ} {ρ : ℝ} {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y ρ) :
    (fun Â ↦ ExteriorAlgebra.map (coverScale w) (G Â)) ∈ boxObsEven s r y ρ :=
  ⟨map_coverScale_mem_boxObs hw hG.1, Submodule.mem_pi.2 fun Â _ ↦
    ExteriorAlgebra.map_mem_even _ (Submodule.mem_pi.1 hG.2 Â (Set.mem_univ _))⟩

omit [Fintype s] [DecidableEq s] [Fintype X] [DecidableEq X]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] in
/-- The weights of a covering trivialization have modulus one. -/
theorem norm_coverTwistWeight (b : (Fin (n + 1) → ℤ) → Circle) (q : CoverGen n s) :
    ‖coverTwistWeight b q‖ = 1 := by
  unfold coverTwistWeight
  split_ifs
  · exact Circle.norm_coe _
  · rw [norm_inv, Circle.norm_coe, inv_one]

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-- **The Berezin integral of a tilted reading of a box observable is integrable** ([QED3,
§subsec:slab-local], the growth eq:slab-box-growth, QED3.tex 31a47c5:1484–1487): for
`G ∈ 𝒢^{ev}(B)` with `B` embedded in the torus, a bounded measurable bosonic factor `Φ` and any
covering presentation `b`, `c ↦ ∫dψ e^{-S} Φ(c) G(c)` is integrable for the Maxwell measure. The
reading `coverTwist p b ∘ liftRead p` of `G` is the unsigned reading of the rescaled observable
(`map_coverScale_mem_boxObsEven`), measurable with the growth of `G` over the plaquettes of `B`
(`measurable_repr_quotRead_of_mem_admissible`,
`exists_weightedCoeffNorm_quotRead_le_of_mem_admissible`), which the embedding bounds by the sum
over all plaquettes of the torus (`Embeds.injOn_cellsIn`). -/
theorem integrable_berezin_smul_coverTwist_liftRead (hr : 0 < r) (b : (Fin (n + 1) → ℤ) → Circle)
    {y : Fin (n + 1) → ℝ} {R : ℝ} {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y R)
    (hE : Embeds p.ker (cube y R)) {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ}
    (hΦ : Measurable Φ) {K : ℝ} (hK : ∀ c, ‖Φ c‖ ≤ K) :
    MeasureTheory.Integrable (fun c ↦ ExteriorAlgebra.berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -ExteriorAlgebra.gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Φ c • coverTwist p b (liftRead p G c)))) (maxwellMeasure p r) := by
  have hG' := map_coverScale_mem_boxObsEven (norm_coverTwistWeight b) hG
  have hadm := mem_admissible_of_mem_boxObsEven (Γ := ⊥) hG' subset_rfl
    fun _ hγ h0 ↦ absurd ((AddSubgroup.mem_bot).1 hγ) h0
  have hread : ∀ c, coverTwist p b (liftRead p G c) =
      quotRead p r (fun Â ↦ ExteriorAlgebra.map (coverScale (coverTwistWeight b)) (G Â)) c :=
    fun _ ↦ rfl
  have hfin : (cellsIn (cube y R) (1 + 1)).Finite := by
    rw [cellsIn_cube_eq_boxCells]
    exact finite_boxCells_coordFrame _ _ _
  obtain ⟨C, ε, hC, hε, hε', hgr⟩ := exists_weightedCoeffNorm_quotRead_le_of_mem_admissible hadm
    hfin p
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  refine integrable_berezin_of_norm_repr_le p γ w ρ M τ hr (fun S ↦ ?_) (C := K * C) hε
    (fun c S ↦ ?_)
  · simp only [hread, map_smul, Finsupp.smul_apply, smul_eq_mul]
    exact hΦ.mul (measurable_repr_quotRead_of_mem_admissible hr hadm subset_rfl p S)
  · have hsum : ∑ᶠ σ ∈ cellsIn (cube y R) (1 + 1),
        fieldStrength _ r 1 c ⟨p σ.site, σ.dirs⟩ ^ 2 ≤ ∑ σ, fieldStrength _ r 1 c σ ^ 2 := by
      rw [finsum_mem_comp_eq_sum_indicator_image hfin (hE.injOn_cellsIn (1 + 1))
        (fun σ ↦ fieldStrength _ r 1 c σ ^ 2)]
      exact Finset.sum_le_sum fun σ _ ↦ Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) σ
    rw [hread, map_smul, Finsupp.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
    refine mul_le_mul (hK c) (((ExteriorAlgebra.norm_repr_le_weightedCoeffNorm _ S).trans
      (hgr c)).trans ?_) (norm_nonneg _) hK0
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum
      (by linarith))) hC

/-- **Linearity of the tilted functionals on the box observables**: for finitely many
`G_a ∈ 𝒢^{ev}(B)`, `B` embedded in the torus, and a bounded measurable bosonic factor `Φ`, the
functional of the reading of `∑_a G_a` is the sum of the functionals
(`integrable_berezin_smul_coverTwist_liftRead`, `chamberFunctional_sum`). This is the linearity
used by the proof of prop:diag-two-layer-principle (QED3.tex 31a47c5:3569–3570, "`o_i^t(X) =
μ_i^t(G_X)` is a unital linear functional"; the linearity of `X ↦ G_X` it also needs is
`weylInsertion_add`, `weylInsertion_smul`, DiagonalNearHermitian) and the passage from an
identity of integrands `P = ∑_a b_a φ_{β_a} Y_a` to the normal form
eq:diag-polynomial-normal-form. -/
theorem chamberFunctional_smul_coverTwist_liftRead_sum (hr : 0 < r)
    (b : (Fin (n + 1) → ℤ) → Circle) {y : Fin (n + 1) → ℝ} {R : ℝ} {ι : Type*} (T : Finset ι)
    {G : ι → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : ∀ a ∈ T, G a ∈ boxObsEven s r y R)
    (hE : Embeds p.ker (cube y R)) {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ}
    (hΦ : Measurable Φ) {K : ℝ} (hK : ∀ c, ‖Φ c‖ ≤ K) :
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (fun Â ↦ ∑ a ∈ T, G a Â) c)) =
      ∑ a ∈ T, chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • coverTwist p b
        (liftRead p (G a) c)) := by
  have h : (fun c ↦ Φ c • coverTwist p b (liftRead p (fun Â ↦ ∑ a ∈ T, G a Â) c)) =
      fun c ↦ ∑ a ∈ T, Φ c • coverTwist p b (liftRead p (G a) c) := funext fun c ↦ by
    simp only [liftRead, map_sum, Finset.smul_sum]
  rw [h]
  exact chamberFunctional_sum p γ w ρ M τ r T _ fun a ha ↦
    integrable_berezin_smul_coverTwist_liftRead p γ w ρ M τ hr b (hG a ha) hE hΦ hK

end Linearity

/-! ### The single-term bound -/

open Classical in
/-- **The single-term step of the proof of eq:diag-polynomial-apriori** (QED3.tex
31a47c5:3756–3757, "apply the coordinate bound to each `Y_a`, absorb the extra character and use
amplification"; a lemma, not the printed display):
thm:diag-amplification (`diag_amplification`) at `φ_β G`. With the standing data of
`diag_amplification` (`nᵢ`, `h`, the radius `R`), for every choice `h''`, `k` of
eq:diag-coarse-widths at `R` there is a threshold, quantified before the offsets `A`, the tilt
`O`, `r`, `w`, `ρ`, `M`, the location `z`, the integrand, the character, `t ≥ 0` and the
presentation, after which every `G ∈ 𝒢^{ev}(z + [-R, R]³)` with the coordinate bound `C` there
has `sup_{supp β ⊂ B} |μ_i^t(φ_β G)| ≤ C γ_{t,i}(k)`, `φ_β = e^{i⟨β, dÂ⟩}`, `β` real on a finite
set `P` of plaquettes of the box (`character_smul_mem_boxObsEven`, `CoordinateBound.character`).
The size of `β` does not enter. The instance arguments are those of `diag_amplification`. -/
theorem diag_amplification_character {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (z : Fin 3 → ℝ) (G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
          ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (C : ℝ),
        G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R → CoordinateBound r w ρ M G z R C →
        ∀ P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)), (∀ σ ∈ P, cellSet σ ⊆ cube z R) →
        ∀ β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ,
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                    (fun Â ↦ Complex.exp ((∑ σ ∈ P, β σ *
                      coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • G Â) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          C * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [(diag_amplification hn h8 h𝒟 hh heven h4 R).2.2 h'' k hdiv hL h16 hdvd h4''
    h2k] with i hi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z G C hG
    hC P hP β t ht τ bD hτ hbD
  exact hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M z _ C
    (character_smul_mem_boxObsEven hG P hP β) (hC.character P β) t ht τ bD hτ hbD

/-! ### The reduction to the normal form -/

open Classical in
/-- **Reduction of eq:diag-polynomial-apriori to eq:diag-polynomial-normal-form** (QED3.tex
31a47c5:3725–3730 and :3756–3768; NOT the source statement, which is `diag_polynomial_apriori`,
DiagonalPolynomialNormalForm): with the standing data of `diag_amplification` and the
radius `R` of one box `B = z + [-R, R]³`, for every choice `h''`, `k` of eq:diag-coarse-widths at
`R` (the source's `k_P`: "all support boxes in the finite normal form and `B₀` fit in one fixed
box; its radius determines `k_P`") there is a threshold after which: if an integrand `P` has on
`D_i`, in the presentation `(τ, b)` of `μ_i^t`, the normal form
`Z[Φ(F) P] = ∑_a b_a Z[Φ(F) φ_{β_a} Y_a]` for every bounded measurable bosonic factor `Φ(F)`, a
function of the field strength (eq:diag-polynomial-normal-form with the source's factors,
:3657; the conclusion of `diag_polynomial_normalForm`), with `Y_a ∈ 𝒢^{ev}(B)` of coordinate
bound `C_a` in `B` and the characters `φ_{β_a}` supported in `B`, then for every `β` supported in
plaquettes `B₀` of `B`, `|μ_i^t(φ_β P)| ≤ (∑_a |b_a| C_a) γ_{t,i}(k)`, `t ≥ 0`
(`diag_amplification_character` at `φ_β φ_{β_a} Y_a`, with the factor `Φ(F) = e^{tV_i(F)} φ_β(F)`
read at the lift of `liftRead`). The size of `β` does not enter; at the coordinate bounds
`C_a = 2^{|S_a|/2} ‖X'_{Y_a}‖` of the two-layer polynomials (`twoLayer_coordinateBound`) the sum
is the source's `C_P`. -/
theorem diag_polynomial_apriori_of_normalForm {n : ℕ → ℕ}
    (hn : Filter.Tendsto n Filter.atTop Filter.atTop) (h8 : ∀ᶠ i in Filter.atTop, 8 ∣ n i)
    (h𝒟 : {m : ℕ | ∀ᶠ i in Filter.atTop, m ∣ n i}.Infinite) {h : ℕ} (hh : 0 < h)
    (heven : Even h) (h4 : ∀ᶠ i in Filter.atTop, 4 * h ∣ n i) (R : ℝ) :
    ∀ h'' k : ℕ, h ∣ h'' → 2 * R + 6 * h ≤ h'' → 16 * h'' ≤ k * h → h'' ∣ k * h →
      (∀ᶠ i in Filter.atTop, 4 * h'' ∣ n i) → (∀ᶠ i in Filter.atTop, 2 * (k * h) ∣ n i) →
      ∀ᶠ i in Filter.atTop, ∀ k' : ℕ, n i = 2 * k' → ∀ A : Fin 3 → ℤ, Even (A 0) → Even (A 1) →
      Odd (A 2) →
      ∀ (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 →₀ ℝ))
        (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ),
      (∀ F, AddMonoidAlgebra.lift ℂ _ _ charMonoidHom cO F = O F) →
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, c ∈ frameCell diagFrame A (2 * h) 0 2) →
      ∀ (rO : ℝ) (yO : Fin 3 → ℝ),
      (∀ β ∈ cO.coeff.support, ∀ c ∈ β.support, cellSet c ⊆ cube yO rO) → 8 * rO + 8 < h →
      ∀ r : ℝ, 0 < r → ∀ w : Fin 4 → ℝ, (∀ i, 0 < w i) → ∀ ρ : ℝ, |ρ| < 1 → ∀ M : ℝ,
      ∀ [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))]
        [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        [Fintype (torusWallGroup diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)])]
        [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
        (z : Fin 3 → ℝ) {ι : Type} (T : Finset ι) (b : ι → ℂ)
        (Pa : ι → Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
        (βa : ι → CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ)
        (Y : ι → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
          ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)) (Ca : ι → ℝ),
        (∀ a ∈ T, Y a ∈ boxObsEven (Fin 2 ⊕ Fin 2) r z R) →
        (∀ a ∈ T, CoordinateBound r w ρ M (Y a) z R (Ca a)) →
        (∀ a ∈ T, ∀ σ ∈ Pa a, cellSet σ ⊆ cube z R) →
        ∀ (Pc : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
          ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ))
          (B₀ : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1))),
        (∀ σ ∈ B₀, cellSet σ ⊆ cube z R) →
        ∀ β : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ,
        ∀ t : ℝ, 0 ≤ t →
        ∀ (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) (Fin 3) 1 → Circle) (bD : (Fin 3 → ℤ) → Circle),
        (∀ y ν, τ (linkEquiv (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
          ((2 * k' : ℕ) : ℤ)) y, ν)) = (bD y)⁻¹ * bD (y + Pi.single ν 1)) →
        (∀ y, bD (y + (k' : ℤ) • (Pi.single 0 1 - Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) = -bD y ∧
          bD (y + ((2 * k' : ℕ) : ℤ) • Pi.single 2 1) = -bD y) →
        (∀ Φ : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ)) (Fin 3) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
            ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 ↦
              Φ (fieldStrength _ r 1 c)) →
          (∃ K, ∀ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
            ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
              ‖Φ (fieldStrength _ r 1 c)‖ ≤ K) →
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ Φ (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk'
              (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD
                (liftRead (QuotientAddGroup.mk'
                (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) Pc c)) =
          ∑ a ∈ T, b a * chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
            ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk'
              (diagTorus (k' : ℤ)
              ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                (fun Â ↦ Complex.exp ((∑ σ ∈ Pa a, βa a σ *
                  coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • Y a Â) c))) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
                  ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                    (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                    (fun Â ↦ Complex.exp ((∑ σ ∈ B₀, β σ *
                      coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • Pc Â) c)) /
          chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
            ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
            (fun c ↦ NormedSpace.exp ((t : ℂ) •
              AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
                ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤
          (∑ a ∈ T, ‖b a‖ * Ca a) * Real.exp (2 * t * AddMonoidAlgebra.l1Norm cO * (k : ℝ) ^ 3 +
            (h : ℝ) ^ 3 / 2 * (k : ℝ) ^ 3 * (cubicPressure pauli w ρ M r ![n i / 2, 2 * n i, n i] -
              cubicPressure pauli w ρ M r ![n i, n i, n i])) := by
  intro h'' k hdiv hL h16 hdvd h4'' h2k
  filter_upwards [diag_amplification_character hn h8 h𝒟 hh heven h4 R h'' k hdiv hL h16 hdvd
    h4'' h2k] with i hi
  intro k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w hw ρ hρ M _ _ _ _ z ι T b Pa
    βa Y Ca hY hCY hPa Pc B₀ hB₀ β t ht τ bD hτ hbD hNF
  have hlift : ∀ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
      IsLiftOn (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
        c Set.univ Set.univ (Classical.epsilon (IsLiftOn (QuotientAddGroup.mk' (diagTorus
          (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) c Set.univ Set.univ)) := fun c ↦
    Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add _ _ _) c)
  -- the bosonic factor `Φ(F) = e^{tV_i(F)} φ_β(F)`, read at the lift of `liftRead`
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) (Fin 3) 2 → ℝ) → ℂ, Φ = fun F ↦
    NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A
      (2 * h) ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO)) F *
      Complex.exp ((∑ σ ∈ B₀, β σ * F
        ⟨QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))
          σ.site, σ.dirs⟩ : ℝ) * Complex.I) := ⟨_, rfl⟩
  have hfs : Measurable (fieldStrength (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1) := measurable_fieldStrength
  have hV : Measurable fun F : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
      ((2 * k' : ℕ) : ℤ)) (Fin 3) (1 + 1) → ℝ ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
          ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO)) F := by
    have hc : Continuous fun F : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (k' : ℤ)
        ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Fin 3) (1 + 1) → ℝ ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO)) F :=
      BoundedContinuousFunction.continuous _
    exact hc.measurable
  have hΦm : Measurable (fun c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1 ↦
        Φ (fieldStrength _ r 1 c)) := by
    subst hΦ
    exact (hV.comp hfs).mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (Finset.measurable_sum _ fun σ _ ↦ measurable_const.mul ((measurable_pi_apply _).comp
        hfs))).mul_const _))
  have hΦb : ∃ K, ∀ c : Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus (k' : ℤ)
      ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)) (Pi.single μ 1)) r 1,
        ‖Φ (fieldStrength _ r 1 c)‖ ≤ K := ⟨_, fun c ↦ by
    simp only [hΦ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact BoundedContinuousFunction.norm_coe_le_norm _ _⟩
  -- the character `φ_β` read at the lift is `Φ` divided by the tilt
  have hread : ∀ G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ),
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun c ↦ NormedSpace.exp ((t : ℂ) •
          AddMonoidAlgebra.lift ℂ _ _ charMonoidHom (arrayTilt diagFrame A (2 * h)
            ![2 * (k' : ℤ), 2 * ((2 * k' : ℕ) : ℤ), ((2 * k' : ℕ) : ℤ)] 2 cO))
            (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
              ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
                (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ)))
                (fun Â ↦ Complex.exp ((∑ σ ∈ B₀, β σ *
                  coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • G Â) c)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ)
        ((2 * k' : ℕ) : ℤ))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun c ↦ Φ (fieldStrength _ r 1 c) • coverTwist (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
          ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) bD (liftRead (QuotientAddGroup.mk'
            (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) G c)) := by
    intro G
    refine congrArg (chamberFunctional _ _ w ρ M τ r) (funext fun c ↦ ?_)
    have hsum : ∑ σ ∈ B₀, β σ * coboundary (fun i ↦ Pi.single i 1) 1
        (Classical.epsilon (IsLiftOn (QuotientAddGroup.mk' (diagTorus (k' : ℤ)
          ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))) c Set.univ Set.univ)) σ =
        ∑ σ ∈ B₀, β σ * fieldStrength _ r 1 c
          ⟨QuotientAddGroup.mk' (diagTorus (k' : ℤ) ((2 * k' : ℕ) : ℤ) ((2 * k' : ℕ) : ℤ))
            σ.site, σ.dirs⟩ :=
      Finset.sum_congr rfl fun σ _ ↦ by rw [(hlift c).2 σ (Set.mem_univ _)]
    simp only [liftRead, map_smul, smul_smul, hsum, hΦ]
    rfl
  rw [hread Pc, hNF Φ hΦm hΦb, Finset.sum_div, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
  rw [mul_div_assoc, norm_mul, mul_assoc ‖b a‖, ← hread (fun Â ↦ Complex.exp ((∑ σ ∈ Pa a,
    βa a σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • Y a Â)]
  exact mul_le_mul_of_nonneg_left (hi k' hk' A hA0 hA1 hA2 cO O hO hsupp rO yO hOsupp hrOh r hr w
    hw ρ hρ M z _ (Ca a) (character_smul_mem_boxObsEven (hY a ha) (Pa a) (hPa a ha) (βa a))
    ((hCY a ha).character (Pa a) (βa a)) B₀ hB₀ β t ht τ bD hτ hbD) (norm_nonneg _)

end AbelianGauge
