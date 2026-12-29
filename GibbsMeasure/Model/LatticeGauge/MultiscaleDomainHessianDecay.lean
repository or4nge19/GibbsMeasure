/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoerciveLocal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionOnEntry
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingKernelLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowsNear

/-!
# The torus operator of a domain from the regularity on the domain only

T. Bałaban, CMP 99 (1985), 389: the bounds behind (3.46) of `G = (Δ_a↾Ω₀)⁻¹` (p. 398), with the
operator of the domain read as the Hessian of the action of its plaquettes (CMP 102 (1985), 277,
(5)), under (3.35) on `Ω₀` only (p. 396). The operator of the domain is the compression to the bonds
of `Ω₀` of the torus operator `T + E_P`, `E_P = H_P - ½ Cᴴ C`, which is coercive on the torus and
whose mass part has a bounded block Schur norm from the plaquettes of `Ω₀`; (3.46) itself is in
`MultiscaleDomainGreenDecay`.

* `isLevelBond_zero_of_covariantCurlMatrixOn_ne_of_not_mem`: the curl of the squares outside `P`
  reads only bonds of level `0`, for the bonds of every set;
* `norm_plaquetteHolonomy_sub_one_le_add_two_of_mem`: the plaquette bound on all plaquettes, with
  `ε + 2` (the plaquettes outside `P` have layer `0`);
* `multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ'`: the operator of `S` at the
  print's averages is a compression, every contour choice;
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem`: the torus operator
  `T + E_P` is coercive from the plaquettes of `S` only;
* `exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem`: its mass part has a bounded block Schur
  norm from the plaquettes of `S` only.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- **The curl of the squares outside `P` reads only bonds of level `0`, on every set of bonds**: if
every plaquette outside `P` has a link based outside `S` and `Sᶜ` is more than `3` from `Ω 1`, then
at every entry where the curl on `P` differs from the covariant curl, the bond of a `1`-form
coordinate of any set `T` is a bond of level `0` of `T`. -/
theorem isLevelBond_zero_of_covariantCurlMatrixOn_ne_of_not_mem {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    {S : Finset (ι → ZMod n)} (hS : ∀ x ∉ S, ∀ y ∈ Ω 1, 3 < torusDist x y)
    {P : Finset (LatticePlaquette (ι → ZMod n) ι)}
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {T : Finset (ι → ZMod n)} (r : ((ι → ZMod n) × (ι × ι)) × κ) (i : BondOn T κ)
    (h : covariantCurlMatrixOn (Pi.single · 1) P U r i.1 ≠
      covariantCurlMatrix (Pi.single · 1) U r i.1) :
    IsLevelBond T L k Ω 0 i.1.1.1 i.1.1.2 := by
  obtain ⟨⟨x, μ, ν⟩, c⟩ := r
  have hon : covariantCurlMatrixOn (Pi.single · 1) P U ((x, (μ, ν)), c) i.1 =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν *
        covariantCurlMatrix (Pi.single · 1) U ((x, (μ, ν)), c) i.1 := rfl
  have hne0 : covariantCurlMatrix (Pi.single · 1) U ((x, (μ, ν)), c) i.1 ≠ 0 := fun h0 ↦
    h (by rw [hon, h0, mul_zero])
  have hw : symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν ≠ 1 := fun h1 ↦
    h (by rw [hon, h1, one_mul])
  have hμν : μ ≠ ν := by
    rintro rfl
    exact hne0 (by simp [covariantCurlMatrix])
  obtain ⟨z, hzS, hzx⟩ := exists_not_mem_torusDist_le_one_of_symmPlaquette_ne_one hP hμν hw
  have hy : torusDist x i.1.1.1 ≤ 1 :=
    torusDist_le_one_of_eq_or (eq_or_of_covariantCurlMatrix_apply_ne_zero _ U hne0)
  have hfar : ∀ e : ι → ZMod n, torusDist x e ≤ 2 → layer k Ω e = 0 := fun e he ↦ by
    by_contra h0
    have heΩ : e ∈ Ω 1 := mem_of_le_layer hΩ le_rfl (Nat.one_le_iff_ne_zero.2 h0)
    have h3 := hS z hzS e heΩ
    have hd : torusDist z e ≤ 3 := by
      rw [torusDist_comm] at hzx
      linarith [torusDist_triangle z x e]
    exact absurd hd (not_le.2 h3)
  refine isLevelBond_zero_of_layer_eq_zero i (hfar _ (hy.trans one_le_two)) (hfar _ ?_)
  linarith [torusDist_triangle x i.1.1.1 (i.1.1.1 + Pi.single i.1.1.2 1),
    torusDist_add_single_le i.1.1.1 i.1.1.2]

omit [Fintype κ] [DecidableEq κ] in
/-- **The plaquette bound of `P` on every plaquette, at `ε + 2`**: if every plaquette outside `P`
has a link based outside `S`, `Sᶜ` is more than `1` from `Ω 1` and `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` on `P`,
`ε ≥ 0`, then `‖U(∂p) - 1‖ ≤ (ε + 2) ℓ(p)⁻²` for every plaquette: a plaquette outside `P` has
layer `0`, and `‖u - 1‖ ≤ 2` for a unitary `u`. -/
theorem norm_plaquetteHolonomy_sub_one_le_add_two_of_mem {A : Type*} [CStarAlgebra A] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    {S : Finset (ι → ZMod n)} (hS : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < torusDist x y)
    {P : Finset (LatticePlaquette (ι → ZMod n) ι)}
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε : ℝ} (hε : 0 ≤ ε)
    (hU : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      ε / layerScale L k Ω p.site ^ 2)
    (p : LatticePlaquette (ι → ZMod n) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      (ε + 2) / layerScale L k Ω p.site ^ 2 := by
  by_cases hp : p ∈ P
  · exact (hU p hp).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
  obtain ⟨l, hl, hlS⟩ := hP p hp
  have hd : torusDist p.site l.site ≤ 1 :=
    torusDist_le_one_of_eq_or (μ := p.dir1) (ν := p.dir2)
      (site_eq_or_of_mem_pathLinks_squareWord _ p hl)
  have h0 : layer k Ω p.site = 0 := by
    by_contra h0
    have h1 := hS l.site hlS p.site (mem_of_le_layer hΩ le_rfl (Nat.one_le_iff_ne_zero.2 h0))
    rw [torusDist_comm] at h1
    linarith
  have h2 : ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ 2 := by
    rcases subsingleton_or_nontrivial A with hA | hA
    · rw [Subsingleton.elim (((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1) 0,
        norm_zero]
      norm_num
    · calc _ ≤ ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A)‖ + ‖(1 : A)‖ :=
            norm_sub_le _ _
        _ = 2 := by
            rw [CStarRing.norm_coe_unitary, norm_one]
            norm_num
  rw [layerScale, h0, pow_zero, one_pow, div_one]
  linarith

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator in
/-- `multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ` for every contour choice `F` of
the print's average of the gauge functions. -/
theorem multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ' {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {a γ : ℝ} (ha : 0 ≤ a)
    (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω (fun l ↦ ρ (U l))
      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a γ)
    (hK : ∀ S : Finset (ι → ZMod (towerSize L N K)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)) a))
    (S : Finset (ι → ZMod (towerSize L N K))) (hS : Ω 1 ⊆ S)
    (hsep : ∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y)
    (QS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQS : QS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (QT : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQT : QT = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (E : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ) :
    multiscaleOneFormOperator S L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
        QS a + E.submatrix Subtype.val Subtype.val =
      (multiscaleOneFormOperator univ L k Ω (fun l ↦ ρ (U l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
        QT a + E.submatrix Subtype.val Subtype.val).submatrix
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ))
        (fun i : BondOn S κ ↦ (⟨i.1, Or.inl (mem_univ _)⟩ :
          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) := by
  have hBS := isUnit_multiscaleOperatorOn hgeom ha hγ hQ S
  have hBT := isUnit_multiscaleOperatorOn hgeom ha hγ hQ univ
  have hKS := hK S fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).2 hx
  have hKT := hK univ fun x _ ↦ mem_univ x
  -- the rows of the line sums of the torus that are not rows of `S` vanish on the `1`-forms of `S`
  have hzero : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ¬ IsLevelBond S L k Ω r.1.1.1.1 r.1.1.1.2 r.1.1.2 → ∀ p : BondOn S κ, QT r p.1 = 0 := by
    intro r hr p
    rw [hQT]
    have hT := r.1.2
    have hj : (r.1.1.1.1 : ℕ) = 0 := by
      by_contra hj
      exact hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1,
        IsLevelBond.meets_of_pos hgeom hS (Nat.pos_of_ne_zero hj) hT⟩
    have hends : r.1.1.1.2 ∉ S ∧ r.1.1.1.2 + Pi.single r.1.1.2 1 ∉ S := by
      have hn : ¬ (r.1.1.1.2 ∈ S ∨ r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) •
          (Pi.single r.1.1.2 1 : ι → ZMod (towerSize L N K)) ∈ S) :=
        fun hh ↦ hr ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hh⟩
      simpa only [hj, pow_zero, one_smul, not_or] using hn
    have hp : p.1.1 ≠ (r.1.1.1.2, r.1.1.2) := by
      intro h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rcases p.2 with h' | h'
      · rw [h1] at h'
        exact hends.1 h'
      · rw [h1, h2] at h'
        exact hends.2 h'
    simp only [Matrix.of_apply]
    rw [towerLevelLineSum_entry_eq_zero_of_level_zero b U hj _ _ _ _ hp, Complex.ofReal_zero]
  have hcomp := multiscaleOneFormOperator_eq_submatrix_univ_of_supp
    (Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ))
    hgeom hS hsep (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun x hx i y ↦
      cellKernelMatrix_gaugeAverageKernel_apply_of_layer_zero hgeom F U _ hx i y)
    (fun l ↦ ρ (U l)) hBS hBT hKS hKT QS QT (by rw [hQS, hQT]; ext r p; rfl) hzero
  rw [hcomp, submatrix_add]
  rfl

/-- **The rate conditions at `ν = min λ λ_K / 4`**: the two conditions on the rate of
`Multiscale.exists_rate_of_one_add_le`, at its rate, for every `ϱ ≥ 1 + 16 d log L / min λ λ_K`. -/
theorem log_div_le_and_le_of_one_add_le {d : ℕ} (hd : 1 ≤ d) {L lam lamK ϱ : ℝ} (hL : 1 < L)
    (hlam : 0 < lam) (hlamK : 0 < lamK) (hϱ : 1 + 16 * d * Real.log L / min lam lamK ≤ ϱ) :
    Real.log L / (ϱ - 1) ≤ min lam lamK / 4 ∧
      2 * d * Real.log L ≤ min lam lamK / 4 / 2 * (ϱ - 1) := by
  have hm : 0 < min lam lamK := lt_min hlam hlamK
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 16 * d * Real.log L ≤ (ϱ - 1) * min lam lamK :=
    (div_le_iff₀ hm).1 (by linarith)
  have hpos : 0 < 16 * (d : ℝ) * Real.log L := by positivity
  have hϱ1 : 0 < ϱ - 1 := by
    by_contra hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hm.le]
  have hdl : Real.log L ≤ d * Real.log L := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hϱ1]
    nlinarith
  · nlinarith


section Domain

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **The torus operator `T + E_P` is coercive from the plaquettes of `S` only**: with the
constants and under the hypotheses of
`exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on_of_mem`, on all bonds
of the torus, `∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (T + E_P) v⟩`, `T` the operator of the torus at the print's
averages and `E_P = H_P - ½ Cᴴ C`, `P` the plaquettes of `S`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C ϱ₀ ε₁ : ℝ, 0 < C ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          C * RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
              Q a +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U))).submatrix Subtype.val Subtype.val) *ᵥ
              v)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on_of_near
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K₃ * (1 + 8 * Fintype.card ι / a) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos hK₃ (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) ha.le))
  have hd : (0 : ℝ) ≤ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by positivity
  have h1 : 0 < 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1 := by linarith
  have hε₂ : 0 < (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
    inv_pos.2 (mul_pos (mul_pos two_pos hc0) h1)
  have hκ : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (2 * c)⁻¹ := by
    calc 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1) *
          (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min hε₁.le hε₂.le) h1.le
      _ = (2 * c)⁻¹ := by
        rw [mul_inv (2 * c), mul_comm, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ((Fintype.card ι : ℝ) + 1) *
      (3 * ((8 * Fintype.card ι + 6 : ℕ) : ℝ) + 5 * L + 2) + 1 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by
    rw [hR]
    positivity
  refine ⟨2 * c, max (max ϱ₀ (4 * (L : ℝ))) (R * L + 4),
    min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹,
    mul_pos two_pos hc0, lt_min hε₁ hε₂,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ v ↦ ?_⟩
  have hϱR := (le_max_right _ _).trans hϱ
  have hϱ0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ4 := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱ3 : (3 : ℝ) < ϱ := by
    linarith only [mul_nonneg hR0 (Nat.cast_nonneg L : (0 : ℝ) ≤ L), hϱR]
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ R * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    (hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱR hp hl)⟩)).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have h3 := H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ0 hsep F hF U R hR.ge hnear univ
    (subset_univ _) (fun x hx ↦ absurd (mem_univ x) hx) Q hQ
  have key := sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le b τ htr
    hb U Ω univ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) Q ha
    (fun w r hr ↦ towerLevelLineSum_mulVec_apply_of_level_zero b univ U hQ w r hr)
    (fun r i h ↦ isLevelBond_zero_of_covariantCurlMatrixOn_ne_of_not_mem hgeom.nested
      (fun x hx y hy ↦ lt_of_lt_of_le (hϱ3.trans (hsepS x hx y hy)) (dist_le_torusDist x y))
      (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) _ r i h)
    (lt_min hε₁ hε₂).le (by omega) hgeom.nested hsep hϱ4 hU hK₃ (by rw [← hc]; exact hκ) h3 v
  rw [← hc] at key
  have e : (torusHessianMatrixOn b τᵣ
        (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
      (torusDiffMatrix (𝒰 U)).submatrix id
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
        multiscaleLandauProjection univ L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a *
        ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
      Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
      Subtype.val Subtype.val =
      multiscaleOneFormOperator univ L k Ω (𝒰 U)
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
            (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) Q a +
        (torusHessianMatrixOn b τᵣ
            (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
              ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 U))).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [multiscaleOneFormOperator, Matrix.add_apply, Matrix.sub_apply, submatrix_apply]
    ring
  rw [e] at key
  exact key

open scoped Matrix.Norms.L2Operator in
/-- **The mass part of `T + E_P` from the plaquettes of `S` only**: for `L ≥ 3`, `a > 0` there are
a rate `ν > 0`, a bound `m₀ ≥ 0`, `ϱ₀`, `ε₁ > 0` and `ν₀`, bound before the volume, the depth, the
geometry, `ϱ`, the contour choice, the field and `S`, such that under `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` on
the plaquettes `P` of `S` only, with `Sᶜ` farther than `ϱ ≥ ϱ₀` from `Ω 1`, the matrix
`M = Qᴴ W Q - X (1 - R) Xᴴ + E_P` of the torus (the print's averages, `E_P = H_P - ½ Cᴴ C`) has
`𝒩_ν(ℓ M ℓ) ≤ m₀`. -/
theorem exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ν m₀ ϱ₀ ε₁ : ℝ, ∃ ν₀ : ℕ, 0 < ν ∧ 0 ≤ m₀ ∧ 0 < ε₁ ∧
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      (∀ p ∈ (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
          (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q -
            (torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
              (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
            ((torusDiffMatrix (𝒰 U)).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ +
            (torusHessianMatrixOn b τᵣ
                (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                  ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                    l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U -
              ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 U))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 U)))) *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤ m₀ := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ) hτ hb
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨γ, _CK, ϱ₆, ε₆, hγ, -, hε₆, H6⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_gaugeAverage_of_near (ι := ι)
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨_γ₀, ε₇, ϱ₇, -, hε₇, H7⟩ :=
    exists_isAveragingKernel_and_isCellAverage_gaugeAverageKernel_of_near ι κ
      (selfAdjoint.adjointColour b τᵣ hτ hb) hCad hρ (by omega : 2 ≤ L) ha
  obtain ⟨c_g, c_K, lam, lamK, ϱK, εK, -, hcK, hlam, hlamK, -, hεK, HL⟩ :=
    exists_blockSchurNorm_landauProjection_le_of_near (ι := ι) (κ := κ) (MonoidHom.id (unitary A))
      (fun N K F U j x ↦ contourFrame _ L N K F U j x (selfAdjoint.adjointColour b τᵣ hτ hb))
      hC hCad hρ (by omega : 2 ≤ L) ha hγ
  obtain ⟨α₁, ϱ₂, rQ, ν₁, hα₁, HR⟩ := exists_towerLevelLineSum_rows_of_near b τ htr hb (ι := ι)
    (κ := κ) hL one_pos
  obtain ⟨ν, hνdef⟩ : ∃ ν : ℝ, ν = min lam lamK / 4 := ⟨_, rfl⟩
  have hν : 0 < ν := by rw [hνdef]; exact div_pos (lt_min hlam hlamK) four_pos
  have hνl : 4 * ν ≤ lam := by rw [hνdef]; linarith [min_le_left lam lamK]
  have hνK : 4 * ν ≤ lamK := by rw [hνdef]; linarith [min_le_right lam lamK]
  obtain ⟨ε₁, hε₁def⟩ : ∃ ε₁ : ℝ, ε₁ = min (min ε₆ ε₇) (min εK α₁) := ⟨_, rfl⟩
  have hε₁ : 0 < ε₁ := by rw [hε₁def]; exact lt_min (lt_min hε₆ hε₇) (lt_min hεK hα₁)
  have hε₁6 : ε₁ ≤ ε₆ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hε₁7 : ε₁ ≤ ε₇ := by rw [hε₁def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hε₁K : ε₁ ≤ εK := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε₁α : ε₁ ≤ α₁ := by rw [hε₁def]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨rP, hrPdef⟩ : ∃ rP : ℝ, rP = max (4 * ((Fintype.card ι : ℝ) + 1) * L) rQ := ⟨_, rfl⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hrP4 : 4 * ((Fintype.card ι : ℝ) + 1) * L ≤ rP := by rw [hrPdef]; exact le_max_left _ _
  have hrPQ : rQ ≤ rP := by rw [hrPdef]; exact le_max_right _ _
  have hrPd : (Fintype.card ι : ℝ) ≤ rP := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    nlinarith only [hrP4, hL1, h0]
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have heE : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ +
      16 * Fintype.card ι := add_nonneg (mul_nonneg (by positivity) hε₁.le) (by positivity)
  refine ⟨ν, (√(2 * a * (1 + 1 ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) + 1) * L +
          Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) +
      L * √(Fintype.card κ) *
          ((4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * ε₁ +
              16 * Fintype.card ι) *
            (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
              2 ^ Fintype.card ι)))) *
        Real.exp (2 * ν * (2 * L + 2 * Fintype.card ι)) * layerSumConst (Fintype.card ι) L ν,
    max (max (max ϱ₆ ϱ₇) (max ϱK ϱ₂)) (max (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) :
      ℝ)) + 1) * L) (4 * L)) (max (rP * L + 4) (1 + 16 * Fintype.card ι * Real.log L /
        min lam lamK))), ε₁, ν₁, hν,
    add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (mul_nonneg hcK hκν)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg heE (by positivity))) (Real.exp_pos _).le) hκν), hε₁,
    fun N K _ hN k Ω o hkK hgeom ho ho' ϱ hϱ hsep F hF U S hS hsepS hU Q hQ ↦ ?_⟩
  have hϱa := (le_max_left _ _).trans hϱ
  have hϱb := (le_max_right _ _).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱa
  have hϱ7 : ϱ₇ ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱa
  have hϱK : ϱK ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱa
  have hϱ2 : ϱ₂ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱa
  have hϱR : 2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hϱb
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱb
  have hϱP : rP * L + 4 ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱb
  have hϱν : 1 + 16 * Fintype.card ι * Real.log L / min lam lamK ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hϱb
  have hϱ1 : 1 < ϱ := by linarith only [hϱ4, hL1]
  have hϱ3 : (3 : ℝ) < ϱ := by
    have : 0 ≤ rP * L := mul_nonneg (le_trans (Nat.cast_nonneg _) hrPd) (by positivity)
    linarith only [hϱP, this]
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hrate := log_div_le_and_le_of_one_add_le (d := Fintype.card ι) Fintype.card_pos
    (L := (L : ℝ)) (by exact_mod_cast (show 1 < L by omega)) hlam hlamK hϱν
  rw [← hνdef] at hrate
  have hnear : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    hU p (mem_filter.2 ⟨mem_univ _, fun l hl ↦
      Or.inl (mem_of_mem_pathLinks_of_near hgeom hsep hS hsepS hϱP hp hl)⟩)
  have hnearα : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₁ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    (hnear p hp).trans (div_le_div_of_nonneg_right hε₁α (sq_nonneg _))
  have hQc := (H6 N K k Ω hgeom hkK (hsepr hϱ6) o ho ho' F hF U ε₁ hε₁.le hε₁6 rP hrP4
    hnear).1
  have hM := (H7 N K k Ω hgeom hkK (hsepr hϱ7) o ho ho' F hF U ε₁ hε₁.le hε₁7 rP hrP4 hnear).1
  have hM' : IsAveragingKernel o L k Ω (fun l ↦ selfAdjoint.adjointColour b τᵣ hτ hb
      (MonoidHom.id (unitary A) (U l)))
      (fun c x ↦ contourFrame _ L N K F U (layer k Ω c) x (selfAdjoint.adjointColour b τᵣ hτ hb))
      ((4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 * ε₁) := by
    rw [mul_assoc _ ((L : ℝ) ^ 2) ε₁]
    exact hM
  have hP0 : (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω q.1.1)
        (diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (layerScale L k Ω q.1.1 : ℂ)) *
          (torusDiffMatrix (𝒰 U)).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
          (1 - multiscaleLandauProjection univ L k Ω (𝒰 U)
            (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
              (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) a) *
          ((torusDiffMatrix (𝒰 U)).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ *
          diagonal (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            (layerScale L k Ω q.1.1 : ℂ))) : ℝ) ≤
      (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
        (c_K * layerSumConst (Fintype.card ι) L ν) :=
    HL N K k Ω hgeom ϱ hϱK hsep o ho ho' F U ε₁ hε₁.le hε₁K rP hrPd hnear hM' hQc ν hν hνl hνK
      hrate.1 hrate.2 univ (fun x _ ↦ mem_univ x)
  have hRw := HR N K k Ω hgeom hkK hN ϱ hϱ2 hsep o ho ho' U rP hrPQ hnearα Q hQ
  have hmQ := blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ1 hsep
    (R := 2 * (Fintype.card ι + 1) * L) hϱR hν hrate.2 hν.le (𝒰 U) ha.le Q hRw.1 hRw.2
  have hS2 : ∀ x ∉ S, ∀ y ∈ Ω 1, 2 < torusDist x y := fun x hx y hy ↦
    lt_of_lt_of_le (by linarith only [hϱ3, hsepS x hx y hy]) (dist_le_torusDist x y)
  have heP := blockSchurNorm_scale_mul_torusHessianMatrixOn_sub_curl_mul_scale_le b τ htr hb U
    hgeom hS2 (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S)
    (fun p hp ↦ exists_mem_pathLinks_not_mem_of_not_mem_filter hp) hε₁.le hϱ1 hsep hϱ4 hν
    hrate.2 hU
  exact blockSchurNorm_scale_oneFormMass_le_of_lineMass_le (𝒰 U) _ Q a hmQ hP0 _ heP

end Domain

/-- info:
'LatticeGauge.Multiscale.isLevelBond_zero_of_covariantCurlMatrixOn_ne_of_not_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isLevelBond_zero_of_covariantCurlMatrixOn_ne_of_not_mem

/-- info:
'LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_add_two_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_plaquetteHolonomy_sub_one_le_add_two_of_mem

/-- info:
'LatticeGauge.Multiscale.multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ''
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleOneFormOperator_gaugeAverage_add_eq_submatrix_univ'

/-- info:
'LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_univ_add_of_mem

/-- info:
'LatticeGauge.Multiscale.log_div_le_and_le_of_one_add_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.log_div_le_and_le_of_one_add_le

/-- info:
'LatticeGauge.Multiscale.exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_blockSchurNorm_scale_oneFormMass_add_le_of_mem

end LatticeGauge.Multiscale
