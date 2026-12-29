/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCodiffGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletSchur

/-!
# Value estimates for flat multiscale codifferential sources

The scalar heat estimate and local energies give the pointwise value endpoint for the
actual flat periodic inverse on a complete codifferential source cell. Colour factorization
transfers invertibility with a threshold chosen before the colour space. Uniform gradient
columns are derived in `MultiscaleGradientAbsolute`. The nonflat identification remains REG-X.
-/

@[expose] public section

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

attribute [local instance] instDecidableEqLevelBondRows

/-- Invertibility of the flat periodic one-form operator with a colour-independent threshold.
The determinant of the one-colour factor controls every finite colour space, including the
empty space. Every period allowed by the multiscale geometry is included. -/
theorem exists_isUnit_multiscaleOneFormOperator_layerCellSumMatrix_one
    {L : ℕ} (hL : 1 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ ϱ : ℝ, ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      IsUnit (multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a).det := by
  obtain ⟨ϱ, H⟩ :=
    exists_posDef_multiscaleOneFormOperator_layerCellSumMatrix_one (ι := ι) (κ := Unit) hL ha
  refine ⟨ϱ, fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  classical
  obtain ⟨X, hX, hXU⟩ := exists_multiscaleOneFormOperator_one_kronecker
    (L := L) (k := k) (Ω := Ω) (κ := κ) (κ' := Unit) univ o o a
  have hd := congrArg det hX
  have hdU := congrArg det hXU
  rw [det_submatrix_equiv_self, det_kronecker, det_one, one_pow, mul_one] at hd hdU
  simp only [Fintype.card_unique, pow_one] at hdU
  rw [hd]
  exact (hdU ▸ (isUnit_iff_isUnit_det _).1
    (H n k Ω o hgeom ho ho' hsep).isUnit).pow _

omit [Nonempty ι] [DecidableEq κ] in
/-- Reading one component of a periodic one-form cannot increase its patch energy. -/
theorem sqrt_sum_norm_sq_euclideanField_component_le
    (u : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
    (P : Finset (ι → ZMod n)) (ν : ι) :
    Real.sqrt (∑ z ∈ P,
      ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ univ.filter (fun i : BondOn univ κ ↦ i.1.1.1 ∈ P), ‖u i‖ ^ 2) := by
  classical
  apply Real.sqrt_le_sqrt
  have heq : (∑ i ∈ univ.filter (fun i : BondOn univ κ ↦ i.1.1.1 ∈ P), ‖u i‖ ^ 2) =
      ∑ μ : ι, ∑ z ∈ P,
        ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, μ)‖ ^ 2 := by
    rw [sum_filter]
    trans ∑ b : ((ι → ZMod n) × ι) × κ,
      if b.1.1 ∈ P then ‖u ⟨b, Or.inl (mem_univ _)⟩‖ ^ 2 else 0
    · exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
        (p := fun b : ((ι → ZMod n) × ι) × κ ↦
          b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
            b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))
        fun _ ↦ Or.inl (mem_univ _)) _ _ fun _ ↦ rfl
    · rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      rw [sum_comm]
      refine sum_congr rfl fun μ _ ↦ ?_
      trans ∑ z, if z ∈ P then
        ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, μ)‖ ^ 2 else 0
      · refine sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ P <;>
          simp [hz, EuclideanSpace.norm_sq_eq, euclideanField]
      · rw [← sum_filter]
        congr 1
        ext z
        simp
  rw [heq]
  exact single_le_sum (f := fun μ ↦ ∑ z ∈ P,
    ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, μ)‖ ^ 2)
    (fun μ _ ↦ sum_nonneg fun z _ ↦ sq_nonneg _) (mem_univ ν)

omit [Nonempty ι] in
/-- The componentwise tensor difference, restricted to all periodic bonds, reads the native
forward lattice derivative of each colour vector. -/
theorem euclideanField_componentwise_torusDiff_mulVec
    (u : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (ν μ : ι) (z : ι → ZMod n) :
    let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
      of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        r.2 (i.1.1.1, i.1.2) else 0
    euclideanField (fun q ↦ (D *ᵥ u) (ν, q)) (z, μ) =
      LatticeResolvent.latticeDerivCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 μ
        (fun y ↦ euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (y, ν)) z := by
  intro D
  classical
  let ut := fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩
  have heq : D *ᵥ u =
      (of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (b.1.1, b.2) else 0) *ᵥ ut := by
    funext r
    exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv
      (p := fun b : ((ι → ZMod n) × ι) × κ ↦
        b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))
      fun _ ↦ Or.inl (mem_univ _)) _ _ fun _ ↦ rfl
  rw [heq, componentwise_mulVec]
  simp only [euclideanField_torusDiffMatrix_one_mulVec,
    LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul]
  rfl


omit [Nonempty ι] [DecidableEq κ] in
/-- Reading one derivative and one one-form component cannot increase tensor patch energy. -/
theorem sqrt_sum_norm_sq_euclideanField_componentwise_le
    (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ)
    (P : Finset (ι → ZMod n)) (ν μ : ι) :
    Real.sqrt (∑ z ∈ P, ‖euclideanField (fun b ↦ J (ν, b)) (z, μ)‖ ^ 2) ≤
      Real.sqrt (∑ r ∈ univ.filter
        (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ r.2.1.1 ∈ P), ‖J r‖ ^ 2) := by
  classical
  apply Real.sqrt_le_sqrt
  have heq : (∑ r ∈ univ.filter
      (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ r.2.1.1 ∈ P), ‖J r‖ ^ 2) =
      ∑ η : ι, ∑ τ : ι, ∑ z ∈ P,
        ‖euclideanField (fun b ↦ J (η, b)) (z, τ)‖ ^ 2 := by
    rw [sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun η _ ↦ ?_
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl fun τ _ ↦ ?_
    trans ∑ z, if z ∈ P then
      ‖euclideanField (fun b ↦ J (η, b)) (z, τ)‖ ^ 2 else 0
    · refine sum_congr rfl fun z _ ↦ ?_
      by_cases hz : z ∈ P <;> simp [hz, EuclideanSpace.norm_sq_eq, euclideanField]
    · rw [← sum_filter]
      congr 1
      ext z
      simp
  rw [heq]
  exact (single_le_sum (f := fun τ ↦ ∑ z ∈ P,
    ‖euclideanField (fun b ↦ J (ν, b)) (z, τ)‖ ^ 2)
    (fun τ _ ↦ sum_nonneg fun z _ ↦ sq_nonneg _) (mem_univ μ)).trans
      (single_le_sum (f := fun η ↦ ∑ τ : ι, ∑ z ∈ P,
        ‖euclideanField (fun b ↦ J (η, b)) (z, τ)‖ ^ 2)
        (fun η _ ↦ sum_nonneg fun τ _ ↦ sum_nonneg fun z _ ↦ sq_nonneg _) (mem_univ ν))

omit [Fintype κ] [DecidableEq κ] [Nonempty ι] in
/-- A source supported in `F` has a uniform weighted bound on a local layer patch.
Only source values enter; a patch meeting the support is a bounded layer distance from it. -/
theorem norm_le_mul_exp_infLayerDist_of_torusDist_le
    {E : Type*} [NormedAddCommGroup E]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ R t M : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (F : Finset (ι → ZMod n)) (hF : F.Nonempty)
    (f : (ι → ZMod n) → E) (hf : ∀ z, f z ≠ 0 → z ∈ F)
    (hfM : ∀ z, ‖f z‖ ≤ M) {x z : ι → ZMod n}
    (hz : torusDist x z ≤ R * layerScale L k Ω x) :
    ‖f z‖ ≤ Real.exp (t * R * L) * M *
      Real.exp (-(t * infLayerDist L k Ω F hF x)) := by
  by_cases hzero : f z = 0
  · rw [hzero, norm_zero]
    positivity
  have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱ hz
  have hρ := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω) hF x z
  rw [infLayerDist_eq_zero hF (hf z hzero), sub_zero,
    abs_of_nonneg (infLayerDist_nonneg hF x)] at hρ
  have he : 1 ≤ Real.exp (t * R * L) *
      Real.exp (-(t * infLayerDist L k Ω F hF x)) := by
    rw [← Real.exp_add]
    apply Real.one_le_exp
    nlinarith only [mul_le_mul_of_nonneg_left (hρ.trans hloc.2.2) ht]
  exact (hfM z).trans (by nlinarith only [mul_le_mul_of_nonneg_left he hM])


omit [Fintype κ] [DecidableEq κ] [Nonempty ι] in
/-- The cutoff supremum and patch energies of an undifferentiated source, with decay from
its support. The patch count is uniform in the period, including patches wrapping the torus. -/
theorem norm_and_sqrt_sum_norm_sq_torusCutoff_source_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ t M : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 2 * (4 * Fintype.card ι + 2) * L ≤ ϱ) (ht : 0 ≤ t) (hM : 0 ≤ M)
    (F : Finset (ι → ZMod n)) (hF : F.Nonempty)
    (h : ((ι → ZMod n) × ι) → E) (hh : ∀ b, h b ≠ 0 → b.1 ∈ F)
    (hhM : ∀ b, ‖h b‖ ≤ M) (x : ι → ZMod n) :
    let R : ℝ := 4 * Fintype.card ι + 2
    let m := layerScale L k Ω x
    let P := univ.filter (fun z ↦ torusDist x z ≤ R * m)
    let χ := torusCutoff (L ^ layer k Ω x) (3 * L ^ layer k Ω x) x
    let E₀ := Real.exp (-(t * infLayerDist L k Ω F hF x))
    let H := Real.exp (t * R * L) * M * E₀
    ‖fun c : CubicalCell (ι → ZMod n) ι 1 ↦
      χ c.site • h (CubicalCell.linkEquiv.symm c)‖ ≤ H ∧
    ∀ μ, Real.sqrt (∑ z ∈ P, ‖h (z, μ)‖ ^ 2) ≤
      Real.sqrt (Real.exp 1 * 4 ^ Fintype.card ι * R ^ Fintype.card ι) *
        H * Real.sqrt (m ^ Fintype.card ι) := by
  intro R m P χ E₀ H
  have hm : 0 < L ^ layer k Ω x := pow_pos hgeom.one_le _
  have hmcast : ((L ^ layer k Ω x : ℕ) : ℝ) = m := by
    simp only [m, layerScale, Nat.cast_pow]
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hH : 0 ≤ H := by dsimp only [H, E₀]; positivity
  have hval (μ : ι) (z : ι → ZMod n) (hz : z ∈ P) : ‖h (z, μ)‖ ≤ H :=
    norm_le_mul_exp_infLayerDist_of_torusDist_le hgeom hsep hR hϱ ht hM F hF
      (fun z ↦ h (z, μ)) (fun z ↦ hh (z, μ)) (fun z ↦ hhM (z, μ)) (mem_filter.1 hz).2
  constructor
  · apply (pi_norm_le_iff_of_nonneg hH).2
    intro c
    by_cases hc : χ c.site = 0
    · rw [hc, zero_smul, norm_zero]
      exact hH
    have hz : c.site ∈ P := by
      have hd := torusDist_le_of_torusCutoff_ne_zero hc
      have hm' : ((3 * L ^ layer k Ω x + (L ^ layer k Ω x - 1) : ℕ) : ℝ) ≤ 4 * m := by
        rw [← hmcast]
        exact_mod_cast (show 3 * L ^ layer k Ω x + (L ^ layer k Ω x - 1) ≤
          4 * L ^ layer k Ω x by omega)
      refine mem_filter.2 ⟨mem_univ _, hd.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg _)).trans
        (by
          dsimp only [R]
          nlinarith only [(layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le])
    obtain ⟨⟨z, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
    rw [Equiv.symm_apply_apply, norm_smul,
      Real.norm_of_nonneg (torusCutoff_nonneg _ _ _ _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (torusCutoff_le_one hm _ _ _)).trans
      (hval μ z hz)
  · intro μ
    have hr : 1 ≤ R * m := by
      have hm1 := one_le_layerScale (k := k) (Ω := Ω) hgeom.one_le x
      have hR1 : 1 ≤ R := by
        dsimp only [R]
        linarith only [Nat.cast_nonneg (Fintype.card ι) (α := ℝ)]
      exact one_le_mul_of_one_le_of_one_le hR1 hm1
    calc
      _ ≤ Real.sqrt ((#P : ℝ) * H ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc
          _ ≤ ∑ _z ∈ P, H ^ 2 := sum_le_sum fun z hz ↦
            pow_le_pow_left₀ (norm_nonneg _) (hval μ z hz) 2
          _ = _ := by simp only [sum_const, nsmul_eq_mul]
      _ ≤ Real.sqrt ((Real.exp 1 * 4 ^ Fintype.card ι *
          R ^ Fintype.card ι * m ^ Fintype.card ι) * H ^ 2) := by
        apply Real.sqrt_le_sqrt
        gcongr
        exact (card_filter_torusDist_le_pow x hr).trans_eq (by rw [mul_pow]; ring)
      _ = _ := by
        rw [show Real.exp 1 * 4 ^ Fintype.card ι * R ^ Fintype.card ι *
          m ^ Fintype.card ι * H ^ 2 =
          (Real.exp 1 * 4 ^ Fintype.card ι * R ^ Fintype.card ι) *
            H ^ 2 * m ^ Fintype.card ι by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hH]

/-- Uniform pointwise value estimate for the flat periodic inverse applied to a tensor
codifferential supported on a complete source cell. Constants precede every period, depth,
domain sequence and colour space. The source is controlled by its values alone. This is
an intermediate flat endpoint; the gradient columns and source identifications in REG-X
remain separate obligations. -/
theorem exists_norm_euclideanField_inv_multiscaleOneFormOperator_componentwise_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C t ϱ : ℝ, 0 < C ∧ 0 < t ∧ 1 < ϱ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type*) [Fintype κ] [DecidableEq κ],
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          r.2 (i.1.1.1, i.1.2) else 0
      ∀ c (hc : layerCorner L k Ω c = c),
      ∀ J : ι × (((ι → ZMod n) × ι) × κ) → ℂ,
        (∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) →
      ∀ M : ℝ, (∀ μ b, ‖euclideanField (fun q ↦ J (μ, q)) b‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν : ι),
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      ‖euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        C * M * layerScale L k Ω x *
          Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) x)) := by
  let R : ℝ := 4 * Fintype.card ι + 2
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  obtain ⟨C₀, t₀, ϱ₀, hC₀, ht₀, hϱ₀, H₀⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOneFormOperator_componentwise_cell_le
      (ι := ι) hL ha hR
  obtain ⟨C₁, t₁, ϱ₁, hC₁, ht₁, _hϱ₁, H₁⟩ :=
    exists_norm_torusCutoff_nonlocal_componentwise_inv_le (ι := ι) hL ha
  obtain ⟨ϱ₂, H₂⟩ :=
    exists_isUnit_multiscaleOneFormOperator_layerCellSumMatrix_one (ι := ι)
      (show 1 ≤ L by omega) ha
  let t := min t₀ t₁
  have ht : 0 < t := lt_min ht₀ ht₁
  let ϱ := max ϱ₀ (max ϱ₁ (max ϱ₂ (2 * R * L)))
  have hϱ₀' : ϱ₀ ≤ ϱ := le_max_left _ _
  have hϱ₁' : ϱ₁ ≤ ϱ := (le_max_left _ _).trans (le_max_right _ _)
  have hϱ₂' : ϱ₂ ≤ ϱ := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hϱR : 2 * R * L ≤ ϱ := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let C_H := Real.exp (t * R * L)
  let C_S := Real.sqrt (Real.exp 1 * 4 ^ Fintype.card ι * R ^ Fintype.card ι) * C_H
  let C := Real.sqrt (5 ^ Fintype.card ι : ℝ) * C₀ +
    4 * Fintype.card ι * C_H + C₁ +
      Real.sqrt ((Fintype.card ι).factorial * 160 ^ Fintype.card ι : ℝ) *
        Fintype.card ι * (4 * C₀ + C_S)
  have hC : 0 < C := by dsimp only [C, C_H, C_S]; positivity
  refine ⟨C, t, ϱ, hC, ht, hϱ₀.trans_le hϱ₀',
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  intro K D c hc J hJ M hJM x ν u
  classical
  have hsep' (r : ℝ) (hr : r ≤ ϱ) :
      ∀ j, 1 ≤ j → j < k → ∀ z ∉ Ω j, ∀ y ∈ Ω (j + 1),
        r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist z y : ℝ) :=
    fun j hj hk z hz y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hk z hz y hy)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hJM ν (x, ν))
  let m := L ^ layer k Ω x
  have hm : 0 < m := pow_pos hgeom.one_le _
  have hmcast : (m : ℝ) = layerScale L k Ω x := by simp only [m, layerScale, Nat.cast_pow]
  have hmn : m ≤ n := (Nat.pow_le_pow_right hgeom.one_le (layer_le k Ω x)).trans
    (Nat.le_of_dvd (NeZero.pos n) hgeom.pow_dvd)
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
  let E₀ := Real.exp (-(t * ρ))
  have hE₀ : 0 < E₀ := Real.exp_pos _
  have he (s : ℝ) (hs : t ≤ s) : Real.exp (-(s * ρ)) ≤ E₀ := by
    apply Real.exp_le_exp.2
    exact neg_le_neg (mul_le_mul_of_nonneg_right hs (infLayerDist_nonneg _ _))
  let v := fun z ↦ euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, ν)
  let h := fun c ↦ euclideanField (fun b ↦ J (ν, b))
    (CubicalCell.linkEquiv.symm c)
  let X := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
    unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))).submatrix id
      (Subtype.val : {z : (ι → ZMod n) × κ // z.1 ∈ (univ : Finset (ι → ZMod n))} → _)
  let Q := layerCellSumMatrix (κ := κ) o L k Ω 1
  let Ql := levelLineSumMatrix (κ := κ) univ o L k Ω 1
  let V := X * (1 - multiscaleLandauProjection univ L k Ω 1 Q a) * Xᴴ -
    Qlᴴ * diagonal (fun r : LevelBond univ L k Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Ql
  let f := fun z ↦ euclideanField
    (V *ᵥ fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) (z, ν)
  let P := univ.filter (fun z ↦ torusDist x z ≤ R * layerScale L k Ω x)
  have hscale : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have henergy := H₀ n k Ω o hgeom ho ho' (hsep' ϱ₀ hϱ₀') κ c hc J hJ M hJM x
  have hv : Real.sqrt (∑ z ∈ P, ‖v z‖ ^ 2) ≤
      (C₀ * M * E₀) * m * Real.sqrt ((m : ℝ) ^ Fintype.card ι) := by
    refine (sqrt_sum_norm_sq_euclideanField_component_le u P ν).trans
      (henergy.1.trans ?_)
    calc
      _ ≤ C₀ * M * layerScale L k Ω x *
          Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) * E₀ := by
        exact mul_le_mul_of_nonneg_left (he t₀ (min_le_left _ _)) (by positivity)
      _ = _ := by rw [hmcast]; ring
  have hd (μ : ι) : Real.sqrt (∑ z ∈ P,
      ‖LatticeResolvent.latticeDerivCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 μ v z‖ ^ 2) ≤
        (C₀ * M * E₀) * Real.sqrt ((m : ℝ) ^ Fintype.card ι) := by
    have heq : (fun z ↦ LatticeResolvent.latticeDerivCLM (EuclideanSpace ℂ κ)
        (Pi.single · 1) 1 μ v z) =
        fun z ↦ euclideanField (fun q ↦ (D *ᵥ u) (ν, q)) (z, μ) :=
      funext fun z ↦ (euclideanField_componentwise_torusDiff_mulVec u ν μ z).symm
    simp only [heq]
    refine (sqrt_sum_norm_sq_euclideanField_componentwise_le (D *ᵥ u) P ν μ).trans
      (henergy.2.trans ?_)
    calc
      _ ≤ C₀ * M * Real.sqrt (layerScale L k Ω x ^ Fintype.card ι) * E₀ := by
        exact mul_le_mul_of_nonneg_left (he t₀ (min_le_left _ _)) (by positivity)
      _ = _ := by rw [hmcast]; ring
  have hsource : ∀ b, euclideanField (fun q ↦ J (ν, q)) b ≠ 0 →
      b.1 ∈ cellSites L k Ω c := by
    intro b hb
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra hn
    apply hb
    ext j
    by_contra hj
    exact hn (hJ (ν, (b, j)) hj)
  have hsrc := norm_and_sqrt_sum_norm_sq_torusCutoff_source_le hgeom hsep hϱR ht.le hM
    (cellSites L k Ω c) (cellSites_nonempty hc)
    (euclideanField (fun q ↦ J (ν, q))) hsource (hJM ν) x
  have hcut : ‖torusCutoff m (3 * m) x • f‖ ≤ (C₁ * M * E₀) / m := by
    have hr := H₁ n k Ω o hgeom ho ho' (hsep' ϱ₁ hϱ₁') κ c hc J hJ M hJM x ν
    refine hr.trans ?_
    rw [hmcast]
    apply div_le_div_of_nonneg_right _ (layerScale_pos hgeom.one_le x).le
    exact mul_le_mul_of_nonneg_left (he t₁ (min_le_right _ _)) (by positivity)
  have hK := H₂ n k Ω o hgeom ho ho' (hsep' ϱ₂ hϱ₂') κ
  have heq := laplacian_componentwise_inv_multiscaleOneFormOperator_codiff o hK J ν
  change LatticeResolvent.latticeLaplacianCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 v =
    (fun z ↦ CubicalCochain.codiff (Pi.single · 1) 0 h (CubicalCell.vertexEquiv z)) + f at heq
  have hheat := norm_le_of_torusCutoff_codiff_local_energy hm hmn v f h heq x
    (C₀ * M * E₀) (C₀ * M * E₀) (C_H * M * E₀) (C_S * M * E₀) (C₁ * M * E₀)
  have hχ : ‖fun c : CubicalCell (ι → ZMod n) ι 1 ↦
      torusCutoff m (3 * m) x c.site • h c‖ ≤ C_H * M * E₀ := hsrc.1
  have hS (μ : ι) : Real.sqrt (∑ z ∈ P, ‖h (CubicalCell.linkEquiv (z, μ))‖ ^ 2) ≤
      (C_S * M * E₀) * Real.sqrt ((m : ℝ) ^ Fintype.card ι) := by
    simpa only [h, Equiv.symm_apply_apply, hmcast, C_S, C_H, mul_assoc] using hsrc.2 μ
  have hv' : Real.sqrt (∑ z ∈ univ.filter
      (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ)), ‖v z‖ ^ 2) ≤
      (C₀ * M * E₀) * m * Real.sqrt ((m : ℝ) ^ Fintype.card ι) := by
    simpa only [hmcast, R] using hv
  have hd' (μ : ι) : Real.sqrt (∑ z ∈ univ.filter
      (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ)),
      ‖LatticeResolvent.latticeDerivCLM (EuclideanSpace ℂ κ) (Pi.single · 1) 1 μ v z‖ ^ 2) ≤
        (C₀ * M * E₀) * Real.sqrt ((m : ℝ) ^ Fintype.card ι) := by
    simpa only [hmcast, R] using hd μ
  have hS' (μ : ι) : Real.sqrt (∑ z ∈ univ.filter
      (fun z ↦ torusDist x z ≤ (4 * Fintype.card ι + 2) * (m : ℝ)),
      ‖h (CubicalCell.linkEquiv (z, μ))‖ ^ 2) ≤
        (C_S * M * E₀) * Real.sqrt ((m : ℝ) ^ Fintype.card ι) := by
    simpa only [hmcast, R] using hS μ
  exact (hheat hv' hd' hχ hS' hcut).trans_eq (by dsimp only [C]; rw [hmcast]; ring)

end LatticeGauge.Multiscale
