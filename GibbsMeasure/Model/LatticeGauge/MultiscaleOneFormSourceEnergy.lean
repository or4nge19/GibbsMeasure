/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleColourFree
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichlet

/-!
# Local energies for codifferential sources of the flat one-form Green operator

The third and fourth weighted Hilbert endpoints give local value and full gradient energies
of the actual periodic inverse applied to the componentwise adjoint derivative. The source
norm contains its values, without differentiating it. Constants precede the volume, depth,
domains, support and colour space. These Hilbert estimates feed the pointwise endpoint in
`MultiscaleOneFormCodiffValue` and the uniform absolute columns in `MultiscaleGradientAbsolute`.
-/

@[expose] public section

open Finset Matrix Filter
open scoped Topology

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- Local energies of `T⁻¹ ∇* J` from the third and fourth colour-free Hilbert endpoints.
The source may occupy any finite set. The patch includes every component of the gradient,
and the distance is measured from the base sites of the undifferentiated source. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOneFormOperator_componentwise_patch_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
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
      ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty)
        (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ),
        (∀ r, J r ≠ 0 → r.2.1.1 ∈ F) → ∀ x : ι → ZMod n,
      let m := layerScale L k Ω x
      let P := univ.filter (fun z : ι → ZMod n ↦ torusDist x z ≤ R * m)
      let E := Real.exp (-(t * infLayerDist L k Ω F hF x))
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      Real.sqrt (∑ i ∈ univ.filter (fun i : BondOn univ κ ↦ i.1.1.1 ∈ P), ‖u i‖ ^ 2) ≤
          C * m * E * Real.sqrt (∑ r, ‖J r‖ ^ 2) ∧
        Real.sqrt (∑ r ∈ univ.filter (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦
          r.2.1.1 ∈ P), ‖(D *ᵥ u) r‖ ^ 2) ≤ C * E * Real.sqrt (∑ r, ‖J r‖ ^ 2) := by
  have hL1 : 1 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₀, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_endpoint_le (ι := ι) hL1 ha
  let ν := min lam lamK / 8
  have hν : 0 < ν := by positivity
  have hνl : 4 * ν ≤ lam := by dsimp only [ν]; linarith [min_le_left lam lamK]
  have hνK : 4 * ν ≤ lamK := by dsimp only [ν]; linarith [min_le_right lam lamK]
  let p := (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
    (c_K * layerSumConst (Fintype.card ι) L ν)
  have hp : 0 ≤ p := by
    have := layerSumConst_nonneg (Fintype.card ι) L ν
    dsimp only [p]
    positivity
  let A := γ / (8 * (Real.exp (2 * Fintype.card ι * ν) *
    (2 * Fintype.card ι + 2 / ν)) *
      (1 + (p + a * (2 * ((max (2 * L ^ Fintype.card ι)
        (4 * Fintype.card ι) : ℕ) : ℝ) * Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2)))
  let B := √(γ / (8 * (2 * Fintype.card ι * Real.exp 1)))
  have hA : 0 < A := by dsimp only [A]; positivity
  have hB : 0 < B := by dsimp only [B]; positivity
  let t := min 1 (min (ν / 2) (min A B))
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have htν : t ≤ ν / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htA : t ≤ A := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have htB : t ≤ B := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))
  have hshift : Tendsto (fun ϱ : ℝ ↦ ϱ - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    exact (eventually_ge_atTop (b + 1)).mono fun x hx ↦ by linarith only [hx]
  have hθ : Tendsto (fun ϱ : ℝ ↦ Real.log L / (ϱ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hshift
  have hcount := Tendsto.const_mul_atTop (half_pos hν) hshift
  obtain ⟨ϱ, hϱ1, hϱ₀, hϱL, hϱR, hθν, hsum⟩ :
      ∃ ϱ : ℝ, 1 < ϱ ∧ ϱ₀ ≤ ϱ ∧ 4 * Fintype.card ι * L ≤ ϱ ∧ 2 * R * L ≤ ϱ ∧
        Real.log L / (ϱ - 1) ≤ ν ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) := by
    have he : ∀ᶠ ϱ : ℝ in atTop, 1 < ϱ ∧ ϱ₀ ≤ ϱ ∧
        4 * Fintype.card ι * L ≤ ϱ ∧ 2 * R * L ≤ ϱ ∧
        Real.log L / (ϱ - 1) ≤ ν ∧
        2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_ge_atTop ϱ₀,
        eventually_ge_atTop (4 * Fintype.card ι * L : ℝ),
        eventually_ge_atTop (2 * R * L : ℝ), hθ.eventually (gt_mem_nhds hν),
        hcount.eventually_ge_atTop (2 * Fintype.card ι * Real.log L)]
        with ϱ h1 h2 h3 h4 h5 h6
      exact ⟨h1, h2, h3, h4, h5.le, h6⟩
    exact he.exists
  let b := √(1 + p / γ) + √(Fintype.card ι) * Real.exp 1 * t / √γ
  let C₁ := 2 * b / √γ
  let C₂ := 2 * b ^ 2
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁, b]; positivity
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  let C := (C₁ + C₂ + 1) * L * Real.exp (t * R * L)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, t, ϱ, hC, ht, hϱ1,
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ ↦ ?_⟩
  dsimp only
  intro F hF J hJ x
  classical
  let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let D : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
    of fun r i ↦ if r.1 = i.1.1.2 then torusDiffMatrix
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      r.2 (i.1.1.1, i.1.2) else 0
  let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
  let m := layerScale L k Ω x
  let P := univ.filter (fun z : ι → ZMod n ↦ torusDist x z ≤ R * m)
  let ρ := infLayerDist L k Ω F hF
  let N := Real.sqrt (∑ r, ‖J r‖ ^ 2)
  have hm : 0 < m := layerScale_pos hgeom.one_le x
  have hpatch (y : ι → ZMod n) (hy : y ∈ P) :
      layerScale L k Ω y ≤ L * m ∧ t * (ρ x - R * L) ≤ t * ρ y := by
    have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱR
      (mem_filter.1 hy).2
    constructor
    · calc
        layerScale L k Ω y ≤ (L : ℝ) ^ (layer k Ω x + 1) :=
          pow_le_pow_right₀ hLr hloc.2.1
        _ = L * m := by rw [pow_succ]; dsimp only [m, layerScale]; ring
    · have hdist := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω) hF x y
      have hxy := le_abs_self (ρ x - ρ y)
      exact mul_le_mul_of_nonneg_left (by linarith [hloc.2.2]) ht.le
  have hE : Real.exp (-(t * (ρ x - R * L))) =
      Real.exp (t * R * L) * Real.exp (-(t * ρ x)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have h₁ : (univ : Finset (BondOn (univ : Finset (ι → ZMod n)) κ)) = ∅ :=
      univ_eq_empty
    have h₂ : (univ : Finset (ι × (((ι → ZMod n) × ι) × κ))) = ∅ := univ_eq_empty
    simp only [h₁, h₂, filter_empty, sum_empty, Real.sqrt_zero, mul_zero, le_refl, and_self]
  have hγ' : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ q _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have Hend := H ν ϱ hν hνl hνK hϱ₀ hθν hsum hϱL n k Ω o hgeom ho ho' hsep κ
    (layerCellSumMatrix o L k Ω 1) _ hγ' hQ
    (isUnit_cornerGreenSq_layerCellSumMatrix univ
      (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ)) (fun _ ↦ Iff.rfl)
    t ht.le ht1 htν htA htB F hF (t * (ρ x - R * L))
  have hval : Real.sqrt (∑ i ∈ univ.filter (fun i : BondOn univ κ ↦ i.1.1.1 ∈ P),
      ‖u i‖ ^ 2) ≤ C₁ * Real.exp (-(t * (ρ x - R * L))) * (L * m) * N := by
    apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
    intro g hg
    have hw : √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) ≤
        (L * m) * √(∑ i, ‖g i‖ ^ 2) := by
      calc
        _ ≤ √((L * m) ^ 2 * ∑ i, ‖g i‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [mul_sum]
          refine sum_le_sum fun i _ ↦ ?_
          by_cases hi : g i = 0
          · simp [hi]
          · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
              (layerScale_pos hgeom.one_le i.1.1.1).le
              (hpatch _ (mem_filter.1 (hg i hi)).2).1 2) (sq_nonneg _)
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hv := Hend.2.2.1 g J hJ
      (fun i hi ↦ (hpatch _ (mem_filter.1 (hg i hi)).2).2)
    calc
      _ ≤ C₁ * Real.exp (-(t * (ρ x - R * L))) *
          ((L * m) * √(∑ i, ‖g i‖ ^ 2) * N) := hv.trans (by gcongr)
      _ = _ := by ring
  have hgrad : Real.sqrt (∑ r ∈ univ.filter
      (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦ r.2.1.1 ∈ P), ‖(D *ᵥ u) r‖ ^ 2) ≤
        C₂ * Real.exp (-(t * (ρ x - R * L))) * N := by
    apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
    intro g hg
    exact (Hend.2.2.2 g J hJ
      (fun r hr ↦ (hpatch _ (mem_filter.1 (hg r hr)).2).2)).trans (le_of_eq (by ring))
  have h₁ : C₁ * L * Real.exp (t * R * L) ≤ C := by
    dsimp only [C]
    gcongr
    linarith only [hC₂]
  have h₂ : C₂ * Real.exp (t * R * L) ≤ C := by
    dsimp only [C]
    gcongr
    calc
      C₂ ≤ C₁ + C₂ + 1 := by linarith only [hC₁]
      _ ≤ (C₁ + C₂ + 1) * L := le_mul_of_one_le_right (by positivity) hLr
  constructor
  · refine hval.trans ?_
    rw [hE]
    calc
      _ = (C₁ * L * Real.exp (t * R * L)) * m * Real.exp (-(t * ρ x)) * N := by ring
      _ ≤ _ := by gcongr
  · refine hgrad.trans ?_
    rw [hE]
    calc
      _ = (C₂ * Real.exp (t * R * L)) * Real.exp (-(t * ρ x)) * N := by ring
      _ ≤ _ := by gcongr

/-- For a complete source cell, both local energies have the scale of a bounded tensor
source: one power of the observation scale for the value, and none for its gradient.
Each colour vector of each source component is bounded by `M`; no derivative of the source
is assumed. The constants also cover empty colour spaces and patches crossing cell faces. -/
theorem exists_sqrt_sum_norm_sq_inv_multiscaleOneFormOperator_componentwise_cell_le
    {L : ℕ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {R : ℝ} (hR : 0 ≤ R) :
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
      ∀ x : ι → ZMod n,
      let m := layerScale L k Ω x
      let P := univ.filter (fun z : ι → ZMod n ↦ torusDist x z ≤ R * m)
      let E := Real.exp (-(t * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) x))
      let u := K⁻¹ *ᵥ (Dᴴ *ᵥ J)
      Real.sqrt (∑ i ∈ univ.filter (fun i : BondOn univ κ ↦ i.1.1.1 ∈ P), ‖u i‖ ^ 2) ≤
          C * M * m * Real.sqrt (m ^ Fintype.card ι) * E ∧
        Real.sqrt (∑ r ∈ univ.filter (fun r : ι × (((ι → ZMod n) × ι) × κ) ↦
          r.2.1.1 ∈ P), ‖(D *ᵥ u) r‖ ^ 2) ≤
            C * M * Real.sqrt (m ^ Fintype.card ι) * E := by
  obtain ⟨C, t, ϱ₀, hC, ht, hϱ₀, H⟩ :=
    exists_sqrt_sum_norm_sq_inv_multiscaleOneFormOperator_componentwise_patch_le
      (ι := ι) hL ha hR
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hshift : Tendsto (fun ϱ : ℝ ↦ ϱ - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    exact (eventually_ge_atTop (b + 1)).mono fun x hx ↦ by linarith only [hx]
  have hcount := Tendsto.const_mul_atTop (half_pos ht) hshift
  obtain ⟨ϱ, hϱ, hsum⟩ : ∃ ϱ : ℝ, ϱ₀ ≤ ϱ ∧
      Fintype.card ι * Real.log L ≤ t / 2 * (ϱ - 1) := by
    exact ((eventually_ge_atTop ϱ₀).and
      (hcount.eventually_ge_atTop (Fintype.card ι * Real.log L))).exists
  let C' := C * Fintype.card ι * (L : ℝ) ^ Fintype.card ι
  have hC' : 0 < C' := by dsimp only [C']; positivity
  refine ⟨C', t / 2, ϱ, hC', half_pos ht, hϱ₀.trans_le hϱ,
    fun n _ k Ω o hgeom ho ho' hsep κ _ _ c hc J hJ M hJM x ↦ ?_⟩
  classical
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (hJM (Classical.arbitrary ι) (x, Classical.arbitrary ι))
  let m := layerScale L k Ω x
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
  let X := (L : ℝ) ^ Fintype.card ι * Real.exp (t / 2 * ρ)
  have hm : 0 < m := layerScale_pos hgeom.one_le x
  have hX : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLr)
    (Real.one_le_exp (mul_nonneg (half_pos ht).le (infLayerDist_nonneg _ _)))
  have hscale : layerScale L k Ω c ^ Fintype.card ι ≤ m ^ Fintype.card ι * X := by
    have hcross := pow_mul_natDist_le_exp hgeom hsep (hϱ₀.trans_le hϱ) (half_pos ht).le
      (Fintype.card ι) hsum hc x
    have hj : layer k Ω c ≤ layer k Ω x + Nat.dist (layer k Ω c) (layer k Ω x) := by
      simp only [Nat.dist]
      omega
    calc
      _ = (L : ℝ) ^ (Fintype.card ι * layer k Ω c) := by
        rw [layerScale, ← pow_mul, Nat.mul_comm]
      _ ≤ (L : ℝ) ^ (Fintype.card ι *
          (layer k Ω x + Nat.dist (layer k Ω c) (layer k Ω x))) :=
        pow_le_pow_right₀ hLr (Nat.mul_le_mul_left _ hj)
      _ = m ^ Fintype.card ι *
          (L : ℝ) ^ (Fintype.card ι * Nat.dist (layer k Ω c) (layer k Ω x)) := by
        rw [Nat.mul_add, pow_add]
        congr 1
        simp only [m, layerScale, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcross (by positivity)
  have hN : Real.sqrt (∑ r, ‖J r‖ ^ 2) ≤
      Fintype.card ι * M * Real.sqrt (m ^ Fintype.card ι) * X := by
    have hzero (μ : ι) (z : ι → ZMod n) (ν : ι) (hz : layerCorner L k Ω z ≠ c) :
        euclideanField (fun q ↦ J (μ, q)) (z, ν) = 0 := by
      ext j
      by_contra hj
      exact hz (hJ (μ, ((z, ν), j)) hj)
    have hsource : ∑ r, ‖J r‖ ^ 2 ≤
        (Fintype.card ι : ℝ) ^ 2 * layerScale L k Ω c ^ Fintype.card ι * M ^ 2 := by
      rw [Fintype.sum_prod_type]
      calc
        _ ≤ ∑ _μ : ι, ∑ _ν : ι, ∑ z ∈ cellSites L k Ω c, M ^ 2 := by
          refine sum_le_sum fun μ _ ↦ ?_
          rw [sum_norm_sq_eq_sum_norm_link_sq]
          refine sum_le_sum fun ν _ ↦ ?_
          rw [cellSites, sum_filter]
          refine sum_le_sum fun z _ ↦ ?_
          split_ifs with hz
          · exact pow_le_pow_left₀ (norm_nonneg _) (hJM μ (z, ν)) 2
          · rw [hzero μ z ν hz, norm_zero, zero_pow two_ne_zero]
        _ = _ := by
          simp only [sum_const, card_univ, nsmul_eq_mul]
          rw [cellSites, card_filter_layerCorner_eq hgeom.one_le
            hgeom.pow_dvd hgeom.nested hgeom.block hc]
          ring
    calc
      _ ≤ Real.sqrt ((Fintype.card ι : ℝ) ^ 2 *
          (m ^ Fintype.card ι * X) * M ^ 2) :=
        Real.sqrt_le_sqrt (hsource.trans (by gcongr))
      _ = Fintype.card ι * M * Real.sqrt (m ^ Fintype.card ι) * Real.sqrt X := by
        rw [show (Fintype.card ι : ℝ) ^ 2 * (m ^ Fintype.card ι * X) * M ^ 2 =
          (Fintype.card ι * M) ^ 2 * m ^ Fintype.card ι * X by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (by positivity)]
      _ ≤ _ := by
        gcongr
        exact (Real.sqrt_le_sqrt (show X ≤ X ^ 2 by nlinarith only [hX])).trans
          (le_of_eq (Real.sqrt_sq (by linarith only [hX])))
  have H' := H n k Ω o hgeom ho ho' (fun j hj hk z hz y hy ↦
    (mul_le_mul_of_nonneg_right hϱ (by positivity)).trans_lt (hsep j hj hk z hz y hy))
    κ (cellSites L k Ω c) (cellSites_nonempty hc) J
    (fun r hr ↦ mem_filter.2 ⟨mem_univ _, hJ r hr⟩) x
  have hE : Real.exp (-(t * ρ)) * Real.exp (t / 2 * ρ) =
      Real.exp (-(t / 2 * ρ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · refine H'.1.trans ((mul_le_mul_of_nonneg_left hN (by positivity)).trans ?_)
    dsimp only [X, C']
    calc
      _ = C * Fintype.card ι * (L : ℝ) ^ Fintype.card ι * M * m *
          Real.sqrt (m ^ Fintype.card ι) *
          (Real.exp (-(t * ρ)) * Real.exp (t / 2 * ρ)) := by ring
      _ = _ := by rw [hE]
    exact le_rfl
  · refine H'.2.trans ((mul_le_mul_of_nonneg_left hN (by positivity)).trans ?_)
    dsimp only [X, C']
    calc
      _ = C * Fintype.card ι * (L : ℝ) ^ Fintype.card ι * M *
          Real.sqrt (m ^ Fintype.card ι) *
          (Real.exp (-(t * ρ)) * Real.exp (t / 2 * ρ)) := by ring
      _ = _ := by rw [hE]
    exact le_rfl

end LatticeGauge.Multiscale
