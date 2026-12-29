/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.FirstVariationLine
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.CoarseOperatorSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationSubspaceWitness
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale

/-!
# A constrained field on which the first variation of the action is not zero

For all values of the thresholds there are a domain sequence of depth two and a background of the
class of T. Bałaban, CMP 102 (1985), 277, (14), p. 280, at which the current `J` of (28) is not
orthogonal to the constrained fields (100). So the operator `𝔊` of (111) has `𝔊 J ≠ 0`.

The background is `exp (i s h)` for small `s`, `h` a field on two parallel links of the last block
with averages zero at the trivial background and with nonzero curl. The first variation in the
direction `h` is of order `s`; the corrections which make `h` a constrained field are a gauge
direction, on which the first variation vanishes, and a term of order `s` times the current, which
is of order `s`.

* `exists_sub_torusDiffMatrix_mulVec_constrained`: the Landau gauge by a covariant gradient;
* `towerBlockSumAverage_one_single_sub_single`: two parallel links with averages zero;
* `exists_norm_towerBlockSumAverage_expUnitary_smul_sub_one_le`,
  `exists_forall_expUnitary_smul_mem_domainRegularSet`: the averages and the class along the line;
* `exists_constrainedField_fderiv_action_ne_zero_subrepresentation`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

/-- **A small perturbation of a coarse-trivial field**: let `M` be a right inverse of `Q` with
entries at most `C`, and let every `v` with `Q v = 0` satisfy the further constraint `G` after
subtraction of some `S σ`, on which the linear form `J` vanishes. If `Q y₀` has coordinates at most
`d` and `|J(e_q)| ≤ j`, and `|J(y₀)|` is larger than `#m j (#ρ C d)`, then `J(y) ≠ 0` for a `y` with
`Q y = 0` and `G y = 0`. -/
theorem Matrix.exists_mulVec_eq_zero_and_apply_ne_zero {m ρ σ γ : Type*} [Fintype m] [DecidableEq m]
    [Fintype ρ] [DecidableEq ρ] [Fintype σ] {Q : Matrix ρ m ℂ} {M : Matrix m ρ ℂ} {S : Matrix m σ ℂ}
    {G : Matrix γ m ℂ} (hQM : Q * M = 1)
    (hG : ∀ v, Q *ᵥ v = 0 → ∃ s, Q *ᵥ (v - S *ᵥ s) = 0 ∧ G *ᵥ (v - S *ᵥ s) = 0)
    (J : (m → ℂ) →ₗ[ℂ] ℂ) (hJS : ∀ s, J (S *ᵥ s) = 0) (y₀ : m → ℂ) {C d j : ℝ}
    (hM : ∀ q r, ‖M q r‖ ≤ C) (hd : ∀ r, ‖(Q *ᵥ y₀) r‖ ≤ d) (hj : ∀ q, ‖J (Pi.single q 1)‖ ≤ j)
    (hlt : Fintype.card m * j * (Fintype.card ρ * (C * d)) < ‖J y₀‖) :
    ∃ y, Q *ᵥ y = 0 ∧ G *ᵥ y = 0 ∧ J y ≠ 0 := by
  obtain ⟨s, hs1, hs2⟩ := hG (y₀ - M *ᵥ (Q *ᵥ y₀)) (by
    rw [mulVec_sub, mulVec_mulVec, hQM, one_mulVec, sub_self])
  refine ⟨_, hs1, hs2, fun h ↦ hlt.not_ge ?_⟩
  rw [map_sub, hJS, sub_zero, map_sub, sub_eq_zero] at h
  have hs : ∀ q : m, (fun i ↦ if q = i then (1 : ℂ) else 0) = Pi.single q 1 := fun q ↦
    funext fun i ↦ by
      rw [Pi.single_apply]
      exact if_congr eq_comm rfl rfl
  rw [h, J.pi_apply_eq_sum_univ]
  simp_rw [hs]
  have h1 : ∀ q, ‖(M *ᵥ (Q *ᵥ y₀)) q‖ ≤ Fintype.card ρ * (C * d) := fun q ↦ by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ ?_).trans_eq
      ((Finset.sum_const (C * d)).trans (by rw [Finset.card_univ, nsmul_eq_mul])))
    rw [norm_mul]
    exact mul_le_mul (hM q r) (hd r) (norm_nonneg _) ((norm_nonneg _).trans (hM q r))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun q _ ↦ ?_).trans_eq
    ((Finset.sum_const (Fintype.card ρ * (C * d) * j)).trans ?_))
  · rw [norm_smul]
    exact mul_le_mul (h1 q) (hj q) (norm_nonneg _) ((norm_nonneg _).trans (h1 q))
  · rw [Finset.card_univ, nsmul_eq_mul]
    ring

/-- **A function with nonzero derivative at a zero is not quadratically small**: if `f(0) = 0` and
`f′(0) = κ₀ ≠ 0`, then `K s² < |f(s)|` for some `s > 0` below given bounds. -/
theorem HasDerivAt.exists_pos_mul_sq_lt_norm {f : ℝ → ℂ} {κ₀ : ℂ} (hf : HasDerivAt f κ₀ 0)
    (hκ₀ : κ₀ ≠ 0) (hf0 : f 0 = 0) {K s₀ α C : ℝ} (hK : 0 ≤ K) (hs₀ : 0 < s₀) (hα : 0 < α)
    (hC : 0 < C) : ∃ s, 0 < s ∧ s ≤ s₀ ∧ C * s ≤ α ∧ K * s ^ 2 < ‖f s‖ := by
  have hκn : 0 < ‖κ₀‖ := norm_pos_iff.2 hκ₀
  have hm : 0 < min s₀ (min (α / C) (‖κ₀‖ / 2 / (K + 1))) := by positivity
  have e1 := (hasDerivAt_iff_isLittleO_nhds_zero.1 hf).def (half_pos hκn)
  have e2 : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
      s ∈ Set.Ioc 0 (min s₀ (min (α / C) (‖κ₀‖ / 2 / (K + 1)))) := Ioc_mem_nhdsGT hm
  obtain ⟨s, ⟨hs, hs'⟩, hsg⟩ := (e2.and (e1.filter_mono nhdsWithin_le_nhds)).exists
  simp only [le_min_iff] at hs'
  obtain ⟨h1, h2, h3⟩ := hs'
  rw [le_div_iff₀ hC] at h2
  rw [le_div_iff₀ (by positivity)] at h3
  refine ⟨s, hs, h1, by linarith, ?_⟩
  rw [zero_add, hf0, sub_zero, Real.norm_of_nonneg hs.le] at hsg
  have h4 : ‖s • κ₀‖ = s * ‖κ₀‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
  have h5 : ‖s • κ₀‖ ≤ ‖f s‖ + ‖f s - s • κ₀‖ := by
    have h6 := norm_sub_le (f s) (f s - s • κ₀)
    rwa [sub_sub_cancel] at h6
  rw [h4] at h5
  nlinarith

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

section Landau

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
  {Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ}

/-- The covariant differences on the fields of the torus. -/
local notation "𝔇" => Matrix.submatrix (torusDiffMatrix U) id
  (Subtype.val : {x : (ι → ZMod n) × κ // Prod.fst x ∈ (univ : Finset (ι → ZMod n))} → _)

/-- **The Landau gauge by a covariant gradient**: if `Q v = 0`, then `v - D s` satisfies
`Q y = 0` and `R Dᴴ y = 0` for some `s`. -/
theorem exists_sub_torusDiffMatrix_mulVec_constrained (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ c y, Q' c y ≠ 0 → layerCorner L k Ω y.1 = c.1)
    (hB : IsUnit (multiscaleOperatorOn univ L k Ω U Q' a))
    (hK : IsUnit (cornerGreenSq univ L k Ω U Q' a))
    (hQD : ∀ v, averageOn univ L k Ω Q' *ᵥ v = 0 → Q *ᵥ (𝔇 *ᵥ v) = 0)
    {v : ((ι → ZMod n) × ι) × κ → ℂ} (hv : Q *ᵥ v = 0) :
    ∃ s, Q *ᵥ (v - torusDiffMatrix U *ᵥ s) = 0 ∧
      (multiscaleLandauProjection univ L k Ω U Q' a * 𝔇ᴴ) *ᵥ (v - torusDiffMatrix U *ᵥ s) = 0 := by
  by_cases hne : ∀ s, torusDiffMatrix U *ᵥ s ≠ v
  swap
  · push Not at hne
    obtain ⟨s, hs⟩ := hne
    exact ⟨s, by rw [hs, sub_self, mulVec_zero], by rw [hs, sub_self, mulVec_zero]⟩
  obtain ⟨R, hR⟩ : ∃ R, R = multiscaleLandauProjection univ L k Ω U Q' a := ⟨_, rfl⟩
  have hRR : R * R = R := by
    rw [hR]
    exact (isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ U Q'
      a).isIdempotentElem.eq
  have hg := conjTranspose_mul_add_mul_inv_multiscaleOperatorOn_eq_one hgeom hsupp univ
    (fun _ _ ↦ mem_univ _) hB
  have hQ'gR :=
    averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ U Q' a hK
  have hQP := Matrix.mul_mul_mul_eq_zero_of_forall_mulVec hQ'gR hQD
  have hDP := Matrix.conjTranspose_mul_mul_mul_eq_of_landau hg hQ'gR
  rw [← hR] at hQP hDP ⊢
  obtain ⟨g, hg'⟩ : ∃ g, g = (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹ := ⟨_, rfl⟩
  rw [← hg'] at hQP hDP
  have hs : torusDiffMatrix U *ᵥ ((g *ᵥ (R *ᵥ (𝔇ᴴ *ᵥ v))) ∘
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm) =
        (𝔇 * g * R) *ᵥ (𝔇ᴴ *ᵥ v) := by
    have h1 := Matrix.submatrix_mulVec_equiv (torusDiffMatrix U) (g *ᵥ (R *ᵥ (𝔇ᴴ *ᵥ v))) id
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
    rw [Function.comp_id] at h1
    refine h1.symm.trans ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    rfl
  refine ⟨_, by rw [hs, mulVec_sub, hv, mulVec_mulVec, hQP, zero_mulVec, sub_zero], ?_⟩
  have h1 : R * 𝔇ᴴ * (𝔇 * g * R) = R := by
    have h2 : R * 𝔇ᴴ * (𝔇 * g * R) = R * (𝔇ᴴ * 𝔇 * g * R) := by simp only [Matrix.mul_assoc]
    rw [h2, hDP, hRR]
  rw [hs, mulVec_sub, mulVec_mulVec _ (R * 𝔇ᴴ), h1, mulVec_mulVec, sub_self]

end Landau

section Line

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

omit [Fintype ι] in
/-- A unit step along `ν` from a site with coordinate `0` stays in the block of side `L^m ≥ 2`. -/
theorem blockCorner_add_single_one {n L m : ℕ} [NeZero n] (hL : 2 ≤ L) (hm : 1 ≤ m) (hn : 1 < n)
    {x : ι → ZMod n} {ν : ι} (hx : x ν = 0) :
    blockCorner L m (x + Pi.single ν 1) = blockCorner L m x := by
  have hLm : 1 < L ^ m := Nat.one_lt_pow (by omega) hL
  have : Fact (1 < n) := ⟨hn⟩
  funext γ
  simp only [blockCorner, Pi.add_apply]
  by_cases hγ : γ = ν
  · subst hγ
    rw [hx, zero_add, Pi.single_eq_same, ZMod.val_one, ZMod.val_zero, Nat.div_eq_of_lt hLm,
      Nat.zero_div]
  · rw [Pi.single_eq_of_ne hγ, add_zero]

/-- **Two parallel links with averages zero**: at the trivial background the averages over the
blocks of side `L^{K-i} ≥ 2` of `X` on the link `(0, μ)` and `-X` on `(e_ν, μ)`, `ν ≠ μ`, vanish. -/
theorem towerBlockSumAverage_one_single_sub_single {L N K i : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hi : i < K) {μ ν : ι} (hμν : μ ≠ ν) (X : selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
        (Pi.single ⟨0, μ⟩ X - Pi.single ⟨Pi.single ν 1, μ⟩ X) c = 0 := by
  have hn : 1 < towerSize L N K := by
    have h1 : L ^ K ≤ towerSize L N K := by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_right _ (NeZero.pos N)
    exact (Nat.one_lt_pow (by omega) hL).trans_le h1
  refine Subtype.ext ((towerBlockSumAverage_one_coe hi.le _ c).trans ?_)
  rw [ZeroMemClass.coe_zero, Finset.sum_comm, Finset.sum_eq_zero, smul_zero]
  intro t _
  simp only [Pi.sub_apply, AddSubgroupClass.coe_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  by_cases hc : c.dir = μ
  swap
  · have h1 : ∀ (z x : ι → ZMod (towerSize L N K)),
        ((Pi.single ⟨z, μ⟩ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
          ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) = 0 := fun z x ↦ by
      rw [Pi.single_eq_of_ne fun h ↦ hc (congrArg LatticeLink.dir h), ZeroMemClass.coe_zero]
    simp only [h1]
  have h1 : ∀ (z x : ι → ZMod (towerSize L N K)),
      ((Pi.single ⟨z, μ⟩ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
        ⟨x + t • Pi.single c.dir 1, c.dir⟩ : A) =
          if x = z - t • (Pi.single μ 1 : ι → ZMod (towerSize L N K)) then (X : A) else 0 := by
    intro z x
    rw [hc]
    by_cases hx : x = z - t • (Pi.single μ 1 : ι → ZMod (towerSize L N K))
    · rw [ite_eq_left hx, hx, sub_add_cancel, Pi.single_eq_same]
    · rw [ite_eq_right hx, Pi.single_eq_of_ne fun h ↦ hx (eq_sub_of_add_eq
        (congrArg LatticeLink.site h)), ZeroMemClass.coe_zero]
  simp only [h1, Finset.sum_ite_eq', mem_filter, mem_univ, true_and]
  have h2 : (Pi.single ν 1 : ι → ZMod (towerSize L N K)) - t • Pi.single μ 1 =
      (0 - t • Pi.single μ 1) + Pi.single ν 1 := by abel
  rw [h2, blockCorner_add_single_one hL (by omega) hn]
  rw [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hμν.symm, smul_zero, Pi.zero_apply, sub_zero]

/-- **The averages along a line of backgrounds**: at fixed volume and depth the averages at the
background `exp (i s h)` differ from those at the trivial background by `O(s)`. -/
theorem exists_norm_towerBlockSumAverage_expUnitary_smul_sub_one_le {L N K : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    (h Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    ∃ C s₀ : ℝ, 0 ≤ C ∧ 0 < s₀ ∧ ∀ s : ℝ, 0 ≤ s → s ≤ s₀ → ∀ i ≤ K,
      ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ‖(towerBlockSumAverage contourFamily (fun l ↦ selfAdjoint.expUnitary (s • h l)) i Y c : A) -
          (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c : A)‖ ≤ C * s := by
  have hLp : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hLK : (1 : ℝ) ≤ (L : ℝ) ^ K := one_le_pow₀ hLp
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℝ, α₁ = 4 * ‖h‖ * ((L : ℝ) ^ K) ^ 2 := ⟨_, rfl⟩
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℝ, β₁ = ‖h‖ * (L : ℝ) ^ K := ⟨_, rfl⟩
  have hα₁0 : 0 ≤ α₁ := by rw [hα₁]; positivity
  have hβ₁0 : 0 ≤ β₁ := by rw [hβ₁]; positivity
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = blockSumCompareConst ι A L α₁ β₁ := ⟨_, rfl⟩
  have hΘs : ∀ s : ℝ, blockSumCompareConst ι A L (α₁ * s) (β₁ * s) = Θ * s := fun s ↦ by
    rw [hΘ, blockSumCompareConst, blockSumCompareConst]
    ring
  have hΘ0 : 0 ≤ Θ := by
    rw [hΘ, blockSumCompareConst]
    have h1 := stepBlockSumConst_nonneg (ι := ι) (A := A) L
    have h2 : (0 : ℝ) ≤ L * (L - 1) := mul_nonneg (by linarith) (by linarith)
    positivity
  have hr := stepCompareRadius_pos (ι := ι) (A := A) L
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = stepCompareRadius ι A L := ⟨_, rfl⟩
  rw [← hrd] at hr
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 432 *
    (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨(L : ℝ) ^ K * (Θ * Real.exp Θ * ‖Y‖),
    min 1 (min (r / (2 * α₁ + 1)) (1 / (3 * (q * α₁) + 1))), by positivity,
    lt_min one_pos (lt_min (by positivity) (by positivity)), fun s hs hs₀ i hi c ↦ ?_⟩
  simp only [le_min_iff] at hs₀
  obtain ⟨hs1, hs2, hs3⟩ := hs₀
  rw [le_div_iff₀ (by positivity)] at hs2 hs3
  have hl : ∀ l, ‖((selfAdjoint.expUnitary (s • h l) : unitary A) : A) - 1‖ ≤ s * ‖h‖ := fun l ↦
    (Unitary.norm_expUnitary_smul_sub_one_le s (h l)).trans (by
      rw [abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h l) hs)
  have hLK0 : (L : ℝ) ^ K ≠ 0 := (zero_lt_one.trans_le hLK).ne'
  have h1 := norm_towerBlockSumAverageNormalized_sub_one_le_of_near (i := i) hL hN
    (U := fun l ↦ selfAdjoint.expUnitary (s • h l)) (α₀ := α₁ * s) (β := β₁ * s) (by positivity)
    (by positivity) (by rw [← hrd]; nlinarith) (by rw [← hq]; nlinarith)
    (fun p ↦ (norm_plaquetteHolonomy_sub_one_le_four_mul _ _ hl p).trans_eq (by
      rw [hα₁]
      field_simp))
    (fun l ↦ (hl l).trans_eq (by
      rw [hβ₁]
      field_simp)) hi Y (norm_nonneg Y) (norm_le_pi_norm Y) c
  rw [hΘs] at h1
  have hLi : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have h2 : ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (towerBlockSumAverage contourFamily U i Y c : A) = ((L : ℝ) ^ (K - i)) •
        (towerBlockSumAverageNormalized contourFamily U i Y c : A) := fun U ↦ by
    rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, smul_inv_smul₀ hLi.ne']
  rw [h2, h2 1, ← smul_sub, norm_smul, Real.norm_of_nonneg hLi.le]
  have h3 : Θ * s * ((L : ℝ) ^ i)⁻¹ * Real.exp (Θ * s) * ‖Y‖ ≤ Θ * Real.exp Θ * ‖Y‖ * s := by
    have h4 : ((L : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hLp)
    have h5 : Real.exp (Θ * s) ≤ Real.exp Θ :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hΘ0 hs1)
    calc _ = Θ * s * (((L : ℝ) ^ i)⁻¹ * Real.exp (Θ * s)) * ‖Y‖ := by ring
      _ ≤ Θ * s * (1 * Real.exp Θ) * ‖Y‖ := by gcongr
      _ = _ := by ring
  calc (L : ℝ) ^ (K - i) * _ ≤ (L : ℝ) ^ K * (Θ * Real.exp Θ * ‖Y‖ * s) :=
        mul_le_mul (pow_le_pow_right₀ hLp (Nat.sub_le K i)) (h1.trans h3) (norm_nonneg _)
          (by positivity)
    _ = _ := by ring

/-- **The class of (14) along a line of backgrounds**: at fixed volume the background
`exp (i s h)`, `s > 0`, is in the class of (14) with the constant `C s`. -/
theorem exists_forall_expUnitary_smul_mem_domainRegularSet {n L K : ℕ} [NeZero n] [NeZero L]
    (Ω : ℕ → Finset (ι → ZMod n)) (h : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → (fun l ↦ selfAdjoint.expUnitary (s • h l)) ∈
      domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ C * s) (fun _ ↦ C * s) Ω K Set.univ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((L : ℝ) ^ K) ^ 3 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (4 * ‖h‖ + Fintype.card ι * (2 * (4 * ‖h‖)) + 1) * P := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  refine ⟨C, hC0, fun s hs ↦ ?_⟩
  have hl : ∀ l, ‖((selfAdjoint.expUnitary (s • h l) : unitary A) : A) - 1‖ ≤ s * ‖h‖ := fun l ↦
    (Unitary.norm_expUnitary_smul_sub_one_le s (h l)).trans (by
      rw [abs_of_pos hs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h l) hs.le)
  have hW := norm_plaquetteHolonomy_sub_one_le_four_mul (Pi.single · (1 : ZMod n)) _ hl
  have hlev : ∀ j ≤ K, ∀ m ≤ 3, C * s / P ≤ C * s * levelSpacing L j ^ m := fun j hj m hm ↦ by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ hL1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [levelSpacing, inv_pow, hP]
    refine inv_anti₀ (by positivity) ?_
    calc ((L : ℝ) ^ j) ^ m ≤ ((L : ℝ) ^ j) ^ 3 := pow_le_pow_right₀ h1 hm
      _ ≤ ((L : ℝ) ^ K) ^ 3 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1 hj) 3
  have hCP : C * s / P = (4 * ‖h‖ + Fintype.card ι * (2 * (4 * ‖h‖)) + 1) * s := by
    rw [hC]
    field_simp
  have h0 : 0 ≤ ‖h‖ * s := by positivity
  have h0' : 0 ≤ (Fintype.card ι : ℝ) * (‖h‖ * s) := by positivity
  refine mem_domainRegularSet_of_forall fun j hj ↦ ⟨fun p _ _ ↦ ?_, fun l _ _ ↦ ?_⟩
  · refine (hW p).trans_lt (lt_of_lt_of_le ?_ (hlev j hj 2 (by norm_num)))
    rw [hCP]
    nlinarith
  · refine (LargeField.norm_plaquetteDivergence_le_of_meets (Pi.single · 1)
      (δ := 4 * (s * ‖h‖)) (by positivity) _ l fun p _ _ ↦ hW p).trans_lt
        (lt_of_lt_of_le ?_ (hlev j hj 3 le_rfl))
    rw [hCP]
    nlinarith

end Line

/-- The curl of the field `1` on the link `(0, μ)` and `-1` on `(e_ν, μ)`, `μ < ν`, is not zero. -/
theorem sum_sq_curl_single_sub_single_pos {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}
    [NeZero n] (hn : 1 < n) {μ ν : ι} (hμν : μ < ν) :
    0 < ∑ p : LatticePlaquette (ι → ZMod n) ι, Abelian.curl (Pi.single · 1)
      (Pi.single ⟨0, μ⟩ 1 - Pi.single ⟨Pi.single ν 1, μ⟩ 1 : LatticeLink (ι → ZMod n) ι → ℝ)
        p ^ 2 := by
  have : Fact (1 < n) := ⟨hn⟩
  have h1 : (Pi.single ν 1 : ι → ZMod n) ≠ 0 := fun h ↦
    one_ne_zero ((Pi.single_eq_same (M := fun _ ↦ ZMod n) ν 1).symm.trans (congrFun h ν))
  refine Finset.sum_pos' (fun p _ ↦ sq_nonneg _) ⟨⟨0, μ, ν, hμν⟩, mem_univ _, ?_⟩
  refine pow_pos (lt_of_lt_of_eq (zero_lt_two (α := ℝ)) (Eq.symm ?_)) 2
  rw [Abelian.curl_apply]
  simp only [Pi.sub_apply, zero_add]
  rw [Pi.single_eq_same, Pi.single_eq_same,
    Pi.single_eq_of_ne fun h ↦ h1 (congrArg LatticeLink.site h).symm,
    Pi.single_eq_of_ne fun h ↦ hμν.ne' (congrArg LatticeLink.dir h),
    Pi.single_eq_of_ne fun h ↦ hμν.ne' (congrArg LatticeLink.dir h),
    Pi.single_eq_of_ne fun h ↦ h1 (congrArg LatticeLink.site h),
    Pi.single_eq_of_ne fun h ↦ hμν.ne' (congrArg LatticeLink.dir h),
    Pi.single_eq_of_ne fun h ↦ hμν.ne' (congrArg LatticeLink.dir h)]
  norm_num

section Main

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The first variation vanishes on the covariant gradients in the coordinates of `𝔤`**: for
complex coordinates `σ` of a gauge function, `𝒜′(0)` vanishes on the field with the coordinates
`D σ`. -/
theorem fderiv_weightedWilsonActionC_zero_sum_torusDiffMatrix_eq_zero {n : ℕ} [NeZero n]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (σ : (ι → ZMod n) × κ → ℂ) :
    fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
        (fun l ↦ ∑ i, (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ σ) ((l.site, l.dir), i) •
          (b i : A)) = 0 := by
  obtain ⟨ω₁, hω₁⟩ : ∃ ω₁ : (ι → ZMod n) → selfAdjoint A, ∀ x, ω₁ x =
    ∑ i, (σ (x, i)).re • (Submodule.inclusion h𝔤 (b i) : selfAdjoint A) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨ω₂, hω₂⟩ : ∃ ω₂ : (ι → ZMod n) → selfAdjoint A, ∀ x, ω₂ x =
    ∑ i, (σ (x, i)).im • (Submodule.inclusion h𝔤 (b i) : selfAdjoint A) := ⟨_, fun _ ↦ rfl⟩
  have hω : ∀ x, ∑ i, σ (x, i) • (b i : A) = (ω₁ x : A) + Complex.I • (ω₂ x : A) := fun x ↦ by
    rw [hω₁, hω₂, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = (σ (x, i)).re • (b i : A) + Complex.I • ((σ (x, i)).im • (b i : A))
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm Complex.I,
      Complex.re_add_im]
  have hF : (fun l : LatticeLink (ι → ZMod n) ι ↦ ∑ i,
      (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ σ) ((l.site, l.dir), i) • (b i : A)) =
      (-1 : ℂ) • (fun l ↦ (gaugeDirection (Pi.single · 1) W ω₁ l : A)) +
        (-Complex.I) • (fun l ↦ (gaugeDirection (Pi.single · 1) W ω₂ l : A)) := by
    funext l
    have h1 := euclideanField_covariantDiffMatrix_mulVec (Pi.single · 1) (fun l ↦ ρ𝔤 (W l)) σ
      l.site l.dir
    have h2 := Unitary.sum_smul_toEuclideanUnitary
      (Representation.subrepresentation (Unitary.conjRep ℝ A) 𝔤
        Submodule.IsUnitaryConjInvariant.le_comap) id
      (fun g x ↦ Unitary.conjRep_apply (S := ℝ) g (x : A)) b
      (fun u ↦ Unitary.transpose_toMatrix_restrict_conjRep_mul_self (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb
        (Submodule.IsUnitaryConjInvariant.le_comap u)) (W l)
      (euclideanField σ (l.site + Pi.single l.dir 1))
    have h3 : ∀ i, (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ σ) ((l.site, l.dir), i) =
        ((ρ𝔤 (W l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField σ (l.site + Pi.single l.dir 1))) i - σ (l.site, i) := fun i ↦
      congrArg (fun v : EuclideanSpace ℂ κ ↦ v i) h1
    simp only [h3, sub_smul, Finset.sum_sub_distrib]
    rw [h2]
    change (W l : A) * (∑ i, σ (l.site + Pi.single l.dir 1, i) • (b i : A)) * star (W l : A) - _ =
      (-1 : ℂ) • (gaugeDirection (Pi.single · 1) W ω₁ l : A) +
        (-Complex.I) • (gaugeDirection (Pi.single · 1) W ω₂ l : A)
    rw [hω, hω, coe_gaugeDirection_apply, coe_gaugeDirection_apply]
    simp only [LatticeLink.target, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
      neg_smul, one_smul]
    abel
  have ht : ∀ x y : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (x * y) =
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (y * x) := fun x y ↦ htr x y
  rw [hF, map_add, map_smul, map_smul, fderiv_weightedWilsonActionC_zero_gaugeDirection _ _ ht,
    fderiv_weightedWilsonActionC_zero_gaugeDirection _ _ ht, smul_zero, smul_zero, add_zero]

include htr hb in
open scoped Matrix.Norms.L2Operator in
/-- **A bounded right inverse of the averages on a colour subspace, every `L ≥ 2`**: the entries of
the constrained minimiser are bounded, uniformly in the volume, the depth, the domain sequence and
the background of the class of T. Bałaban, CMP 102 (1985), 277, (14), p. 280. -/
theorem exists_rightInverse_norm_apply_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ CM αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ CM ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    ∃ M : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Q * M = 1 ∧ ∀ q r, ‖M q r‖ ≤ CM := by
  obtain ⟨lam, C₀, C₁, εs, εJs, ϱ₂, ν₂, hlam, hC₀, hC₁, hεs, hεJs, HM⟩ :=
    exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_le_subrepresentation (ι := ι) b τ htr
      hb h𝔤 hτ0 (.id ℂ A) (fun _ _ _ ↦ rfl) hL ha
  have hCM : 0 ≤ C₀ + C₁ * εJs := by positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (‖ContinuousLinearMap.id ℂ A‖ + 1) * (1 + Fintype.card ι) :=
    ⟨_, rfl⟩
  have hY0 : 0 < Y := by rw [hY]; positivity
  refine ⟨C₀ + C₁ * εJs, min (min εs 1) (εJs / Y), ϱ₂, ν₂, hCM,
    lt_min (lt_min hεs one_pos) (div_pos hεJs hY0),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [le_min_iff] at hαs
  obtain ⟨⟨hαε, hα1⟩, hαJ⟩ := hαs
  obtain ⟨hWp, hWJ⟩ :=
    norm_plaquetteHolonomy_and_current_le_of_mem_domainRegularSet hα hα1 (.id ℂ A) hW
  obtain ⟨-, hS, hM⟩ := HM N K K Ω hΩ.isMultiscaleGeometry le_rfl hN ϱ hϱ hΩ.separated_of_one_le W
    α hα hαε hWp (Y * α) (by positivity) ((le_div_iff₀' hY0).1 hαJ) (by rw [hY]; exact hWJ) Q hQ
  have hCle : C₀ + C₁ * (Y * α) ≤ C₀ + C₁ * εJs :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_div_iff₀' hY0).1 hαJ) hC₁)
  refine ⟨_, Matrix.mul_constrainedMinimizer hS, fun q r ↦ ?_⟩
  have h1 := (hM r.1 (Pi.single r 1) (fun r' hr' ↦ by
    by_contra h
    exact hr' (Pi.single_eq_of_ne (fun h' ↦ h (congrArg Prod.fst h')) _)) q.1.1 q.1.2).1
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hm : (1 : ℝ) ≤ (L : ℝ) ^ (r.1.1.1.1 : ℕ) := one_le_pow₀ hL1
  have hg : √(∑ r', ‖(Pi.single r 1 :
      LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ) r'‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single r (fun r' _ h ↦ by
      rw [Pi.single_eq_of_ne h, norm_zero, zero_pow two_ne_zero])
      (fun h ↦ absurd (mem_univ r) h), Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one]
  rw [hg, mul_one] at h1
  have h2 := (PiLp.norm_apply_le _ q.2).trans h1
  rw [show ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ), euclideanField v (q.1.1, q.1.2) q.2 =
    v q from fun _ ↦ rfl, mulVec_single_one, col_apply, mul_diagonal, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hm)] at h2
  refine (le_mul_of_one_le_right (norm_nonneg _) hm).trans (h2.trans ?_)
  refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (neg_nonpos.2
    (mul_nonneg hlam.le (layerDist_nonneg (Nat.cast_nonneg L) _ _))))).trans ?_
  exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hm))).trans hCle

open scoped Matrix.Norms.L2Operator in
/-- **A constrained field on which the first variation of the action is not zero, for all values of
the thresholds** (T. Bałaban, CMP 102 (1985), 277, (28), p. 282, (100), p. 293): `𝔤 ≠ 0` is a real
subspace of the self-adjoint elements invariant under the conjugations, `μ₀ < ν₀` two directions.
For `α_* > 0`, `ϱ_*` and `ν_*` there are a volume `N ≥ ν_*`, a domain sequence of depth two with
separation `ϱ ≥ ϱ_*`, `Ω₁` proper and `0 ∈ Ω₂`, and a background of the class of (14), p. 280, with
`0 < α ≤ α_*`, such that a field `x` with values in the complex span of `𝔤`, zero averages and the
Landau gauge has `𝒜′(0) x ≠ 0`. The links of this background are exponentials `exp(i h(l))`,
`h(l) ∈ 𝔤`, and they commute. -/
theorem exists_constrainedField_fderiv_action_ne_zero_subrepresentation [Nonempty κ] [Nontrivial A]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {αs : ℝ} (hαs : 0 < αs) (ϱs : ℝ)
    (νs : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (ϱ α : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N 2)))
      (W : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary A),
      νs ≤ N ∧ ϱs ≤ ϱ ∧ 0 < α ∧ α ≤ αs ∧ IsDomainSequence L N 2 1 ϱ Ω ∧ (∃ x, x ∉ Ω 1) ∧ 0 ∈ Ω 2 ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 2 Set.univ ∧
      (∃ h : LatticeLink (ι → ZMod (towerSize L N 2)) ι → selfAdjoint A,
        (∀ l, (h l : A) ∈ 𝔤) ∧ W = fun l ↦ selfAdjoint.expUnitary (h l)) ∧
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω × κ)
      (((ι → ZMod (towerSize L N 2)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W 2 Ω →
    let Q' := cellKernelMatrix L 2 Ω
      (fun c z ↦ gaugeAverageKernel L N 2 contourFamily 2 Ω W c z ρ𝔤)
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N 2)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N 2)))} → _)
    let R := multiscaleLandauProjection univ L 2 Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let c := fun (x : LatticeLink (ι → ZMod (towerSize L N 2)) ι → A)
      (p : ((ι → ZMod (towerSize L N 2)) × ι) × κ) ↦ τ ((b p.2 : A) * x ⟨p.1.1, p.1.2⟩)
    ∃ x, (Q *ᵥ c x = 0 ∧ (R * Dᴴ) *ᵥ c x = 0 ∧ ∀ l, x l ∈ Submodule.span ℂ (𝔤 : Set A)) ∧
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 x ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨ε₀, ϱ₀, ν₀', hε₀, HP⟩ :=
    exists_isUnit_and_posDef_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨CM, α₁, ϱ₁, ν₁, hCM, hα₁, HM⟩ := exists_rightInverse_norm_apply_le_subrepresentation
    (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨N, hN0, Ω, -, -, hN, hΩ, hout, h0, -⟩ :=
    exists_isDomainSequence_two_current_ne_zero (L := L) hμν one_pos (max ϱs (max ϱ₀ ϱ₁))
      (max νs (max ν₀' (max ν₁ (2 * ((2 * Fintype.card ι + 3) * L + 1)))))
  simp only [max_le_iff] at hN
  have hgeom := hΩ.isMultiscaleGeometry
  have hLN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    hN.2.2.2.trans (Nat.le_mul_of_pos_left N (NeZero.pos L))
  have hn : 1 < towerSize L N 2 := by
    have h1 : L ^ 2 ≤ towerSize L N 2 := by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_right _ (NeZero.pos N)
    exact (Nat.one_lt_pow (by omega) hL).trans_le h1
  -- the field on two parallel links
  obtain ⟨i₀⟩ := ‹Nonempty κ›
  have hτb := PositiveLinearMap.map_mul_eq_ite_of_re (b := b) (τ := τ) h𝔤
    (fun i j ↦ htr (b i) (b j)) hb
  obtain ⟨T, hT⟩ : ∃ T : selfAdjoint A, T = Submodule.inclusion h𝔤 (b i₀) := ⟨_, rfl⟩
  have hTb : (T : A) = b i₀ := by rw [hT]; rfl
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : LatticeLink (ι → ZMod (towerSize L N 2)) ι, l₁ = ⟨0, μ₀⟩ := ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l₂ : LatticeLink (ι → ZMod (towerSize L N 2)) ι,
    l₂ = ⟨Pi.single ν₀ 1, μ₀⟩ := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : LatticeLink (ι → ZMod (towerSize L N 2)) ι → selfAdjoint A,
    h = Pi.single l₁ T - Pi.single l₂ T := ⟨_, rfl⟩
  -- the averages of the field at the trivial background are zero
  have havg : ∀ r : LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω,
      towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary A) (2 - r.1.1.1) h
          ⟨towerIndex L N 2 (2 - r.1.1.1) r.1.1.2, r.1.2⟩ = 0 := fun r ↦ by
    rw [hh, hl₁, hl₂]
    by_cases hr : (r.1.1.1 : ℕ) = 0
    · have hb0 : blockCorner L 2 (0 : ι → ZMod (towerSize L N 2)) = 0 := by
        funext γ
        simp [blockCorner]
      have h1 : ∀ x : ι → ZMod (towerSize L N 2), blockCorner L 2 x = 0 →
          towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary A) (2 - r.1.1.1)
            (Pi.single ⟨x, μ₀⟩ T) ⟨towerIndex L N 2 (2 - r.1.1.1) r.1.1.2, r.1.2⟩ = 0 :=
        fun x hx ↦ by
          by_contra hne
          have h2 := (eq_zero_or_of_towerBlockSumAverage_single_ne_zero hgeom one_le_two h0 1 r hx
            μ₀ T hne).1
          omega
      have h2 := blockCorner_add_single_one hL one_le_two hn
        (x := (0 : ι → ZMod (towerSize L N 2))) (ν := ν₀) rfl
      rw [zero_add, hb0] at h2
      rw [map_sub, Pi.sub_apply, h1 _ hb0, h1 _ h2, sub_zero]
    · have h3 : (r.1.1.1 : ℕ) < 3 := r.1.1.1.2
      exact towerBlockSumAverage_one_single_sub_single hL (by omega) hμν.ne T _
  -- the first variation along the line
  have ht : ∀ x y : A, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (x * y) =
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (y * x) := fun x y ↦ htr x y
  obtain ⟨κ₀, hκ₀, hline⟩ : ∃ κ₀ : ℂ, κ₀ ≠ 0 ∧ HasDerivAt (fun s : ℝ ↦
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1)
          fun l ↦ selfAdjoint.expUnitary (s • h l)) 0 (fun l ↦ (h l : A))) κ₀ 0 := by
    refine ⟨_, ?_, hasDerivAt_fderiv_weightedWilsonActionC_expUnitary_smul _ _ ht _ h⟩
    have h1 : (fun l ↦ (h l : A)) = fun l ↦ (((Pi.single l₁ 1 - Pi.single l₂ 1 :
        LatticeLink (ι → ZMod (towerSize L N 2)) ι → ℝ) l : ℝ) : ℂ) • (b i₀ : A) := by
      funext l
      rw [hh, Pi.sub_apply, Pi.sub_apply, AddSubgroupClass.coe_sub, Complex.ofReal_sub, sub_smul]
      refine congrArg₂ _ ?_ ?_
      · by_cases hl : l = l₁
        · rw [hl, Pi.single_eq_same, Pi.single_eq_same, Complex.ofReal_one, one_smul, hTb]
        · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, Complex.ofReal_zero, zero_smul]
          rfl
      · by_cases hl : l = l₂
        · rw [hl, Pi.single_eq_same, Pi.single_eq_same, Complex.ofReal_one, one_smul, hTb]
        · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl, Complex.ofReal_zero, zero_smul]
          rfl
    rw [h1, sum_mul_trace_curlC_sq_smul_const]
    refine mul_ne_zero ?_ ?_
    · change τ ((b i₀ : A) * b i₀) ≠ 0
      rw [hτb, ite_eq_left rfl]
      exact one_ne_zero
    · simp only [one_mul]
      rw [← Complex.ofReal_sum, hl₁, hl₂]
      exact Complex.ofReal_ne_zero.2 (sum_sq_curl_single_sub_single_pos hn hμν).ne'
  -- the constants of the volume
  obtain ⟨C₂, s₂, hC₂, hs₂, H2⟩ :=
    exists_norm_towerBlockSumAverage_expUnitary_smul_sub_one_le hL hLN h h
  obtain ⟨C₁, hC₁, H1⟩ :=
    exists_forall_expUnitary_smul_mem_domainRegularSet (L := L) (K := 2) Ω h
  obtain ⟨tn, htn⟩ : ∃ tn : ℝ, tn = ‖(PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)‖ :=
    ⟨_, rfl⟩
  have htn0 : 0 ≤ tn := by rw [htn]; positivity
  obtain ⟨Bn, hBn⟩ : ∃ Bn : ℝ, Bn = ∑ i, ‖(b i : A)‖ := ⟨_, rfl⟩
  have hBn0 : 0 ≤ Bn := by rw [hBn]; positivity
  have hbBn : ∀ i, ‖(b i : A)‖ ≤ Bn := fun i ↦ by
    rw [hBn]
    exact Finset.single_le_sum (f := fun i ↦ ‖(b i : A)‖) (fun i _ ↦ norm_nonneg _) (mem_univ i)
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ, Cd = (L : ℝ) ^ (Fintype.card ι * 2) * (‖τᵣ‖ * (Bn * C₂)) :=
    ⟨_, rfl⟩
  have hCd0 : 0 ≤ Cd := by rw [hCd]; positivity
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℝ, K₃ =
    Fintype.card (((ι → ZMod (towerSize L N 2)) × ι) × κ) * (tn * C₁ * Bn) *
      (Fintype.card (LevelBond (univ : Finset (ι → ZMod (towerSize L N 2))) L 2 Ω × κ) *
        (CM * Cd)) := ⟨_, rfl⟩
  have hK₃0 : 0 ≤ K₃ := by rw [hK₃]; positivity
  -- the size of the background
  obtain ⟨αm, hαm⟩ : ∃ αm : ℝ, αm = min αs (min ε₀ α₁) := ⟨_, rfl⟩
  have hαm0 : 0 < αm := by rw [hαm]; exact lt_min hαs (lt_min hε₀ hα₁)
  obtain ⟨s, hs0, hs2, hsα, hsg⟩ := hline.exists_pos_mul_sq_lt_norm hκ₀ (by
    simp only [zero_smul, selfAdjoint.expUnitary_zero]
    exact congrArg (fun φ : (LatticeLink (ι → ZMod (towerSize L N 2)) ι → A) →L[ℂ] ℂ ↦
      φ fun l ↦ (h l : A)) (fderiv_weightedWilsonActionC_zero _ _ _)) hK₃0 hs₂ hαm0 hC₁
  rw [hαm] at hsα
  simp only [le_min_iff] at hsα
  obtain ⟨hsα₀, hsε, hsα₁⟩ := hsα
  have hCs : 0 < C₁ * s := mul_pos hC₁ hs0
  have hW := H1 s hs0
  obtain ⟨W, hWd⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N 2)) ι → unitary A,
    W = fun l ↦ selfAdjoint.expUnitary (s • h l) := ⟨_, rfl⟩
  rw [← hWd] at hW hsg
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 2)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L 2 Ω p.site ^ 2 := fun p ↦
    (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ C₁ * s) (εl := fun _ ↦ C₁ * s) (c := C₁ * s) NeZero.one_le hCs.le
      (fun _ _ ↦ le_rfl) hW p).trans (div_le_div_of_nonneg_right hsε (sq_nonneg _))
  refine ⟨N, hN0, max ϱs (max ϱ₀ ϱ₁), C₁ * s, Ω, W, hN.1, le_max_left _ _, hCs, hsα₀, hΩ, hout, h0,
    hW, ⟨fun l ↦ s • h l, fun l ↦ ?_, hWd⟩, fun Q hQ ↦ ?_⟩
  · have hT𝔤 : (T : A) ∈ 𝔤 := hTb ▸ (b i₀).2
    have h1 (l') : ((Pi.single l' T : LatticeLink (ι → ZMod (towerSize L N 2)) ι →
        selfAdjoint A) l : A) ∈ 𝔤 := by
      by_cases hl : l = l'
      · rw [hl, Pi.single_eq_same]
        exact hT𝔤
      · rw [Pi.single_eq_of_ne hl]
        exact 𝔤.zero_mem
    rw [selfAdjoint.val_smul, hh, Pi.sub_apply, AddSubgroupClass.coe_sub]
    exact 𝔤.smul_mem _ (𝔤.sub_mem (h1 l₁) (h1 l₂))
  obtain ⟨hB, hKG, hQD, -⟩ := HP N 2 2 Ω hgeom le_rfl hN.2.1 (max ϱs (max ϱ₀ ϱ₁))
    ((le_max_left _ _).trans (le_max_right _ _)) hΩ.separated_of_one_le W hWp Q hQ
  obtain ⟨M, hQM, hMn⟩ := HM N 2 1 hN.2.2.1 (max ϱs (max ϱ₀ ϱ₁)) Ω hΩ
    ((le_max_right _ _).trans (le_max_right _ _)) W (C₁ * s) hCs.le hsα₁ hW Q hQ
  intro Q' D R c
  -- the field with given coordinates
  obtain ⟨F, hF⟩ : ∃ F : ((((ι → ZMod (towerSize L N 2)) × ι) × κ) → ℂ) →ₗ[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N 2)) ι → A),
      ∀ y l, F y l = ∑ i, y ((l.site, l.dir), i) • (b i : A) :=
    ⟨{ toFun := fun y l ↦ ∑ i, y ((l.site, l.dir), i) • (b i : A)
       map_add' := fun y z ↦ funext fun l ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
       map_smul' := fun r y ↦ funext fun l ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] },
      fun _ _ ↦ rfl⟩
  have hcF : ∀ y, c (F y) = y := fun y ↦ by
    funext p
    change τ ((b p.2 : A) * F y ⟨p.1.1, p.1.2⟩) = _
    rw [hF]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hτb, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hFc : F (c fun l ↦ (h l : A)) = fun l ↦ (h l : A) := by
    funext l
    rw [hF]
    change ∑ i, τ ((b i : A) * (h l : A)) • (b i : A) = _
    refine PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤 (fun i j ↦ htr (b i) (b j))
      hb ?_
    rw [hh, Pi.sub_apply, AddSubgroupClass.coe_sub]
    have h1 : ∀ l' : LatticeLink (ι → ZMod (towerSize L N 2)) ι,
        ((Pi.single l' T : LatticeLink (ι → ZMod (towerSize L N 2)) ι → selfAdjoint A) l : A) ∈
          Submodule.span ℂ (𝔤 : Set A) := fun l' ↦ by
      by_cases hl : l = l'
      · rw [hl, Pi.single_eq_same, hTb]
        exact Submodule.subset_span (b i₀).2
      · rw [Pi.single_eq_of_ne hl]
        exact Submodule.zero_mem _
    exact Submodule.sub_mem _ (h1 l₁) (h1 l₂)
  have hch : c (fun l ↦ (h l : A)) =
      Pi.single ((l₁.site, l₁.dir), i₀) 1 - Pi.single ((l₂.site, l₂.dir), i₀) 1 := by
    have h1 : ∀ l' : LatticeLink (ι → ZMod (towerSize L N 2)) ι,
        F (Pi.single ((l'.site, l'.dir), i₀) 1) = fun l ↦ ((Pi.single l' T :
          LatticeLink (ι → ZMod (towerSize L N 2)) ι → selfAdjoint A) l : A) := fun l' ↦ by
      funext l
      rw [hF]
      by_cases hl : l = l'
      · subst hl
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
          rw [Pi.single_eq_of_ne (fun h' ↦ hi (congrArg Prod.snd h')), zero_smul])
          (fun h' ↦ absurd (mem_univ i₀) h'), Pi.single_eq_same, Pi.single_eq_same, one_smul, hTb]
      · rw [Pi.single_eq_of_ne hl, ZeroMemClass.coe_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Pi.single_eq_of_ne (fun h' ↦ hl ?_), zero_smul]
        have h2 := congrArg Prod.fst h'
        have h3 : l.site = l'.site := congrArg Prod.fst h2
        have h4 : l.dir = l'.dir := congrArg Prod.snd h2
        cases l
        cases l'
        cases h3
        cases h4
        rfl
    rw [← hcF (Pi.single ((l₁.site, l₁.dir), i₀) 1 - Pi.single ((l₂.site, l₂.dir), i₀) 1), map_sub,
      h1, h1, hh]
    rfl
  -- the averages of the field at the background
  have hQh : ∀ r, ‖(Q *ᵥ c fun l ↦ (h l : A)) r‖ ≤ Cd * s := fun r ↦ by
    have h1 : (Q *ᵥ c fun l ↦ (h l : A)) r = (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        τᵣ ((b r.2 : A) * (towerBlockSumAverage contourFamily W (2 - r.1.1.1.1) h
          ⟨towerIndex L N 2 (2 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)) : ℝ) : ℂ) := by
      rw [hch, mulVec_sub, mulVec_single_one, mulVec_single_one, Pi.sub_apply, col_apply, col_apply,
        hQ, levelBondAverageMatrix, of_apply, of_apply,
        ← hT, hh, map_sub, Pi.sub_apply, AddSubgroupClass.coe_sub, mul_sub,
        map_sub, mul_sub, Complex.ofReal_sub]
    have h2 := H2 s hs0.le hs2 (2 - r.1.1.1.1) (Nat.sub_le _ _)
      ⟨towerIndex L N 2 (2 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩
    rw [havg r.1, ZeroMemClass.coe_zero, sub_zero, ← hWd] at h2
    rw [h1, Complex.norm_real, norm_mul, Real.norm_of_nonneg (by positivity)]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
    have h3 : (L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) ≤ (L : ℝ) ^ (Fintype.card ι * 2) :=
      pow_le_pow_right₀ hL1 (Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 r.1.1.1.1.2))
    have h4 : ‖τᵣ ((b r.2 : A) * (towerBlockSumAverage contourFamily W (2 - r.1.1.1.1) h
        ⟨towerIndex L N 2 (2 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A))‖ ≤ ‖τᵣ‖ * (Bn * (C₂ * s)) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul (hbBn _) h2 (norm_nonneg _) hBn0)) (norm_nonneg _))
    refine (mul_le_mul h3 h4 (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [hCd]
    ring
  -- the first variation on one coordinate
  have hJ1 : ∀ q, ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0
        (F (Pi.single q 1))‖ ≤ tn * (C₁ * s) * Bn := fun q ↦ by
    have h1 : F (Pi.single q 1) = Pi.single ⟨q.1.1, q.1.2⟩ (b q.2 : A) := by
      funext l
      rw [hF]
      by_cases hl : l = ⟨q.1.1, q.1.2⟩
      · subst hl
        rw [Pi.single_eq_same, Finset.sum_eq_single q.2 (fun i _ hi ↦ by
          rw [Pi.single_eq_of_ne (fun h' ↦ hi (congrArg Prod.snd h')), zero_smul])
          (fun h' ↦ absurd (mem_univ _) h')]
        exact (congrArg (· • (b q.2 : A)) (Pi.single_eq_same (M := fun _ ↦ ℂ) q 1)).trans
          (one_smul _ _)
      · rw [Pi.single_eq_of_ne hl]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [Pi.single_eq_of_ne (fun h' ↦ hl ?_), zero_smul]
        rw [← h']
    rw [h1]
    refine (norm_fderiv_weightedWilsonActionC_zero_single_le τ htr NeZero.one_le hCs.le hW _
      _).trans ?_
    rw [← htn]
    refine mul_le_mul ?_ (hbBn _) (norm_nonneg _) (by positivity)
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀
      (one_le_pow₀ (one_le_layerScale NeZero.one_le _)))
  obtain ⟨y, hy1, hy2, hy3⟩ := Matrix.exists_mulVec_eq_zero_and_apply_ne_zero
    (S := torusDiffMatrix fun l ↦ ρ𝔤 (W l)) (G := R * Dᴴ) hQM
    (fun v hv ↦ exists_sub_torusDiffMatrix_mulVec_constrained hgeom
      (fun c y h ↦ cellKernelMatrix_apply_ne_zero h) hB hKG hQD hv)
    ((fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0).toLinearMap ∘ₗ F)
    (fun σ ↦ (congrArg _ (funext fun l ↦ hF _ l)).trans
      (fderiv_weightedWilsonActionC_zero_sum_torusDiffMatrix_eq_zero b τ htr hb h𝔤 W σ))
    (c fun l ↦ (h l : A)) hMn hQh hJ1 (by
      refine lt_of_eq_of_lt ?_ (hsg.trans_eq (congrArg (fun x ↦ ‖fderiv ℂ (weightedWilsonActionC
        (Pi.single · 1) (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 x‖)
          hFc.symm))
      rw [hK₃]
      ring)
  exact ⟨F y, ⟨by rw [hcF]; exact hy1, by rw [hcF]; exact hy2, fun l ↦ by
    rw [hF]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)⟩,
    hy3⟩

end Main

end LatticeGauge.Multiscale
