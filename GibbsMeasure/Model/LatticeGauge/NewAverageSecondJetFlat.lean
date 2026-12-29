/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverage
public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgSecondDerivative

/-!
# The new average of a pure gauge at the flat field, and its second jet

T. Bałaban, CMP 98 (1985), 17, (63), (89), (105); CMP 109 (1987), 249, (0.4). At the flat
background a gauge transform `1^g` by `g = exp (i λ)` with `λ = 0` at the block centres of a coarse
link `c` has relative contour variables `g(y + n)⁻¹` (independent of the contour), so the
correction of the new average is `exp (-i m)`, `m` the block mean of `λ`, and the new average
coordinate on `c` is `arg (exp (i m₋) exp (-i m₊))` exactly
(`stepNewCoord_one_eq_of_twistField_eq_gaugeTransform`). For `λ` supported away from the ends of
every link, the pure gauge is the twist of the gauge direction `D(1) λ`
(`twistField_one_gaugeDirection_of_forall`).

* `relativeLogAverage_one_gaugeTransform_one`, `stepNewGauge_one_gaugeTransform_expUnitary`.
* `deriv_deriv_stepNewCoord_one_gaugeDirection`: at the corners `x`, `x'` of the blocks of the ends
  of `c`, the mixed second jet of the coordinate in the directions `D(1) δ_x a`, `D(1) δ_{x'} b` is
  the second-order Baker–Campbell–Hausdorff term `(i / 2) [L^{-d} a, -L^{-d} b]`.
* `towerNewCoord_zero_eq_stepNewCoord`, `deriv_deriv_towerNewCoord_one_gaugeDirection`: the same
  for the coordinate of level `0` of the tower of depth one.
-/

@[expose] public section

open Finset Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **At the flat background the relative contour average of a pure gauge does not see the
contours**: for every contour choice `F` and every unitary gauge `g`, the relative logarithmic
average of `1^g` at `y` is `∑_{n ∈ blockOffsets L} L^{-d} log (g(y) g(y + n)⁻¹)`. -/
theorem relativeLogAverage_one_gaugeTransform_one {X : Type*} [AddCommGroup X] (e : ι → X)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) (L : ℕ)
    (g : X → unitary A) (y : X) :
    relativeLogAverage F L e 1 (gaugeTransform LatticeLink.site (LatticeLink.target e) g 1) y =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A ((g y * (g (y + ∑ ν, n ν • e ν))⁻¹ : unitary A) : A) := by
  simp only [relativeLogAverage, contourAverage]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1
  have hΓ : ∀ Γ ∈ F n, ((Finset.card (F n) : ℝ))⁻¹ •
      localLog ℂ A ((pathHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) g 1)
        y Γ * (pathHolonomy e (1 : LatticeLink X ι → unitary A) y Γ)⁻¹ : unitary A) : A) =
      ((Finset.card (F n) : ℝ))⁻¹ •
        localLog ℂ A ((g y * (g (y + ∑ ν, n ν • e ν))⁻¹ : unitary A) : A) := by
    intro Γ hΓ
    rw [pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily ((hF n).2 hΓ)]
    simp only [pathHolonomy_one, inv_one, mul_one]
  rw [Finset.sum_congr rfl hΓ, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (hF n).1)), one_smul]

/-- **The correction of the new average at a pure gauge of the flat field**: for `λ` vanishing at
the centre of the block `z` and in the domain of the local logarithm, the exponent `θ(z)` of the
correction of `1^{exp (i λ)}` is minus the block mean of `λ`. -/
theorem stepNewGauge_one_gaugeTransform_expUnitary {L M : ℕ}
    (lam : (ι → ZMod (L * M)) → selfAdjoint A) (z : ι → ZMod M)
    (hz : lam (torusBlockCenter L M z) = 0)
    (hlog : ∀ x, localLog ℂ A (((selfAdjoint.expUnitary (lam x))⁻¹ : unitary A) : A) =
      -(I • (lam x : A))) :
    stepNewGauge contourFamily L M 1 (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (selfAdjoint.expUnitary ∘ lam) 1) z =
      -(((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ n ∈ blockOffsets L,
        lam (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1)) := by
  have hI (c : ℝ) (x : A) : I • (c • -(I • x)) = c • x := by
    rw [smul_comm, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  have harg : -(I • relativeLogAverage contourFamily L (Pi.single · 1) 1
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (selfAdjoint.expUnitary ∘ lam) 1) (torusBlockCenter L M z)) =
      ((-(((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ n ∈ blockOffsets L,
        lam (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1)) : selfAdjoint A) : A) := by
    rw [relativeLogAverage_one_gaugeTransform_one _ isContourChoice_contourFamily]
    simp only [Function.comp_apply, hz, selfAdjoint.expUnitary_zero, one_mul, hlog,
      Finset.smul_sum, hI, NegMemClass.coe_neg, selfAdjoint.val_smul,
      AddSubmonoidClass.coe_finsetSum]
  rw [stepNewGauge, harg, selfAdjointPartL_coe]

/-- **The new average coordinate of a pure gauge of the flat field**: if the twist of `Y` at the
flat field is the gauge transform of `1` by `exp (i λ)`, `λ` vanishing at the centres of the blocks
of the two ends of `c` and in the domain of the local logarithm, then on `c` the coordinate is
`arg (exp (i m₋) exp (-i m₊))`, `m±` the block means of `λ` at the ends of `c`. -/
theorem stepNewCoord_one_eq_of_twistField_eq_gaugeTransform {L M : ℕ} [NeZero L] [NeZero M]
    (lam : (ι → ZMod (L * M)) → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι)
    (hlo : lam (torusBlockCenter L M c.site) = 0)
    (hhi : lam (torusBlockCenter L M (c.target (Pi.single · 1))) = 0)
    (hlog : ∀ x, localLog ℂ A (((selfAdjoint.expUnitary (lam x))⁻¹ : unitary A) : A) =
      -(I • (lam x : A)))
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A}
    (hY : twistField 1 Y = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (selfAdjoint.expUnitary ∘ lam) 1) :
    stepNewCoord contourFamily L M 1 Y c = Unitary.argSelfAdjoint
      (selfAdjoint.expUnitary (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ n ∈ blockOffsets L,
          lam (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1)) *
        selfAdjoint.expUnitary (-(((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ n ∈ blockOffsets L,
          lam (torusBlockCenter L M (c.target (Pi.single · 1)) + ∑ ν, n ν • Pi.single ν 1)))) := by
  have hM : torusBlockAverageMap L M (twistField 1 Y) c = 1 := by
    rw [hY, torusBlockAverageMap_gaugeTransform, torusBlockAverageMap_one, gaugeTransform_apply]
    simp only [Function.comp_apply, hlo, hhi, selfAdjoint.expUnitary_zero, Pi.one_apply, mul_one,
      inv_one]
  have e1 : stepNewCoord contourFamily L M 1 Y c = Unitary.argSelfAdjoint
      (stepNewAverage contourFamily L M 1 (twistField 1 Y) c *
        (torusBlockAverageMap L M 1 c)⁻¹) := rfl
  rw [e1, torusBlockAverageMap_one]
  simp only [Pi.one_apply, inv_one, mul_one, stepNewAverage, gaugeTransform_apply, hM, inv_inv]
  rw [hY, stepNewGauge_one_gaugeTransform_expUnitary lam c.site hlo hlog,
    stepNewGauge_one_gaugeTransform_expUnitary lam _ hhi hlog, expUnitary_inv, neg_neg]

omit [Fintype ι] [LinearOrder ι] in
/-- **The twist of a gauge direction of the flat field is a pure gauge** when no link has a
nonzero value of `λ` at both ends: `exp (i D(1) λ) = 1^{exp (i λ)}`. -/
theorem twistField_one_gaugeDirection_of_forall {X : Type*} [AddCommGroup X] (e : ι → X)
    (lam : X → selfAdjoint A) (h : ∀ l : LatticeLink X ι, lam l.site = 0 ∨ lam (l.target e) = 0) :
    twistField 1 (gaugeDirection e (1 : LatticeLink X ι → unitary A) lam) =
      gaugeTransform LatticeLink.site (LatticeLink.target e) (selfAdjoint.expUnitary ∘ lam) 1 := by
  funext l
  have hD : gaugeDirection e (1 : LatticeLink X ι → unitary A) lam l =
      lam l.site - lam (l.target e) := by
    apply Subtype.ext
    rw [coe_gaugeDirection_apply]
    simp
  simp only [twistField, hD, gaugeTransform_apply, Pi.one_apply, mul_one, Function.comp_apply]
  rcases h l with h0 | h0
  · rw [h0, zero_sub, selfAdjoint.expUnitary_zero, one_mul, expUnitary_inv]
  · rw [h0, sub_zero, selfAdjoint.expUnitary_zero, inv_one, mul_one]

/-- **At depth one the coordinate of level `0` is one step of the new average** at the
background. -/
theorem towerNewCoord_zero_eq_stepNewCoord {L N : ℕ} (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) (Y : FineField ι A L N 1) :
    towerNewCoord F U 0 Y = stepNewCoord F L (towerSize L N 0) U Y := by
  funext c
  simp only [towerNewCoord, stepNewCoord, towerNewAverage_of_lt F U _ Nat.zero_lt_one,
    levelFieldN_succ U Nat.zero_lt_one]
  rw [towerNewAverage_of_le F U _ le_rfl]
  simp only [levelFieldN_self]
  rfl

section Corner

variable {L M : ℕ} [NeZero L] [NeZero M]

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
/-- The centre of a block is its site at the position `⌊L / 2⌋`. -/
theorem torusBlockCenter_eq_torusBlockSite (z : ι → ZMod M) :
    torusBlockCenter L M z =
      torusBlockSite L M z (fun _ ↦ ⟨L / 2, Nat.div_lt_self (NeZero.pos L) one_lt_two⟩) :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- The block chart is injective. -/
theorem torusBlockSite_eq_iff {z z' : ι → ZMod M} {i i' : ι → Fin L} :
    torusBlockSite L M z i = torusBlockSite L M z' i' ↔ z = z' ∧ i = i' := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ by rw [h.1, h.2]⟩
  · have h1 := congrArg (torusBlockIndex L M) h
    rwa [torusBlockIndex_torusBlockSite, torusBlockIndex_torusBlockSite] at h1
  · have h1 := congrArg (torusBlockPos L M) h
    rwa [torusBlockPos_torusBlockSite, torusBlockPos_torusBlockSite] at h1

omit [Fintype ι] in
/-- A unit step from the corner of a block stays in the block (`L ≥ 2`). -/
theorem torusBlockIndex_torusBlockSite_zero_add_single (hL : 2 ≤ L)
    (z : ι → ZMod M) (ν : ι) :
    torusBlockIndex L M (torusBlockSite L M z 0 + Pi.single ν 1) = z := by
  rw [torusBlockSite_add_single z 0 (μ := ν) (by simp; omega), torusBlockIndex_torusBlockSite]

end Corner

section CornerSum

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- **The block mean of a field supported at one site**: summed over the offsets from the centre
of the block `z`, a field supported at the site `i` of the block `z'` gives its value if
`z' = z` and `0` otherwise. -/
theorem sum_blockOffsets_pi_single_torusBlockSite {R : Type*} [AddCommMonoid R]
    (z z' : ι → ZMod M) (i : ι → Fin L) (r : R) :
    ∑ n ∈ blockOffsets L, (Pi.single (torusBlockSite L M z' i) r : (ι → ZMod (L * M)) → R)
        (torusBlockCenter L M z + ∑ ν, n ν • Pi.single ν 1) = if z' = z then r else 0 := by
  rw [Abelian.sum_blockOffsets_torusBlockCenter_add]
  simp only [Pi.single_apply, torusBlockSite_eq_iff]
  split_ifs with hz
  · subst hz
    simp
  · simp [Ne.symm hz]

end CornerSum

omit [Fintype ι] [LinearOrder ι] in
/-- **A field supported on two sites with no link between them** vanishes at one end of every
link. -/
theorem smul_pi_single_add_smul_pi_single_site_eq_zero_or {X : Type*} [AddCommGroup X]
    [DecidableEq X] (e : ι → X) {x x' : X} (a b : selfAdjoint A) (s t : ℝ)
    (hxx' : ∀ ν, x + e ν ≠ x ∧ x + e ν ≠ x' ∧ x' + e ν ≠ x' ∧ x' + e ν ≠ x)
    (l : LatticeLink X ι) :
    (s • (Pi.single x a : X → selfAdjoint A) + t • (Pi.single x' b : X → selfAdjoint A))
        l.site = 0 ∨
      (s • (Pi.single x a : X → selfAdjoint A) + t • (Pi.single x' b : X → selfAdjoint A))
        (l.target e) = 0 := by
  by_cases h1 : l.site = x
  · right
    have h := hxx' l.dir
    simp only [LatticeLink.target, h1, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h.1,
      Pi.single_eq_of_ne h.2.1, smul_zero, add_zero]
  · by_cases h2 : l.site = x'
    · right
      have h := hxx' l.dir
      simp only [LatticeLink.target, h2, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h.2.2.2,
        Pi.single_eq_of_ne h.2.2.1, smul_zero, add_zero]
    · left
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
        smul_zero, add_zero]

/-- **The local logarithm of a small unitary exponential**: near `0`,
`log (exp (i v))⁻¹ = -i v`. -/
theorem eventually_localLog_expUnitary_inv :
    ∀ᶠ v in 𝓝 (0 : selfAdjoint A),
      localLog ℂ A (((selfAdjoint.expUnitary v)⁻¹ : unitary A) : A) = -(I • (v : A)) := by
  have hc : Continuous fun v : selfAdjoint A ↦ -(I • (v : A)) :=
    (continuous_subtype_val.const_smul I).neg
  have ht : Tendsto (fun v : selfAdjoint A ↦ -(I • (v : A))) (𝓝 0) (𝓝 0) := by
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually (localLog_spec ℂ A).2.2.2.1] with v hv
  rw [expUnitary_inv, selfAdjoint.expUnitary_coe, NegMemClass.coe_neg, smul_neg]
  exact hv

/-- **The mixed second jet of the new average at the flat field, at the corners of a coarse link**:
for `L, M ≥ 2`, the gauge directions `D(1) δ_x a`, `D(1) δ_{x'} b` at the corners `x`, `x'` of the
blocks of the two ends of `c` (no link joins them, neither is a centre) are twists of pure gauges
(`twistField_one_gaugeDirection_of_forall`), so near `0` the coordinate on `c` is
`arg (exp (i s L^{-d} a) exp (-i t L^{-d} b))`
(`stepNewCoord_one_eq_of_twistField_eq_gaugeTransform`) and its mixed second derivative is the
second-order Baker–Campbell–Hausdorff term `(i / 2) [L^{-d} a, -L^{-d} b]`
(`Unitary.deriv_deriv_argSelfAdjoint_expUnitary_mul_expUnitary`). -/
theorem deriv_deriv_stepNewCoord_one_gaugeDirection {L M : ℕ} [NeZero L] [NeZero M]
    (hL : 2 ≤ L) (hM : 2 ≤ M) (c : LatticeLink (ι → ZMod M) ι) (a b : selfAdjoint A) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (stepNewCoord contourFamily L M 1
      (s • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single (torusBlockSite L M c.site 0) a) +
        t • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single (torusBlockSite L M (c.target (Pi.single · 1)) 0) b)) c : A)) 0) 0 =
      (I / 2) • ⁅((((L : ℝ) ^ Fintype.card ι)⁻¹ • a : selfAdjoint A) : A),
        ((-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b) : selfAdjoint A) : A)⁆ := by
  have hcc : c.site ≠ c.target (Pi.single · 1) := by
    intro h
    have h' : c.site + Pi.single c.dir 1 = c.site + 0 := by
      rw [add_zero]
      exact h.symm
    exact pi_single_ne_zero hM c.dir (add_left_cancel h')
  obtain ⟨x, hx⟩ : ∃ x, x = torusBlockSite L M c.site 0 := ⟨_, rfl⟩
  obtain ⟨x', hx'⟩ : ∃ x', x' = torusBlockSite L M (c.target (Pi.single · 1)) 0 := ⟨_, rfl⟩
  rw [← hx, ← hx']
  have hxne : x ≠ x' := fun h ↦ hcc (torusBlockSite_eq_iff.1 (hx.symm.trans (h.trans hx'))).1
  have hxx' : ∀ ν, x + Pi.single ν 1 ≠ x ∧ x + Pi.single ν 1 ≠ x' ∧
      x' + Pi.single ν 1 ≠ x' ∧ x' + Pi.single ν 1 ≠ x := by
    intro ν
    have h1 : (Pi.single ν 1 : ι → ZMod (L * M)) ≠ 0 := pi_single_ne_zero (by nlinarith) ν
    refine ⟨fun h ↦ h1 (add_eq_left.1 h), fun h ↦ hcc ?_, fun h ↦ h1 (add_eq_left.1 h),
      fun h ↦ hcc ?_⟩
    · have h2 := congrArg (torusBlockIndex L M) h
      rwa [hx, hx', torusBlockIndex_torusBlockSite_zero_add_single hL,
        torusBlockIndex_torusBlockSite] at h2
    · have h2 := congrArg (torusBlockIndex L M) h
      rw [hx, hx', torusBlockIndex_torusBlockSite_zero_add_single hL,
        torusBlockIndex_torusBlockSite] at h2
      exact h2.symm
  have hcen (z z' : ι → ZMod M) : torusBlockCenter L M z ≠ torusBlockSite L M z' 0 := by
    rw [torusBlockCenter_eq_torusBlockSite, Ne, torusBlockSite_eq_iff]
    intro h
    have h2 := congrArg Fin.val (congrFun h.2 c.dir)
    simp at h2
    omega
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ → ℝ → (ι → ZMod (L * M)) → selfAdjoint A,
      lam = fun s t ↦ s • (Pi.single x a : (ι → ZMod (L * M)) → selfAdjoint A) +
        t • (Pi.single x' b : (ι → ZMod (L * M)) → selfAdjoint A) := ⟨_, rfl⟩
  have hlx (s t : ℝ) : lam s t x = s • a := by
    rw [hlamdef]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hxne,
      smul_zero, add_zero]
  have hlx' (s t : ℝ) : lam s t x' = t • b := by
    rw [hlamdef]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hxne),
      smul_zero, zero_add]
  have hly (s t : ℝ) (y : ι → ZMod (L * M)) (hy : y ≠ x) (hy' : y ≠ x') : lam s t y = 0 := by
    rw [hlamdef]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hy',
      smul_zero, add_zero]
  have hlam (s t : ℝ) : s • gaugeDirection (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (Pi.single x a) +
      t • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
        (Pi.single x' b) = gaugeDirection (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (lam s t) := by
    rw [hlamdef, map_add, map_smul, map_smul]
  have hsupp (s t : ℝ) (l : LatticeLink (ι → ZMod (L * M)) ι) :
      lam s t l.site = 0 ∨ lam s t (l.target (Pi.single · 1)) = 0 := by
    rw [hlamdef]
    exact smul_pi_single_add_smul_pi_single_site_eq_zero_or _ a b s t hxx' l
  have hmlo (s t : ℝ) : ∑ n ∈ blockOffsets L,
      lam s t (torusBlockCenter L M c.site + ∑ ν, n ν • Pi.single ν 1) = s • a := by
    rw [hlamdef]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hx, hx',
      sum_blockOffsets_pi_single_torusBlockSite, Ne.symm hcc, ↓reduceIte, smul_zero, add_zero]
  have hmhi (s t : ℝ) : ∑ n ∈ blockOffsets L,
      lam s t (torusBlockCenter L M (c.target (Pi.single · 1)) + ∑ ν, n ν • Pi.single ν 1) =
        t • b := by
    rw [hlamdef]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hx, hx',
      sum_blockOffsets_pi_single_torusBlockSite, hcc, ↓reduceIte, smul_zero, zero_add]
  have hta : Tendsto (fun p : ℝ × ℝ ↦ p.1 • a) (𝓝 (0, 0)) (𝓝 0) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.1 • a).tendsto' (0, 0) 0 (zero_smul ℝ a)
  have htb : Tendsto (fun p : ℝ × ℝ ↦ p.2 • b) (𝓝 (0, 0)) (𝓝 0) :=
    (by fun_prop : Continuous fun p : ℝ × ℝ ↦ p.2 • b).tendsto' (0, 0) 0 (zero_smul ℝ b)
  have hlog0 : localLog ℂ A (((selfAdjoint.expUnitary (0 : selfAdjoint A))⁻¹ : unitary A) : A) =
      -(I • ((0 : selfAdjoint A) : A)) := by
    simp [selfAdjoint.expUnitary_zero, (localLog_spec ℂ A).2.1]
  have key : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), (stepNewCoord contourFamily L M 1
      (p.1 • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single x a) +
        p.2 • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single x' b)) c : A) =
      (Unitary.argSelfAdjoint (selfAdjoint.expUnitary (p.1 • (((L : ℝ) ^ Fintype.card ι)⁻¹ • a)) *
        selfAdjoint.expUnitary (p.2 • (-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b)))) : A) := by
    filter_upwards [hta.eventually eventually_localLog_expUnitary_inv,
      htb.eventually eventually_localLog_expUnitary_inv] with p hpa hpb
    have hlog : ∀ y, localLog ℂ A (((selfAdjoint.expUnitary (lam p.1 p.2 y))⁻¹ : unitary A) : A) =
        -(I • ((lam p.1 p.2 y : selfAdjoint A) : A)) := by
      intro y
      by_cases hy : y = x
      · rw [hy, hlx]
        exact hpa
      · by_cases hy' : y = x'
        · rw [hy', hlx']
          exact hpb
        · rw [hly _ _ y hy hy']
          exact hlog0
    have hlo : lam p.1 p.2 (torusBlockCenter L M c.site) = 0 :=
      hly _ _ _ (by rw [hx]; exact hcen _ _) (by rw [hx']; exact hcen _ _)
    have hhi : lam p.1 p.2 (torusBlockCenter L M (c.target (Pi.single · 1))) = 0 :=
      hly _ _ _ (by rw [hx]; exact hcen _ _) (by rw [hx']; exact hcen _ _)
    rw [hlam, stepNewCoord_one_eq_of_twistField_eq_gaugeTransform _ c hlo hhi hlog
      (twistField_one_gaugeDirection_of_forall _ _ (hsupp p.1 p.2)), hmlo, hmhi,
      smul_comm _ p.1, smul_comm _ p.2, ← smul_neg]
  have hcur : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℝ), (stepNewCoord contourFamily L M 1
      (s • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single x a) +
        t • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single x' b)) c : A) =
      (Unitary.argSelfAdjoint (selfAdjoint.expUnitary (s • (((L : ℝ) ^ Fintype.card ι)⁻¹ • a)) *
        selfAdjoint.expUnitary (t • (-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b)))) : A) := by
    rw [nhds_prod_eq] at key
    exact key.curry
  have hin : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (stepNewCoord contourFamily L M 1
      (s • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single x a) +
        t • gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (Pi.single x' b)) c : A)) 0) =ᶠ[𝓝 0] fun s : ℝ ↦ deriv (fun t : ℝ ↦
        (Unitary.argSelfAdjoint (selfAdjoint.expUnitary (s • (((L : ℝ) ^ Fintype.card ι)⁻¹ • a)) *
          selfAdjoint.expUnitary (t • (-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b)))) : A)) 0 :=
    hcur.mono fun s hs ↦ Filter.EventuallyEq.deriv_eq hs
  rw [hin.deriv_eq]
  exact Unitary.deriv_deriv_argSelfAdjoint_expUnitary_mul_expUnitary _ _

/-- **The mixed second jet of the coordinate of level `0` at depth one, at the flat field, at the
corners of the blocks of `c`**: `deriv_deriv_stepNewCoord_one_gaugeDirection` through
`towerNewCoord_zero_eq_stepNewCoord`. -/
theorem deriv_deriv_towerNewCoord_one_gaugeDirection {L N : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) (c : LatticeLink (ι → ZMod (towerSize L N 0)) ι)
    (a b : selfAdjoint A) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ (towerNewCoord contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) 0
      (s • gaugeDirection (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
          (Pi.single (torusBlockSite L (towerSize L N 0) c.site 0) a) +
        t • gaugeDirection (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
          (Pi.single (torusBlockSite L (towerSize L N 0) (c.target (Pi.single · 1)) 0) b))
        c : A)) 0) 0 =
      (I / 2) • ⁅((((L : ℝ) ^ Fintype.card ι)⁻¹ • a : selfAdjoint A) : A),
        ((-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b) : selfAdjoint A) : A)⁆ := by
  simp only [towerNewCoord_zero_eq_stepNewCoord]
  exact deriv_deriv_stepNewCoord_one_gaugeDirection hL hN c a b

end LatticeGauge

/-- info:
'LatticeGauge.relativeLogAverage_one_gaugeTransform_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.relativeLogAverage_one_gaugeTransform_one

/-- info:
'LatticeGauge.stepNewGauge_one_gaugeTransform_expUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepNewGauge_one_gaugeTransform_expUnitary

/-- info:
'LatticeGauge.stepNewCoord_one_eq_of_twistField_eq_gaugeTransform'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepNewCoord_one_eq_of_twistField_eq_gaugeTransform

/-- info:
'LatticeGauge.twistField_one_gaugeDirection_of_forall'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.twistField_one_gaugeDirection_of_forall

/-- info:
'LatticeGauge.towerNewCoord_zero_eq_stepNewCoord'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoord_zero_eq_stepNewCoord

/-- info:
'LatticeGauge.torusBlockCenter_eq_torusBlockSite'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockCenter_eq_torusBlockSite

/-- info:
'LatticeGauge.torusBlockSite_eq_iff'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockSite_eq_iff

/-- info:
'LatticeGauge.torusBlockIndex_torusBlockSite_zero_add_single'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockIndex_torusBlockSite_zero_add_single

/-- info:
'LatticeGauge.sum_blockOffsets_pi_single_torusBlockSite'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_blockOffsets_pi_single_torusBlockSite

/-- info:
'LatticeGauge.smul_pi_single_add_smul_pi_single_site_eq_zero_or'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.smul_pi_single_add_smul_pi_single_site_eq_zero_or

/-- info:
'LatticeGauge.eventually_localLog_expUnitary_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_localLog_expUnitary_inv

/-- info:
'LatticeGauge.deriv_deriv_stepNewCoord_one_gaugeDirection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.deriv_deriv_stepNewCoord_one_gaugeDirection

/-- info:
'LatticeGauge.deriv_deriv_towerNewCoord_one_gaugeDirection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.deriv_deriv_towerNewCoord_one_gaugeDirection
