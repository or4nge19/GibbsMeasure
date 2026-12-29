/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.BoxIntegral.UnitPartition
public import Mathlib.Analysis.Convex.Measure
public import GibbsMeasure.Mathlib.Analysis.Fourier.BoxFourierComplete

/-!
# Riemann sums on the uniform grid of a box

For a continuous `G : EuclideanSpace ℝ ι → ℂ`, a corner `c` and a side `R > 0`, the Riemann sums
on the grid `c + (R/N) x`, `x ∈ {0, …, N - 1}^ι` (`x : ι → ZMod N`, read by `ZMod.val`), converge:

  `N^{-|ι|} ∑_x G(c + (R/N) x) → R^{-|ι|} ∫_{c + [0, R)^ι} G`
  (`EuclideanSpace.tendsto_inv_pow_mul_sum_gridPoint`),

from Mathlib's `tendsto_tsum_div_pow_atTop_integral` on the unit cube `[0, 1)^ι` (bounded,
measurable, convex, hence with null frontier), the grid points of the cube
(`EuclideanSpace.tsum_eq_sum_zmod_val_div`) and the affine change of variables
`EuclideanSpace.boxAffine` (`EuclideanSpace.preimage_boxAffine_boxIco`). With sampled values
`φ_N(x)` uniformly within `ε_N → 0` of `a(c + (R/N) x)` and `G` bounded,
`N^{-|ι|} ∑_x G(c + (R/N) x) φ_N(x) → R^{-|ι|} ∫ G a`
(`EuclideanSpace.tendsto_inv_pow_mul_sum_gridPoint_mul`).

These are the Riemann sums "with weights `η³`" of [QED3], proof of `prop:response-fourth`,
L16014–16017, at `η = R/N`.

**With a rate**: if `G` is continuous and `L`-Lipschitz on the box, then
`|N^{-|ι|} ∑_x G(c + (R/N) x) - R^{-|ι|} ∫_{c + [0, R)^ι} G| ≤ L √|ι| R / N`
(`EuclideanSpace.norm_inv_pow_mul_sum_gridPoint_sub_le`), from the partition of the box into the
grid cells `c + (R/N) x + [0, R/N)^ι` (`EuclideanSpace.boxIco_eq_iUnion_gridCell`,
`EuclideanSpace.pairwise_disjoint_gridCell`), each of Euclidean diameter `√|ι| R / N`
(`EuclideanSpace.norm_le_sqrt_card_mul_of_forall_abs_le`). Mathlib has only the qualitative
`tendsto_tsum_div_pow_atTop_integral` (`Mathlib/Analysis/BoxIntegral/UnitPartition.lean`).

## References

* [QED3] `QED3/QED3.tex` (upstream 31a47c5), proof of `prop:response-fourth`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Pointwise

noncomputable section

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem preimage_boxAffine_boxIco (c : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    boxAffine c hR.ne' ⁻¹' boxIco c R = Set.univ.pi fun _ ↦ Ico (0 : ℝ) 1 := by
  ext y
  simp only [mem_preimage, boxIco, boxAffine_apply, mem_ofPred_eq, Set.mem_pi, mem_univ,
    true_implies, mem_Ico]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_nonneg_iff_of_pos_left hR).1 (by linarith),
      (mul_lt_iff_lt_one_right hR).1 (by linarith)⟩
  · rintro ⟨h1, h2⟩
    have h3 := mul_nonneg hR.le h1
    have h4 := mul_lt_of_lt_one_right hR h2
    exact ⟨by linarith, by linarith⟩

/-- **The grid points of the unit cube**: a set `A` of the points `y ∈ [0, 1)^ι` with `N y`
integral is `{x / N : x ∈ {0, …, N - 1}^ι}`, so sums over it are sums over `ι → ZMod N`. -/
theorem tsum_eq_sum_zmod_val_div {N : ℕ} [NeZero N] {A : Set (ι → ℝ)}
    (hA : ∀ y, y ∈ A ↔
      (∀ i, 0 ≤ y i ∧ y i < 1) ∧ ∀ i, (N : ℝ) * y i ∈ Set.range (algebraMap ℤ ℝ))
    (f : (ι → ℝ) → ℝ) :
    ∑' y : A, f y = ∑ x : ι → ZMod N, f fun i ↦ ((x i).val : ℝ) / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hNp : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hmem : ∀ x : ι → ZMod N, (fun i ↦ ((x i).val : ℝ) / N) ∈ A := fun x ↦ (hA _).2
    ⟨fun i ↦ ⟨by positivity, (div_lt_one hNp).2 (by exact_mod_cast ZMod.val_lt (x i))⟩,
      fun i ↦ ⟨((x i).val : ℤ), by simp [mul_div_cancel₀ _ hN]⟩⟩
  let e : (ι → ZMod N) → A := fun x ↦ ⟨_, hmem x⟩
  have he : Function.Bijective e := by
    refine ⟨fun x y h ↦ funext fun i ↦ ZMod.val_injective N ?_, fun y ↦ ?_⟩
    · have h' := congrFun (congrArg Subtype.val h) i
      simp only [e] at h'
      exact_mod_cast (div_left_inj' hN).1 h'
    · obtain ⟨h1, h2⟩ := (hA y).1 y.2
      choose k hk using h2
      have hk' : ∀ i, (k i : ℝ) = N * y.1 i := fun i ↦ by simpa using hk i
      refine ⟨fun i ↦ (k i : ZMod N), Subtype.ext (funext fun i ↦ ?_)⟩
      have hk0 : 0 ≤ k i := by
        have : (0 : ℝ) ≤ k i := by rw [hk' i]; exact mul_nonneg hNp.le (h1 i).1
        exact_mod_cast this
      have hkN : k i < N := by
        have : (k i : ℝ) < N := by rw [hk' i]; exact mul_lt_of_lt_one_right hNp (h1 i).2
        exact_mod_cast this
      have hv : (((k i : ZMod N).val : ℤ)) = k i := by
        rw [ZMod.val_intCast, Int.emod_eq_of_lt hk0 hkN]
      have hv' : (((k i : ZMod N).val : ℝ)) = k i := by exact_mod_cast hv
      change ((k i : ZMod N).val : ℝ) / N = y.1 i
      rw [hv', hk' i, mul_div_cancel_left₀ _ hN]
  rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
  rfl

/-- **Riemann sums on the grid of a box**: for continuous `G`,
`N^{-|ι|} ∑_{x ∈ (ℤ/N)^ι} G(c + (R/N) x) → R^{-|ι|} ∫_{c + [0, R)^ι} G` as `N → ∞`, the grid
point read by the representatives `ZMod.val x_μ ∈ {0, …, N - 1}`. -/
theorem tendsto_inv_pow_mul_sum_gridPoint {G : EuclideanSpace ℝ ι → ℂ} (hG : Continuous G)
    (c : ι → ℝ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun N : ℕ+ ↦ ((((N : ℕ) : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → ZMod N, G (WithLp.toLp 2 fun μ ↦ c μ + R / N * ((x μ).val : ℝ))))
      atTop (𝓝 ((((R ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ∫ y in boxIco c R, G y)) := by
  set S : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Ico (0 : ℝ) 1
  set F : (ι → ℝ) → ℂ := fun t ↦ G (boxAffine c hR.ne' t)
  have hF : Continuous F := hG.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_const.add (continuous_const_smul R)))
  have hS1 : Bornology.IsBounded S := (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded.subset
    (Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)
  have hS2 : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  have hS3 : volume (frontier S) = 0 :=
    Convex.addHaar_frontier volume (convex_pi fun _ _ ↦ convex_Ico 0 1)
  have hFi : IntegrableOn F S :=
    (hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _ ↦ Ico_subset_Icc_self)
  -- the grid sums of the real and imaginary parts
  have hgrid : ∀ (N : ℕ+) (f : (ι → ℝ) → ℝ),
      ∑' y : ↑(S ∩ ((N : ℕ) : ℝ)⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) :
        Set (ι → ℝ))), f y = ∑ x : ι → ZMod N, f fun i ↦ ((x i).val : ℝ) / (N : ℕ) :=
    fun N f ↦ tsum_eq_sum_zmod_val_div (fun y ↦ by
      rw [Set.mem_inter_iff, ← Submodule.coe_pointwise_smul, SetLike.mem_coe,
        BoxIntegral.unitPartition.mem_smul_span_iff]
      simp only [S, Set.mem_pi, mem_univ, true_implies, mem_Ico]) f
  have hre := (tendsto_tsum_div_pow_atTop_integral (s := S) (F := fun t ↦ (F t).re)
    (Complex.continuous_re.comp hF) hS1 hS2 hS3).comp tendsto_PNat_val_atTop_atTop
  have him := (tendsto_tsum_div_pow_atTop_integral (s := S) (F := fun t ↦ (F t).im)
    (Complex.continuous_im.comp hF) hS1 hS2 hS3).comp tendsto_PNat_val_atTop_atTop
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp hre).add
    (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
  -- the limit
  have hint : ∫ t in S, F t = (((R ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ∫ y in boxIco c R, G y := by
    have h := (measurePreserving_boxAffine c hR).setIntegral_preimage_emb
      (boxAffine c hR.ne').measurableEmbedding G (boxIco c R)
    rw [preimage_boxAffine_boxIco c hR, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (by positivity), Complex.real_smul] at h
    exact h
  have h1 : ∫ t in S, (F t).re = (∫ t in S, F t).re := integral_re hFi
  have h2 : ∫ t in S, (F t).im = (∫ t in S, F t).im := integral_im hFi
  rw [← hint, ← Complex.re_add_im (∫ t in S, F t), ← h1, ← h2]
  refine hlim.congr fun N ↦ ?_
  simp only [Function.comp_apply]
  rw [hgrid N (fun t ↦ (F t).re), hgrid N (fun t ↦ (F t).im)]
  have hpt : ∀ x : ι → ZMod N, F (fun i ↦ ((x i).val : ℝ) / (N : ℕ)) =
      G (WithLp.toLp 2 fun μ ↦ c μ + R / N * ((x μ).val : ℝ)) := fun x ↦ by
    simp only [F, boxAffine_apply]
    congr 2
    funext μ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [hpt]
  refine Complex.ext ?_ ?_
  · simp [Complex.re_sum, div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv]
  · simp [Complex.im_sum, div_eq_inv_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv]

/-- **Riemann sums of sampled values**: if `φ_N(x)` is within `ε_N → 0` of `a(c + (R/N) x)`
uniformly in `x`, and `G` is continuous and bounded by `B`, then
`N^{-|ι|} ∑_x G(c + (R/N) x) φ_N(x) → R^{-|ι|} ∫_{c + [0, R)^ι} G a`. -/
theorem tendsto_inv_pow_mul_sum_gridPoint_mul {G a : EuclideanSpace ℝ ι → ℂ} (hG : Continuous G)
    (ha : Continuous a) {B : ℝ} (hB : ∀ y, ‖G y‖ ≤ B) (c : ι → ℝ) {R : ℝ} (hR : 0 < R)
    {φ : ∀ N : ℕ+, (ι → ZMod (N : ℕ)) → ℂ} {ε : ℕ+ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    (hφ : ∀ N x, ‖φ N x - a (WithLp.toLp 2 fun μ ↦ c μ + R / N * ((x μ).val : ℝ))‖ ≤ ε N) :
    Tendsto (fun N : ℕ+ ↦ ((((N : ℕ) : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → ZMod N, G (WithLp.toLp 2 fun μ ↦ c μ + R / N * ((x μ).val : ℝ)) * φ N x))
      atTop (𝓝 ((((R ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ∫ y in boxIco c R, G y * a y)) := by
  set p : ∀ N : ℕ+, (ι → ZMod (N : ℕ)) → EuclideanSpace ℝ ι :=
    fun N x ↦ WithLp.toLp 2 fun μ ↦ c μ + R / N * ((x μ).val : ℝ) with hp
  have h1 : Tendsto (fun N : ℕ+ ↦ ((((N : ℕ) : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → ZMod N, G (p N x) * a (p N x)))
      atTop (𝓝 ((((R ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ∫ y in boxIco c R, G y * a y)) :=
    tendsto_inv_pow_mul_sum_gridPoint (hG.mul ha) c hR
  have h2 : Tendsto (fun N : ℕ+ ↦ ((((N : ℕ) : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → ZMod N, G (p N x) * (φ N x - a (p N x)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hε.const_mul B)
    have hN : (0 : ℝ) < ((N : ℕ) : ℝ) ^ Fintype.card ι := pow_pos (by simp) _
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
    calc (((N : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ * ‖∑ x, G (p N x) * (φ N x - a (p N x))‖
        ≤ (((N : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ * ∑ _x : ι → ZMod N, B * ε N := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
          rw [norm_mul]
          exact mul_le_mul (hB _) (hφ N x) (norm_nonneg _) ((norm_nonneg _).trans (hB (p N x)))
      _ = B * ε N := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
            Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr fun N ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-! ### Riemann sums of Lipschitz functions, with rate -/

omit [DecidableEq ι] in
/-- A vector with coordinates of size at most `r` has Euclidean norm at most `√d r`. -/
theorem norm_le_sqrt_card_mul_of_forall_abs_le {v : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 ≤ r)
    (hv : ∀ μ, |v μ| ≤ r) : ‖v‖ ≤ √(Fintype.card ι) * r := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hr, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ μ, ‖v μ‖ ^ 2 ≤ ∑ _μ : ι, r ^ 2 := Finset.sum_le_sum fun μ _ ↦ by
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv μ) 2
    _ = Fintype.card ι * r ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- **The cells of the grid partition the box**: `c + [0, R)^ι` is the disjoint union of the
cells `c + (R/N) x + [0, R/N)^ι`, `x ∈ {0, …, N - 1}^ι`. -/
theorem boxIco_eq_iUnion_gridCell (c : ι → ℝ) {R : ℝ} (hR : 0 < R) (N : ℕ) [NeZero N] :
    boxIco c R = ⋃ x : ι → ZMod N, boxIco (fun μ ↦ c μ + R / N * ((x μ).val : ℝ)) (R / N) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hh : 0 < R / N := div_pos hR hN
  ext y
  simp only [Set.mem_iUnion, boxIco, Set.mem_ofPred_eq]
  constructor
  · intro hy
    have hk : ∀ μ, ⌊(y μ - c μ) / (R / N)⌋₊ < N := fun μ ↦ by
      refine (Nat.floor_lt (div_nonneg (by linarith [(hy μ).1]) hh.le)).2 ?_
      rw [div_lt_iff₀ hh]
      have := (hy μ).2
      calc y μ - c μ < R := by linarith
        _ = N * (R / N) := by field_simp
    refine ⟨fun μ ↦ (⌊(y μ - c μ) / (R / N)⌋₊ : ZMod N), fun μ ↦ ?_⟩
    rw [ZMod.val_natCast_of_lt (hk μ)]
    have h0 : 0 ≤ (y μ - c μ) / (R / N) := div_nonneg (by linarith [(hy μ).1]) hh.le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((y μ - c μ) / (R / N))
    rw [le_div_iff₀ hh] at h1
    rw [div_lt_iff₀ hh] at h2
    constructor
    · linarith
    · linarith
  · rintro ⟨x, hx⟩ μ
    have hv : ((x μ).val : ℝ) + 1 ≤ N := by exact_mod_cast ZMod.val_lt (x μ)
    obtain ⟨h1, h2⟩ := hx μ
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) (x μ).val]
    · calc y μ < c μ + R / N * ((x μ).val : ℝ) + R / N := h2
        _ = c μ + R / N * ((x μ).val + 1) := by ring
        _ ≤ c μ + R / N * N := by gcongr
        _ = c μ + R := by field_simp

omit [Fintype ι] [DecidableEq ι] in
theorem pairwise_disjoint_gridCell (c : ι → ℝ) {R : ℝ} (hR : 0 < R) (N : ℕ) [NeZero N] :
    Pairwise fun x x' : ι → ZMod N ↦ Disjoint
      (boxIco (fun μ ↦ c μ + R / N * ((x μ).val : ℝ)) (R / N))
      (boxIco (fun μ ↦ c μ + R / N * ((x' μ).val : ℝ)) (R / N)) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hh : 0 < R / N := div_pos hR hN
  intro x x' hxx'
  refine Set.disjoint_left.2 fun y hy hy' ↦ hxx' (funext fun μ ↦ ZMod.val_injective N ?_)
  obtain ⟨h1, h2⟩ := hy μ
  obtain ⟨h3, h4⟩ := hy' μ
  have e1 : ((x μ).val : ℝ) < (x' μ).val + 1 := by
    have : R / N * (x μ).val < R / N * ((x' μ).val + 1) := by linarith
    exact lt_of_mul_lt_mul_left this hh.le
  have e2 : ((x' μ).val : ℝ) < (x μ).val + 1 := by
    have : R / N * (x' μ).val < R / N * ((x μ).val + 1) := by linarith
    exact lt_of_mul_lt_mul_left this hh.le
  have e1' : (x μ).val < (x' μ).val + 1 := by exact_mod_cast e1
  have e2' : (x' μ).val < (x μ).val + 1 := by exact_mod_cast e2
  omega

/-- **Riemann sums of Lipschitz functions, with rate**: if `G` is continuous and `L`-Lipschitz on
the box `c + [0, R)^ι`, then
`|N^{-|ι|} ∑_x G(c + (R/N) x) - R^{-|ι|} ∫_{c + [0, R)^ι} G| ≤ L √|ι| R / N`
(the cell diameter `√|ι| R / N` times `L`). -/
theorem norm_inv_pow_mul_sum_gridPoint_sub_le {G : EuclideanSpace ℝ ι → ℂ} (hG : Continuous G)
    (c : ι → ℝ) {R : ℝ} (hR : 0 < R) {L : NNReal} (hL : LipschitzOnWith L G (boxIco c R))
    (N : ℕ) [NeZero N] :
    ‖(((N : ℂ) ^ Fintype.card ι)⁻¹ *
        ∑ x : ι → ZMod N, G (WithLp.toLp 2 fun μ ↦ c μ + R / N * ((x μ).val : ℝ))) -
      (((R ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) * ∫ y in boxIco c R, G y‖ ≤
        L * √(Fintype.card ι) * R / N := by
  set d := Fintype.card ι with hd
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  set h : ℝ := R / N with hh
  have hh0 : 0 < h := div_pos hR hN
  set cell : (ι → ZMod N) → Set (EuclideanSpace ℝ ι) :=
    fun x ↦ boxIco (fun μ ↦ c μ + h * ((x μ).val : ℝ)) h with hcell
  set g : (ι → ZMod N) → EuclideanSpace ℝ ι :=
    fun x ↦ WithLp.toLp 2 fun μ ↦ c μ + h * ((x μ).val : ℝ) with hg
  have hcover : boxIco c R = ⋃ x ∈ (Finset.univ : Finset (ι → ZMod N)), cell x := by
    rw [boxIco_eq_iUnion_gridCell c hR N]; simp [hcell, hh]
  have hsub : ∀ x, cell x ⊆ boxIco c R := fun x y hy ↦ by
    rw [hcover]; exact Set.mem_biUnion (Finset.mem_univ x) hy
  have hgmem : ∀ x, g x ∈ boxIco c R := fun x ↦ hsub x fun μ ↦
    ⟨le_rfl, by simp only [hg, WithLp.ofLp_toLp]; linarith⟩
  -- integrability on the cells
  have hcomp : IsCompact (Metric.closedBall (WithLp.toLp 2 c : EuclideanSpace ℝ ι)
      (√d * R)) := isCompact_closedBall _ _
  have hboxball : boxIco c R ⊆ Metric.closedBall (WithLp.toLp 2 c) (√d * R) := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    refine norm_le_sqrt_card_mul_of_forall_abs_le hR.le fun μ ↦ ?_
    obtain ⟨h1, h2⟩ := hy μ
    simp only [PiLp.sub_apply]
    rw [abs_le]; constructor <;> linarith
  have hintbox : IntegrableOn G (boxIco c R) :=
    (hG.continuousOn.integrableOn_compact hcomp).mono_set hboxball
  have hintcell : ∀ x, IntegrableOn G (cell x) := fun x ↦ hintbox.mono_set (hsub x)
  have hvol : ∀ x, volume.real (cell x) = h ^ d := fun x ↦ by
    rw [measureReal_def, hcell, volume_boxIco, ENNReal.toReal_pow, ENNReal.toReal_ofReal hh0.le]
  have hfin : ∀ x, volume (cell x) < ⊤ := fun x ↦ volume_boxIco_lt_top _ _
  have hmeas : ∀ x, MeasurableSet (cell x) := fun x ↦ measurableSet_boxIco _ _
  have hint : ∫ y in boxIco c R, G y = ∑ x, ∫ y in cell x, G y := by
    rw [hcover, integral_biUnion_finset _ (fun x _ ↦ hmeas x)
      (fun x _ x' _ hxx' ↦ pairwise_disjoint_gridCell c hR N hxx') (fun x _ ↦ hintcell x)]
  -- the pointwise error on a cell
  have hcellbd : ∀ x, ∀ y ∈ cell x, ‖G (g x) - G y‖ ≤ L * (√d * h) := fun x y hy ↦ by
    have hl := (lipschitzOnWith_iff_dist_le_mul.1 hL) (g x) (hgmem x) y (hsub x hy)
    rw [dist_eq_norm, dist_eq_norm] at hl
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    refine norm_le_sqrt_card_mul_of_forall_abs_le hh0.le fun μ ↦ ?_
    obtain ⟨h1, h2⟩ := hy μ
    simp only [hg, PiLp.sub_apply]
    rw [abs_le]; constructor <;> linarith
  have hconst : ∀ x, ∫ _ in cell x, G (g x) = ((h ^ d : ℝ) : ℂ) * G (g x) := fun x ↦ by
    rw [setIntegral_const, hvol, Complex.real_smul]
  have hRN : ((R ^ d)⁻¹ : ℝ) * h ^ d = ((N : ℝ) ^ d)⁻¹ := by
    rw [hh, div_pow]; field_simp
  have hkey : ((N : ℂ) ^ d)⁻¹ * ∑ x, G (g x) - (((R ^ d)⁻¹ : ℝ) : ℂ) * ∑ x, ∫ y in cell x, G y =
      (((R ^ d)⁻¹ : ℝ) : ℂ) * ∑ x, ∫ y in cell x, (G (g x) - G y) := by
    have hsplit : ∀ x, ∫ y in cell x, (G (g x) - G y) =
        ((h ^ d : ℝ) : ℂ) * G (g x) - ∫ y in cell x, G y := fun x ↦ by
      have hc : IntegrableOn (fun _ ↦ G (g x)) (cell x) := integrableOn_const (hfin x).ne
      rw [integral_sub (μ := volume.restrict (cell x)) hc (hintcell x), hconst]
    simp only [hsplit, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, hRN]
    push_cast; ring
  have hgx : ∀ x : ι → ZMod N, WithLp.toLp 2 (fun μ ↦ c μ + R / N * ((x μ).val : ℝ)) = g x :=
    fun x ↦ rfl
  simp only [hgx]
  rw [hint, hkey, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hcellint : ∀ x, ‖∫ y in cell x, (G (g x) - G y)‖ ≤ L * (√d * h) * h ^ d := fun x ↦ by
    have := norm_setIntegral_le_of_norm_le_const (hfin x) (hcellbd x)
    rwa [hvol] at this
  calc ((R ^ d)⁻¹ : ℝ) * ‖∑ x, ∫ y in cell x, (G (g x) - G y)‖
      ≤ ((R ^ d)⁻¹ : ℝ) * ∑ _x : ι → ZMod N, L * (√d * h) * h ^ d := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ hcellint x)
    _ = L * √d * R / N := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul,
          ← hd, hh, div_pow]
        push_cast
        field_simp

end EuclideanSpace
