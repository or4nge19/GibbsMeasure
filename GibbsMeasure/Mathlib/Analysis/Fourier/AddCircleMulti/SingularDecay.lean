/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fourier decay of periodic functions with a power singularity

Let `d = |ι| ≥ 1`, `q < d < q + k` and `1/2 < r ≤ 1`. If a function `g` on the torus
`UnitAddTorus ι = (ℝ/ℤ)^ι` lifts to `T` on `ℝ^ι` which is `C^k` on the punctured sup-norm ball
of radius `r`, with `‖T p‖ ≤ A ‖p‖^{-q}` and `‖D^k T p‖ ≤ A ‖p‖^{-(q+k)}` there, then
`‖ĝ(n)‖ ≤ C A (1 + ‖n‖)^{-(d-q)}` with `C` independent of `g`, `T`, `A`, `n`
(`UnitAddTorus.exists_norm_mFourierCoeff_le_of_singular`). The radius must be `< 1` for a
genuinely singular `g`: the lift `T` is periodic, so it is singular at every point of `ℤ^ι`, and
the punctured unit ball has the points `±e_i` on its boundary.

The proof uses finite differences, not a smooth cutoff. For `‖n‖ ≤ k / (2r - 1)` the bound
`‖ĝ(n)‖ ≤ ‖g‖_{L¹}` suffices. Otherwise let `R = ‖n‖ = |n_μ|` and `c = e_μ / (2 n_μ)`, so that
`e_n(c) = -1` and `‖ĝ(n)‖ = 2^{-k} ‖(Δ_c^k g)^(n)‖`. On the fundamental cube, `Δ_c^k T` is
expanded into `k + 1` shifts of `T` on the ball of radius `ρ = k / R`, and is bounded by
`‖c‖^k sup ‖D^k T‖` (mean value inequality) outside it. Both pieces are `O(A R^{-(d-q)})` by
scaling of `∫ ‖x‖^p`.

## Main results

* `norm_fwdDiff_iter_le`: `‖Δ_v^k f(x)‖ ≤ M ‖v‖^k` if `f` is `C^k` on an open set containing
  the segment `x + [0, k] v`, on which `‖D^k f‖ ≤ M`.
* `fwdDiff_iter_comp_addMonoidHom`: forward differences commute with additive maps.
* `MeasureTheory.Measure.setIntegral_smul_set_norm_rpow`: `∫_{r s} ‖x‖^p = r^{dim + p} ∫_s ‖x‖^p`
  for a Haar measure, specialised to balls and their complements;
  `MeasureTheory.integrableOn_compl_ball_norm_rpow`: `‖x‖^p` is integrable off a ball when
  `p < -dim`.
* `UnitAddTorus.mFourierCoeff_comp_add_right`: `(f(· + y))^(n) = e_n(y) f̂(n)`;
  `UnitAddTorus.mFourierCoeff_fwdDiff_iter`: `(Δ_y^k f)^(n) = (e_n(y) - 1)^k f̂(n)` for
  integrable `f`.
* `UnitAddTorus.integrable_iff_integrableOn_preimage`,
  `UnitAddTorus.norm_mFourierCoeff_le_lintegral`: integrability and the `L¹` bound of the
  coefficients, read on a fundamental cube.
* `UnitAddTorus.integrable_of_norm_le_rpow`: an integrable power singularity is integrable on the
  torus.
* `UnitAddTorus.exists_norm_mFourierCoeff_le_of_singular`: the decay estimate.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Module fwdDiff
open scoped Pointwise

/-! ### Forward differences -/

/-- Forward differences commute with precomposition by an additive map:
`Δ_h^k (g ∘ φ) (y) = Δ_{φ h}^k g (φ y)`. -/
theorem fwdDiff_iter_comp_addMonoidHom {M N G : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [AddCommGroup G] (φ : M →+ N) (g : N → G) (h : M) (k : ℕ) (y : M) :
    Δ_[h]^[k] (g ∘ φ) y = Δ_[φ h]^[k] g (φ y) := by
  simp only [fwdDiff_iter_eq_sum_shift, Function.comp_apply, map_add, map_nsmul]

section FwdDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Bound on a `k`-th forward difference.** If `f` is `C^k` on an open set containing the
segment `x + [0, k] v`, on which `‖D^k f‖ ≤ M`, then `‖Δ_v^k f(x)‖ ≤ M ‖v‖^k`. -/
theorem norm_fwdDiff_iter_le {f : E → F} {U : Set E} {k : ℕ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ k f U) {x v : E} {M : ℝ}
    (hxv : ∀ t ∈ Icc (0 : ℝ) k, x + t • v ∈ U)
    (hM : ∀ t ∈ Icc (0 : ℝ) k, ‖iteratedFDeriv ℝ k f (x + t • v)‖ ≤ M) :
    ‖Δ_[v]^[k] f x‖ ≤ M * ‖v‖ ^ k := by
  induction k generalizing f U M with
  | zero => simpa using hM 0 (by simp)
  | succ k ih =>
    have hshift : ∀ t : ℝ, x + t • v + v = x + (t + 1) • v := fun t ↦ by
      rw [add_smul, one_smul, add_assoc]
    have hkk : ((k : ℕ) : WithTop ℕ∞) ≤ ((k + 1 : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    set U' := U ∩ (· + v) ⁻¹' U
    have hU' : IsOpen U' := hU.inter (hU.preimage (continuous_id.add continuous_const))
    have hfv : ContDiffOn ℝ k (fun y ↦ f (y + v)) U' :=
      (hf.of_le hkk).comp (contDiffOn_id.add contDiffOn_const) fun y hy ↦ hy.2
    have hg : ContDiffOn ℝ k (Δ_[v] f) U' :=
      hfv.sub ((hf.of_le hkk).mono inter_subset_left)
    have hmem : ∀ t ∈ Icc (0 : ℝ) k, x + t • v ∈ U' := fun t ht ↦
      ⟨hxv t ⟨ht.1, by push_cast; linarith [ht.2]⟩, by
        change x + t • v + v ∈ U
        rw [hshift]
        exact hxv _ ⟨by linarith [ht.1], by push_cast; linarith [ht.2]⟩⟩
    rw [Function.iterate_succ_apply, pow_succ', ← mul_assoc]
    refine ih hU' hg hmem fun t ht ↦ ?_
    -- the `k`-th derivative of `Δ_[v] f` is the forward difference of the `k`-th derivative
    have hat : ∀ s ∈ Icc (0 : ℝ) (k + 1 : ℕ), ContDiffAt ℝ (k + 1 : ℕ) f (x + s • v) :=
      fun s hs ↦ hf.contDiffAt (hU.mem_nhds (hxv s hs))
    have ht0 : t ∈ Icc (0 : ℝ) (k + 1 : ℕ) := ⟨ht.1, by push_cast; linarith [ht.2]⟩
    have ht1 : t + 1 ∈ Icc (0 : ℝ) (k + 1 : ℕ) :=
      ⟨by linarith [ht.1], by push_cast; linarith [ht.2]⟩
    have hD : iteratedFDeriv ℝ k (Δ_[v] f) (x + t • v) =
        iteratedFDeriv ℝ k f (x + t • v + v) - iteratedFDeriv ℝ k f (x + t • v) := by
      have h1 : ContDiffAt ℝ k (fun y ↦ f (y + v)) (x + t • v) := by
        have := (hat _ ht1).of_le hkk
        rw [← hshift] at this
        exact this.comp (x + t • v) (contDiffAt_id.add contDiffAt_const)
      have h2 : ContDiffAt ℝ k f (x + t • v) := (hat _ ht0).of_le hkk
      rw [show Δ_[v] f = (fun y ↦ f (y + v)) - f from rfl, iteratedFDeriv_sub_apply h1 h2,
        iteratedFDeriv_comp_add_right]
    rw [hD]
    -- mean value inequality for the `k`-th derivative on the segment `[x + t v, x + (t+1) v]`
    have hseg : ∀ y ∈ segment ℝ (x + t • v) (x + t • v + v),
        ∃ s ∈ Icc (0 : ℝ) (k + 1 : ℕ), y = x + s • v := by
      intro y hy
      rw [segment_eq_image'] at hy
      obtain ⟨θ, hθ, rfl⟩ := hy
      refine ⟨t + θ, ⟨by linarith [ht.1, hθ.1], by push_cast; linarith [ht.2, hθ.2]⟩, ?_⟩
      dsimp only
      rw [add_sub_cancel_left, add_smul, add_assoc]
    have := (convex_segment (x + t • v) (x + t • v + v)).norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ k f) (𝕜 := ℝ) (C := M)
      (fun y hy ↦ by
        obtain ⟨s, hs, rfl⟩ := hseg y hy
        exact (hat s hs).differentiableAt_iteratedFDeriv (by norm_cast; omega))
      (fun y hy ↦ by
        obtain ⟨s, hs, rfl⟩ := hseg y hy
        rw [norm_fderiv_iteratedFDeriv]
        exact hM s hs)
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    simpa using this

end FwdDiff

/-! ### Integrals of powers of the norm -/

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Scaling of `∫ ‖x‖ ^ p`**: for `r > 0`, `∫_{r s} ‖x‖ ^ p dx = r ^ (dim E + p) ∫_s ‖x‖ ^ p dx`.
No integrability hypothesis is needed. -/
theorem setIntegral_smul_set_norm_rpow (s : Set E) (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x in r • s, ‖x‖ ^ p ∂μ = r ^ (finrank ℝ E + p) * ∫ x in s, ‖x‖ ^ p ∂μ := by
  have h := setIntegral_comp_smul_of_pos μ (fun x : E ↦ ‖x‖ ^ p) s hr
  have h2 : ∫ x in s, ‖r • x‖ ^ p ∂μ = r ^ p * ∫ x in s, ‖x‖ ^ p ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [norm_smul, Real.norm_of_nonneg hr.le, Real.mul_rpow hr.le (norm_nonneg _)]
  rw [h2, smul_eq_mul] at h
  rw [Real.rpow_add hr, Real.rpow_natCast, mul_assoc, h, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

/-- **Scaling of `∫ ‖x‖ ^ p` over a ball**:
`∫_{B(0, r)} ‖x‖ ^ p dx = r ^ (dim E + p) ∫_{B(0, 1)} ‖x‖ ^ p dx` for `r > 0`. -/
theorem setIntegral_ball_norm_rpow (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x in ball (0 : E) r, ‖x‖ ^ p ∂μ =
      r ^ (finrank ℝ E + p) * ∫ x in ball (0 : E) 1, ‖x‖ ^ p ∂μ := by
  rw [← setIntegral_smul_set_norm_rpow μ _ p hr, smul_unitBall_of_pos hr]

/-- **Scaling of `∫ ‖x‖ ^ p` off a ball**:
`∫_{B(0, r)ᶜ} ‖x‖ ^ p dx = r ^ (dim E + p) ∫_{B(0, 1)ᶜ} ‖x‖ ^ p dx` for `r > 0`. -/
theorem setIntegral_compl_ball_norm_rpow (p : ℝ) {r : ℝ} (hr : 0 < r) :
    ∫ x in (ball (0 : E) r)ᶜ, ‖x‖ ^ p ∂μ =
      r ^ (finrank ℝ E + p) * ∫ x in (ball (0 : E) 1)ᶜ, ‖x‖ ^ p ∂μ := by
  rw [← setIntegral_smul_set_norm_rpow μ _ p hr]
  congr 2
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [mem_compl_iff, mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
    not_lt, le_inv_mul_iff₀ hr, mul_one]

end MeasureTheory.Measure

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- `‖x‖ ^ p` is integrable away from a ball around `0` when `p < -dim E`. -/
theorem integrableOn_compl_ball_norm_rpow {p r : ℝ} (hp : p < -finrank ℝ E) (hr : 0 < r) :
    IntegrableOn (fun x : E ↦ ‖x‖ ^ p) (ball (0 : E) r)ᶜ μ := by
  have hp0 : p ≤ 0 := hp.le.trans (by simp)
  refine Integrable.mono' (((integrable_one_add_norm (μ := μ) (r := -p) (by linarith)).const_mul
    ((r⁻¹ + 1) ^ (-p))).integrableOn) (measurable_norm.pow_const p).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_ball.compl).2 (ae_of_all _ fun x hx ↦ ?_)
  simp only [mem_compl_iff, mem_ball_zero_iff, not_lt] at hx
  have hx0 : 0 < ‖x‖ := hr.trans_le hx
  have hle : 1 + ‖x‖ ≤ (r⁻¹ + 1) * ‖x‖ := by
    rw [add_mul, one_mul, add_le_add_iff_right, ← div_eq_inv_mul, one_le_div hr]
    exact hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), neg_neg]
  calc ‖x‖ ^ p = (r⁻¹ + 1) ^ (-p) * ((r⁻¹ + 1) * ‖x‖) ^ p := by
        rw [Real.mul_rpow (by positivity) hx0.le, ← mul_assoc, ← Real.rpow_add (by positivity),
          neg_add_cancel, Real.rpow_zero, one_mul]
    _ ≤ (r⁻¹ + 1) ^ (-p) * (1 + ‖x‖) ^ p :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hle hp0)
          (by positivity)

end MeasureTheory

/-! ### Fourier coefficients of translates and forward differences -/

/-- As in `Mathlib/Analysis/Fourier/AddCircleMulti.lean`, the measure on `ℝ / ℤ` is the Haar
probability measure, so that `volume` on `UnitAddTorus d` is the one used by `mFourierCoeff`. -/
local instance measureSpaceUnitAddCircleSingularDecay : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

local instance isAddHaarMeasureUnitAddCircleSingularDecay :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

local instance isProbabilityMeasureUnitAddCircleSingularDecay :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

namespace UnitAddTorus

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E]

/-- Translating a function multiplies its Fourier coefficients by a monomial:
`(f(· + y))^(n) = e_n(y) f̂(n)`. -/
theorem mFourierCoeff_comp_add_right [NormedSpace ℂ E] (f : UnitAddTorus d → E)
    (y : UnitAddTorus d) (n : d → ℤ) :
    mFourierCoeff (fun x ↦ f (x + y)) n = mFourier n y • mFourierCoeff f n := by
  have hmul : ∀ (m : d → ℤ) (a b : UnitAddTorus d),
      mFourier m (a + b) = mFourier m a * mFourier m b := fun m a b ↦ by
    simp only [mFourier, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply,
      fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
  have hinv : mFourier n y * mFourier (-n) y = 1 := by
    rw [← mFourier_add, add_neg_cancel, mFourier_zero, ContinuousMap.one_apply]
  set h : UnitAddTorus d → E := fun x ↦ mFourier n y • (mFourier (-n) x • f x)
  calc mFourierCoeff (fun x ↦ f (x + y)) n = ∫ x, h (x + y) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp only [h, smul_smul, hmul (-n) x y, mul_left_comm _ (mFourier (-n) x), hinv,
          mul_one]
    _ = ∫ x, h x := integral_add_right_eq_self h y
    _ = mFourier n y • mFourierCoeff f n := integral_smul _ _

/-- The Fourier coefficients of a forward difference: `(Δ_y f)^(n) = (e_n(y) - 1) f̂(n)`. -/
theorem mFourierCoeff_fwdDiff [NormedSpace ℂ E] {f : UnitAddTorus d → E} (hf : Integrable f)
    (y : UnitAddTorus d) (n : d → ℤ) :
    mFourierCoeff (Δ_[y] f) n = (mFourier n y - 1) • mFourierCoeff f n := by
  have hint : ∀ g : UnitAddTorus d → E, Integrable g →
      Integrable fun x ↦ mFourier (-n) x • g x := fun g hg ↦
    hg.bdd_smul 1 (mFourier (-n)).continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe])
  rw [sub_smul, one_smul, ← mFourierCoeff_comp_add_right]
  have := integral_sub (hint _ (hf.comp_add_right y)) (hint _ hf)
  unfold mFourierCoeff fwdDiff
  simpa only [smul_sub] using this

/-- The Fourier coefficients of an iterated forward difference:
`(Δ_y^k f)^(n) = (e_n(y) - 1)^k f̂(n)`. -/
theorem mFourierCoeff_fwdDiff_iter [NormedSpace ℂ E] {f : UnitAddTorus d → E}
    (hf : Integrable f) (y : UnitAddTorus d) (k : ℕ) (n : d → ℤ) :
    mFourierCoeff (Δ_[y]^[k] f) n = (mFourier n y - 1) ^ k • mFourierCoeff f n := by
  have hint : ∀ j, Integrable (Δ_[y]^[j] f) := fun j ↦ by
    induction j with
    | zero => exact hf
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.comp_add_right y).sub ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', mFourierCoeff_fwdDiff (hint k), ih, smul_smul, pow_succ']

/-- A function on the torus is integrable iff its pullback to a fundamental cube is. -/
theorem integrable_iff_integrableOn_preimage (f : UnitAddTorus d → E) (a : d → ℝ) :
    Integrable f ↔ IntegrableOn (fun x : d → ℝ ↦ f fun i ↦ x i)
      {x : d → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)} := by
  have hs : MeasurableSet {x : d → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)} :=
    MeasurableSet.univ_pi' fun i ↦ measurableSet_Ioc
  rw [integrableOn_iff_comap_subtypeVal hs,
    ← (measurePreserving_equivPiIoc a).symm.integrable_comp_emb
      (measurableEquivPiIoc a).symm.measurableEmbedding]
  rfl

/-- The norm of a Fourier coefficient is at most the `L¹` norm of the pullback of the function to
a fundamental cube `∏ i, (a i, a i + 1]`. -/
theorem norm_mFourierCoeff_le_lintegral [NormedSpace ℂ E] (f : UnitAddTorus d → E) (n : d → ℤ)
    (a : d → ℝ) :
    ‖mFourierCoeff f n‖ ≤ (∫⁻ x in {x : d → ℝ | ∀ i, x i ∈ Ioc (a i) (a i + 1)},
      ENNReal.ofReal ‖f fun i ↦ x i‖).toReal := by
  have hnorm : ∀ x, ‖mFourier (-n) x‖ = 1 := fun x ↦ by
    simp [mFourier, fourier_apply, norm_prod, Circle.norm_coe]
  refine (norm_integral_le_lintegral_norm _).trans_eq ?_
  rw [lintegral_preimage _ a]
  simp only [norm_smul, hnorm, one_mul]

/-! ### Fourier decay -/

/-- **A function with an integrable power singularity is integrable on the torus**: if `g` lifts
to `T`, continuous on the punctured ball of radius `r > 1/2` (sup norm) with
`‖T p‖ ≤ A ‖p‖^{-q}`, `q < d`, there, then `g` is integrable. -/
theorem integrable_of_norm_le_rpow (ι : Type*) [Fintype ι] [Nonempty ι] {q r A : ℝ}
    (hq : q < Fintype.card ι) (hr : 1 / 2 < r) {g : UnitAddTorus ι → E} {T : (ι → ℝ) → E}
    (hgT : ∀ p : ι → ℝ, g (fun i ↦ (p i : UnitAddCircle)) = T p)
    (hT : ContinuousOn T {p | p ≠ 0 ∧ ‖p‖ < r})
    (hT0 : ∀ p : ι → ℝ, p ≠ 0 → ‖p‖ < r → ‖T p‖ ≤ A * ‖p‖ ^ (-q)) : Integrable g := by
  have hfin : (finrank ℝ (ι → ℝ) : ℝ) = Fintype.card ι := by
    rw [Module.finrank_fintype_fun_eq_card]
  have hint1 : IntegrableOn (fun x : ι → ℝ ↦ ‖x‖ ^ (-q)) (ball 0 1) :=
    integrableOn_ball_of_norm_le_rpow
      (by rw [Module.finrank_fintype_fun_eq_card]; exact Fintype.card_pos) (by rwa [hfin])
      (ae_of_all _ fun x ↦ by rw [one_mul, Real.norm_of_nonneg (by positivity)])
      (measurable_norm.pow_const _).aestronglyMeasurable
  set a : ι → ℝ := fun _ ↦ -1 / 2
  set Q : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi' fun i ↦ measurableSet_Ioc
  have hQ : ∀ p ∈ Q, ‖p‖ ≤ 1 / 2 := fun p hp ↦
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
      have := hp i
      simp only [a, mem_Ioc] at this
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]
  have hQball : Q ⊆ ball 0 1 := fun p hp ↦
    mem_ball_zero_iff.2 ((hQ p hp).trans_lt (by norm_num))
  have hTQ : ∀ᵐ p ∂(volume.restrict Q), ‖T p‖ ≤ A * ‖p‖ ^ (-q) := by
    rw [ae_restrict_iff' hQm]
    have h0 : ∀ᵐ p ∂(volume : Measure (ι → ℝ)), p ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
      exact measure_singleton _
    filter_upwards [h0] with p hp hpQ
    exact hT0 p hp ((hQ p hpQ).trans_lt hr)
  rw [integrable_iff_integrableOn_preimage g a]
  simp only [hgT]
  refine Integrable.mono' ((hint1.mono_set hQball).const_mul A) ?_ hTQ
  have hsub : Q \ {0} ⊆ {p | p ≠ 0 ∧ ‖p‖ < r} := fun p hp ↦ ⟨hp.2, (hQ p hp.1).trans_lt hr⟩
  have := (hT.mono hsub).aestronglyMeasurable (μ := volume)
    (hQm.diff (measurableSet_singleton 0))
  rwa [Measure.restrict_congr_set (sdiff_null_ae_eq_self (measure_singleton 0))] at this

/-- **Fourier decay of a periodic function with a power singularity.** Let `d = |ι| ≥ 1`,
`q < d < q + k` and `1/2 < r ≤ 1`. There is `C ≥ 0` such that, whenever `g` on the torus lifts to
`T` on `ℝ^ι`, `T` is `C^k` on the punctured ball `{p | p ≠ 0 ∧ ‖p‖ < r}` (sup norm), and
`‖T p‖ ≤ A ‖p‖^{-q}`, `‖D^k T p‖ ≤ A ‖p‖^{-(q+k)}` there, the Fourier coefficients satisfy
`‖ĝ(n)‖ ≤ C A (1 + ‖n‖)^{-(d-q)}`. The constant does not depend on `g`, `T`, `A`, `n`. For `g`
singular at `0` take `r < 1`: the periodic lift is singular at the boundary points `±e_i` of the
unit ball.

`Nonempty ι` is needed: for empty `ι` the torus is a point and the hypotheses on `T` are
vacuous. -/
theorem exists_norm_mFourierCoeff_le_of_singular [NormedSpace ℂ E] (ι : Type*) [Fintype ι]
    [Nonempty ι] (k : ℕ) {q : ℝ} (hq : q < Fintype.card ι) (hqk : (Fintype.card ι : ℝ) < q + k)
    {r : ℝ} (hr : 1 / 2 < r) (hr1 : r ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : UnitAddTorus ι → E) (T : (ι → ℝ) → E) (A : ℝ),
      (∀ p : ι → ℝ, g (fun i ↦ (p i : UnitAddCircle)) = T p) →
      ContDiffOn ℝ k T {p | p ≠ 0 ∧ ‖p‖ < r} →
      (∀ p : ι → ℝ, p ≠ 0 → ‖p‖ < r → ‖T p‖ ≤ A * ‖p‖ ^ (-q)) →
      (∀ p : ι → ℝ, p ≠ 0 → ‖p‖ < r → ‖iteratedFDeriv ℝ k T p‖ ≤ A * ‖p‖ ^ (-(q + k))) →
      ∀ n : ι → ℤ, ‖mFourierCoeff g n‖ ≤ C * A * (1 + ‖n‖) ^ (-((Fintype.card ι : ℝ) - q)) := by
  classical
  set d : ℝ := (Fintype.card ι : ℝ)
  have hfin : (finrank ℝ (ι → ℝ) : ℝ) = d := by rw [Module.finrank_fintype_fun_eq_card]
  have hk1 : (1 : ℝ) ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      simp only [CharP.cast_eq_zero, add_zero] at hqk
      linarith
    · exact_mod_cast h
  -- the two radial integrals
  set K1 : ℝ := ∫ x in ball (0 : ι → ℝ) 1, ‖x‖ ^ (-q)
  set K2 : ℝ := ∫ x in (ball (0 : ι → ℝ) 1)ᶜ, ‖x‖ ^ (-(q + k))
  have hK1 : 0 ≤ K1 := setIntegral_nonneg measurableSet_ball fun x _ ↦ by positivity
  have hK2 : 0 ≤ K2 := setIntegral_nonneg measurableSet_ball.compl fun x _ ↦ by positivity
  have hint1 : ∀ r, IntegrableOn (fun x : ι → ℝ ↦ ‖x‖ ^ (-q)) (ball 0 r) := fun r ↦
    integrableOn_ball_of_norm_le_rpow
      (by rw [Module.finrank_fintype_fun_eq_card]; exact Fintype.card_pos) (by rwa [hfin])
      (ae_of_all _ fun x ↦ by rw [one_mul, Real.norm_of_nonneg (by positivity)])
      (measurable_norm.pow_const _).aestronglyMeasurable
  have hL1 : ∀ r > 0, ∫⁻ x in ball (0 : ι → ℝ) r, ENNReal.ofReal (‖x‖ ^ (-q)) =
      ENNReal.ofReal (r ^ (d - q) * K1) := fun r hr ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint1 r) (ae_of_all _ fun x ↦ by positivity),
      Measure.setIntegral_ball_norm_rpow _ _ hr, hfin, ← sub_eq_add_neg]
  have hL2 : ∀ r > 0, ∫⁻ x in (ball (0 : ι → ℝ) r)ᶜ, ENNReal.ofReal (‖x‖ ^ (-(q + k))) =
      ENNReal.ofReal (r ^ (d - (q + k)) * K2) := fun r hr ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_compl_ball_norm_rpow (by rw [hfin]; linarith) hr)
      (ae_of_all _ fun x ↦ by positivity),
      Measure.setIntegral_compl_ball_norm_rpow _ _ hr, hfin, ← sub_eq_add_neg]
  -- the constants
  clear_value K1 K2
  obtain ⟨C1, hC1⟩ : ∃ C1 : ℝ, C1 = K1 * (1 + k / (2 * r - 1)) ^ (d - q) := ⟨_, rfl⟩
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = 2 ^ (d - q) *
      ((3 * k / 2) ^ (d - q) * K1 + 2 ^ q * (2 ^ k)⁻¹ * k ^ (d - (q + k)) * K2) := ⟨_, rfl⟩
  have h2r : 0 < 2 * r - 1 := by linarith
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  refine ⟨C1 + C2, by positivity, fun g T A hgT hT hT0 hTk n ↦ ?_⟩
  set U : Set (ι → ℝ) := {p | p ≠ 0 ∧ ‖p‖ < r}
  have hU : IsOpen U := isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  have hA : 0 ≤ A := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    have hp : ‖(Pi.single i (1 / 2 : ℝ) : ι → ℝ)‖ = 1 / 2 := by
      rw [Pi.norm_single, Real.norm_of_nonneg (by norm_num)]
    have hp0 : (Pi.single i (1 / 2 : ℝ) : ι → ℝ) ≠ 0 := by
      intro h
      rw [h, norm_zero] at hp
      norm_num at hp
    have h := (norm_nonneg _).trans (hT0 _ hp0 (by rw [hp]; exact hr))
    rw [hp] at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  -- the fundamental cube
  set a : ι → ℝ := fun _ ↦ -1 / 2
  set Q : Set (ι → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
  have hQm : MeasurableSet Q := MeasurableSet.univ_pi' fun i ↦ measurableSet_Ioc
  have hQ : ∀ p ∈ Q, ‖p‖ ≤ 1 / 2 := fun p hp ↦
    (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i ↦ by
      have := hp i
      simp only [a, mem_Ioc] at this
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [this.1, this.2]
  have hQball : Q ⊆ ball 0 1 := fun p hp ↦
    mem_ball_zero_iff.2 ((hQ p hp).trans_lt (by norm_num))
  have hae : ∀ v : ι → ℝ, ∀ᵐ p ∂(volume : Measure (ι → ℝ)), p + v ≠ 0 := fun v ↦ by
    rw [ae_iff]
    have : {p : ι → ℝ | ¬p + v ≠ 0} = {-v} := by
      ext p
      simp [add_eq_zero_iff_eq_neg]
    rw [this]
    exact measure_singleton _
  have hTQ : ∀ᵐ p ∂(volume.restrict Q), ‖T p‖ ≤ A * ‖p‖ ^ (-q) := by
    rw [ae_restrict_iff' hQm]
    filter_upwards [hae 0] with p hp hpQ
    rw [add_zero] at hp
    exact hT0 p hp ((hQ p hpQ).trans_lt hr)
  have hTriv : ∫⁻ p in Q, ENNReal.ofReal ‖T p‖ ≤ ENNReal.ofReal (A * K1) :=
    calc ∫⁻ p in Q, ENNReal.ofReal ‖T p‖ ≤ ∫⁻ p in Q, ENNReal.ofReal (A * ‖p‖ ^ (-q)) :=
          lintegral_mono_ae (hTQ.mono fun p hp ↦ ENNReal.ofReal_le_ofReal hp)
      _ ≤ ∫⁻ p in ball (0 : ι → ℝ) 1, ENNReal.ofReal (A * ‖p‖ ^ (-q)) :=
          lintegral_mono_set hQball
      _ = ENNReal.ofReal A * ENNReal.ofReal (1 ^ (d - q) * K1) := by
          simp_rw [ENNReal.ofReal_mul hA]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hL1 1 one_pos]
      _ = ENNReal.ofReal (A * K1) := by rw [Real.one_rpow, one_mul, ← ENNReal.ofReal_mul hA]
  -- `g` is integrable on the torus
  have hgint : Integrable g := integrable_of_norm_le_rpow ι hq hr hgT hT.continuousOn hT0
  set R : ℝ := ‖n‖
  have hR0 : 0 ≤ R := norm_nonneg _
  have hdq : 0 ≤ d - q := by linarith
  by_cases hRk : R ≤ k / (2 * r - 1)
  · -- small frequencies: the trivial bound `‖ĝ(n)‖ ≤ ‖g‖₁`
    have h1 : ‖mFourierCoeff g n‖ ≤ A * K1 := by
      refine (norm_mFourierCoeff_le_lintegral g n a).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
      simpa only [hgT] using hTriv
    have hpos : 0 < 1 + R := by linarith
    calc ‖mFourierCoeff g n‖ ≤ A * K1 := h1
      _ = A * K1 * (1 + R) ^ (d - q) * (1 + R) ^ (-(d - q)) := by
          rw [mul_assoc (A * K1), ← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ A * K1 * (1 + k / (2 * r - 1)) ^ (d - q) * (1 + R) ^ (-(d - q)) := by
          gcongr
      _ = C1 * A * (1 + R) ^ (-(d - q)) := by rw [hC1]; ring
      _ ≤ (C1 + C2) * A * (1 + R) ^ (-(d - q)) := by
          gcongr
          linarith
  · -- large frequencies: a `k`-th difference along the largest coordinate of `n`
    rw [not_le] at hRk
    have hRpos : 0 < R := (div_nonneg (Nat.cast_nonneg k) h2r.le).trans_lt hRk
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, R = |(n i₀ : ℝ)| := by
      obtain ⟨i₀, -, hi₀⟩ :=
        Finset.exists_max_image Finset.univ (fun i ↦ ‖n i‖) Finset.univ_nonempty
      refine ⟨i₀, ?_⟩
      rw [← Int.norm_eq_abs]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦
        hi₀ i (Finset.mem_univ i)) (norm_le_pi_norm n i₀)
    have hni₀ : (n i₀ : ℝ) ≠ 0 := by
      intro h
      rw [h, abs_zero] at hi₀
      linarith
    set c : ι → ℝ := Pi.single i₀ (1 / (2 * n i₀))
    have hc : ‖c‖ = 1 / (2 * R) := by
      rw [Pi.norm_single, Real.norm_eq_abs, abs_div, abs_one, abs_mul, abs_two, ← hi₀]
    set lift : (ι → ℝ) →+ UnitAddTorus ι :=
      AddMonoidHom.compLeft (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) ι
    have hexp : mFourier n (lift c) = -1 := by
      have hni₀' : ((n i₀ : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hni₀
      simp only [mFourier, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      · change fourier (n i₀) ((c i₀ : ℝ) : UnitAddCircle) = -1
        rw [fourier_coe_apply]
        simp only [c, Pi.single_eq_same]
        rw [← Complex.exp_pi_mul_I]
        congr 1
        push_cast
        field_simp
      · change fourier (n i) ((c i : ℝ) : UnitAddCircle) = 1
        simp [c, Pi.single_eq_of_ne hi]
    -- the Fourier coefficient of the `k`-th difference is `(-2)^k ĝ(n)`
    set D := Δ_[lift c]^[k] g with hD_def
    have hgD : ‖mFourierCoeff g n‖ = ‖mFourierCoeff D n‖ / 2 ^ k := by
      rw [hD_def, mFourierCoeff_fwdDiff_iter hgint, hexp, norm_smul, norm_pow,
        show (-1 - 1 : ℂ) = -2 by norm_num, norm_neg, Complex.norm_two]
      field_simp
    have hDT : ∀ p : ι → ℝ, D (fun i ↦ (p i : UnitAddCircle)) = Δ_[c]^[k] T p := fun p ↦ by
      rw [← funext hgT]
      exact (fwdDiff_iter_comp_addMonoidHom lift g c k p).symm
    -- geometry of the shifts
    set ρ : ℝ := k / R with hρ_def
    have hρ : 0 < ρ := by positivity
    have hρr : ρ < 2 * r - 1 := by
      rw [hρ_def, div_lt_iff₀ hRpos]
      rw [div_lt_iff₀ h2r] at hRk
      linarith
    have hρ1 : ρ < 1 := by linarith
    have hkR : (k : ℝ) < R := by rwa [hρ_def, div_lt_one hRpos] at hρ1
    have hkc : (k : ℝ) * ‖c‖ = ρ / 2 := by
      rw [hc, hρ_def]
      field_simp
    -- translating the singularity by at most `ρ / 2`
    have hshift : ∀ v : ι → ℝ, ‖v‖ ≤ ρ / 2 →
        ∫⁻ p in ball (0 : ι → ℝ) ρ, ENNReal.ofReal (‖p + v‖ ^ (-q)) ≤
          ∫⁻ p in ball (0 : ι → ℝ) (3 * ρ / 2), ENNReal.ofReal (‖p‖ ^ (-q)) := by
      intro v hv
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
      calc ∫⁻ p, (ball (0 : ι → ℝ) ρ).indicator (fun p ↦ ENNReal.ofReal (‖p + v‖ ^ (-q))) p
          ≤ ∫⁻ p, (ball (0 : ι → ℝ) (3 * ρ / 2)).indicator
              (fun p ↦ ENNReal.ofReal (‖p‖ ^ (-q))) (p + v) := by
            refine lintegral_mono fun p ↦ ?_
            by_cases hp : p ∈ ball (0 : ι → ℝ) ρ
            · have hpv : p + v ∈ ball (0 : ι → ℝ) (3 * ρ / 2) := by
                rw [mem_ball_zero_iff] at hp ⊢
                linarith [norm_add_le p v]
              rw [indicator_of_mem hp, indicator_of_mem hpv]
            · rw [indicator_of_notMem hp]
              exact zero_le
        _ = ∫⁻ p, (ball (0 : ι → ℝ) (3 * ρ / 2)).indicator
              (fun p ↦ ENNReal.ofReal (‖p‖ ^ (-q))) p := lintegral_add_right_eq_self _ v
    -- near the singularity: expand the difference
    have hnear : ∫⁻ p in Q ∩ ball 0 ρ, ENNReal.ofReal ‖Δ_[c]^[k] T p‖ ≤
        ENNReal.ofReal (2 ^ k * A * ((3 * ρ / 2) ^ (d - q) * K1)) := by
      have hjc : ∀ j ∈ Finset.range (k + 1), ‖j • c‖ ≤ ρ / 2 := fun j hj ↦ by
        have hj' : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [← hkc]
        exact norm_nsmul_le.trans (by gcongr)
      have hpt : ∀ᵐ p ∂(volume.restrict (Q ∩ ball 0 ρ)), ENNReal.ofReal ‖Δ_[c]^[k] T p‖ ≤
          ∑ j ∈ Finset.range (k + 1),
            ENNReal.ofReal (k.choose j * A) * ENNReal.ofReal (‖p + j • c‖ ^ (-q)) := by
        rw [ae_restrict_iff' (hQm.inter measurableSet_ball)]
        filter_upwards [(Filter.eventually_all_finset (Finset.range (k + 1))).2
          fun j _ ↦ hae (j • c)] with p hp hpQ
        rw [fwdDiff_iter_eq_sum_shift]
        calc ENNReal.ofReal ‖∑ j ∈ Finset.range (k + 1),
              ((-1 : ℤ) ^ (k - j) * k.choose j) • T (p + j • c)‖
            ≤ ENNReal.ofReal (∑ j ∈ Finset.range (k + 1),
              k.choose j * (A * ‖p + j • c‖ ^ (-q))) := by
              refine ENNReal.ofReal_le_ofReal ((norm_sum_le _ _).trans
                (Finset.sum_le_sum fun j hj ↦ ?_))
              rw [norm_zsmul ℝ]
              have hz : ‖(((-1 : ℤ) ^ (k - j) * k.choose j : ℤ) : ℝ)‖ = k.choose j := by
                simp
              rw [hz]
              refine mul_le_mul_of_nonneg_left (hT0 _ (hp j hj) ?_) (by positivity)
              linarith [norm_add_le p (j • c), hQ p hpQ.1, hjc j hj]
          _ = ∑ j ∈ Finset.range (k + 1),
              ENNReal.ofReal (k.choose j * A) * ENNReal.ofReal (‖p + j • c‖ ^ (-q)) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← mul_assoc, ENNReal.ofReal_mul (by positivity)]
      calc ∫⁻ p in Q ∩ ball 0 ρ, ENNReal.ofReal ‖Δ_[c]^[k] T p‖
          ≤ ∫⁻ p in Q ∩ ball 0 ρ, ∑ j ∈ Finset.range (k + 1),
              ENNReal.ofReal (k.choose j * A) * ENNReal.ofReal (‖p + j • c‖ ^ (-q)) :=
            lintegral_mono_ae hpt
        _ ≤ ∫⁻ p in ball 0 ρ, ∑ j ∈ Finset.range (k + 1),
              ENNReal.ofReal (k.choose j * A) * ENNReal.ofReal (‖p + j • c‖ ^ (-q)) :=
            lintegral_mono_set inter_subset_right
        _ = ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (k.choose j * A) *
              ∫⁻ p in ball 0 ρ, ENNReal.ofReal (‖p + j • c‖ ^ (-q)) := by
            rw [lintegral_finsetSum' _ fun j _ ↦ by fun_prop]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ∑ j ∈ Finset.range (k + 1), ENNReal.ofReal (k.choose j * A) *
              ∫⁻ p in ball (0 : ι → ℝ) (3 * ρ / 2), ENNReal.ofReal (‖p‖ ^ (-q)) := by
            gcongr ∑ _ ∈ _, _ * ?_ with j hj
            exact hshift _ (hjc j hj)
        _ = ENNReal.ofReal (2 ^ k * A * ((3 * ρ / 2) ^ (d - q) * K1)) := by
            rw [hL1 _ (by positivity), ← Finset.sum_mul,
              ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity,
              ← ENNReal.ofReal_mul (Finset.sum_nonneg fun j _ ↦ by positivity),
              ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
            push_cast
            rfl
    -- away from the singularity: the mean value bound along the segment `p + [0, k] c`
    have hfar : ∫⁻ p in Q \ ball 0 ρ, ENNReal.ofReal ‖Δ_[c]^[k] T p‖ ≤
        ENNReal.ofReal (A * 2 ^ (q + k) * ‖c‖ ^ k * (ρ ^ (d - (q + k)) * K2)) := by
      have hpt : ∀ p ∈ Q \ ball (0 : ι → ℝ) ρ, ENNReal.ofReal ‖Δ_[c]^[k] T p‖ ≤
          ENNReal.ofReal (A * 2 ^ (q + k) * ‖c‖ ^ k) *
            ENNReal.ofReal (‖p‖ ^ (-(q + k))) := by
        intro p hp
        have hpρ : ρ ≤ ‖p‖ := by simpa using hp.2
        have hp0 : 0 < ‖p‖ := hρ.trans_le hpρ
        have hseg : ∀ t ∈ Icc (0 : ℝ) k, ‖p‖ / 2 ≤ ‖p + t • c‖ ∧ ‖p + t • c‖ < r := by
          intro t ht
          have htc : ‖t • c‖ ≤ ρ / 2 := by
            rw [norm_smul, Real.norm_of_nonneg ht.1, ← hkc]
            exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
          constructor
          · have := norm_sub_norm_le p (-(t • c))
            rw [sub_neg_eq_add, norm_neg] at this
            linarith
          · linarith [norm_add_le p (t • c), hQ p hp.1]
        have hne : ∀ t ∈ Icc (0 : ℝ) k, p + t • c ≠ 0 := fun t ht ↦
          norm_pos_iff.1 (by linarith [(hseg t ht).1])
        have key := norm_fwdDiff_iter_le hU hT (x := p) (v := c)
          (M := A * (‖p‖ / 2) ^ (-(q + k))) (fun t ht ↦ ⟨hne t ht, (hseg t ht).2⟩)
          (fun t ht ↦ (hTk _ (hne t ht) (hseg t ht).2).trans
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
              (hseg t ht).1 (by linarith)) hA))
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (key.trans_eq ?_)
        rw [Real.div_rpow (norm_nonneg _) zero_le_two, Real.rpow_neg zero_le_two,
          div_inv_eq_mul]
        ring
      calc ∫⁻ p in Q \ ball 0 ρ, ENNReal.ofReal ‖Δ_[c]^[k] T p‖
          ≤ ∫⁻ p in Q \ ball 0 ρ, ENNReal.ofReal (A * 2 ^ (q + k) * ‖c‖ ^ k) *
              ENNReal.ofReal (‖p‖ ^ (-(q + k))) :=
            setLIntegral_mono' (hQm.diff measurableSet_ball) hpt
        _ ≤ ∫⁻ p in (ball (0 : ι → ℝ) ρ)ᶜ, ENNReal.ofReal (A * 2 ^ (q + k) * ‖c‖ ^ k) *
              ENNReal.ofReal (‖p‖ ^ (-(q + k))) :=
            lintegral_mono_set fun p hp ↦ hp.2
        _ = ENNReal.ofReal (A * 2 ^ (q + k) * ‖c‖ ^ k * (ρ ^ (d - (q + k)) * K2)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hL2 ρ hρ,
              ← ENNReal.ofReal_mul (by positivity)]
    -- the cube splits into the near and the far region
    have hsplit : ‖mFourierCoeff D n‖ ≤ 2 ^ k * A * ((3 * ρ / 2) ^ (d - q) * K1) +
        A * 2 ^ (q + k) * ‖c‖ ^ k * (ρ ^ (d - (q + k)) * K2) := by
      refine (norm_mFourierCoeff_le_lintegral D n a).trans
        (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
      simp only [hDT]
      rw [← lintegral_inter_add_sdiff _ Q (measurableSet_ball (x := (0 : ι → ℝ)) (ε := ρ)),
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hnear hfar
    -- collect the powers of `R`
    set X : ℝ := R ^ (-(d - q)) with hX_def
    have hX0 : 0 ≤ X := by positivity
    have hdivR : ∀ (x s : ℝ), 0 ≤ x → (x / R) ^ s = x ^ s * R ^ (-s) := fun x s hx ↦ by
      rw [Real.div_rpow hx hR0, Real.rpow_neg hR0, div_eq_mul_inv]
    have hnear' : (3 * ρ / 2) ^ (d - q) = (3 * k / 2) ^ (d - q) * X := by
      rw [show 3 * ρ / 2 = 3 * k / 2 / R by rw [hρ_def]; ring, hdivR _ _ (by positivity)]
    have hfar' : 2 ^ (q + k) * ‖c‖ ^ k * ρ ^ (d - (q + k)) = 2 ^ q * k ^ (d - (q + k)) * X := by
      have hRk' : R ^ (-(d - (q + k))) = X * R ^ k := by
        rw [hX_def, ← Real.rpow_natCast, ← Real.rpow_add hRpos]
        congr 1
        ring
      rw [hρ_def, hdivR _ _ (Nat.cast_nonneg _), hRk', hc, Real.rpow_add two_pos,
        Real.rpow_natCast, one_div, mul_inv, mul_pow, inv_pow, inv_pow]
      field_simp
    have hXle : X ≤ 2 ^ (d - q) * (1 + R) ^ (-(d - q)) := by
      have h2R : (2 * R) ^ (-(d - q)) ≤ (1 + R) ^ (-(d - q)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.mul_rpow zero_le_two hR0] at h2R
      calc X = 2 ^ (d - q) * (2 ^ (-(d - q)) * X) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ 2 ^ (d - q) * (1 + R) ^ (-(d - q)) := by gcongr
    calc ‖mFourierCoeff g n‖
        ≤ (2 ^ k * A * ((3 * ρ / 2) ^ (d - q) * K1) +
            A * 2 ^ (q + k) * ‖c‖ ^ k * (ρ ^ (d - (q + k)) * K2)) / 2 ^ k := by
          rw [hgD]
          gcongr
      _ = A * X * ((3 * k / 2) ^ (d - q) * K1 + 2 ^ q * (2 ^ k)⁻¹ * k ^ (d - (q + k)) * K2) := by
          rw [show A * 2 ^ (q + k) * ‖c‖ ^ k * (ρ ^ (d - (q + k)) * K2) =
            A * (2 ^ (q + k) * ‖c‖ ^ k * ρ ^ (d - (q + k))) * K2 by ring, hfar', hnear']
          field_simp
      _ ≤ A * (2 ^ (d - q) * (1 + R) ^ (-(d - q))) *
            ((3 * k / 2) ^ (d - q) * K1 + 2 ^ q * (2 ^ k)⁻¹ * k ^ (d - (q + k)) * K2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXle hA) (by positivity)
      _ = C2 * A * (1 + R) ^ (-(d - q)) := by rw [hC2]; ring
      _ ≤ (C1 + C2) * A * (1 + R) ^ (-(d - q)) := by
          gcongr
          linarith

end UnitAddTorus
