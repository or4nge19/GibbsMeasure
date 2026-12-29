/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.SchattenClass

/-!
# Strong convergence against a Schatten-class operator

A bounded family `Aₜ` converging strongly to `A₀` converges to `A₀` in the Schatten `q`-norm
after composition with a fixed `T ∈ S_q` (`1 ≤ q`):

* `ContinuousLinearMap.tendsto_of_tendsto_apply_of_finiteDimensional`: on a finite-dimensional
  domain, pointwise convergence of bounded operators is norm convergence;
* `ContinuousLinearMap.eSchattenNorm_rpow_le_mul_of_rank_le`: `‖T‖_p^p ≤ N ‖T‖^p` when
  `rank T ≤ N`;
* `ContinuousLinearMap.tendsto_eSchattenNorm_comp_of_rank_lt`: `‖Sₜ R‖_p → 0` for `R` of finite
  rank and `Sₜ → 0` pointwise;
* `ContinuousLinearMap.tendsto_eSchattenNorm_sub_comp_of_tendsto_apply`: `‖(Aₜ - A₀) T‖_q → 0`
  for `T ∈ S_q`, `‖Aₜ‖ ≤ C` eventually and `Aₜ y → A₀ y` for every `y`;
* `ContinuousLinearMap.tendsto_eSchattenNorm_comp_sub_of_tendsto_adjoint_apply`: the adjoint
  form `‖K (Bₜ - B₀)‖_q → 0` for `K ∈ S_q`, `‖Bₜ‖ ≤ C` eventually and `Bₜ* y → B₀* y`;
* `ContinuousLinearMap.tendsto_eSchattenNorm_comp_sub_comp_of_tendsto_adjoint_apply`: products,
  `‖Xₜ Yₜ - X₀ Y₀‖_q → 0` for `Xₜ → X₀ ∈ S_q` in `S_q` and `Yₜ` bounded, adjoint-strongly
  convergent;
* `ContinuousLinearMap.IsSchatten.of_tendsto_eSchattenNorm_sub`: `S_q` is closed under
  `S_q`-limits.

The proof approximates `T` in `S_q` by finite-rank operators
(`ContinuousLinearMap.exists_tendsto_eSchattenNorm_sub`).
-/

@[expose] public section

open Filter Topology Module
open scoped ENNReal InnerProductSpace

namespace ContinuousLinearMap

section FiniteDimensional

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

/-- On a finite-dimensional domain, pointwise convergence of bounded operators is convergence in
operator norm. -/
theorem tendsto_of_tendsto_apply_of_finiteDimensional {ι : Type*} {l : Filter ι}
    {S : ι → E →L[𝕜] F} {S₀ : E →L[𝕜] F} (hS : ∀ x, Tendsto (fun t ↦ S t x) l (𝓝 (S₀ x))) :
    Tendsto S l (𝓝 S₀) := by
  obtain ⟨K, -, hK⟩ := (Module.finBasis 𝕜 E).exists_opNorm_le (F := F)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hM : Tendsto (fun t ↦ K * ∑ i, ‖(S t - S₀) (Module.finBasis 𝕜 E i)‖) l (𝓝 (K * 0)) := by
    refine tendsto_const_nhds.mul ?_
    simpa only [_root_.sub_apply, sub_self, _root_.norm_zero, Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ ↦
        ((hS (Module.finBasis 𝕜 E i)).sub_const (S₀ (Module.finBasis 𝕜 E i))).norm
  rw [mul_zero] at hM
  refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ hK
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) fun i ↦ ?_) hM
  exact Finset.single_le_sum (f := fun i ↦ ‖(S t - S₀) (Module.finBasis 𝕜 E i)‖)
    (fun i _ ↦ norm_nonneg _) (Finset.mem_univ i)

end FiniteDimensional

variable {𝕜 : Type*} [RCLike 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [NormedAddCommGroup F]
  [InnerProductSpace 𝕜 F] [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

/-- **`‖T‖_p^p ≤ N ‖T‖^p`** for `rank T ≤ N`. -/
theorem eSchattenNorm_rpow_le_mul_of_rank_le {p : ℝ} (hp : 0 < p) (T : E →L[𝕜] F) {N : ℕ}
    (hN : (T : E →ₗ[𝕜] F).rank ≤ N) :
    T.eSchattenNorm p ^ p ≤ N * ENNReal.ofReal ‖T‖ ^ p := by
  rw [eSchattenNorm_rpow hp, tsum_eq_sum (s := Finset.range N) fun n hn ↦ by
    rw [approximationNumber_eq_zero_of_rank_le (hN.trans (Nat.cast_le.2 (by simpa using hn))),
      ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp]]
  calc ∑ n ∈ Finset.range N, ENNReal.ofReal (T.approximationNumber n) ^ p
      ≤ ∑ _n ∈ Finset.range N, ENNReal.ofReal ‖T‖ ^ p :=
        Finset.sum_le_sum fun n _ ↦ by gcongr; exact approximationNumber_le_norm T n
    _ = N * ENNReal.ofReal ‖T‖ ^ p := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- For `R` of finite rank and `Sₜ → 0` pointwise, `‖Sₜ R‖_p → 0`. -/
theorem tendsto_eSchattenNorm_comp_of_rank_lt {p : ℝ} (hp : 0 < p) {R : E →L[𝕜] F}
    (hR : (R : E →ₗ[𝕜] F).rank < Cardinal.aleph0) {ι : Type*} {l : Filter ι}
    {S : ι → F →L[𝕜] G} (hS : ∀ y, Tendsto (fun t ↦ S t y) l (𝓝 0)) :
    Tendsto (fun t ↦ (S t ∘L R).eSchattenNorm p) l (𝓝 0) := by
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 hR
  set V := LinearMap.range (R : E →ₗ[𝕜] F)
  have : FiniteDimensional 𝕜 V := finiteDimensional_range_of_rank_lt hR
  set R' : E →L[𝕜] V := R.codRestrict V fun x ↦ LinearMap.mem_range_self _ x
  have hV : Tendsto (fun t ↦ S t ∘L V.subtypeL) l (𝓝 0) :=
    tendsto_of_tendsto_apply_of_finiteDimensional fun y ↦ by simpa using hS y
  have h0 : Tendsto (fun t ↦ ‖S t ∘L R‖) l (𝓝 0) := by
    refine squeeze_zero (fun t ↦ norm_nonneg _) (fun t ↦ opNorm_comp_le (S t ∘L V.subtypeL) R')
      ?_
    simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hV).mul_const ‖R'‖
  have h1 := ENNReal.tendsto_ofReal h0
  rw [ENNReal.ofReal_zero] at h1
  have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1
  rw [ENNReal.zero_rpow_of_pos hp] at h2
  have h3 := ENNReal.Tendsto.const_mul h2 (Or.inr (ENNReal.natCast_ne_top N))
  rw [mul_zero] at h3
  have hrank : ∀ t, ((S t ∘L R : E →L[𝕜] G) : E →ₗ[𝕜] G).rank ≤ N := fun t ↦ by
    have h := LinearMap.lift_rank_comp_le_right (R : E →ₗ[𝕜] F) (S t : F →ₗ[𝕜] G)
    rw [hN, Cardinal.lift_natCast] at h
    exact Cardinal.lift_le_nat_iff.1 h
  have hpow : Tendsto (fun t ↦ (S t ∘L R).eSchattenNorm p ^ p) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
      fun t ↦ eSchattenNorm_rpow_le_mul_of_rank_le hp _ (hrank t)
  have h4 := ((ENNReal.continuous_rpow_const (y := p⁻¹)).tendsto 0).comp hpow
  rw [ENNReal.zero_rpow_of_pos (inv_pos.2 hp)] at h4
  exact h4.congr fun t ↦ ENNReal.rpow_rpow_inv hp.ne' _

/-- `‖-T‖_p = ‖T‖_p`. -/
theorem eSchattenNorm_neg {p : ℝ} (T : E →L[𝕜] F) :
    (-T).eSchattenNorm p = T.eSchattenNorm p := by
  simp only [eSchattenNorm, approximationNumber_neg]

variable [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

omit [CompleteSpace G] in
/-- **`S_q` is closed under `S_q`-limits**: if `‖Tₜ - T₀‖_q → 0` and `Tₜ ∈ S_q` eventually
(`1 ≤ q`, `l ≠ ⊥`), then `T₀ ∈ S_q`. -/
theorem IsSchatten.of_tendsto_eSchattenNorm_sub {q : ℝ} (hq : 1 ≤ q) {ι : Type*} {l : Filter ι}
    [l.NeBot] {T : ι → E →L[𝕜] F} {T₀ : E →L[𝕜] F}
    (h : Tendsto (fun t ↦ (T t - T₀).eSchattenNorm q) l (𝓝 0))
    (hT : ∀ᶠ t in l, (T t).IsSchatten q) : T₀.IsSchatten q := by
  obtain ⟨t, ht, ht'⟩ := (hT.and (h.eventually (gt_mem_nhds ENNReal.zero_lt_top))).exists
  have hneg : (-(T t - T₀)).IsSchatten q := by
    rw [IsSchatten, eSchattenNorm_neg]
    exact ht'.ne
  have e : T₀ = T t + -(T t - T₀) := by abel
  rw [e]
  exact ht.add hq hneg

/-- **Strong convergence is Schatten convergence against `S_q`**: for `T ∈ S_q` (`1 ≤ q`),
`‖Aₜ‖ ≤ C` eventually and `Aₜ y → A₀ y` for every `y`, `‖(Aₜ - A₀) T‖_q → 0`. -/
theorem tendsto_eSchattenNorm_sub_comp_of_tendsto_apply {q : ℝ} (hq : 1 ≤ q) {T : E →L[𝕜] F}
    (hT : T.IsSchatten q) {ι : Type*} {l : Filter ι} {A : ι → F →L[𝕜] G} {A₀ : F →L[𝕜] G}
    {C : ℝ} (hC : ∀ᶠ t in l, ‖A t‖ ≤ C) (hA : ∀ y, Tendsto (fun t ↦ A t y) l (𝓝 (A₀ y))) :
    Tendsto (fun t ↦ ((A t - A₀) ∘L T).eSchattenNorm q) l (𝓝 0) := by
  have hq₀ : 0 < q := by linarith
  obtain ⟨R, hR, hRT⟩ := exists_tendsto_eSchattenNorm_sub hq₀ hT
  have hS : ∀ y, Tendsto (fun t ↦ (A t - A₀) y) l (𝓝 0) := fun y ↦ by
    simpa only [_root_.sub_apply, sub_self] using (hA y).sub_const (A₀ y)
  set c : ℝ≥0∞ := ENNReal.ofReal (C + ‖A₀‖)
  have hbound : ∀ m, ∀ᶠ t in l, ((A t - A₀) ∘L T).eSchattenNorm q ≤
      c * (T - R m).eSchattenNorm q + ((A t - A₀) ∘L R m).eSchattenNorm q :=
    fun m ↦ hC.mono fun t ht ↦ by
      have hsplit : (A t - A₀) ∘L T = (A t - A₀) ∘L (T - R m) + (A t - A₀) ∘L R m := by
        rw [← comp_add, sub_add_cancel]
      rw [hsplit]
      refine (eSchattenNorm_add_le hq _ _).trans ?_
      gcongr
      refine (eSchattenNorm_comp_le_norm_mul hq₀ _ _).trans (mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal ((norm_sub_le (A t) A₀).trans (by linarith))) zero_le)
  have hc : Tendsto (fun m ↦ c * (T - R m).eSchattenNorm q) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hRT (Or.inr ENNReal.ofReal_ne_top)
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (ENNReal.tendsto_nhds_zero.1 hc (ε / 2) (ENNReal.half_pos hε.ne')).exists
  filter_upwards [hbound m, ENNReal.tendsto_nhds_zero.1
    (tendsto_eSchattenNorm_comp_of_rank_lt hq₀ (hR m) hS) (ε / 2)
    (ENNReal.half_pos hε.ne')] with t h1 h2
  exact h1.trans ((add_le_add hm h2).trans_eq (ENNReal.add_halves ε))

/-- **Adjoint form**: for `K ∈ S_q` (`1 ≤ q`), `‖Bₜ‖ ≤ C` eventually and `Bₜ* y → B₀* y` for
every `y`, `‖K (Bₜ - B₀)‖_q → 0`. -/
theorem tendsto_eSchattenNorm_comp_sub_of_tendsto_adjoint_apply {q : ℝ} (hq : 1 ≤ q)
    {K : F →L[𝕜] G} (hK : K.IsSchatten q) {ι : Type*} {l : Filter ι} {B : ι → E →L[𝕜] F}
    {B₀ : E →L[𝕜] F} {C : ℝ} (hC : ∀ᶠ t in l, ‖B t‖ ≤ C)
    (hB : ∀ y, Tendsto (fun t ↦ adjoint (B t) y) l (𝓝 (adjoint B₀ y))) :
    Tendsto (fun t ↦ (K ∘L (B t - B₀)).eSchattenNorm q) l (𝓝 0) := by
  refine (tendsto_eSchattenNorm_sub_comp_of_tendsto_apply hq hK.adjoint
    (hC.mono fun t ht ↦ (adjoint.norm_map (B t)).trans_le ht) hB).congr fun t ↦ ?_
  rw [← eSchattenNorm_adjoint (K ∘L (B t - B₀)), adjoint_comp, map_sub]

/-- **Products converge in `S_q`**: if `‖Xₜ - X₀‖_q → 0` with `X₀ ∈ S_q` (`1 ≤ q`), `‖Yₜ‖ ≤ C`
eventually and `Yₜ* y → Y₀* y` for every `y`, then `‖Xₜ Yₜ - X₀ Y₀‖_q → 0`: split
`(Xₜ - X₀) Yₜ + X₀ (Yₜ - Y₀)`. -/
theorem tendsto_eSchattenNorm_comp_sub_comp_of_tendsto_adjoint_apply {q : ℝ} (hq : 1 ≤ q)
    {ι : Type*} {l : Filter ι} {X : ι → F →L[𝕜] G} {X₀ : F →L[𝕜] G} (hX₀ : X₀.IsSchatten q)
    (hX : Tendsto (fun t ↦ (X t - X₀).eSchattenNorm q) l (𝓝 0)) {Y : ι → E →L[𝕜] F}
    {Y₀ : E →L[𝕜] F} {C : ℝ} (hC : ∀ᶠ t in l, ‖Y t‖ ≤ C)
    (hY : ∀ y, Tendsto (fun t ↦ adjoint (Y t) y) l (𝓝 (adjoint Y₀ y))) :
    Tendsto (fun t ↦ (X t ∘L Y t - X₀ ∘L Y₀).eSchattenNorm q) l (𝓝 0) := by
  have hq₀ : 0 < q := by linarith
  have h1 : Tendsto (fun t ↦ (X t - X₀).eSchattenNorm q * ENNReal.ofReal C) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hX (Or.inr ENNReal.ofReal_ne_top)
  have h2 := tendsto_eSchattenNorm_comp_sub_of_tendsto_adjoint_apply hq hX₀ hC hY
  have h3 := h1.add h2
  rw [zero_add] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3
    (Eventually.of_forall fun _ ↦ zero_le) (hC.mono fun t ht ↦ ?_)
  have hsplit : X t ∘L Y t - X₀ ∘L Y₀ = (X t - X₀) ∘L Y t + X₀ ∘L (Y t - Y₀) := by
    rw [sub_comp, comp_sub]
    abel
  rw [hsplit]
  refine (eSchattenNorm_add_le hq _ _).trans (add_le_add ?_ le_rfl)
  exact (eSchattenNorm_comp_le_mul_norm hq₀ _ _).trans
    (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ht) zero_le)

end ContinuousLinearMap
