/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.LieProduct
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The Lie algebra of a closed subgroup of the units of a Banach algebra

Let `𝔸` be a complete normed `ℝ`-algebra and `H` a closed subgroup of its units
(a closed subgroup of `GL_n(ℝ)` when `𝔸` is the matrix algebra). Its Lie algebra
`H.expSubmodule hH` is the set of `x` with `exp (t • x) ∈ H` for every real `t`:
* it is a real subspace (`Subgroup.expSubmodule`): sums by the Lie product formula
  `exp (t • (x + y)) = lim (exp (n⁻¹ t • x) * exp (n⁻¹ t • y)) ^ n` and closedness of `H`;
* it is invariant under conjugation by `H`
  (`Subgroup.units_mul_mul_inv_mem_expSubmodule`), since `exp (u x u⁻¹) = u exp x u⁻¹`;
* in finite dimension, if it is `0` then `H` is discrete: `1` is isolated in `H`
  (`Subgroup.exists_forall_norm_sub_one_lt_imp_eq_one`). This is von Neumann's argument: if
  `u n ∈ H \ {1}` tend to `1`, then `u n = exp (x n)` with `x n → 0`, `x n ≠ 0`, a limit point `y`
  of the directions `x n / ‖x n‖` exists, and `u n ^ ⌊t / ‖x n‖⌋ ∈ H` tends to `exp (t • y)` along
  it (`Subgroup.mem_expSubmodule_of_tendsto`, `Subgroup.expSubmodule_ne_bot_of_forall_exists`);
* in finite dimension, **Cartan's closed subgroup theorem, local form**: small `x` with
  `exp x ∈ H` lie in the Lie algebra
  (`Subgroup.exists_forall_norm_lt_exp_mem_imp_mem_expSubmodule`), by the inverse function
  theorem for `(X, Y) ↦ exp X * exp Y` on the Lie algebra times a complement and the same limit
  directions.

In a star algebra, a one-parameter group of unitaries has a skew-adjoint generator
(`NormedSpace.mem_skewAdjoint_of_forall_exp_smul_mem_unitary`): the Lie algebra of a subgroup of
the unitaries consists of skew-adjoint elements.
-/

@[expose] public section

open Filter Topology Metric NormedSpace

namespace Subgroup

variable {𝔸 : Type*} [NormedRing 𝔸] [CompleteSpace 𝔸] {H : Subgroup 𝔸ˣ}

/-- A unit that is the limit in `𝔸` of elements of a closed subgroup of `𝔸ˣ` lies in it: `Units.val`
is an open embedding. -/
theorem mem_of_tendsto_val (hH : IsClosed (H : Set 𝔸ˣ)) {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → 𝔸ˣ} (hu : ∀ᶠ a in l, u a ∈ H) {v : 𝔸ˣ} (h : Tendsto (fun a ↦ (u a : 𝔸)) l (𝓝 v)) :
    v ∈ H :=
  hH.mem_of_tendsto (Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.2 h) hu

variable [NormedAlgebra ℝ 𝔸]

/-- An exponential that is the limit in `𝔸` of elements of a closed subgroup of `𝔸ˣ` lies in it. -/
theorem exp_mem_of_tendsto (hH : IsClosed (H : Set 𝔸ˣ)) {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → 𝔸ˣ} (hu : ∀ᶠ a in l, u a ∈ H) {y : 𝔸} (h : Tendsto (fun a ↦ (u a : 𝔸)) l (𝓝 (exp y))) :
    exp y ∈ Units.val '' (H : Set 𝔸ˣ) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  exact ⟨(isUnit_exp y).unit, mem_of_tendsto_val hH hu h, rfl⟩

/-- If `u = exp x`, then `u ^ k = exp (k • x)` for every integer `k`. -/
theorem _root_.Units.val_zpow_eq_exp_smul {u : 𝔸ˣ} {x : 𝔸} (hux : (u : 𝔸) = exp x) (k : ℤ) :
    ((u ^ k : 𝔸ˣ) : 𝔸) = exp ((k : ℝ) • x) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, hux, Int.cast_natCast, Nat.cast_smul_eq_nsmul,
      exp_nsmul]
  · rw [zpow_neg, zpow_natCast, Int.cast_neg, Int.cast_natCast, neg_smul]
    refine Units.inv_eq_of_mul_eq_one_left ?_
    rw [Units.val_pow_eq_pow_val, hux, ← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
      ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]

/-- **The Lie algebra of a closed subgroup** `H` of `𝔸ˣ`: the `x` with `exp (t • x) ∈ H` for every
real `t`, as a real subspace (sums by the Lie product formula); closure under commutators is not
proved here. -/
noncomputable def expSubmodule (H : Subgroup 𝔸ˣ) (hH : IsClosed (H : Set 𝔸ˣ)) :
    Submodule ℝ 𝔸 where
  carrier := {x | ∀ t : ℝ, exp (t • x) ∈ Units.val '' (H : Set 𝔸ˣ)}
  zero_mem' t := ⟨1, H.one_mem, by simp⟩
  add_mem' {x y} hx hy t := by
    choose u hu hux using fun n : ℕ ↦ hx ((n : ℝ)⁻¹ * t)
    choose w hw hwy using fun n : ℕ ↦ hy ((n : ℝ)⁻¹ * t)
    refine exp_mem_of_tendsto hH (l := atTop) (u := fun n ↦ (u n * w n) ^ n)
      (Eventually.of_forall fun n ↦ H.pow_mem (H.mul_mem (hu n) (hw n)) n) ?_
    have h := tendsto_exp_inv_smul_mul_exp_inv_smul_pow (𝕂 := ℝ) (t • x) (t • y)
    rw [← smul_add] at h
    refine h.congr fun n ↦ ?_
    simp only [Units.val_pow_eq_pow_val, Units.val_mul, hux, hwy, smul_smul]
  smul_mem' c x hx t := by simpa [smul_smul] using hx (t * c)

theorem mem_expSubmodule (hH : IsClosed (H : Set 𝔸ˣ)) {x : 𝔸} :
    x ∈ H.expSubmodule hH ↔ ∀ t : ℝ, exp (t • x) ∈ Units.val '' (H : Set 𝔸ˣ) :=
  Iff.rfl

/-- **The Lie algebra is invariant under conjugation by the group**: `exp (t • u x u⁻¹) =
u exp (t • x) u⁻¹`. -/
theorem units_mul_mul_inv_mem_expSubmodule (hH : IsClosed (H : Set 𝔸ˣ)) {u : 𝔸ˣ} (hu : u ∈ H)
    {x : 𝔸} (hx : x ∈ H.expSubmodule hH) : (u : 𝔸) * x * ↑u⁻¹ ∈ H.expSubmodule hH := fun t ↦ by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  obtain ⟨v, hv, hvx⟩ := hx t
  refine ⟨u * v * u⁻¹, H.mul_mem (H.mul_mem hu hv) (H.inv_mem hu), ?_⟩
  rw [← smul_mul_assoc, ← mul_smul_comm, exp_units_conj, ← hvx]
  simp

/-- **The limit directions of small exponentials in a closed subgroup lie in its Lie algebra**
(von Neumann): if `x n → 0`, `x n ≠ 0`, `exp (x n) ∈ H` and the directions `‖x n‖⁻¹ • x n` tend
to `y`, then `exp (t • y) = lim exp (x n) ^ ⌊t / ‖x n‖⌋ ∈ H` for every real `t`. -/
theorem mem_expSubmodule_of_tendsto (hH : IsClosed (H : Set 𝔸ˣ)) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → 𝔸} {y : 𝔸} (hx0 : Tendsto x l (𝓝 0)) (hxne : ∀ᶠ n in l, x n ≠ 0)
    (hxH : ∀ᶠ n in l, exp (x n) ∈ Units.val '' (H : Set 𝔸ˣ))
    (hy : Tendsto (fun n ↦ ‖x n‖⁻¹ • x n) l (𝓝 y)) : y ∈ H.expSubmodule hH := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  intro t
  have hxn : Tendsto (fun n ↦ ‖x n‖) l (𝓝 0) := by simpa using hx0.norm
  -- `k n ‖x n‖ → t` for `k n = ⌊t / ‖x n‖⌋`
  set k : α → ℤ := fun n ↦ ⌊t / ‖x n‖⌋
  have hk : Tendsto (fun n ↦ (k n : ℝ) * ‖x n‖) l (𝓝 t) := by
    have hlo : Tendsto (fun n ↦ t - ‖x n‖) l (𝓝 t) := by
      simpa using tendsto_const_nhds.sub hxn
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hxne] with n hn
      have hpos : 0 < ‖x n‖ := norm_pos_iff.2 hn
      have := Int.lt_floor_add_one (t / ‖x n‖)
      rw [div_lt_iff₀ hpos] at this
      linarith
    · filter_upwards [hxne] with n hn
      exact (le_div_iff₀ (norm_pos_iff.2 hn)).1 (Int.floor_le _)
  choose! u hu hux using fun n (h : exp (x n) ∈ Units.val '' (H : Set 𝔸ˣ)) ↦ h
  refine exp_mem_of_tendsto hH (l := l) (u := fun n ↦ u n ^ k n)
    (hxH.mono fun n hn ↦ H.zpow_mem (hu n hn) _) ?_
  refine ((hk.smul hy).exp).congr' ?_
  filter_upwards [hxH, hxne] with n hn hne
  rw [Units.val_zpow_eq_exp_smul (hux n hn) (k n), smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hne), mul_one]

/-- **Von Neumann's lemma.** In finite dimension, if elements `≠ 1` of a closed subgroup `H` of
`𝔸ˣ` come arbitrarily close to `1`, the Lie algebra of `H` is nonzero. -/
theorem expSubmodule_ne_bot_of_forall_exists [FiniteDimensional ℝ 𝔸] (hH : IsClosed (H : Set 𝔸ˣ))
    (h : ∀ ε > 0, ∃ u ∈ H, u ≠ 1 ∧ ‖(u : 𝔸) - 1‖ < ε) : H.expSubmodule hH ≠ ⊥ := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  choose u hu hu1 hun using fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hlim : Tendsto (fun n ↦ (u n : 𝔸)) atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hun n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨log, -, hlog1, hlogd, -, hexplog⟩ := exists_localLog ℝ 𝔸
  set x : ℕ → 𝔸 := fun n ↦ log (u n)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have h := (hlogd.continuousAt.tendsto).comp hlim
    rw [hlog1] at h
    exact h
  have hxu : ∀ᶠ n in atTop, exp (x n) = u n := hlim.eventually hexplog
  have hxne : ∀ᶠ n in atTop, x n ≠ 0 := hxu.mono fun n hn h0 ↦ hu1 n <| Units.ext <| by
    rw [← hn, h0, exp_zero, Units.val_one]
  -- the directions `x n / ‖x n‖` have a limit point `y` on the unit sphere
  obtain ⟨y, hy, φ, hφ, hyφ⟩ := (isCompact_sphere (0 : 𝔸) 1).tendsto_subseq'
    (x := fun n ↦ ‖x n‖⁻¹ • x n) (hxne.mono fun n hn ↦ by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn)]).frequently
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  refine fun hbot ↦ hy0 ((Submodule.eq_bot_iff _).1 hbot y ?_)
  exact mem_expSubmodule_of_tendsto hH (hx0.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hxne)
    ((hφ.tendsto_atTop.eventually hxu).mono fun n hn ↦ ⟨u (φ n), hu _, hn.symm⟩) hyφ

/-- **A closed subgroup with zero Lie algebra is discrete** (finite dimension): `1` is isolated in
`H`. -/
theorem exists_forall_norm_sub_one_lt_imp_eq_one [FiniteDimensional ℝ 𝔸]
    (hH : IsClosed (H : Set 𝔸ˣ)) (hbot : H.expSubmodule hH = ⊥) :
    ∃ ε > 0, ∀ u ∈ H, ‖(u : 𝔸) - 1‖ < ε → u = 1 := by
  by_contra! h
  exact expSubmodule_ne_bot_of_forall_exists hH (fun ε hε ↦ by
    obtain ⟨u, hu, hlt, hne⟩ := h ε hε
    exact ⟨u, hu, hne, hlt⟩) hbot

variable [FiniteDimensional ℝ 𝔸]

/-- **Cartan's closed subgroup theorem, local form** (finite dimension): there is `δ > 0` such
that every `x` with `‖x‖ < δ` and `exp x ∈ H` lies in the Lie algebra of `H`. With a complement
`𝔪` of the Lie algebra `𝔥`, `(X, Y) ↦ exp X * exp Y` is a local diffeomorphism of `𝔥 × 𝔪` at `0`
(inverse function theorem); if `x n → 0`, `exp (x n) ∈ H`, `x n ∉ 𝔥`, then
`exp (x n) = exp (X n) * exp (Y n)` with `Y n ∈ 𝔪 \ {0}`, `Y n → 0`, `exp (Y n) ∈ H`, and a limit
direction of `Y n` is a unit vector of `𝔥 ∩ 𝔪 = 0` (`Subgroup.mem_expSubmodule_of_tendsto`). -/
theorem exists_forall_norm_lt_exp_mem_imp_mem_expSubmodule (hH : IsClosed (H : Set 𝔸ˣ)) :
    ∃ δ > 0, ∀ x : 𝔸, ‖x‖ < δ → exp x ∈ Units.val '' (H : Set 𝔸ˣ) →
      x ∈ H.expSubmodule hH := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  set 𝔥 := H.expSubmodule hH
  obtain ⟨𝔪, h𝔪⟩ := Submodule.exists_isCompl 𝔥
  set Φ : 𝔥 × 𝔪 → 𝔸 := fun p ↦ exp (p.1 : 𝔸) * exp (p.2 : 𝔸) with hΦ_def
  set e : (𝔥 × 𝔪) ≃L[ℝ] 𝔸 :=
    (Submodule.prodEquivOfIsCompl 𝔥 𝔪 h𝔪).toContinuousLinearEquiv with he
  have hexp : HasStrictFDerivAt (exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  have h1 : HasStrictFDerivAt (fun p : 𝔥 × 𝔪 ↦ exp (p.1 : 𝔸))
      ((1 : 𝔸 →L[ℝ] 𝔸).comp (𝔥.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔥 𝔪))) 0 :=
    hexp.comp (0 : 𝔥 × 𝔪) (𝔥.subtypeL.comp (ContinuousLinearMap.fst ℝ 𝔥 𝔪)).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun p : 𝔥 × 𝔪 ↦ exp (p.2 : 𝔸))
      ((1 : 𝔸 →L[ℝ] 𝔸).comp (𝔪.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔥 𝔪))) 0 :=
    hexp.comp (0 : 𝔥 × 𝔪) (𝔪.subtypeL.comp (ContinuousLinearMap.snd ℝ 𝔥 𝔪)).hasStrictFDerivAt
  have hΦ : HasStrictFDerivAt Φ (e : (𝔥 × 𝔪) →L[ℝ] 𝔸) 0 := by
    refine (h1.mul' h2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
    simp [he, Submodule.coe_prodEquivOfIsCompl', add_comm]
  have hΦ0 : Φ 0 = 1 := by simp [hΦ_def]
  have hψ := hΦ.localInverse_tendsto
  have hΦψ := hΦ.eventually_right_inverse
  rw [hΦ0] at hψ hΦψ
  set ψ := hΦ.localInverse Φ e 0
  obtain ⟨log, -, -, -, hlogexp, -⟩ := exists_localLog ℝ 𝔸
  by_contra! h
  choose x hxn hxH hx𝔥 using fun n : ℕ ↦ h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have hx0 : Tendsto x atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero
    (fun _ ↦ norm_nonneg _) (fun n ↦ by simpa using (hxn n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat)
  have hex : Tendsto (fun n ↦ exp (x n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (exp_continuous.tendsto 0).comp hx0
  set p : ℕ → 𝔥 × 𝔪 := fun n ↦ ψ (exp (x n)) with hp
  have hp0 : Tendsto p atTop (𝓝 0) := hψ.comp hex
  have hΦp : ∀ᶠ n in atTop, Φ (p n) = exp (x n) := hex.eventually hΦψ
  set X : ℕ → 𝔸 := fun n ↦ ((p n).1 : 𝔸) with hX
  set Y : ℕ → 𝔸 := fun n ↦ ((p n).2 : 𝔸) with hY
  have hX0 : Tendsto X atTop (𝓝 0) :=
    ((continuous_subtype_val.comp continuous_fst).tendsto 0).comp hp0
  have hY0 : Tendsto Y atTop (𝓝 0) :=
    ((continuous_subtype_val.comp continuous_snd).tendsto 0).comp hp0
  have hYne : ∀ᶠ n in atTop, Y n ≠ 0 := by
    filter_upwards [hΦp, hx0.eventually hlogexp, hX0.eventually hlogexp] with n hn h₁ h₂ hYn
    refine hx𝔥 n ?_
    have hYn' : ((p n).2 : 𝔸) = 0 := hYn
    have hxX : exp (x n) = exp (X n) := by
      rw [← hn, hΦ_def]
      simp only
      rw [hYn', exp_zero, mul_one]
    rw [← h₁, hxX, h₂]
    exact (p n).1.2
  have hYH : ∀ᶠ n in atTop, exp (Y n) ∈ Units.val '' (H : Set 𝔸ˣ) := by
    filter_upwards [hΦp] with n hn
    obtain ⟨u, hu, hux⟩ := hxH n
    obtain ⟨v, hv, hvx⟩ := (p n).1.2 (-1)
    refine ⟨v * u, H.mul_mem hv hu, ?_⟩
    rw [Units.val_mul, hux, hvx, ← hn, hΦ_def, ← mul_assoc, neg_one_smul,
      ← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero, one_mul]
  obtain ⟨y, hy, φ, hφ, hyφ⟩ := (isCompact_sphere (0 : 𝔸) 1).tendsto_subseq'
    (x := fun n ↦ ‖Y n‖⁻¹ • Y n) (hYne.mono fun n hn ↦ by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hn)]).frequently
  have hy𝔥 : y ∈ 𝔥 := mem_expSubmodule_of_tendsto hH (hY0.comp hφ.tendsto_atTop)
    (hφ.tendsto_atTop.eventually hYne) (hφ.tendsto_atTop.eventually hYH) hyφ
  have hy𝔪 : y ∈ 𝔪 := 𝔪.isClosed_of_finiteDimensional.mem_of_tendsto hyφ
    (Eventually.of_forall fun n ↦ 𝔪.smul_mem _ (p (φ n)).2.2)
  have hy0 : y = 0 := Submodule.disjoint_def.1 h𝔪.disjoint y hy𝔥 hy𝔪
  simp [hy0] at hy

end Subgroup

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [StarRing 𝔸]
  [ContinuousStar 𝔸] [StarModule ℝ 𝔸]

/-- **A unitary one-parameter group has a skew-adjoint generator**: differentiate
`star (exp (t • x)) * exp (t • x) = exp (t • star x) * exp (t • x) = 1` at `t = 0`. -/
theorem mem_skewAdjoint_of_forall_exp_smul_mem_unitary {x : 𝔸}
    (h : ∀ t : ℝ, exp (t • x) ∈ unitary 𝔸) : x ∈ skewAdjoint 𝔸 := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hconst : ((fun t : ℝ ↦ exp (t • star x)) * fun t ↦ exp (t • x)) = fun _ ↦ 1 :=
    funext fun t ↦ by
      have hs : star (t • x) = t • star x := by rw [star_smul, star_trivial]
      rw [Pi.mul_apply, ← hs, ← star_exp]
      exact Unitary.star_mul_self_of_mem (h t)
  have hd := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (star x) 0).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) x 0)
  rw [hconst] at hd
  have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (1 : 𝔸))
  simp only [zero_smul, exp_zero, one_mul, mul_one] at h0
  rw [skewAdjoint.mem_iff]
  exact eq_neg_of_add_eq_zero_left h0

end NormedSpace
