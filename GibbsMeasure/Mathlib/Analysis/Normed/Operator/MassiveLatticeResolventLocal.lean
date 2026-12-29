/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventGradient

/-!
# Local Hölder and mixed bounds from the cutoff identity of the massive lattice resolvent

For a finite additive group `X` with steps `e : ι → X`, spacing `h > 0`, a Banach space `E` and
`s > 0`, let `R_s = (s⁻² + Δ_h)⁻¹` (`MassiveLatticeResolvent.lean`), `D_ν` the forward and
`D_ν^* = latticeDerivCLM E (-e) h ν` the backward difference. Hölder bounds are along paths:
`‖f(x + Σ l) - f(x)‖ ≤ F (h |l|)^β` for every list `l` of steps `± e ν`.

* `le_mul_rpow_of_le_of_le_mul` (a Hölder bound from a supremum and a Lipschitz bound),
  `norm_apply_add_sum_sub_le_of_forall_step` (telescoping along a path),
  `commute_ringInverse_right_of_commute`, `commute_latticeDerivCLM_ringInverse_massiveLaplacian`,
  `commute_translateCLM_ringInverse_massiveLaplacian`.
* `norm_ringInverse_mul_latticeDerivCLM_neg_apply_sub_le`: rs17's remark after (15.3), the third
  line of (15.3) for `R_s D_ν^*` on a bounded input, `R_s D_ν^* = -T_{-e ν} D_ν R_s`;
  `norm_ringInverse_massiveLaplacian_apply_add_sum_sub_le`: `R_s v` is `α`-Hölder with constant
  `6 s^{2-α}`.
* `ringInverse_massiveLaplacian_mul_latticeDeriv_neg_apply`: `R_s D_ν^* f(x) = -D_ν R_s f(x - e ν)`;
  for a bond field with `‖F_ν‖ ≤ A`, `‖R_s ∑_ν D_ν^* F_ν‖ ≤ d 6 s A`
  (`norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_le`) and the Hölder constant
  `d 32/(1-α) s^{1-α} A`
  (`norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_apply_add_sum_sub_le`).
* `norm_cutoff_sources_le`: the sources `F_ν`, `v` of the cutoff identity on a patch.
* `norm_apply_add_sum_sub_le_of_cutoff_eq` (**rs17 (29.9)**, one patch): a solution of
  `Δ_h u = ∑_ν D_ν^* J_ν + g` near the support of a cutoff `χ`, bounded by `U` on a patch `P`
  containing the support of `χ` and its neighbours, with `|J_ν| ≤ M` on `P` and `|χ g| ≤ G`, is
  `α`-Hölder where `χ = 1`, with constant `32/(1-α) s^{1-α} d (M + 2 A₁ U) + 6 s^{2-α} V`,
  `V = s⁻² U + G + A₂ U + d A₁ M`, `|D_νχ| ≤ A₁`, `|Δ_hχ| ≤ A₂`.
* `norm_apply_add_sum_sub_le_of_curl_le`: a link field bounded by `a`, with curl bounded by `κ` and
  vanishing divergence near the support of `χ`, is `α`-Hölder where `χ = 1`, with the same constant
  at `U = a`, `M = κ`, `G = 0` (the flat Hodge identity makes `Δ_h B_ν` the divergence of the curl).
* `norm_latticeDerivCLM_apply_le_of_cutoff_holder` (**rs17 (29.16)**, one patch): if moreover
  `χ J_ν` is `β`-Hölder with constant `H`, `D_νχ` with `B₁` and `u` with `U'` between points of
  `P`, then `‖D_μ u(x)‖ ≤ 4/β s^β d (H + 2 B₁ U + 2 A₁ U') + 6 s V` where `χ = 1` at `x`,
  `x + e μ` (`norm_latticeDerivCLM_apply_le_of_cutoff_eq`, rs17 (24.11), with the product rule
  for `D_νχ (u(· + e ν) + u)`).

The multiscale instances (the flat one-form Green operator, rs17 (29.12), (29.16)) are in
`GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormMixed`.

## References

* rs17 `solution-r7.md`, §15.3, §24.3, §29.2, §29.4.
-/

@[expose] public section

open NormedSpace

namespace LatticeResolvent

variable {X ι E : Type*} [AddCommGroup X] [Fintype X] [Fintype ι] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E]

/-- A number bounded by `A` and by `A t` is bounded by `A t^β`, `0 ≤ β ≤ 1`: the Hölder bound
from a supremum bound and a Lipschitz bound. -/
theorem le_mul_rpow_of_le_of_le_mul {a A t β : ℝ} (ha : a ≤ A) (hat : a ≤ A * t) (hA : 0 ≤ A)
    (ht : 0 ≤ t) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) : a ≤ A * t ^ β := by
  rcases le_total t 1 with ht1 | ht1
  · rcases ht.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hat
      exact hat.trans (mul_nonneg hA (Real.rpow_nonneg ht _))
    · have h1 : t ≤ t ^ β := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge h0 ht1 hβ1
      exact hat.trans (mul_le_mul_of_nonneg_left h1 hA)
  · exact ha.trans (le_mul_of_one_le_right hA (Real.one_le_rpow ht1 hβ0))

omit [Fintype X] [Fintype ι] [NormedSpace ℝ E] [CompleteSpace E] in
/-- **Telescoping along a path**: if every step `± e ν` changes `w` by at most `a`, a path `l`
changes it by at most `|l| a`. -/
theorem norm_apply_add_sum_sub_le_of_forall_step (e : ι → X) {w : X → E} {a : ℝ}
    (hw : ∀ ν z, ‖w (z + e ν) - w z‖ ≤ a) (y : X) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖w (y + l.sum) - w y‖ ≤ l.length * a := by
  induction l generalizing y with
  | nil => simp
  | cons v l ih =>
    obtain ⟨ν, hν⟩ := hl v List.mem_cons_self
    have ih' := ih (y + v) fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
    have hstep : ‖w (y + v) - w y‖ ≤ a := by
      rcases hν with rfl | rfl
      · exact hw ν y
      · have := hw ν (y + -e ν)
        rwa [neg_add_cancel_right, norm_sub_rev] at this
    rw [List.sum_cons, ← add_assoc, List.length_cons, Nat.cast_succ]
    calc _ ≤ ‖w (y + v + l.sum) - w (y + v)‖ + ‖w (y + v) - w y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ l.length * a + a := add_le_add ih' hstep
      _ = _ := by ring

omit [Fintype X] [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- An element commuting with `b` commutes with `Ring.inverse b`. -/
theorem commute_ringInverse_right_of_commute {M : Type*} [MonoidWithZero M] {a b : M}
    (h : Commute a b) : Commute a (Ring.inverse b) := by
  by_cases hb : IsUnit b
  · obtain ⟨u, rfl⟩ := hb
    rw [Ring.inverse_unit]
    exact h.units_inv_right
  · rw [Ring.inverse_non_unit _ hb]
    exact Commute.zero_right a

omit [Fintype X] [CompleteSpace E] in
/-- `D_ν` commutes with `R_s`. -/
theorem commute_latticeDerivCLM_ringInverse_massiveLaplacian (e : ι → X) (h s : ℝ) (ν : ι) :
    Commute (latticeDerivCLM E e h ν) (Ring.inverse ((s ^ 2)⁻¹ •
      (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)) :=
  commute_ringInverse_right_of_commute
    (((Commute.one_right _).smul_right _).add_right
      (commute_latticeDerivCLM_latticeLaplacianCLM e h ν))

omit [Fintype X] [CompleteSpace E] in
/-- Translations commute with `R_s`. -/
theorem commute_translateCLM_ringInverse_massiveLaplacian (e : ι → X) (h s : ℝ) (v : X) :
    Commute (translateCLM v : (X → E) →L[ℝ] (X → E)) (Ring.inverse ((s ^ 2)⁻¹ •
      (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)) :=
  commute_ringInverse_right_of_commute
    (((Commute.one_right _).smul_right _).add_right
      (commute_translateCLM_latticeLaplacianCLM v e h))

/-- **rs17 (15.3), third line, for `R_s D_ν^*`** (the remark after (15.3)): along every path `l`
of steps `± e ν`, `‖R_s D_ν^* f(x + Σ l) - R_s D_ν^* f(x)‖ ≤ 32/(1-α) s^{1-α} (h |l|)^α ‖f‖`,
`0 ≤ α < 1`, from `R_s D_ν^* = -T_{-e ν} D_ν R_s` and
`norm_latticeDerivCLM_mul_ringInverse_apply_sub_le`. -/
theorem norm_ringInverse_mul_latticeDerivCLM_neg_apply_sub_le (e : ι → X) {h s α : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) (ν : ι) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) (f : X → E) (x : X) :
    ‖(Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) *
        latticeDerivCLM E (-e) h ν) f (x + l.sum) -
      (Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) *
        latticeDerivCLM E (-e) h ν) f x‖ ≤
      32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α * ‖f‖ := by
  set R := Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
  set D := latticeDerivCLM E e h ν
  have hcomm : Commute (latticeDerivCLM E (-e) h ν) R :=
    commute_ringInverse_right_of_commute (((Commute.one_right _).smul_right _).add_right
      (((commute_translateCLM_latticeLaplacianCLM ((-e) ν) e h).sub_left
        (Commute.one_left _)).smul_left _))
  have hkey : ∀ y, (R * latticeDerivCLM E (-e) h ν) f y = -((D * R) f (y + -e ν)) := by
    intro y
    rw [← hcomm.eq, mul_apply_eq_comp, mul_apply_eq_comp, latticeDerivCLM_apply,
      latticeDerivCLM_apply, Pi.neg_apply, neg_add_cancel_right, ← smul_neg, neg_sub]
  rw [hkey, hkey, neg_sub_neg, norm_sub_rev, add_right_comm]
  exact norm_latticeDerivCLM_mul_ringInverse_apply_sub_le e hh hs hα0 hα1 ν hl f (x + -e ν)

/-- **`R_s v` is Hölder along paths**: `‖R_s v(x + Σ l) - R_s v(x)‖ ≤ 6 s^{2-α} (h |l|)^α ‖v‖`,
`0 ≤ α ≤ 1`, from `‖R_s‖ ≤ s²` and `‖D_ν R_s‖ ≤ 6 s` telescoped along the path. -/
theorem norm_ringInverse_massiveLaplacian_apply_add_sum_sub_le (e : ι → X) {h s α : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {l : List X}
    (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) (f : X → E) (x : X) :
    ‖Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) f
        (x + l.sum) -
      Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) f x‖ ≤
      6 * s ^ (2 - α) * (h * l.length) ^ α * ‖f‖ := by
  set R := Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
  obtain ⟨-, hR⟩ := isUnit_and_norm_ringInverse_massiveLaplacian_le (E := E) e hh.ne' hs
  set r := h * (l.length : ℝ)
  have hr : 0 ≤ r := by positivity
  have hf := norm_nonneg f
  have hRf : ‖R f‖ ≤ s ^ 2 * ‖f‖ :=
    (R.le_opNorm f).trans (mul_le_mul_of_nonneg_right hR hf)
  have hA : ‖R f (x + l.sum) - R f x‖ ≤ 2 * (s ^ 2 * ‖f‖) := by
    have h1 := norm_le_pi_norm (R f) (x + l.sum)
    have h2 := norm_le_pi_norm (R f) x
    exact (norm_sub_le _ _).trans (by linarith)
  have hstep : ∀ μ, ‖(translateCLM (e μ) - 1 : (X → E) →L[ℝ] (X → E)) (R f)‖ ≤
      h * (6 * s * ‖f‖) := by
    intro μ
    have hDR := ((latticeDerivCLM E e h μ * R).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_latticeDerivCLM_mul_ringInverse_le e hh hs μ) hf)
    have heq : (translateCLM (e μ) - 1 : (X → E) →L[ℝ] (X → E)) (R f) =
        h • (latticeDerivCLM E e h μ * R) f := by
      funext y
      simp [mul_apply_eq_comp, latticeDerivCLM_apply, smul_smul, hh.ne']
    rw [heq, norm_smul, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left hDR hh.le
  have hB : ‖R f (x + l.sum) - R f x‖ ≤ r * (6 * s * ‖f‖) := by
    have hp := norm_translateCLM_sum_sub_one_apply_le e hstep hl
    have hx := norm_le_pi_norm ((translateCLM l.sum - 1 : (X → E) →L[ℝ] (X → E)) (R f)) x
    have hev : ((translateCLM l.sum - 1 : (X → E) →L[ℝ] (X → E)) (R f)) x =
        R f (x + l.sum) - R f x := by simp
    rw [hev] at hx
    calc _ ≤ _ := hx
      _ ≤ _ := hp
      _ = r * (6 * s * ‖f‖) := by dsimp only [r]; ring
  have hs1 : s * s ^ (1 - α) = s ^ (2 - α) := by
    rw [show (2 : ℝ) - α = 1 + (1 - α) by ring,
      Real.rpow_one_add' hs.le (by linarith : (0 : ℝ) < 1 + (1 - α)).ne']
  rcases hr.eq_or_lt with h0 | h0
  · have hB0 := hB
    rw [← h0, zero_mul] at hB0
    exact hB0.trans (by
      have : 0 ≤ s ^ (2 - α) := Real.rpow_nonneg hs.le _
      have : 0 ≤ r ^ α := Real.rpow_nonneg hr _
      positivity)
  rcases le_total r s with hrs | hrs
  · have hpow : r ^ (1 - α) ≤ s ^ (1 - α) := Real.rpow_le_rpow hr hrs (by linarith)
    have hsplit : r = r ^ α * r ^ (1 - α) := by
      rw [← Real.rpow_add h0, add_sub_cancel, Real.rpow_one]
    calc _ ≤ r * (6 * s * ‖f‖) := hB
      _ = 6 * s * r ^ (1 - α) * r ^ α * ‖f‖ := by
          conv_lhs => rw [hsplit]
          ring
      _ ≤ 6 * s * s ^ (1 - α) * r ^ α * ‖f‖ := by gcongr
      _ = 6 * s ^ (2 - α) * r ^ α * ‖f‖ := by rw [mul_assoc 6 s, hs1]
  · have hpow : s ^ α ≤ r ^ α := Real.rpow_le_rpow hs.le hrs hα0
    have hs2 : s ^ 2 = s ^ (2 - α) * s ^ α := by
      rw [← Real.rpow_add hs, sub_add_cancel, Real.rpow_two]
    calc _ ≤ 2 * (s ^ 2 * ‖f‖) := hA
      _ = 2 * s ^ (2 - α) * s ^ α * ‖f‖ := by rw [hs2]; ring
      _ ≤ 6 * s ^ (2 - α) * r ^ α * ‖f‖ := by
          have : 0 ≤ s ^ (2 - α) := Real.rpow_nonneg hs.le _
          have : 0 ≤ s ^ α := Real.rpow_nonneg hs.le _
          gcongr
          norm_num

omit [Fintype X] [CompleteSpace E] in
/-- **`R_s D_ν^*` is a translate of `-D_ν R_s`**: `R_s D_ν^* f(x) = -D_ν R_s f(x - e ν)` for all `h`
and `s`, from `D_ν^* = -T_{-e ν} D_ν` (`latticeDerivCLM_neg_eq`) and `D_ν^* R_s = R_s D_ν^*`
(`commute_ringInverse_right_of_commute`); when `s⁻² + Δ_h` is not invertible both sides vanish. -/
theorem ringInverse_massiveLaplacian_mul_latticeDeriv_neg_apply (e : ι → X) (h s : ℝ) (ν : ι)
    (f : X → E) (x : X) :
    (Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h) *
        latticeDerivCLM E (-e) h ν) f x =
      -(latticeDerivCLM E e h ν * Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h)) f (x - e ν) := by
  set R := Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
  have hcomm : Commute (latticeDerivCLM E (-e) h ν) R :=
    commute_ringInverse_right_of_commute (((Commute.one_right _).smul_right _).add_right
      (((commute_translateCLM_latticeLaplacianCLM ((-e) ν) e h).sub_left
        (Commute.one_left _)).smul_left _))
  have h1 : R * latticeDerivCLM E (-e) h ν =
      -(translateCLM (-e ν) * (latticeDerivCLM E e h ν * R)) := by
    rw [← hcomm.eq, latticeDerivCLM_neg_eq]
    exact (neg_mul (translateCLM (-e ν) * latticeDerivCLM E e h ν : (X → E) →L[ℝ] (X → E))
      R).trans (congrArg _ (mul_assoc _ _ _))
  rw [h1, sub_eq_add_neg]
  rfl

/-- **The resolvent of the divergence of a bounded field**: for `h, s > 0` and `F : ι → X → E` with
`‖F_ν‖_∞ ≤ A` for every `ν`, `‖R_s ∑_ν D_ν^* F_ν‖_∞ ≤ d · 6 s · A`, `d = #ι`, uniformly in `h`, the
volume and `E`: each term is a translate of `-D_ν R_s F_ν`
(`ringInverse_massiveLaplacian_mul_latticeDeriv_neg_apply`) and `‖D_ν R_s‖ ≤ 6 s`
(`norm_latticeDerivCLM_mul_ringInverse_le`). No difference of `F` enters. -/
theorem norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_le (e : ι → X) {h s A : ℝ}
    (hh : 0 < h) (hs : 0 < s) {F : ι → X → E} (hF : ∀ ν, ‖F ν‖ ≤ A) :
    ‖Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
        (∑ ν, latticeDerivCLM E (-e) h ν (F ν))‖ ≤ Fintype.card ι * (6 * s) * A := by
  set R := Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
  have hterm : ∀ ν, ‖R (latticeDerivCLM E (-e) h ν (F ν))‖ ≤ 6 * s * A := by
    intro ν
    have hA : 0 ≤ A := (norm_nonneg _).trans (hF ν)
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x ↦ ?_
    have hx := ringInverse_massiveLaplacian_mul_latticeDeriv_neg_apply e h s ν (F ν) x
    rw [mul_apply_eq_comp] at hx
    rw [hx, norm_neg]
    exact (norm_le_pi_norm _ _).trans (((latticeDerivCLM E e h ν * R).le_opNorm _).trans
      (mul_le_mul (norm_latticeDerivCLM_mul_ringInverse_le e hh hs ν) (hF ν) (norm_nonneg _)
        (by positivity)))
  rw [map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hterm ν).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The resolvent of the divergence of a bounded field is Hölder**: for `h, s > 0`, `0 ≤ α < 1`,
`‖F_ν‖_∞ ≤ A` for every `ν` and a path `l` of steps `± e ν`,
`‖R_s ∑_ν D_ν^* F_ν (x + Σ l) - R_s ∑_ν D_ν^* F_ν (x)‖ ≤ d · 32/(1-α) · s^{1-α} (h |l|)^α A`,
`d = #ι`, uniformly in `h`, the volume and `E`
(`norm_ringInverse_mul_latticeDerivCLM_neg_apply_sub_le` in each direction). The input is only
bounded: no difference, curl or Hölder bound of `F` enters. -/
theorem norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_apply_add_sum_sub_le
    (e : ι → X) {h s α A : ℝ} (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α < 1)
    {F : ι → X → E} (hF : ∀ ν, ‖F ν‖ ≤ A) {l : List X} (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν)
    (x : X) :
    ‖Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
        (∑ ν, latticeDerivCLM E (-e) h ν (F ν)) (x + l.sum) -
      Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
        (∑ ν, latticeDerivCLM E (-e) h ν (F ν)) x‖ ≤
      Fintype.card ι * (32 / (1 - α)) * s ^ (1 - α) * (h * l.length) ^ α * A := by
  set R := Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
  have hC : 0 ≤ 32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg hs.le _))
      (Real.rpow_nonneg (by positivity) _)
  have hterm : ∀ ν, ‖(R * latticeDerivCLM E (-e) h ν) (F ν) (x + l.sum) -
      (R * latticeDerivCLM E (-e) h ν) (F ν) x‖ ≤
        32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α * A := fun ν ↦
    (norm_ringInverse_mul_latticeDerivCLM_neg_apply_sub_le e hh hs hα0 hα1 ν hl (F ν) x).trans
      (mul_le_mul_of_nonneg_left (hF ν) hC)
  simp only [map_sum, Finset.sum_apply, ← Finset.sum_sub_distrib, ← mul_apply_eq_comp]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ν _ ↦ hterm ν).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

omit [Fintype X] [CompleteSpace E] in
/-- **The sources of the cutoff identity on a patch** (rs17 (24.10), (29.8)): if `P` contains
the support of `χ` and its neighbours, `|χ| ≤ 1`, `|D_νχ| ≤ A₁`, `|Δ_hχ| ≤ A₂`, `‖u‖ ≤ U` on `P`,
`‖J_ν‖ ≤ M` and `‖χ g‖ ≤ G`, then `D_νχ ≠ 0` only at `y` with `y, y + e ν ∈ P`, the fields
`F_ν = χ J_ν + D_νχ (u(· + e ν) + u)` of `massiveLaplacian_smul_apply_eq` are bounded by
`M + 2 A₁ U`, and its remainder by `s⁻² U + G + A₂ U + d A₁ M` (`‖J_ν‖ ≤ M` is needed on `P`
only). -/
theorem norm_cutoff_sources_le (e : ι → X) {h s A₁ A₂ U M G : ℝ} (χ : X → ℝ) {u g : X → E}
    {J : ι → X → E} (P : Set X) (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ ν y, |latticeDerivCLM ℝ e h ν χ y| ≤ A₁)
    (hΔχ : ∀ y, |latticeLaplacianCLM ℝ e h χ y| ≤ A₂)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hU : ∀ y ∈ P, ‖u y‖ ≤ U) (hU0 : 0 ≤ U) (hJ : ∀ ν, ∀ y ∈ P, ‖J ν y‖ ≤ M) (hM0 : 0 ≤ M)
    (hg : ∀ y, ‖χ y • g y‖ ≤ G) :
    (∀ ν y, latticeDerivCLM ℝ e h ν χ y ≠ 0 → y ∈ P ∧ y + e ν ∈ P) ∧
    (∀ ν y, ‖(χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) y‖ ≤
      M + 2 * A₁ * U) ∧
    ∀ y, ‖(s ^ 2)⁻¹ • (χ y • u y) + χ y • g y - latticeLaplacianCLM ℝ e h χ y • u y +
      ∑ ν, latticeDerivCLM ℝ e h ν χ (y - e ν) • J ν (y - e ν)‖ ≤
      (s ^ 2)⁻¹ * U + G + A₂ * U + Fintype.card ι * (A₁ * M) := by
  have hsupp : ∀ ν y, latticeDerivCLM ℝ e h ν χ y ≠ 0 → y ∈ P ∧ y + e ν ∈ P := by
    intro ν y hy
    by_cases h0 : χ y = 0
    · have h1 : χ (y + e ν) ≠ 0 := by
        intro h1
        apply hy
        rw [latticeDerivCLM_apply, h0, h1, sub_zero, smul_zero]
      obtain ⟨hP1, hP2⟩ := hP _ h1
      have := (hP2 ν).2
      rw [add_neg_cancel_right] at this
      exact ⟨this, hP1⟩
    · exact ⟨(hP y h0).1, ((hP y h0).2 ν).1⟩
  have hΔsupp : ∀ y, latticeLaplacianCLM ℝ e h χ y ≠ 0 → y ∈ P := by
    intro y hy
    by_contra hyP
    apply hy
    have h0 : χ y = 0 := by_contra fun h ↦ hyP (hP y h).1
    have h1 : ∀ ν, χ (y + e ν) = 0 := fun ν ↦ by_contra fun h ↦ hyP (by
      simpa only [add_neg_cancel_right] using ((hP _ h).2 ν).2)
    have h2 : ∀ ν, χ (y + -e ν) = 0 := fun ν ↦ by_contra fun h ↦ hyP (by
      simpa only [neg_add_cancel_right] using ((hP _ h).2 ν).1)
    rw [latticeLaplacianCLM_apply]
    simp [h0, h1, h2]
  have hA₁ : ∀ ν y, 0 ≤ A₁ := fun ν y ↦ (abs_nonneg _).trans (hDχ ν y)
  refine ⟨hsupp, fun ν y ↦ ?_, fun y ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply']
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      by_cases h0 : χ y = 0
      · rw [h0, abs_zero, zero_mul]
        exact hM0
      · exact (mul_le_mul (hχ y) (hJ ν y (hP y h0).1) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul M)
    · by_cases hd : latticeDerivCLM ℝ e h ν χ y = 0
      · rw [hd, zero_smul, norm_zero]
        exact mul_nonneg (mul_nonneg zero_le_two (hA₁ ν y)) hU0
      · obtain ⟨hy, hye⟩ := hsupp ν y hd
        rw [norm_smul, Real.norm_eq_abs]
        calc _ ≤ A₁ * (U + U) := mul_le_mul (hDχ ν y)
              ((norm_add_le _ _).trans (add_le_add (hU _ hye) (hU _ hy))) (norm_nonneg _)
              (hA₁ ν y)
          _ = 2 * A₁ * U := by ring
  · have h1 : ‖χ y • u y‖ ≤ U := by
      by_cases h0 : χ y = 0
      · rw [h0, zero_smul, norm_zero]
        exact hU0
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hχ y) (hU _ (hP y h0).1) (norm_nonneg _) zero_le_one).trans_eq
          (one_mul U)
    have h2 : ‖latticeLaplacianCLM ℝ e h χ y • u y‖ ≤ A₂ * U := by
      by_cases h0 : latticeLaplacianCLM ℝ e h χ y = 0
      · rw [h0, zero_smul, norm_zero]
        exact mul_nonneg ((abs_nonneg _).trans (hΔχ y)) hU0
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hΔχ y) (hU _ (hΔsupp y h0)) (norm_nonneg _)
          ((abs_nonneg _).trans (hΔχ y))
    have h3 : ‖∑ ν, latticeDerivCLM ℝ e h ν χ (y - e ν) • J ν (y - e ν)‖ ≤
        Fintype.card ι * (A₁ * M) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _ν : ι, A₁ * M := Finset.sum_le_sum fun ν _ ↦ by
            by_cases h0 : latticeDerivCLM ℝ e h ν χ (y - e ν) = 0
            · rw [h0, zero_smul, norm_zero]
              exact mul_nonneg (hA₁ ν y) hM0
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul (hDχ ν _) (hJ ν _ (hsupp ν _ h0).1) (norm_nonneg _) (hA₁ ν y)
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h4 : ‖(s ^ 2)⁻¹ • (χ y • u y)‖ ≤ (s ^ 2)⁻¹ * U := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc _ ≤ ‖(s ^ 2)⁻¹ • (χ y • u y)‖ + ‖χ y • g y‖ +
          ‖latticeLaplacianCLM ℝ e h χ y • u y‖ +
          ‖∑ ν, latticeDerivCLM ℝ e h ν χ (y - e ν) • J ν (y - e ν)‖ :=
        (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (add_le_add h4 (hg y)) h2) h3

omit [Fintype X] in
/-- **rs17 (29.9), one patch**: a solution of `Δ_h u = ∑_ν D_ν^* J_ν + g` where `χ ≠ 0`, with
the bounds of `norm_cutoff_sources_le`, is `α`-Hölder between points where `χ = 1`:
`‖u(x + Σ l) - u(x)‖ ≤ (32/(1-α) s^{1-α} d (M + 2 A₁ U) + 6 s^{2-α} V) (h |l|)^α`,
`V = s⁻² U + G + A₂ U + d A₁ M`, `0 ≤ α < 1`. Only values of `u`, `J`, `g` enter: the cutoff
identity writes `χ u = ∑_ν R_s D_ν^* F_ν + R_s v` (`massiveLaplacian_smul_eq`). -/
theorem norm_apply_add_sum_sub_le_of_cutoff_eq [Finite X] (e : ι → X) {h s α A₁ A₂ U M G : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) (χ : X → ℝ) {u g : X → E}
    {J : ι → X → E} (P : Set X)
    (hu : ∀ y, χ y ≠ 0 → latticeLaplacianCLM E e h u y =
      ∑ ν, latticeDerivCLM E (-e) h ν (J ν) y + g y)
    (hχ : ∀ y, |χ y| ≤ 1) (hDχ : ∀ ν y, |latticeDerivCLM ℝ e h ν χ y| ≤ A₁)
    (hΔχ : ∀ y, |latticeLaplacianCLM ℝ e h χ y| ≤ A₂)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hU : ∀ y ∈ P, ‖u y‖ ≤ U) (hJ : ∀ ν, ∀ y ∈ P, ‖J ν y‖ ≤ M) (hM0 : 0 ≤ M)
    (hg : ∀ y, ‖χ y • g y‖ ≤ G)
    {x : X} {l : List X} (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) (hx : χ x = 1)
    (hx' : χ (x + l.sum) = 1) :
    ‖u (x + l.sum) - u x‖ ≤
      (32 / (1 - α) * s ^ (1 - α) * (Fintype.card ι * (M + 2 * A₁ * U)) +
        6 * s ^ (2 - α) * ((s ^ 2)⁻¹ * U + G + A₂ * U + Fintype.card ι * (A₁ * M))) *
        (h * l.length) ^ α := by
  have := Fintype.ofFinite X
  obtain ⟨hB, -⟩ := isUnit_and_norm_ringInverse_massiveLaplacian_le (E := E) e hh.ne' hs
  have hxP := hP x (by rw [hx]; exact one_ne_zero)
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU x hxP.1)
  obtain ⟨-, hF, hv⟩ := norm_cutoff_sources_le (s := s) e χ P hχ hDχ hΔχ hP hU hU0 hJ hM0 hg
  have hBχ := massiveLaplacian_smul_eq e h s χ hu
  set R := Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
  set F : ι → X → E := fun ν ↦
    χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y) with hFdef
  set v : X → E := fun y ↦ (s ^ 2)⁻¹ • (χ y • u y) + χ y • g y -
    latticeLaplacianCLM ℝ e h χ y • u y +
      ∑ ν, latticeDerivCLM ℝ e h ν χ (y - e ν) • J ν (y - e ν) with hvdef
  have hw : χ • u = ∑ ν, (R * latticeDerivCLM E (-e) h ν) (F ν) + R v := by
    have h1 : χ • u = R (((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h) (χ • u)) := by
      rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hB, one_apply_eq_self]
    rw [h1, hBχ, map_add, map_sum]
    simp only [mul_apply_eq_comp]
    rfl
  have hdiff : u (x + l.sum) - u x =
      ∑ ν, ((R * latticeDerivCLM E (-e) h ν) (F ν) (x + l.sum) -
        (R * latticeDerivCLM E (-e) h ν) (F ν) x) + (R v (x + l.sum) - R v x) := by
    have e1 : u (x + l.sum) = (χ • u) (x + l.sum) := by
      rw [Pi.smul_apply', hx', one_smul]
    have e0 : u x = (χ • u) x := by rw [Pi.smul_apply', hx, one_smul]
    rw [e1, e0, hw, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply,
      Finset.sum_sub_distrib]
    abel
  have hFn : ∀ ν, ‖F ν‖ ≤ M + 2 * A₁ * U := fun ν ↦
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hF ν x))).2 (hF ν)
  have hvn : ‖v‖ ≤ (s ^ 2)⁻¹ * U + G + A₂ * U + Fintype.card ι * (A₁ * M) :=
    (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hv x))).2 hv
  have hq : 0 < 1 - α := by linarith
  have hr : 0 ≤ (h * l.length) ^ α := Real.rpow_nonneg (by positivity) _
  have hc : 0 ≤ 32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α :=
    mul_nonneg (mul_nonneg (div_nonneg (by norm_num) hq.le) (Real.rpow_nonneg hs.le _)) hr
  have hsum : ‖∑ ν, ((R * latticeDerivCLM E (-e) h ν) (F ν) (x + l.sum) -
      (R * latticeDerivCLM E (-e) h ν) (F ν) x)‖ ≤
      ∑ _ν : ι, 32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α * (M + 2 * A₁ * U) :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦
      (norm_ringInverse_mul_latticeDerivCLM_neg_apply_sub_le e hh hs hα0 hα1 ν hl (F ν) x).trans
        (mul_le_mul_of_nonneg_left (hFn ν) hc))
  have hvb := (norm_ringInverse_massiveLaplacian_apply_add_sum_sub_le e hh hs hα0 hα1.le hl v
    x).trans (mul_le_mul_of_nonneg_left hvn (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg hs.le _)) hr))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  rw [hdiff]
  calc _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsum hvb)
    _ = _ := by ring

omit [Fintype X] in
/-- **Local Hölder bound for a link field with bounded curl and vanishing divergence**: let
`B : ι → X → E` be the components of a link field with `‖B_ν‖ ≤ a` and curl components
`‖D_μ B_ν - D_ν B_μ‖ ≤ κ` on a patch `P` containing the support of a cutoff `χ` and its neighbours
(`|χ| ≤ 1`, `|D_μ χ| ≤ A₁`, `|Δ_h χ| ≤ A₂`), and let the divergence `∑_μ D_μ^* B_μ` vanish at `y`
and at `y + e ν` wherever `χ(y) ≠ 0`. Then between points where `χ = 1`,
`‖B_ν(x + Σ l) - B_ν(x)‖ ≤ (32/(1-α) s^{1-α} d (κ + 2 A₁ a) + 6 s^{2-α} V) (h |l|)^α` with
`V = s⁻² a + A₂ a + d A₁ κ`, `0 ≤ α < 1`, `h, s > 0`: the flat Hodge identity
(`latticeLaplacianCLM_apply_eq_sum_latticeDerivCLM_neg_add`) makes `Δ_h B_ν` the divergence of the
curl, and `norm_apply_add_sum_sub_le_of_cutoff_eq` applies with no further source. Only values of
`B` and of its curl enter. -/
theorem norm_apply_add_sum_sub_le_of_curl_le [Finite X] (e : ι → X) {h s α A₁ A₂ a κ : ℝ}
    (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hα1 : α < 1) (χ : X → ℝ) (B : ι → X → E) (ν : ι)
    (P : Set X)
    (hdiv : ∀ y, χ y ≠ 0 → (∑ μ, latticeDerivCLM E (-e) h μ (B μ)) y = 0 ∧
      (∑ μ, latticeDerivCLM E (-e) h μ (B μ)) (y + e ν) = 0)
    (hχ : ∀ y, |χ y| ≤ 1) (hDχ : ∀ μ y, |latticeDerivCLM ℝ e h μ χ y| ≤ A₁)
    (hΔχ : ∀ y, |latticeLaplacianCLM ℝ e h χ y| ≤ A₂)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ μ, y + e μ ∈ P ∧ y + -e μ ∈ P)
    (hB : ∀ y ∈ P, ‖B ν y‖ ≤ a)
    (hcurl : ∀ μ, ∀ y ∈ P,
      ‖(latticeDerivCLM E e h μ (B ν) - latticeDerivCLM E e h ν (B μ)) y‖ ≤ κ) (hκ : 0 ≤ κ)
    {x : X} {l : List X} (hl : ∀ v ∈ l, ∃ μ, v = e μ ∨ v = -e μ) (hx : χ x = 1)
    (hx' : χ (x + l.sum) = 1) :
    ‖B ν (x + l.sum) - B ν x‖ ≤
      (32 / (1 - α) * s ^ (1 - α) * (Fintype.card ι * (κ + 2 * A₁ * a)) +
        6 * s ^ (2 - α) * ((s ^ 2)⁻¹ * a + 0 + A₂ * a + Fintype.card ι * (A₁ * κ))) *
        (h * l.length) ^ α := by
  refine norm_apply_add_sum_sub_le_of_cutoff_eq e hh hs hα0 hα1 χ
    (J := fun μ ↦ latticeDerivCLM E e h μ (B ν) - latticeDerivCLM E e h ν (B μ))
    (g := latticeDerivCLM E e h ν (∑ μ, latticeDerivCLM E (-e) h μ (B μ))) P
    (fun y _ ↦ latticeLaplacianCLM_apply_eq_sum_latticeDerivCLM_neg_add e h B ν y) hχ hDχ hΔχ hP
    hB hcurl hκ (fun y ↦ ?_) hl hx hx'
  by_cases hy : χ y = 0
  · rw [hy, zero_smul, norm_zero]
  · rw [latticeDerivCLM_apply, (hdiv y hy).1, (hdiv y hy).2, sub_zero, smul_zero, smul_zero,
      norm_zero]

omit [Fintype X] [Fintype ι] [CompleteSpace E] in
/-- **The fluxes of the cutoff identity are Hölder** (rs17 §29.4, the product rule applied to
(24.10)): if `D_νχ ≠ 0` only at `y` with `y, y + e ν ∈ P`, `|D_νχ| ≤ A₁`, `D_νχ` is `β`-Hölder
along paths with constant `B₁`, `‖u‖ ≤ U` on `P`, `u` is `β`-Hölder with constant `U'` between
points of `P` and `χ J_ν` with constant `H`, then `F_ν = χ J_ν + D_νχ (u(· + e ν) + u)` is
`β`-Hölder along paths with constant `H + 2 B₁ U + 2 A₁ U'`. -/
theorem norm_cutoff_flux_add_sum_sub_le (e : ι → X) {h β A₁ B₁ U U' H : ℝ} (χ : X → ℝ)
    {u : X → E} {J : ι → X → E} (P : Set X) (hh : 0 ≤ h) (hA₁ : 0 ≤ A₁) (hB₁ : 0 ≤ B₁)
    (hU0 : 0 ≤ U) (hU'0 : 0 ≤ U') (hDχ : ∀ ν y, |latticeDerivCLM ℝ e h ν χ y| ≤ A₁)
    (hDχH : ∀ ν y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      |latticeDerivCLM ℝ e h ν χ (y + l.sum) - latticeDerivCLM ℝ e h ν χ y| ≤
        B₁ * (h * l.length) ^ β)
    (hsupp : ∀ ν y, latticeDerivCLM ℝ e h ν χ y ≠ 0 → y ∈ P ∧ y + e ν ∈ P)
    (hU : ∀ y ∈ P, ‖u y‖ ≤ U)
    (hUH : ∀ y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) → y ∈ P → y + l.sum ∈ P →
      ‖u (y + l.sum) - u y‖ ≤ U' * (h * l.length) ^ β)
    (hJH : ∀ ν y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖χ (y + l.sum) • J ν (y + l.sum) - χ y • J ν y‖ ≤ H * (h * l.length) ^ β)
    (ν : ι) (y : X) (l : List X) (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) :
    ‖(χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) (y + l.sum) -
      (χ • J ν + fun y ↦ latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)) y‖ ≤
      (H + 2 * B₁ * U + 2 * A₁ * U') * (h * l.length) ^ β := by
  have hr : 0 ≤ (h * l.length) ^ β := Real.rpow_nonneg (by positivity) _
  have hda := hDχH ν y l hl
  have hw : ‖latticeDerivCLM ℝ e h ν χ (y + l.sum) • (u (y + l.sum + e ν) + u (y + l.sum)) -
      latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)‖ ≤
      (2 * B₁ * U + 2 * A₁ * U') * (h * l.length) ^ β := by
    by_cases ha : latticeDerivCLM ℝ e h ν χ y = 0 <;>
      by_cases ha' : latticeDerivCLM ℝ e h ν χ (y + l.sum) = 0
    · rw [ha, ha', zero_smul, zero_smul, sub_zero, norm_zero]
      positivity
    · obtain ⟨hP1, hP2⟩ := hsupp ν _ ha'
      rw [ha, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
      rw [ha, sub_zero] at hda
      calc _ ≤ B₁ * (h * l.length) ^ β * (U + U) :=
            mul_le_mul hda ((norm_add_le _ _).trans (add_le_add (hU _ hP2) (hU _ hP1)))
              (norm_nonneg _) (mul_nonneg hB₁ hr)
        _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hA₁ hU'0) hr]
    · obtain ⟨hP1, hP2⟩ := hsupp ν _ ha
      rw [ha', zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
      rw [ha', zero_sub, abs_neg] at hda
      calc _ ≤ B₁ * (h * l.length) ^ β * (U + U) :=
            mul_le_mul hda ((norm_add_le _ _).trans (add_le_add (hU _ hP2) (hU _ hP1)))
              (norm_nonneg _) (mul_nonneg hB₁ hr)
        _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg hA₁ hU'0) hr]
    · obtain ⟨hP1, hP2⟩ := hsupp ν _ ha
      obtain ⟨hP1', hP2'⟩ := hsupp ν _ ha'
      have hsplit : latticeDerivCLM ℝ e h ν χ (y + l.sum) •
            (u (y + l.sum + e ν) + u (y + l.sum)) -
          latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y) =
          (latticeDerivCLM ℝ e h ν χ (y + l.sum) - latticeDerivCLM ℝ e h ν χ y) •
            (u (y + l.sum + e ν) + u (y + l.sum)) +
          latticeDerivCLM ℝ e h ν χ y •
            ((u (y + e ν + l.sum) - u (y + e ν)) + (u (y + l.sum) - u y)) := by
        rw [add_right_comm y (e ν) l.sum]
        simp only [sub_smul, smul_add, smul_sub]
        abel
      have hP2'' : y + e ν + l.sum ∈ P := by rwa [add_right_comm]
      have h1 := hUH (y + e ν) l hl hP2 hP2''
      have h2 := hUH y l hl hP1 hP1'
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc _ ≤ B₁ * (h * l.length) ^ β * (U + U) +
            A₁ * (U' * (h * l.length) ^ β + U' * (h * l.length) ^ β) :=
          add_le_add (mul_le_mul hda ((norm_add_le _ _).trans
            (add_le_add (hU _ hP2') (hU _ hP1'))) (norm_nonneg _) (mul_nonneg hB₁ hr))
            (mul_le_mul (hDχ ν y) ((norm_add_le _ _).trans (add_le_add h1 h2))
              (norm_nonneg _) hA₁)
        _ = _ := by ring
  simp only [Pi.add_apply, Pi.smul_apply']
  rw [add_sub_add_comm]
  calc _ ≤ ‖χ (y + l.sum) • J ν (y + l.sum) - χ y • J ν y‖ +
        ‖latticeDerivCLM ℝ e h ν χ (y + l.sum) • (u (y + l.sum + e ν) + u (y + l.sum)) -
          latticeDerivCLM ℝ e h ν χ y • (u (y + e ν) + u y)‖ := norm_add_le _ _
    _ ≤ H * (h * l.length) ^ β + (2 * B₁ * U + 2 * A₁ * U') * (h * l.length) ^ β :=
        add_le_add (hJH ν y l hl) hw
    _ = _ := by ring

omit [Fintype X] in
/-- **rs17 (29.16), one patch** (the mixed bound with Hölder input): under the hypotheses of
`norm_cutoff_sources_le` for `Δ_h u = ∑_ν D_ν^* J_ν + g`, if `χ J_ν` is `β`-Hölder along paths
with constant `H`, `D_νχ` with `B₁`, and `u` with `U'` between points of `P`, then where `χ = 1`
at `x` and `x + e μ`,
`‖D_μ u(x)‖ ≤ 4/β s^β d (H + 2 B₁ U + 2 A₁ U') + 6 s (s⁻² U + G + A₂ U + d A₁ M)`,
`0 < β ≤ 1`: rs17 (24.11) (`norm_latticeDerivCLM_apply_le_of_cutoff_eq`) with the product rule
for `D_νχ (u(· + e ν) + u)` (`norm_cutoff_flux_add_sum_sub_le`). -/
theorem norm_latticeDerivCLM_apply_le_of_cutoff_holder [Finite X] (e : ι → X)
    {h s β A₁ A₂ B₁ U U' M H G : ℝ} (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (μ : ι) (χ : X → ℝ) {u g : X → E} {J : ι → X → E} (P : Set X)
    (hu : ∀ y, χ y ≠ 0 → latticeLaplacianCLM E e h u y =
      ∑ ν, latticeDerivCLM E (-e) h ν (J ν) y + g y)
    (hχ : ∀ y, |χ y| ≤ 1) (hDχ : ∀ ν y, |latticeDerivCLM ℝ e h ν χ y| ≤ A₁)
    (hΔχ : ∀ y, |latticeLaplacianCLM ℝ e h χ y| ≤ A₂)
    (hDχH : ∀ ν y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      |latticeDerivCLM ℝ e h ν χ (y + l.sum) - latticeDerivCLM ℝ e h ν χ y| ≤
        B₁ * (h * l.length) ^ β)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hU : ∀ y ∈ P, ‖u y‖ ≤ U)
    (hUH : ∀ y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) → y ∈ P → y + l.sum ∈ P →
      ‖u (y + l.sum) - u y‖ ≤ U' * (h * l.length) ^ β)
    (hJ : ∀ ν, ∀ y ∈ P, ‖J ν y‖ ≤ M)
    (hJH : ∀ ν y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖χ (y + l.sum) • J ν (y + l.sum) - χ y • J ν y‖ ≤ H * (h * l.length) ^ β)
    (hg : ∀ y, ‖χ y • g y‖ ≤ G) {x : X} (hx : χ x = 1) (hx' : χ (x + e μ) = 1) :
    ‖latticeDerivCLM E e h μ u x‖ ≤
      4 / β * s ^ β * (Fintype.card ι * (H + 2 * B₁ * U + 2 * A₁ * U')) +
        6 * s * ((s ^ 2)⁻¹ * U + G + A₂ * U + Fintype.card ι * (A₁ * M)) := by
  have hxP := hP x (by rw [hx]; exact one_ne_zero)
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU x hxP.1)
  obtain ⟨hsupp, -, hv⟩ := norm_cutoff_sources_le (s := s) e χ P hχ hDχ hΔχ hP hU hU0 hJ
    ((norm_nonneg _).trans (hJ μ x hxP.1)) hg
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans (hDχ μ x)
  have hlμ : ∀ v ∈ [e μ], ∃ ν, v = e ν ∨ v = -e ν :=
    fun v hv ↦ ⟨μ, Or.inl (List.mem_singleton.1 hv)⟩
  have hhβ : 0 < (h * ([e μ] : List X).length) ^ β := by
    simp only [List.length_singleton, Nat.cast_one, mul_one]
    exact Real.rpow_pos_of_pos hh β
  have hB₁ : 0 ≤ B₁ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hDχH μ x [e μ] hlμ)) hhβ
  have hU'0 : 0 ≤ U' := by
    have hsum : x + ([e μ] : List X).sum ∈ P := by
      simpa only [List.sum_cons, List.sum_nil, add_zero] using (hxP.2 μ).1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      (hUH x [e μ] hlμ hxP.1 hsum)) hhβ
  have hmain := norm_latticeDerivCLM_apply_le_of_cutoff_eq e hh hs hβ0 hβ1 μ χ hu
    (Φ := fun _ ↦ H + 2 * B₁ * U + 2 * A₁ * U')
    (norm_cutoff_flux_add_sum_sub_le e χ P hh.le hA₁ hB₁ hU0 hU'0 hDχ hDχH hsupp hU hUH hJH) hv
    hx hx'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmain
  exact hmain

omit [Fintype X] in
/-- **rs17 (29.17), one patch** (the Hölder line of the mixed bound): under the hypotheses of
`norm_latticeDerivCLM_apply_le_of_cutoff_holder`, with `0 ≤ α < β < 1`, a path `l` of steps
`± e ν` and `χ = 1` at `x`, `x + e μ`, `x + Σ l`, `x + Σ l + e μ`,
`‖D_μ u(x + Σ l) - D_μ u(x)‖ ≤ (8/β + 11/(1-β)) s^{β-α} (h |l|)^α d (H + 2 B₁ U + 2 A₁ U')
  + 32/(1-α) s^{1-α} (h |l|)^α (s⁻² U + G + A₂ U + d A₁ M)`: rs17 (24.12)
(`norm_latticeDerivCLM_apply_add_sum_sub_le_of_cutoff_eq`) with the fluxes of
`norm_cutoff_flux_add_sum_sub_le`. -/
theorem norm_latticeDerivCLM_apply_add_sum_sub_le_of_cutoff_holder [Finite X] (e : ι → X)
    {h s α β A₁ A₂ B₁ U U' M H G : ℝ} (hh : 0 < h) (hs : 0 < s) (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβ1 : β < 1) (μ : ι) (χ : X → ℝ) {u g : X → E} {J : ι → X → E} (P : Set X)
    (hu : ∀ y, χ y ≠ 0 → latticeLaplacianCLM E e h u y =
      ∑ ν, latticeDerivCLM E (-e) h ν (J ν) y + g y)
    (hχ : ∀ y, |χ y| ≤ 1) (hDχ : ∀ ν y, |latticeDerivCLM ℝ e h ν χ y| ≤ A₁)
    (hΔχ : ∀ y, |latticeLaplacianCLM ℝ e h χ y| ≤ A₂)
    (hDχH : ∀ ν y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      |latticeDerivCLM ℝ e h ν χ (y + l.sum) - latticeDerivCLM ℝ e h ν χ y| ≤
        B₁ * (h * l.length) ^ β)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hU : ∀ y ∈ P, ‖u y‖ ≤ U)
    (hUH : ∀ y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) → y ∈ P → y + l.sum ∈ P →
      ‖u (y + l.sum) - u y‖ ≤ U' * (h * l.length) ^ β)
    (hJ : ∀ ν, ∀ y ∈ P, ‖J ν y‖ ≤ M)
    (hJH : ∀ ν y (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖χ (y + l.sum) • J ν (y + l.sum) - χ y • J ν y‖ ≤ H * (h * l.length) ^ β)
    (hg : ∀ y, ‖χ y • g y‖ ≤ G) {x : X} {l : List X} (hl : ∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν)
    (hx : χ x = 1) (hx' : χ (x + e μ) = 1) (hy : χ (x + l.sum) = 1)
    (hy' : χ (x + l.sum + e μ) = 1) :
    ‖latticeDerivCLM E e h μ u (x + l.sum) - latticeDerivCLM E e h μ u x‖ ≤
      (8 / β + 11 / (1 - β)) * s ^ (β - α) * (h * l.length) ^ α *
          (Fintype.card ι * (H + 2 * B₁ * U + 2 * A₁ * U')) +
        32 / (1 - α) * s ^ (1 - α) * (h * l.length) ^ α *
          ((s ^ 2)⁻¹ * U + G + A₂ * U + Fintype.card ι * (A₁ * M)) := by
  have hxP := hP x (by rw [hx]; exact one_ne_zero)
  have hU0 : 0 ≤ U := (norm_nonneg _).trans (hU x hxP.1)
  obtain ⟨hsupp, -, hv⟩ := norm_cutoff_sources_le (s := s) e χ P hχ hDχ hΔχ hP hU hU0 hJ
    ((norm_nonneg _).trans (hJ μ x hxP.1)) hg
  have hA₁ : 0 ≤ A₁ := (abs_nonneg _).trans (hDχ μ x)
  have hlμ : ∀ v ∈ [e μ], ∃ ν, v = e ν ∨ v = -e ν :=
    fun v hv ↦ ⟨μ, Or.inl (List.mem_singleton.1 hv)⟩
  have hhβ : 0 < (h * ([e μ] : List X).length) ^ β := by
    simp only [List.length_singleton, Nat.cast_one, mul_one]
    exact Real.rpow_pos_of_pos hh β
  have hB₁ : 0 ≤ B₁ :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hDχH μ x [e μ] hlμ)) hhβ
  have hU'0 : 0 ≤ U' := by
    have hsum : x + ([e μ] : List X).sum ∈ P := by
      simpa only [List.sum_cons, List.sum_nil, add_zero] using (hxP.2 μ).1
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans
      (hUH x [e μ] hlμ hxP.1 hsum)) hhβ
  have hmain := norm_latticeDerivCLM_apply_add_sum_sub_le_of_cutoff_eq e hh hs hα0 hαβ hβ1 μ χ
    hu (Φ := fun _ ↦ H + 2 * B₁ * U + 2 * A₁ * U')
    (norm_cutoff_flux_add_sum_sub_le e χ P hh.le hA₁ hB₁ hU0 hU'0 hDχ hDχH hsupp hU hUH hJH) hv
    hl hx hx' hy hy'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmain
  exact hmain

omit [Fintype X] [Fintype ι] [CompleteSpace E] in
/-- `D_μ f = -T_{e μ} D_μ^* f`: the forward difference is the translate of minus the backward
one. -/
theorem latticeDerivCLM_apply_eq_neg_neg (e : ι → X) (h : ℝ) (μ : ι) (f : X → E) (y : X) :
    latticeDerivCLM E e h μ f y = -latticeDerivCLM E (-e) h μ f (y + e μ) := by
  simp only [latticeDerivCLM_apply, Pi.neg_apply, add_neg_cancel_right, ← smul_neg, neg_sub]

/-- **The second differences of `R_s` on Hölder inputs** (the scalar core of the `∇∇G` /
`∂^*∂ G` companion of rs17 (24.5); CMP 99a (1.39), CMP 102b (152)): for `h, s > 0`,
`0 < β ≤ 1` and `f` Hölder along paths with constant `F`,
`‖D_κ D_μ R_s f‖_∞ ≤ 4/β s^β F`, uniformly in `h`, the volume, `E` and the dimension. Proof:
`D_κ D_μ R_s f (y) = -(D_κ R_s D_μ^* f)(y + e μ)` (`latticeDerivCLM_apply_eq_neg_neg`, `D_μ` and
the translations commute with `R_s`) and rs17 (24.5)
(`norm_latticeDerivCLM_mul_ringInverse_mul_apply_le`). No bound on bounded inputs alone is
claimed (rs17 §20 exhibits logarithmic growth; not formalised, Divergences E2-ROUTE (d)). -/
theorem norm_latticeDerivCLM_mul_latticeDerivCLM_mul_ringInverse_apply_le (e : ι → X)
    {h s β F : ℝ} (hh : 0 < h) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (κ μ : ι) {f : X → E}
    (hf : ∀ (x : X) (l : List X), (∀ v ∈ l, ∃ ν, v = e ν ∨ v = -e ν) →
      ‖f (x + l.sum) - f x‖ ≤ F * (h * l.length) ^ β) :
    ‖(latticeDerivCLM E e h κ * latticeDerivCLM E e h μ *
      Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) +
        latticeLaplacianCLM E e h)) f‖ ≤ 4 / β * s ^ β * F := by
  set R := Ring.inverse ((s ^ 2)⁻¹ • (1 : (X → E) →L[ℝ] (X → E)) + latticeLaplacianCLM E e h)
  set Dκ := latticeDerivCLM E e h κ
  have hmix := norm_latticeDerivCLM_mul_ringInverse_mul_apply_le e hh hs hβ0 hβ1 κ μ hf
  have hcomm : Commute (latticeDerivCLM E e h μ) R :=
    commute_latticeDerivCLM_ringInverse_massiveLaplacian e h s μ
  have hT : Commute (translateCLM (e μ) : (X → E) →L[ℝ] (X → E)) (Dκ * R) :=
    (commute_translateCLM_latticeDerivCLM (e μ) e h κ).mul_right
      (commute_translateCLM_ringInverse_massiveLaplacian e h s (e μ))
  have hD : latticeDerivCLM E e h μ f =
      -(translateCLM (e μ) : (X → E) →L[ℝ] (X → E)) (latticeDerivCLM E (-e) h μ f) := by
    funext y
    rw [latticeDerivCLM_apply_eq_neg_neg e h μ f y, Pi.neg_apply, translateCLM_apply]
  have hkey : (Dκ * latticeDerivCLM E e h μ * R) f =
      -(translateCLM (e μ) : (X → E) →L[ℝ] (X → E))
        ((Dκ * R * latticeDerivCLM E (-e) h μ) f) := by
    have h1 : (Dκ * latticeDerivCLM E e h μ * R) f = (Dκ * R) (latticeDerivCLM E e h μ f) := by
      rw [mul_assoc, hcomm.eq, ← mul_assoc, mul_apply_eq_comp]
    rw [h1, hD, map_neg]
    congr 1
    change ((Dκ * R * translateCLM (e μ) : (X → E) →L[ℝ] (X → E)) _) =
      ((translateCLM (e μ) * (Dκ * R) : (X → E) →L[ℝ] (X → E)) _)
    rw [hT.eq]
    rfl
  rw [hkey, norm_neg]
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hmix)).2 fun y ↦ ?_
  rw [translateCLM_apply]
  exact (norm_le_pi_norm _ _).trans hmix

end LatticeResolvent

/-- info:
'LatticeResolvent.ringInverse_massiveLaplacian_mul_latticeDeriv_neg_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeResolvent.ringInverse_massiveLaplacian_mul_latticeDeriv_neg_apply

/-- info:
'LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_le

/-- info:
'LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_apply_add_sum_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_apply_add_sum_sub_le

/-- info:
'LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le
