/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.Aliasing
public import GibbsMeasure.Mathlib.Analysis.Fourier.AddCircleMulti.PartialDeriv
public import Mathlib.Algebra.Module.ZLattice.Summable

/-!
# Fourier decay by integration by parts; twisted Riemann sums on the torus

This file owns the Fourier decay of a function on the torus `(ℝ/ℤ)^d` whose `r`-th partial
derivative is holomorphic and bounded in a strip, and the bound on the difference of its Riemann
sums on two shifted grids `(ℤ/N)^ι / N + s`, `+ s'`, uniform in the shifts.

## Main results

* `UnitAddTorus.mFourierCoeff_eq_pow_mul_of_hasDerivAt`: if `g₀, …, g_r` are continuous on the
  torus and lift to `F₀, …, F_r` on `ℝ^d` with `∂_μ F_k = F_{k+1}`, then
  `ĝ_r(c) = (2πi c_μ)^r ĝ₀(c)` (`r` applications of
  `UnitAddTorus.mFourierCoeff_eq_mul_of_hasDerivAt`).
* `UnitAddTorus.norm_mFourierCoeff_le_of_hasDerivAt_of_strip`: if moreover `g_r` extends, in its
  `ν`-th variable, to `1`-periodic functions holomorphic on `|Im z| ≤ κ` with bound `M`, then
  `‖ĝ₀(m)‖ ≤ M (2π|m_ν|)^{-r} e^{-2πκ|m_ν|}` for `m_ν ≠ 0` (the contour shift
  `UnitAddTorus.norm_mFourierCoeff_le_of_strip`).
* `UnitAddTorus.norm_mFourierCoeff_le_of_hasDerivAt_of_strip_sup`: in every direction,
  `‖ĝ₀(m)‖ ≤ M (2π)^{-r} ‖m‖^{-r} e^{-2πκ‖m‖}` for `m ≠ 0` (sup norm).
* `summable_norm_rpow_int`: the lattice `p`-series `∑_{l ∈ ℤ^ι} ‖l‖^{-p}` converges for `p > |ι|`
  (Mathlib's `ZLattice.summable_norm_rpow` on the standard lattice of `ℝ^ι`); hence
  `UnitAddTorus.summable_mFourierCoeff_of_le_rpow`.
* `UnitAddTorus.norm_sum_add_sub_sum_add_le`: if `‖Ĝ(m)‖ ≤ M ‖m‖^{-p} e^{-a‖m‖}` for `m ≠ 0`,
  `p > |ι|`, `a ≥ 0`, then
  `‖∑_k G(k/N + s) - ∑_k G(k/N + s')‖ ≤ 2 S M N^{|ι|-p} e^{-aN}`, `S = ∑_l ‖l‖^{-p}`: by aliasing
  (`UnitAddTorus.sum_add_eq_card_mul_tsum`) both sums are `N^{|ι|} ∑_l Ĝ(N l) e_{N l}(·)`, the
  `l = 0` terms cancel, and `‖Ĝ(N l)‖ ≤ M N^{-p} ‖l‖^{-p} e^{-aN}` for `l ≠ 0`. With the previous
  item at `r = p = 4`, `a = 2πκ`, `|ι| = 3`, this is `2 S₄ M (2π)^{-4} N^{-1} e^{-2πκN}`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, proof of Proposition 4.2, its last step: four integrations by parts and a
  contour shift, then (term-Fourier-sampling) at `θ` and at `0`, subtracted.

Searched (pin `d13f23b7`): `Mathlib/Analysis/Fourier/AddCircle.lean` and
`Mathlib/Analysis/Fourier/AddCircleMulti.lean` (no iterated integration by parts or derivative
decay on the torus); `Mathlib/Analysis/PSeries.lean` (`Real.summable_abs_int_rpow`, one variable);
`summable_one_div_norm_rpow` (`ℤ²` only); `Mathlib/Algebra/Module/ZLattice/Summable.lean`
(lattices in a real space, here transported to `ι → ℤ`); the carrier's
`GibbsMeasure/Mathlib/Analysis/PSeries/Lattice.lean` (the cut-off series `(e ∨ ‖i‖)^{-p}` on
`Fin D → ℤ`) and `GibbsMeasure/Mathlib/Analysis/Fourier/AddCircleMulti/Aliasing.lean` (one Riemann
sum against `Ĝ(0)` under exponential decay, not the difference of two shifts).
-/

@[expose] public section

open Complex Real

/-! ### The lattice `p`-series -/

/-- A nonzero point of `ℤ^ι` has sup norm at least `1`. -/
theorem Int.one_le_norm_pi_of_ne_zero {ι : Type*} [Fintype ι] {l : ι → ℤ} (hl : l ≠ 0) :
    1 ≤ ‖l‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hl
  refine le_trans ?_ (norm_le_pi_norm l i)
  rw [Int.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi

/-- **The lattice `p`-series** `∑_{l ∈ ℤ^ι} ‖l‖^p < ∞` for `p < -|ι|` (sup norm; the `l = 0`
term is `0 ^ p = 0`): `ZLattice.summable_norm_rpow` for the standard lattice of `ℝ^ι`. -/
theorem summable_norm_rpow_int {ι : Type*} [Fintype ι] {p : ℝ}
    (hp : p < -(Fintype.card ι : ℝ)) : Summable fun l : ι → ℤ ↦ ‖l‖ ^ p := by
  set b := Pi.basisFun ℝ ι
  set L := Submodule.span ℤ (Set.range b)
  have hmem : ∀ l : ι → ℤ, (fun i ↦ (l i : ℝ)) ∈ L := fun l ↦
    (b.mem_span_iff_repr_mem ℤ _).2 fun i ↦ ⟨l i, by simp [b]⟩
  set φ : (ι → ℤ) → L := fun l ↦ ⟨fun i ↦ (l i : ℝ), hmem l⟩
  have hφ : Function.Injective φ := fun l l' h ↦ funext fun i ↦ by
    have : (l i : ℝ) = l' i := congrFun (congrArg Subtype.val h) i
    exact_mod_cast this
  have hrank : Module.finrank ℤ L = Fintype.card ι :=
    Module.finrank_eq_card_basis (b.restrictScalars ℤ)
  refine ((ZLattice.summable_norm_rpow L p (by rwa [hrank])).comp_injective hφ).congr fun l ↦ ?_
  change ‖(fun i ↦ (l i : ℝ))‖ ^ p = ‖l‖ ^ p
  rw [norm_intCast_pi]

namespace UnitAddTorus

/-! ### Fourier decay by integration by parts -/

/-- **Iterated integration by parts**: if `g₀, …, g_r` are continuous on the torus and lift to
`F₀, …, F_r` on `ℝ^d` with `∂_μ F_k = F_{k+1}`, then `ĝ_r(c) = (2πi c_μ)^r ĝ₀(c)`. -/
theorem mFourierCoeff_eq_pow_mul_of_hasDerivAt {d : Type*} [Fintype d] [DecidableEq d] (μ : d)
    {r : ℕ} {F : ℕ → (d → ℝ) → ℂ} {g : ℕ → UnitAddTorus d → ℂ}
    (hg : ∀ k ≤ r, Continuous (g k))
    (hgF : ∀ k ≤ r, ∀ y, g k (fun i ↦ (y i : UnitAddCircle)) = F k y)
    (hF : ∀ k < r, ∀ y,
      HasDerivAt (fun t : ℝ ↦ F k (Function.update y μ t)) (F (k + 1) y) (y μ))
    (c : d → ℤ) :
    mFourierCoeff (g r) c = (2 * π * I * c μ) ^ r * mFourierCoeff (g 0) c := by
  suffices h : ∀ k ≤ r, mFourierCoeff (g k) c = (2 * π * I * c μ) ^ k * mFourierCoeff (g 0) c from
    h r le_rfl
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [mFourierCoeff_eq_mul_of_hasDerivAt μ (hg k (by omega)) (hg (k + 1) hk) (hgF k (by omega))
      (hgF (k + 1) hk) (hF k hk) c, ih (by omega), pow_succ]
    ring

/-- **Fourier decay from a holomorphic `r`-th derivative**: if `g₀, …, g_r` are continuous on the
torus `(ℝ/ℤ)^{n+1}` and lift to `F₀, …, F_r` with `∂_ν F_k = F_{k+1}`, and `g_r` extends, in its
`ν`-th variable, to `1`-periodic functions holomorphic on `|Im z| ≤ κ` with bound `M`, then
`‖ĝ₀(m)‖ ≤ M (2π|m_ν|)^{-r} e^{-2πκ|m_ν|}` for `m_ν ≠ 0`: `r` integrations by parts
(`UnitAddTorus.mFourierCoeff_eq_pow_mul_of_hasDerivAt`) and a contour shift
(`UnitAddTorus.norm_mFourierCoeff_le_of_strip`). -/
theorem norm_mFourierCoeff_le_of_hasDerivAt_of_strip {n r : ℕ} (ν : Fin (n + 1)) {κ M : ℝ}
    (hκ : 0 ≤ κ) {F : ℕ → (Fin (n + 1) → ℝ) → ℂ} {g : ℕ → UnitAddTorus (Fin (n + 1)) → ℂ}
    (hg : ∀ k ≤ r, Continuous (g k))
    (hgF : ∀ k ≤ r, ∀ y, g k (fun i ↦ (y i : UnitAddCircle)) = F k y)
    (hF : ∀ k < r, ∀ y,
      HasDerivAt (fun t : ℝ ↦ F k (Function.update y ν t)) (F (k + 1) y) (y ν))
    {H : (Fin n → ℝ) → ℂ → ℂ}
    (hH : ∀ (y : Fin n → ℝ) (x : ℝ),
      g r (Fin.insertNth ν (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = H y x)
    (hper : ∀ y z, H y (z + 1) = H y z) (hd : ∀ y, DifferentiableOn ℂ (H y) {z | |z.im| ≤ κ})
    (hM : ∀ y z, |z.im| ≤ κ → ‖H y z‖ ≤ M) {m : Fin (n + 1) → ℤ} (hm : m ν ≠ 0) :
    ‖mFourierCoeff (g 0) m‖ ≤
      M / (2 * π * |(m ν : ℝ)|) ^ r * rexp (-(2 * π * κ * |(m ν : ℝ)|)) := by
  have hs := norm_mFourierCoeff_le_of_strip (hg r le_rfl) ν hκ hH hper hd hM m
  rw [mFourierCoeff_eq_pow_mul_of_hasDerivAt ν hg hgF hF m, norm_mul, norm_pow] at hs
  have hc : ‖2 * π * I * (m ν : ℂ)‖ = 2 * π * |(m ν : ℝ)| := by
    simp [abs_of_pos pi_pos]
  rw [hc] at hs
  have hpos : 0 < (2 * π * |(m ν : ℝ)|) ^ r := by
    have : (0 : ℝ) < |(m ν : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
    positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  exact hs

/-- **Fourier decay from holomorphic `r`-th derivatives in every variable**: if the hypotheses
of `UnitAddTorus.norm_mFourierCoeff_le_of_hasDerivAt_of_strip` hold in every direction `ν` (for
families `g ν k` with `g ν 0 = f`), then `‖f̂(m)‖ ≤ M (2π)^{-r} ‖m‖^{-r} e^{-2πκ‖m‖}` for `m ≠ 0`
(sup norm): choose `ν` with `|m_ν| = ‖m‖`. -/
theorem norm_mFourierCoeff_le_of_hasDerivAt_of_strip_sup {n r : ℕ} {κ M : ℝ} (hκ : 0 ≤ κ)
    {f : UnitAddTorus (Fin (n + 1)) → ℂ} {F : Fin (n + 1) → ℕ → (Fin (n + 1) → ℝ) → ℂ}
    {g : Fin (n + 1) → ℕ → UnitAddTorus (Fin (n + 1)) → ℂ} (hf : ∀ ν, g ν 0 = f)
    (hg : ∀ ν, ∀ k ≤ r, Continuous (g ν k))
    (hgF : ∀ ν, ∀ k ≤ r, ∀ y, g ν k (fun i ↦ (y i : UnitAddCircle)) = F ν k y)
    (hF : ∀ ν, ∀ k < r, ∀ y,
      HasDerivAt (fun t : ℝ ↦ F ν k (Function.update y ν t)) (F ν (k + 1) y) (y ν))
    {H : Fin (n + 1) → (Fin n → ℝ) → ℂ → ℂ}
    (hH : ∀ ν (y : Fin n → ℝ) (x : ℝ),
      g ν r (Fin.insertNth ν (x : UnitAddCircle) fun j ↦ (y j : UnitAddCircle)) = H ν y x)
    (hper : ∀ ν y z, H ν y (z + 1) = H ν y z)
    (hd : ∀ ν y, DifferentiableOn ℂ (H ν y) {z | |z.im| ≤ κ})
    (hM : ∀ ν y z, |z.im| ≤ κ → ‖H ν y z‖ ≤ M) {m : Fin (n + 1) → ℤ} (hm : m ≠ 0) :
    ‖mFourierCoeff f m‖ ≤ M / (2 * π) ^ r * ‖m‖ ^ (-(r : ℝ)) * rexp (-(2 * π * κ * ‖m‖)) := by
  obtain ⟨ν, hν⟩ : ∃ ν, ‖m‖ = |(m ν : ℝ)| := by
    obtain ⟨ν, -, hν⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |(m i : ℝ)|)
      Finset.univ_nonempty
    refine ⟨ν, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) ?_⟩
    · rw [Int.norm_eq_abs]
      exact hν i (Finset.mem_univ i)
    · have := norm_le_pi_norm m ν
      rwa [Int.norm_eq_abs] at this
  have hmν : m ν ≠ 0 := fun h ↦ by
    have := Int.one_le_norm_pi_of_ne_zero hm
    rw [hν, h, Int.cast_zero, abs_zero] at this
    linarith
  have h := norm_mFourierCoeff_le_of_hasDerivAt_of_strip ν hκ (hg ν) (hgF ν) (hF ν) (hH ν)
    (hper ν) (hd ν) (hM ν) hmν
  rw [hf ν, ← hν] at h
  refine h.trans_eq ?_
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, mul_pow]
  ring

/-! ### Twisted Riemann sums -/

variable {ι : Type*} [Fintype ι]

/-- If `‖f̂(m)‖ ≤ M ‖m‖^{-p}` for `m ≠ 0` and `p > |ι|`, then `f̂` is summable. -/
theorem summable_mFourierCoeff_of_le_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : UnitAddTorus ι → E} {M p : ℝ} (hp : (Fintype.card ι : ℝ) < p)
    (hf : ∀ m, m ≠ 0 → ‖mFourierCoeff f m‖ ≤ M * ‖m‖ ^ (-p)) :
    Summable (mFourierCoeff f) := by
  refine Summable.of_norm_bounded_eventually
    ((summable_norm_rpow_int (ι := ι) (p := -p) (by linarith)).mul_left M) ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with m hm
  exact hf m hm

variable [DecidableEq ι] {N : ℕ} [NeZero N]

/-- **The twist difference of shifted Riemann sums**: if `‖Ĝ(m)‖ ≤ M ‖m‖^{-p} e^{-a‖m‖}` for
`m ≠ 0` (sup norm), with `p > |ι|` and `a ≥ 0`, then for all shifts `s`, `s'`,
`‖∑_k G(k/N + s) - ∑_k G(k/N + s')‖ ≤ 2 S M N^{|ι| - p} e^{-aN}`, `S = ∑_{l ∈ ℤ^ι} ‖l‖^{-p}`
(the `l = 0` term is `0 ^ (-p) = 0`; summable by `summable_norm_rpow_int`). By aliasing
(`UnitAddTorus.sum_add_eq_card_mul_tsum`) both sums are `N^{|ι|} ∑_l Ĝ(N l) e_{N l}(·)`; the
`l = 0` terms cancel, and `‖Ĝ(N l)‖ ≤ M N^{-p} ‖l‖^{-p} e^{-aN}` for `l ≠ 0`. -/
theorem norm_sum_add_sub_sum_add_le (G : C(UnitAddTorus ι, ℂ)) {a M p : ℝ} (ha : 0 ≤ a)
    (hp : (Fintype.card ι : ℝ) < p)
    (hG : ∀ m, m ≠ 0 → ‖mFourierCoeff G m‖ ≤ M * ‖m‖ ^ (-p) * rexp (-(a * ‖m‖)))
    (s s' : UnitAddTorus ι) :
    ‖∑ k : ι → ZMod N, G (ZMod.toUnitAddTorus k + s) -
        ∑ k : ι → ZMod N, G (ZMod.toUnitAddTorus k + s')‖ ≤
      2 * (∑' l : ι → ℤ, ‖l‖ ^ (-p)) * M * (N : ℝ) ^ ((Fintype.card ι : ℝ) - p) *
        rexp (-(a * N)) := by
  have hp0 : 0 < p := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  have hGs : Summable (mFourierCoeff G) := summable_mFourierCoeff_of_le_rpow (M := |M|) hp
    fun m hm ↦ (hG m hm).trans <| by
      have h1 : rexp (-(a * ‖m‖)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have := mul_nonneg ha (norm_nonneg m)
        linarith)
      have h2 : 0 ≤ ‖m‖ ^ (-p) := by positivity
      calc M * ‖m‖ ^ (-p) * rexp (-(a * ‖m‖)) ≤ |M| * ‖m‖ ^ (-p) * rexp (-(a * ‖m‖)) := by
            gcongr
            exact le_abs_self M
        _ ≤ |M| * ‖m‖ ^ (-p) * 1 := by gcongr
        _ = |M| * ‖m‖ ^ (-p) := mul_one _
  have h1 := hasSum_mFourierCoeff_mul_add (N := N) G hGs 0 s
  have h2 := hasSum_mFourierCoeff_mul_add (N := N) G hGs 0 s'
  simp only [neg_zero, mFourier_zero, ContinuousMap.one_apply, one_mul, zero_add] at h1 h2
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hcard : ‖(Fintype.card (ι → ZMod N) : ℂ)‖ = (N : ℝ) ^ Fintype.card ι := by
    rw [Complex.norm_natCast, Fintype.card_fun, ZMod.card, Nat.cast_pow]
  set B : ℝ := 2 * M * (N : ℝ) ^ ((Fintype.card ι : ℝ) - p) * rexp (-(a * N)) with hB
  have hsum := (summable_norm_rpow_int (ι := ι) (p := -p) (by linarith)).hasSum.mul_left B
  refine ((h1.sub h2).norm_le_of_bounded hsum fun l ↦ ?_).trans_eq (by rw [hB]; ring)
  rw [← mul_sub, ← mul_sub, norm_mul, norm_mul, hcard]
  rcases eq_or_ne l 0 with rfl | hl
  · simp [mFourier_zero, Real.zero_rpow (by linarith : -p ≠ 0)]
  have hl1 := Int.one_le_norm_pi_of_ne_zero hl
  have hNl : (N : ℤ) • l ≠ 0 := smul_ne_zero (Int.natCast_ne_zero.2 (NeZero.ne N)) hl
  have hnorm : ‖(N : ℤ) • l‖ = N * ‖l‖ := by rw [norm_smul, Int.norm_natCast]
  have hb := hG _ hNl
  rw [hnorm, Real.mul_rpow hN.le (norm_nonneg _)] at hb
  have hM : 0 ≤ M := by
    have hpos : 0 < (N : ℝ) ^ (-p) * ‖l‖ ^ (-p) * rexp (-(a * (N * ‖l‖))) := by
      have : 0 < ‖l‖ := by linarith
      positivity
    refine (mul_nonneg_iff_of_pos_right hpos).1 ?_
    rw [← mul_assoc]
    exact (norm_nonneg _).trans hb
  have hexp : rexp (-(a * (N * ‖l‖))) ≤ rexp (-(a * N)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff]
    calc a * N = a * N * 1 := (mul_one _).symm
      _ ≤ a * N * ‖l‖ := mul_le_mul_of_nonneg_left hl1 (mul_nonneg ha hN.le)
      _ = a * (N * ‖l‖) := mul_assoc _ _ _
  have hĜ : ‖mFourierCoeff G ((N : ℤ) • l)‖ ≤
      M * ((N : ℝ) ^ (-p) * ‖l‖ ^ (-p)) * rexp (-(a * N)) :=
    hb.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hdiff : ‖mFourier ((N : ℤ) • l) s - mFourier ((N : ℤ) • l) s'‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mFourier_apply, norm_mFourier_apply]
    norm_num
  have hNp : (N : ℝ) ^ Fintype.card ι * (N : ℝ) ^ (-p) =
      (N : ℝ) ^ ((Fintype.card ι : ℝ) - p) := by
    rw [Real.rpow_sub hN, Real.rpow_natCast, Real.rpow_neg hN.le, div_eq_mul_inv]
  calc (N : ℝ) ^ Fintype.card ι * (‖mFourierCoeff G ((N : ℤ) • l)‖ *
        ‖mFourier ((N : ℤ) • l) s - mFourier ((N : ℤ) • l) s'‖)
      ≤ (N : ℝ) ^ Fintype.card ι *
          ((M * ((N : ℝ) ^ (-p) * ‖l‖ ^ (-p)) * rexp (-(a * N))) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hĜ hdiff (norm_nonneg _)
          (mul_nonneg (mul_nonneg hM (by positivity)) (by positivity))) (by positivity)
    _ = B * ‖l‖ ^ (-p) := by rw [hB, ← hNp]; ring

end UnitAddTorus
