/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.LatticeGauge.Abelian.CoveringCutoff

/-!
# Global representatives on a small polymer

RNM1 Proposition 5.1 ([RN1, prop:rg-small-polymer-representatives]) on the fine torus
`(ℤ/nN)^ι` at scale `n`, for the scaled fields `𝒜_L, 𝒞_L` of [RN1, eq:rg-connection-scaling].

* `offsetBox`, `offsetBox_subset_torusBlockBall`, `IsLocallyGaugeRegular.exists_offsetBox`: the
  enlarged cubes of the gauge domain contain boxes of offsets, so a field of the domain has a
  local real representative on the box of offsets of radius `ρ` around every site.
* The slope bound ([RN1, eq:rg-linear-slope-bound], `norm_linearSlope_le`): the slopes of the
  linear part are at most `s = 2 min(b₂, d (ℓ/3 + 1) b₃)`, the second from the mean-zero global
  curl and first differences (`physCurl`, `norm_le_of_sum_eq_zero`).
* The construction ([RN1, eq:rg-global-representative-construction], `globalCoverField`): the
  remainders cut off at radius `r`, the linear part at radius `r'`, pushed to the torus; its
  bounds (`isCoverRegular_globalCoverField`), the external field
  (`isDifferenceBounded_coverPush_cutoffField`), and the gauge identity on the box of radius
  `n r - 1` (`globalRepresentative_identity`, [RN1, eq:rg-small-polymer-gauge-identity]).
  `exists_globalRepresentative` is the statement with the bounds of the construction.
* The numerics of [RN1] in three dimensions (`rn1_global_bounds`, `rn1_ext_bounds`, `rn1_radii`,
  `rn1_disk`, `rn1_leg₁`, `rn1_leg₃`), with `r = 2 L M`, `r' = min(e^{-ε}, ℓ/5)`.
* The construction of RNM1 Proposition 5.1 at the fine scale (`exists_smallPolymerRepresentative`,
  from the scaled thresholds and local real representatives on boxes around a centre): the
  bounds `64, 137, 1382 × L^{-15/8+3ε/2} θᵢ` for `𝒜^b`, `L^{-7/4} dᵢ / 2` for `𝒞^b`, the constant
  bounds, the analytic disk `|t| ≤ 3/2 · L^{7/4}`, and `𝒞^b = 𝒦₂ = 0` when `𝒞_L = 0`. The
  proposition at its hypotheses (`(𝒜, 𝒞) ∈ R̃_{k+1} × 𝔛_{k+1}`, `X` small) is
  `exists_smallPolymerRepresentative_of_mem_connectionDomain` (ScaledDomain).
* **The interface of Proposition 5.2** (`exists_smallPolymerRepresentative_premises`): from
  `𝒜_L` in the gauge domain with the `M`-cubes enlarged by `R₀ ≥ 4 L M + 7` blocks (the scaled
  coarse cubes `□†` of `R̃_{k+1}`, `IsLocallyGaugeRegular.scaled`) and `𝒞_L ∈ 𝔛_k` with the scaled
  thresholds, the premises
  of `norm_repr_le_of_mem_activitySpace`: `(𝒜_L, 𝒞_L) ∈ R̃_k × 𝔛_k`, `𝒜^b ∈ R̃_k`, `𝒞^b ∈ 𝔛_k`
  with the room for the constants, the leg bounds, and the gauge identities near `X`.

The norms are those of `IsLocallyRegular` (NLM1's and RN1's sup-distance `‖·‖₃`; the cutoff
estimate carries RN1's factor `4 d = 12`); the external global bounds
are half of those of [RN1] and the disk is larger, which leaves room for the constants of
Proposition 5.2. The geometric input of the polymer (the bonds read near `X` within
`|· - c|_∞ + 1 ≤ 2 n L M`, the leg sites within `ℓ¹` distance `9 n L M`, [RN1, App. B]) is a
hypothesis of the interface theorem.

The passage from the level-`k+1` domain to the scaled fields ([RN1, eq:rg-scaled-domain-inclusion])
is `IsLocallyGaugeRegular.scaled` and `Extraction.scaled_mem_of_mem_connectionDomain`
(ScaledDomain); the polymer geometry of [RN1, App. B] placing `near X` and `legs X` in the boxes
above is `exists_centre_near_legs` and `exists_centre_hgeom` (SmallPolymerGeometry).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §4 (eq:rg-scaled-field-thresholds, eq:rg-scaled-external-thresholds) and Proposition 5.1
  (`prop:rg-small-polymer-representatives`) with its proof.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {M : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Boxes of offsets on the torus -/

section OffsetBox

variable {m : ℕ}

/-- **The box of offsets** `|y - y₀|_∞ ≤ ρ` around a site `y₀` of the torus, read in the offsets
`torusOffset y₀`. -/
def offsetBox (y₀ : ι → ZMod m) (ρ : ℝ) : Set (ι → ZMod m) :=
  {y | torusOffset y₀ y ∈ coverBox ρ}

omit [Fintype ι] [LinearOrder ι] in
theorem coverSite_mem_offsetBox [NeZero m] (c : ι → ZMod m) {ρ ρ' : ℝ} (hρ' : 2 * ρ' < m)
    (hρ : ρ' ≤ ρ) {x : ι → ℤ} (hx : x ∈ coverBox ρ') : coverSite c x ∈ offsetBox c ρ := by
  change torusOffset c (coverSite c x) ∈ coverBox ρ
  rw [torusOffset_coverSite_of_mem c hρ' hx]
  exact coverBox_mono hρ hx

omit [Fintype ι] [LinearOrder ι] in
theorem add_intCast_mem_offsetBox [NeZero m] (y : ι → ZMod m) {ρ ρ' : ℝ} (hρ' : 2 * ρ' < m)
    (hρ : ρ' ≤ ρ) {s : ι → ℤ} (hs : s ∈ coverBox ρ') :
    (y + fun σ ↦ (s σ : ZMod m)) ∈ offsetBox y ρ :=
  coverSite_mem_offsetBox y hρ' hρ hs

end OffsetBox

/-! ### Boxes of offsets inside balls of blocks -/

section BlockBall

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
/-- **The block index of a displaced site**: in the coordinate `σ`, the block of `y + s` differs
from that of `y` by `⌊(y_σ + s_σ) / n⌋ - ⌊y_σ / n⌋`, `y_σ ∈ [0, n N)` its representative. -/
theorem torusBlockIndex_add_intCast_sub (y : ι → ZMod (n * N)) (s : ι → ℤ) (σ : ι) :
    torusBlockIndex n N (y + fun τ ↦ (s τ : ZMod (n * N))) σ - torusBlockIndex n N y σ =
      ((((y σ).val : ℤ) + s σ) / n - ((y σ).val : ℤ) / n : ℤ) := by
  set a : ℤ := ((y σ).val : ℤ) with ha
  set b : ℤ := ((y σ + (s σ : ZMod (n * N))).val : ℤ) with hb
  have hdvd : ((n * N : ℕ) : ℤ) ∣ b - (a + s σ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [hb, ha, Int.cast_sub, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val,
      sub_self]
  obtain ⟨k, hk⟩ := hdvd
  have hb' : b = (a + s σ) + n * (N * k) := by push_cast at hk; linear_combination hk
  have hn0 : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hdiv : b / n = (a + s σ) / n + N * k := by rw [hb', Int.add_mul_ediv_left _ _ hn0]
  have e1 : (((y σ + (s σ : ZMod (n * N))).val / n : ℕ) : ZMod N) = ((b / n : ℤ) : ZMod N) := by
    rw [hb, ← Int.natCast_ediv, Int.cast_natCast]
  have e2 : (((y σ).val / n : ℕ) : ZMod N) = ((a / n : ℤ) : ZMod N) := by
    rw [ha, ← Int.natCast_ediv, Int.cast_natCast]
  simp only [torusBlockIndex, Pi.add_apply]
  rw [e1, e2, hdiv]
  push_cast
  rw [ZMod.natCast_self]
  ring

/-- **The block displacement is bounded**: `|⌊(a + s) / n⌋ - ⌊a / n⌋| < |s| / n + 1`. -/
theorem abs_ediv_add_sub_ediv_lt (a s : ℤ) {n : ℕ} (hn : 0 < n) :
    |((((a + s) / n - a / n : ℤ)) : ℝ)| < |(s : ℝ)| / n + 1 := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := Int.mul_ediv_self_le (x := a + s) hnZ.ne'
  have h2 := Int.lt_mul_ediv_self_add (x := a + s) hnZ
  have h3 := Int.mul_ediv_self_le (x := a) hnZ.ne'
  have h4 := Int.lt_mul_ediv_self_add (x := a) hnZ
  set j := (a + s) / n - a / n with hj
  have hj1 : (n : ℤ) * j < s + n := by
    have : (n : ℤ) * j = n * ((a + s) / n) - n * (a / n) := by rw [hj]; ring
    linarith
  have hj2 : s - n < (n : ℤ) * j := by
    have : (n : ℤ) * j = n * ((a + s) / n) - n * (a / n) := by rw [hj]; ring
    linarith
  have hjR1 : (n : ℝ) * j < s + n := by exact_mod_cast hj1
  have hjR2 : (s : ℝ) - n < n * j := by exact_mod_cast hj2
  have h5 : |(n : ℝ) * j - s| < n := by rw [abs_sub_lt_iff]; constructor <;> linarith
  have h6 : (n : ℝ) * |(j : ℝ)| < n + |(s : ℝ)| := by
    have := abs_sub_abs_le_abs_sub ((n : ℝ) * j) s
    rw [abs_mul, abs_of_pos hnR] at this
    linarith
  rw [div_add_one hnR.ne', lt_div_iff₀ hnR]
  linarith

omit [LinearOrder ι] in
/-- **A box of offsets lies in a ball of blocks**: the sites within `|· - y₀|_∞ ≤ ρ` have their
blocks within sup distance `ρ / n + 1` of the block of `y₀`, when `0 ≤ ρ` and
`2 (ρ / n + 1) ≤ N`. -/
theorem offsetBox_subset_torusBlockBall {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρN : 2 * (ρ / n + 1) ≤ N)
    (y₀ : ι → ZMod (n * N)) :
    offsetBox y₀ ρ ⊆ torusBlockBall n N (torusBlockIndex n N y₀) (ρ / n + 1) := by
  intro y hy
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set s := torusOffset y₀ y
  have hy' : y = y₀ + fun τ ↦ (s τ : ZMod (n * N)) := (coverSite_torusOffset y₀ y).symm
  change ‖fun σ ↦ (torusBlockIndex n N y σ - torusBlockIndex n N y₀ σ).valMinAbs‖ ≤ ρ / n + 1
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ ↦ ?_
  rw [hy', torusBlockIndex_add_intCast_sub, Int.norm_eq_abs]
  have hlt := abs_ediv_add_sub_ediv_lt ((y₀ σ).val : ℤ) (s σ) (NeZero.pos n)
  have hsσ : |(s σ : ℝ)| / n ≤ ρ / n := div_le_div_of_nonneg_right (hy σ) hnR.le
  set j := (((y₀ σ).val : ℤ) + s σ) / n - ((y₀ σ).val : ℤ) / n
  have hj : ((j : ZMod N)).valMinAbs = j := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    have hjR : |(j : ℝ)| < ρ / n + 1 := by linarith
    have h2 : 2 * |(j : ℝ)| < N := by linarith
    have h3 := abs_lt.1 (show |(j : ℝ)| < (N : ℝ) / 2 by linarith)
    constructor
    · have : (-(N : ℝ)) < j * 2 := by linarith [h3.1]
      exact_mod_cast this
    · have : (j : ℝ) * 2 ≤ N := by linarith [h3.2]
      exact_mod_cast this
  rw [hj]
  linarith

/-- **The gauge domain gives local real representatives on boxes of offsets**: if `B` lies in
the gauge domain with the `M`-cubes enlarged by `R ≥ ρ / n + 1` blocks, `0 ≤ ρ`,
`2 (ρ / n + 1) ≤ N`, then
`B = B₀ + B₁` with `B₀` real, `B₁` regular on the torus, and `B₀ - ∇ν` regular on the box of
offsets of radius `ρ` around every site, for some real `ν`. -/
theorem IsLocallyGaugeRegular.exists_offsetBox {R θ t₁ t₂ t₃ ρ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B)
    (hM : 0 < M) (hρ0 : 0 ≤ ρ) (hρR : ρ / n + 1 ≤ R) (hρN : 2 * (ρ / n + 1) ≤ N) :
    ∃ B₀ B₁ : LatticeLink (ι → ZMod (n * N)) ι → ℂ, B = B₀ + B₁ ∧ (∀ l, (B₀ l).im = 0) ∧
      IsLocallyRegular n Set.univ θ t₁ t₂ t₃ B₁ ∧
      ∀ y₀, ∃ ν : (ι → ZMod (n * N)) → ℝ, IsLocallyRegular n (offsetBox y₀ ρ) θ t₁ t₂ t₃
        fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ) := by
  obtain ⟨B₀, B₁, hB, hre, h₁, h₀⟩ := h
  refine ⟨B₀, B₁, hB, hre, h₁, fun y₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ (torusBlockIndex n N y₀)
  refine ⟨ν, hν.mono (fun y hy ↦ ?_) le_rfl le_rfl le_rfl⟩
  exact torusBlockBall_subset_enlargedCube hM _
    ((offsetBox_subset_torusBlockBall hρ0 hρN y₀ hy).trans hρR)

omit [NeZero n] [NeZero N] in
/-- **The gauge domain is monotone in its bounds.** -/
theorem IsLocallyGaugeRegular.mono_bounds {R θ t₁ t₂ t₃ t₁' t₂' t₃' : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B)
    (h₁ : t₁ ≤ t₁') (h₂ : t₂ ≤ t₂') (h₃ : t₃ ≤ t₃') :
    IsLocallyGaugeRegular n N M R θ t₁' t₂' t₃' B := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  exact ⟨B₀, B₁, hB, hre, hB₁.mono subset_rfl h₁ h₂ h₃,
    fun z₀ ↦ (h₀ z₀).imp fun ν hν ↦ hν.mono subset_rfl h₁ h₂ h₃⟩

omit [NeZero n] [NeZero N] in
/-- **A globally regular field lies in the gauge domain**, with the zero real part. -/
theorem isLocallyGaugeRegular_of_isLocallyRegular {R θ t₁ t₂ t₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyRegular n Set.univ θ t₁ t₂ t₃ B)
    (h₁ : 0 ≤ t₁) (h₂ : 0 ≤ t₂) (h₃ : 0 ≤ t₃) : IsLocallyGaugeRegular n N M R θ t₁ t₂ t₃ B := by
  refine ⟨0, B, (zero_add B).symm, fun l ↦ by simp, h, fun z₀ ↦ ⟨0, ?_⟩⟩
  have h0 : (fun l ↦ (0 : LatticeLink (ι → ZMod (n * N)) ι → ℂ) l -
      ((gradient (Pi.single · 1) (0 : (ι → ZMod (n * N)) → ℝ) l : ℝ) : ℂ)) = 0 := by
    funext l
    simp
  rw [h0]
  exact isLocallyRegular_zero h₁ h₂ h₃

end BlockBall

/-! ### The construction -/

section Construction

variable {m : ℕ}

/-- **The pulled-back local real representative** `a'₀ = A₀ - ∇ν` around `c`, as a real field of
the covering lattice. -/
noncomputable def repReal (A₀ : LatticeLink (ι → ZMod m) ι → ℂ) (ν : (ι → ZMod m) → ℝ)
    (c : ι → ZMod m) : (ι → ℤ) → ι → ℝ :=
  fun x μ ↦ (A₀ ⟨coverSite c x, μ⟩).re - gradient (Pi.single · 1) ν ⟨coverSite c x, μ⟩

omit [Fintype ι] in
theorem coverLift_sub_gradient {A₀ : LatticeLink (ι → ZMod m) ι → ℂ}
    (hA₀ : ∀ l, (A₀ l).im = 0) (ν : (ι → ZMod m) → ℝ) (c : ι → ZMod m) :
    coverLift c (fun l ↦ A₀ l - (gradient (Pi.single · 1) ν l : ℂ)) =
      fun x μ ↦ (repReal A₀ ν c x μ : ℂ) := by
  funext x μ
  simp only [coverLift, repReal, Complex.ofReal_sub]
  congr 1
  exact Complex.ext (by simp) (by simp [hA₀])

/-- **The global field on the covering lattice**
([RN1, eq:rg-global-representative-construction]):
`cut_{n r}(rem[a'₀] + rem[a₁]) + cut_{n r'} P`. -/
noncomputable def globalCoverField (n : ℕ) (r r' : ℝ) (a : (ι → ℤ) → ι → ℝ)
    (b : (ι → ℤ) → ι → ℂ) : (ι → ℤ) → ι → ℂ :=
  cutoffField (n * r) (coverRem (fun x μ ↦ (a x μ : ℂ)) + coverRem b) +
    cutoffField (n * r') (linearPart a b)

/-- **The slopes of the linear part** `½ (W⁰_{νμ} - W⁰_{μν}) + W¹_{νμ}`. -/
noncomputable def linearSlope (a : (ι → ℤ) → ι → ℝ) (b : (ι → ℤ) → ι → ℂ) (ν μ : ι) : ℂ :=
  (((realSlope a ν μ - realSlope a μ ν) / 2 : ℝ) : ℂ) + coverSlope b ν μ

theorem linearPart_eq_linField (a : (ι → ℤ) → ι → ℝ) (b : (ι → ℤ) → ι → ℂ) :
    linearPart a b = linField (linearSlope a b) := rfl

end Construction

/-! ### The slope bound -/

section Slope

variable {n N : ℕ} [NeZero n] [NeZero N] {θ b₁ b₂ b₃ : ℝ}

omit [Fintype ι] [NeZero n] [NeZero N] in
/-- The curl of a gradient vanishes, in first differences. -/
theorem gradient_curl (ν : (ι → ZMod (n * N)) → ℝ) (y : ι → ZMod (n * N)) (α μ : ι) :
    (gradient (Pi.single · 1) ν ⟨y + Pi.single α 1, μ⟩ - gradient (Pi.single · 1) ν ⟨y, μ⟩) -
      (gradient (Pi.single · 1) ν ⟨y + Pi.single μ 1, α⟩ -
        gradient (Pi.single · 1) ν ⟨y, α⟩) = 0 := by
  simp only [gradient_apply, LatticeLink.target]
  rw [add_right_comm y (Pi.single α 1) (Pi.single μ 1)]
  ring

/-- **The curl of `A` in physical units**,
`n² ((A(y + e_α, μ) - A(y, μ)) - (A(y + e_μ, α) - A(y, α)))`. -/
noncomputable def physCurl (A : LatticeLink (ι → ZMod (n * N)) ι → ℂ) (α μ : ι)
    (y : ι → ZMod (n * N)) : ℂ :=
  (n : ℂ) ^ 2 * ((A ⟨y + Pi.single α 1, μ⟩ - A ⟨y, μ⟩) - (A ⟨y + Pi.single μ 1, α⟩ - A ⟨y, α⟩))

omit [Fintype ι] [NeZero n] [NeZero N] in
theorem physCurl_sub_gradient (A : LatticeLink (ι → ZMod (n * N)) ι → ℂ)
    (ν : (ι → ZMod (n * N)) → ℝ) (α μ : ι) (y : ι → ZMod (n * N)) :
    physCurl (fun l ↦ A l - (gradient (Pi.single · 1) ν l : ℂ)) α μ y = physCurl A α μ y := by
  have h := gradient_curl ν y α μ
  simp only [physCurl]
  have h' : ((gradient (Pi.single · 1) ν ⟨y + Pi.single α 1, μ⟩ : ℂ) -
      gradient (Pi.single · 1) ν ⟨y, μ⟩) -
        ((gradient (Pi.single · 1) ν ⟨y + Pi.single μ 1, α⟩ : ℂ) -
          gradient (Pi.single · 1) ν ⟨y, α⟩) = 0 := by exact_mod_cast h
  linear_combination (-(n : ℂ) ^ 2) * h'

theorem sum_physCurl (A : LatticeLink (ι → ZMod (n * N)) ι → ℂ) (α μ : ι) :
    ∑ y, physCurl A α μ y = 0 := by
  have h1 := sum_add_single_sub (fun y ↦ A ⟨y, μ⟩) α
  have h2 := sum_add_single_sub (fun y ↦ A ⟨y, α⟩) μ
  simp only [physCurl]
  rw [← mul_sum, sum_sub_distrib, h1, h2, sub_zero, mul_zero]

/-- **The Hölder steps of the curl**: if `A - ∇ν_y` is regular on the box of offsets of radius
`ρ ≥ n + 2` around every site `y` (the cells of the Hölder cells, up to `y + r + e_β + e_γ`), the
curl changes by at most `2 b₃` over a coordinate step of length at most `n`. -/
theorem norm_physCurl_step_le {A : LatticeLink (ι → ZMod (n * N)) ι → ℂ} {ρ : ℝ}
    (hρ : (n : ℝ) + 2 ≤ ρ) (hm : 2 * ((n : ℝ) + 2) < ((n * N : ℕ) : ℝ)) (hθ : 0 ≤ θ)
    (hb₃ : 0 ≤ b₃)
    (hloc : ∀ y₀, ∃ ν : (ι → ZMod (n * N)) → ℝ, IsLocallyRegular n (offsetBox y₀ ρ) θ b₁ b₂ b₃
      fun l ↦ A l - (gradient (Pi.single · 1) ν l : ℂ))
    (α μ : ι) (y : ι → ZMod (n * N)) (σ : ι) (j : ℕ) (hj0 : 0 < j) (hjn : j ≤ n) :
    ‖physCurl A α μ (y + Pi.single σ (j : ZMod (n * N))) - physCurl A α μ y‖ ≤ 2 * b₃ := by
  obtain ⟨ν, hν⟩ := hloc y
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set r : ι → ℤ := Pi.single σ (j : ℤ)
  have hr : ‖r‖ = j := by simp [r, Pi.norm_single]
  have hrn : ‖r‖ ≤ n := by rw [hr]; exact_mod_cast hjn
  have hrr : (fun τ ↦ (r τ : ZMod (n * N))) = Pi.single σ (j : ZMod (n * N)) :=
    intCast_single_natCast σ j
  -- the eight cells of each Hölder cell lie in the box around `y`
  have hmem (s : ι → ℤ) (hs : ∀ τ, |s τ| ≤ (n : ℤ) + 2) :
      (y + fun τ ↦ (s τ : ZMod (n * N))) ∈ offsetBox y ρ :=
    add_intCast_mem_offsetBox y hm hρ fun τ ↦ by exact_mod_cast hs τ
  have hjnR : (j : ℝ) ≤ n := by exact_mod_cast hjn
  have hb (s : ι → ℤ) (hs : s = 0 ∨ s = r ∨ (∃ β, s = Pi.single β 1) ∨
      (∃ β, s = r + Pi.single β 1) ∨ (∃ β γ, s = Pi.single β 1 + Pi.single γ 1) ∨
      ∃ β γ, s = r + Pi.single β 1 + Pi.single γ 1) (τ : ι) : |s τ| ≤ (n : ℤ) + 2 := by
    rcases hs with rfl | rfl | ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨β, γ, rfl⟩ | ⟨β, γ, rfl⟩ <;>
      simp only [r, Pi.add_apply, Pi.single_apply, Pi.zero_apply] <;> (try split_ifs) <;>
      rw [abs_le] <;> omega
  have e0 : (y + fun τ ↦ (((0 : ι → ℤ) τ : ℤ) : ZMod (n * N))) = y := by funext τ; simp
  have eadd (s : ι → ℤ) (β : ι) :
      (y + fun τ ↦ ((s + Pi.single β (1 : ℤ) : ι → ℤ) τ : ZMod (n * N))) =
        (y + fun τ ↦ (s τ : ZMod (n * N))) + Pi.single β 1 := by
    rw [← intCast_single (m := n * N) β]
    funext τ
    simp only [Pi.add_apply, Int.cast_add]
    ring
  have e1 (β : ι) : (y + fun τ ↦ ((Pi.single β (1 : ℤ) : ι → ℤ) τ : ZMod (n * N))) =
      y + Pi.single β 1 := by rw [intCast_single]
  set a : LatticeLink (ι → ZMod (n * N)) ι → ℂ :=
    fun l ↦ A l - (gradient (Pi.single · 1) ν l : ℂ) with ha
  set yr := y + fun τ ↦ (r τ : ZMod (n * N)) with hyr
  have hcell (β γ : ι) : (n : ℝ) * ‖(n : ℂ) * (a ⟨yr + Pi.single β 1, γ⟩ - a ⟨yr, γ⟩) -
      (n : ℂ) * (a ⟨y + Pi.single β 1, γ⟩ - a ⟨y, γ⟩)‖ ≤ b₃ := by
    have m0 := hmem 0 (hb _ (by simp))
    have m1 := hmem _ (hb _ (Or.inr (Or.inr (Or.inl ⟨β, rfl⟩))))
    have m2 := hmem r (hb _ (by simp))
    have m3 := hmem _ (hb _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, rfl⟩)))))
    have m0γ := hmem _ (hb _ (Or.inr (Or.inr (Or.inl ⟨γ, rfl⟩))))
    have m1γ := hmem _ (hb _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨β, γ, rfl⟩))))))
    have m2γ := hmem _ (hb _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, rfl⟩)))))
    have m3γ := hmem _ (hb _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨β, γ, rfl⟩))))))
    rw [e0] at m0
    rw [e1] at m1 m0γ
    rw [eadd] at m3 m2γ m1γ m3γ
    rw [e1] at m1γ
    rw [eadd] at m3γ
    have h := hν.2.2 y r β γ hrn m0 m1 m2 m3 m0γ m1γ m2γ m3γ
    refine h.trans ?_
    rw [hr]
    exact mul_le_of_le_one_right hb₃
      (Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hjnR hnR.le) hθ)
  rw [← physCurl_sub_gradient A ν α μ (y + _), ← physCurl_sub_gradient A ν α μ y, ← hrr]
  have h1 := hcell α μ
  have h2 := hcell μ α
  have key : physCurl a α μ yr - physCurl a α μ y =
      (n : ℂ) * ((n : ℂ) * (a ⟨yr + Pi.single α 1, μ⟩ - a ⟨yr, μ⟩) -
        (n : ℂ) * (a ⟨y + Pi.single α 1, μ⟩ - a ⟨y, μ⟩)) -
      (n : ℂ) * ((n : ℂ) * (a ⟨yr + Pi.single μ 1, α⟩ - a ⟨yr, α⟩) -
        (n : ℂ) * (a ⟨y + Pi.single μ 1, α⟩ - a ⟨y, α⟩)) := by
    simp only [physCurl]
    ring
  rw [key]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  linarith

theorem mean_zero_bound_eq {n N : ℕ} [NeZero n] (d : ℝ) (B : ℝ) :
    d * (((n * N : ℕ) : ℝ) / (3 * n) + 1) * B = d * (N / 3 + 1) * B := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  push_cast
  field_simp

/-- **The slope bound** ([RN1, eq:rg-linear-slope-bound]): every slope of the linear part,
`½ (W⁰_{νμ} - W⁰_{μν}) + W¹_{νμ}`, is bounded in physical units by
`s = 2 min(b₂, d (N/3 + 1) b₃)`: by the local derivative bounds of the real representative and
the global small field at the centre, and by the oscillation bound of the mean-zero global curl
and global first differences on the torus of side `N` (`norm_le_of_sum_eq_zero`). -/
theorem norm_linearSlope_le {A₀ A₁ : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA₀ : ∀ l, (A₀ l).im = 0) (hA₁ : IsLocallyRegular n Set.univ θ b₁ b₂ b₃ A₁) {ρ : ℝ}
    (hρ : (n : ℝ) + 2 ≤ ρ) (hm : 2 * ((n : ℝ) + 2) < ((n * N : ℕ) : ℝ)) (hθ : 0 ≤ θ)
    (hb₃ : 0 ≤ b₃)
    (hloc : ∀ y₀, ∃ ν : (ι → ZMod (n * N)) → ℝ, IsLocallyRegular n (offsetBox y₀ ρ) θ b₁ b₂ b₃
      fun l ↦ A₀ l - (gradient (Pi.single · 1) ν l : ℂ))
    {c : ι → ZMod (n * N)} {ν : (ι → ZMod (n * N)) → ℝ}
    (hν : IsLocallyRegular n (offsetBox c ρ) θ b₁ b₂ b₃
      fun l ↦ A₀ l - (gradient (Pi.single · 1) ν l : ℂ)) (α μ : ι) :
    (n : ℝ) ^ 2 * ‖linearSlope (repReal A₀ ν c) (coverLift c A₁) α μ‖ ≤
      2 * min b₂ (Fintype.card ι * (N / 3 + 1) * b₃) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set a := repReal A₀ ν c
  set b := coverLift c A₁
  -- the lifted representative
  have hlift := hν.isCoverRegular_coverLift c
  rw [coverLift_sub_gradient hA₀] at hlift
  have hρ1 : (2 : ℝ) ≤ ρ := by linarith
  have hm1 : 2 * (2 : ℝ) < ((n * N : ℕ) : ℝ) := by linarith
  have m0 : (0 : ι → ℤ) ∈ {x | coverSite c x ∈ offsetBox c ρ} :=
    coverSite_mem_offsetBox c hm1 hρ1 (mem_coverBox_zero zero_le_two)
  have me (β : ι) : (0 : ι → ℤ) + Pi.single β 1 ∈ {x | coverSite c x ∈ offsetBox c ρ} := by
    rw [zero_add]
    exact coverSite_mem_offsetBox c hm1 hρ1 fun τ ↦ (abs_single_le_one β τ).trans one_le_two
  have mee (β γ : ι) :
      (0 : ι → ℤ) + Pi.single β 1 + Pi.single γ 1 ∈ {x | coverSite c x ∈ offsetBox c ρ} := by
    rw [zero_add]
    refine coverSite_mem_offsetBox c hm1 hρ1 fun τ ↦ ?_
    have hZ : |(Pi.single β (1 : ℤ) + Pi.single γ 1 : ι → ℤ) τ| ≤ 2 := by
      simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
    exact_mod_cast hZ
  have hsite (β : ι) : coverSite c (Pi.single β 1) = c + Pi.single β 1 := by
    rw [show (Pi.single β (1 : ℤ) : ι → ℤ) = 0 + Pi.single β 1 from (zero_add _).symm,
      coverSite_add_single, coverSite_zero]
  -- route 1: the local derivative bounds
  have hW0 (β γ : ι) : (n : ℝ) ^ 2 * |realSlope a β γ| ≤ b₂ := by
    have h := hlift.2.1 0 m0 β (me β) γ (me γ) (mee β γ)
    rw [zero_add] at h
    have e : (n : ℂ) * ((a (Pi.single β 1) γ : ℂ) - (a 0 γ : ℂ)) =
        (((n : ℝ) * realSlope a β γ : ℝ) : ℂ) := by
      simp only [realSlope]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hnR, ← mul_assoc,
      ← sq] at h
    exact h
  have hWb (β γ : ι) : coverSlope b β γ = A₁ ⟨c + Pi.single β 1, γ⟩ - A₁ ⟨c, γ⟩ := by
    simp only [coverSlope, b, coverLift, coverSite_zero, hsite]
  have hW1 (β γ : ι) : (n : ℝ) ^ 2 * ‖coverSlope b β γ‖ ≤ b₂ := by
    have h := hA₁.2.1 c trivial β trivial γ trivial trivial
    rw [norm_mul, Complex.norm_natCast, ← mul_assoc, ← sq] at h
    rw [hWb]
    exact h
  -- route 2: the mean-zero bounds
  have hcurl : ‖physCurl A₀ α μ c‖ ≤ Fintype.card ι * (N / 3 + 1) * (2 * b₃) := by
    have h := norm_le_of_sum_eq_zero (p := n) (NeZero.pos n) (sum_physCurl A₀ α μ)
      (by positivity : (0 : ℝ) ≤ 2 * b₃)
      (fun y σ j hj0 hjn ↦ norm_physCurl_step_le hρ hm hθ hb₃ hloc α μ y σ j hj0 hjn) c
    rwa [mean_zero_bound_eq] at h
  have hcurl_eq : (((n : ℝ) ^ 2 * (realSlope a α μ - realSlope a μ α) : ℝ) : ℂ) =
      physCurl A₀ α μ c := by
    rw [← physCurl_sub_gradient A₀ ν α μ c]
    have hlift_eq := coverLift_sub_gradient hA₀ ν c
    have e (β γ : ι) : (a (Pi.single β 1) γ : ℂ) =
        A₀ ⟨c + Pi.single β 1, γ⟩ -
          (gradient (Pi.single · 1) ν ⟨c + Pi.single β 1, γ⟩ : ℂ) := by
      have := congrFun (congrFun hlift_eq (Pi.single β 1)) γ
      simp only [coverLift] at this
      rw [← this, hsite]
    have e0 (γ : ι) : (a 0 γ : ℂ) =
        A₀ ⟨c, γ⟩ - (gradient (Pi.single · 1) ν ⟨c, γ⟩ : ℂ) := by
      have := congrFun (congrFun hlift_eq 0) γ
      simp only [coverLift, coverSite_zero] at this
      rw [← this]
    simp only [physCurl, realSlope]
    push_cast
    rw [e, e, e0, e0]
  have hg (β γ : ι) : ‖(n : ℂ) ^ 2 * (A₁ ⟨c + Pi.single β 1, γ⟩ - A₁ ⟨c, γ⟩)‖ ≤
      Fintype.card ι * (N / 3 + 1) * b₃ := by
    have hsum : ∑ y : ι → ZMod (n * N),
        (n : ℂ) ^ 2 * (A₁ ⟨y + Pi.single β 1, γ⟩ - A₁ ⟨y, γ⟩) = 0 := by
      rw [← mul_sum, sum_add_single_sub (fun y ↦ A₁ ⟨y, γ⟩) β, mul_zero]
    have h := norm_le_of_sum_eq_zero (p := n) (NeZero.pos n) hsum hb₃ (fun y σ j hj0 hjn ↦ by
      set r : ι → ℤ := Pi.single σ (j : ℤ)
      have hr : ‖r‖ = j := by simp [r, Pi.norm_single]
      have hH := hA₁.2.2 y r β γ (by rw [hr]; exact_mod_cast hjn) trivial trivial trivial
        trivial trivial trivial trivial trivial
      rw [hr, intCast_single_natCast σ j] at hH
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
      have e : (A₁ ⟨y + Pi.single σ (j : ZMod (n * N)) + Pi.single β 1, γ⟩ -
          A₁ ⟨y + Pi.single σ (j : ZMod (n * N)), γ⟩ -
            (A₁ ⟨y + Pi.single β 1, γ⟩ - A₁ ⟨y, γ⟩)) =
          (n : ℂ)⁻¹ * ((n : ℂ) * (A₁ ⟨y + Pi.single σ (j : ZMod (n * N)) + Pi.single β 1, γ⟩ -
            A₁ ⟨y + Pi.single σ (j : ZMod (n * N)), γ⟩) -
            (n : ℂ) * (A₁ ⟨y + Pi.single β 1, γ⟩ - A₁ ⟨y, γ⟩)) := by
        rw [← mul_sub, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
      rw [← mul_sub, e, norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      have e2 (z : ℝ) : (n : ℝ) ^ 2 * ((n : ℝ)⁻¹ * z) = n * z := by field_simp
      rw [e2]
      refine hH.trans (mul_le_of_le_one_right hb₃ ?_)
      exact Real.rpow_le_one (by positivity) (div_le_one_of_le₀ (by exact_mod_cast hjn) hnR.le)
        hθ) c
    rwa [mean_zero_bound_eq] at h
  -- assemble
  have hA : (n : ℝ) ^ 2 * |(realSlope a α μ - realSlope a μ α) / 2| ≤
      min b₂ (Fintype.card ι * (N / 3 + 1) * b₃) := by
    refine le_min ?_ ?_
    · rw [abs_div, abs_two]
      have := abs_sub (realSlope a α μ) (realSlope a μ α)
      have h1 := hW0 α μ
      have h2 := hW0 μ α
      calc (n : ℝ) ^ 2 * (|realSlope a α μ - realSlope a μ α| / 2)
          ≤ (n : ℝ) ^ 2 * ((|realSlope a α μ| + |realSlope a μ α|) / 2) := by gcongr
        _ = ((n : ℝ) ^ 2 * |realSlope a α μ| + (n : ℝ) ^ 2 * |realSlope a μ α|) / 2 := by
            ring
        _ ≤ (b₂ + b₂) / 2 := by gcongr
        _ = b₂ := by ring
    · have h := congrArg norm hcurl_eq
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)] at h
      rw [abs_div, abs_two]
      calc (n : ℝ) ^ 2 * (|realSlope a α μ - realSlope a μ α| / 2)
          = ‖physCurl A₀ α μ c‖ / 2 := by rw [← h]; ring
        _ ≤ Fintype.card ι * (N / 3 + 1) * (2 * b₃) / 2 := by gcongr
        _ = Fintype.card ι * (N / 3 + 1) * b₃ := by ring
  have hB : (n : ℝ) ^ 2 * ‖coverSlope b α μ‖ ≤ min b₂ (Fintype.card ι * (N / 3 + 1) * b₃) := by
    refine le_min (hW1 α μ) ?_
    have := hg α μ
    rw [norm_mul, norm_pow, Complex.norm_natCast] at this
    rwa [hWb]
  calc (n : ℝ) ^ 2 * ‖linearSlope a b α μ‖
      ≤ (n : ℝ) ^ 2 * (|(realSlope a α μ - realSlope a μ α) / 2| + ‖coverSlope b α μ‖) := by
        gcongr
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [Complex.norm_real, Real.norm_eq_abs]
    _ = (n : ℝ) ^ 2 * |(realSlope a α μ - realSlope a μ α) / 2| +
          (n : ℝ) ^ 2 * ‖coverSlope b α μ‖ := by ring
    _ ≤ min b₂ (Fintype.card ι * (N / 3 + 1) * b₃) +
          min b₂ (Fintype.card ι * (N / 3 + 1) * b₃) := add_le_add hA hB
    _ = 2 * min b₂ (Fintype.card ι * (N / 3 + 1) * b₃) := by ring

end Slope

/-! ### Global representatives -/

section Representative

variable {n N : ℕ} [NeZero n] [NeZero N] {θ b₁ b₂ b₃ c₁ c₂ : ℝ}

/-- The support of the global field: a box of radius `2 n r' + 1`. -/
theorem mem_coverBox_of_globalCoverField_ne_zero {r r' : ℝ} (hr : 0 < r) (hrr' : r ≤ r')
    {a : (ι → ℤ) → ι → ℝ} {b : (ι → ℤ) → ι → ℂ} {x : ι → ℤ} {μ : ι}
    (h : globalCoverField n r r' a b x μ ≠ 0) : x ∈ coverBox (2 * (n * r') + 1) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  by_cases h1 : cutoffField (n * r) (coverRem (fun x μ ↦ (a x μ : ℂ)) + coverRem b) x μ = 0
  · have h2 : cutoffField (n * r') (linearPart a b) x μ ≠ 0 := by
      intro h2; apply h; simp [globalCoverField, h1, h2]
    exact mem_coverBox_of_cutoffField_ne_zero (mul_pos hnR (hr.trans_le hrr')) h2
  · have : (n : ℝ) * r ≤ n * r' := mul_le_mul_of_nonneg_left hrr' hnR.le
    exact coverBox_mono (by linarith) (mem_coverBox_of_cutoffField_ne_zero (mul_pos hnR hr) h1)

/-- **The bounds of the global field** ([RN1, proof of prop:rg-small-polymer-representatives]):
if `a'₀` and `a₁` are regular on the box of radius `2 n r + 2 n + 3` with Hölder bound `b₃`, and
the slopes of the linear part are bounded by `s`, the global field is regular on all of `ℤ^ι`
with any bounds `T₁, T₂, T₃` dominating those of the remainder and linear cutoffs. -/
theorem isCoverRegular_globalCoverField (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb₃ : 0 ≤ b₃) {r : ℕ}
    (hr : 0 < r) {r' : ℝ} (hrr' : (r : ℝ) ≤ r') {s : ℝ} (hs0 : 0 ≤ s) {t₁ t₂ t₁' t₂' : ℝ}
    {a : (ι → ℤ) → ι → ℝ} {b : (ι → ℤ) → ι → ℂ}
    (ha : IsCoverRegular n (coverBox (2 * n * r + 2 * n + 3)) θ t₁ t₂ b₃
      fun x μ ↦ (a x μ : ℂ))
    (hb : IsCoverRegular n (coverBox (2 * n * r + 2 * n + 3)) θ t₁' t₂' b₃ b)
    (hW : ∀ ν μ, (n : ℝ) ^ 2 * ‖linearSlope a b ν μ‖ ≤ s) {T₁ T₂ T₃ : ℝ}
    (hT₁ : 2 * ((Fintype.card ι : ℝ) * (2 * r + 5)) * ((2 * r + 6) * b₃) +
      (Fintype.card ι : ℝ) * (2 * r' + 5) * s ≤ T₁)
    (hT₂ : 2 * ((2 * r + 6) * b₃) +
      4 * ((Fintype.card ι : ℝ) * (2 * r + 5)) * ((2 * r + 6) * b₃) / r +
      (s + 2 * ((Fintype.card ι : ℝ) * (2 * r' + 5)) * s / r') ≤ T₂)
    (hT₃ : 2 * b₃ + 8 * (Fintype.card ι : ℝ) * ((2 * r + 6) * b₃) / r +
      8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * r + 5)) * ((2 * r + 6) * b₃) /
        r ^ 2 + (4 * (Fintype.card ι : ℝ) * s / r' +
          4 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * r' + 5)) * s / r' ^ 2) ≤ T₃) :
    IsCoverRegular n Set.univ θ T₁ T₂ T₃ (globalCoverField n r r' a b) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr'R : 0 < r' := hrR.trans_le hrr'
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hnr : 0 ≤ (n : ℝ) * r := by positivity
  have hnr' : 0 ≤ (n : ℝ) * r' := mul_nonneg hnR.le hr'R.le
  have hρK1 : (2 : ℝ) ≤ 2 * n * r + 2 * n + 3 := by linarith
  have hρKn : (2 * n * r + 2 * n + 3) / n ≤ 2 * (r : ℝ) + 5 := by
    rw [div_le_iff₀ hnR]
    have : (2 * r + 5) * (n : ℝ) = 2 * n * r + 5 * n := by ring
    rw [this]
    linarith
  have hρKn' : (2 * n * r' + 2 * n + 3) / n ≤ 2 * r' + 5 := by
    rw [div_le_iff₀ hnR]
    have : (2 * r' + 5) * (n : ℝ) = 2 * n * r' + 5 * n := by ring
    rw [this]
    linarith
  have hKbox : coverBox (2 * (n * (r : ℝ)) + 2 * n + 3) ⊆
      coverBox (ι := ι) (2 * n * r + 2 * n + 3) := coverBox_mono (le_of_eq (by ring))
  have hKbox' : coverBox (2 * (n * r') + 2 * n + 3) ⊆
      coverBox (ι := ι) (2 * n * r' + 2 * n + 3) :=
    coverBox_mono (le_of_eq (by ring))
  have hrem := (ha.isCoverRegular_coverRem (NeZero.pos n) hθ0 hb₃ hρK1).add
    (hb.isCoverRegular_coverRem (NeZero.pos n) hθ0 hb₃ hρK1)
  have hρpos : 0 ≤ (2 * n * r + 2 * n + 3 : ℝ) / n := div_nonneg (by linarith) hnR.le
  have hcutrem := isCoverRegular_cutoffField (NeZero.pos n) hrR (isCoordConvex_coverBox _)
    hKbox hθ1 hrem (by positivity) (by positivity) (by positivity)
  have hlin := isCoverRegular_linField (θ := θ) (NeZero.pos n) hW (2 * n * r' + 2 * n + 3)
  rw [← linearPart_eq_linField] at hlin
  have hcutlin := isCoverRegular_cutoffField (NeZero.pos n) hr'R (isCoordConvex_coverBox _)
    hKbox' hθ1 hlin (by positivity) hs0 le_rfl
  set ρn := (2 * n * r + 2 * n + 3 : ℝ) / n with hρn
  set d : ℝ := (Fintype.card ι : ℝ) with hd
  set M := (ρn + 1) * b₃ with hM
  have hM0 : 0 ≤ M := by positivity
  have hDK : d * ρn ≤ d * (2 * r + 5) := mul_le_mul_of_nonneg_left hρKn hd0
  have hMle : M ≤ (2 * r + 6) * b₃ := by
    rw [hM]
    exact mul_le_mul_of_nonneg_right (by linarith) hb₃
  have h1 : d * ρn * M ≤ d * (2 * r + 5) * ((2 * r + 6) * b₃) :=
    mul_le_mul hDK hMle hM0 (by positivity)
  have h2 : d * (2 * n * r' + 2 * n + 3) * s / n ≤ d * (2 * r' + 5) * s := by
    rw [show d * (2 * n * r' + 2 * n + 3) * s / n = d * ((2 * n * r' + 2 * n + 3) / n) * s by
      ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρKn' hd0) hs0
  refine (hcutrem.add hcutlin).mono subset_rfl ?_ ?_ ?_
  · linarith
  · have h3 : 2 * (d * ρn * M + d * ρn * M) / r ≤
        4 * (d * (2 * r + 5)) * ((2 * r + 6) * b₃) / r :=
      div_le_div_of_nonneg_right (by linarith) hrR.le
    have h4 : 2 * (d * (2 * n * r' + 2 * n + 3) * s / n) / r' ≤
        2 * (d * (2 * r' + 5)) * s / r' :=
      div_le_div_of_nonneg_right (by linarith) hr'R.le
    linarith
  · have h3 : 4 * d * (d * ρn * M + d * ρn * M) / r ^ 2 ≤
        8 * d * (d * (2 * r + 5)) * ((2 * r + 6) * b₃) / r ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * d)
      linarith
    have h4 : 4 * d * (d * (2 * n * r' + 2 * n + 3) * s / n) / r' ^ 2 ≤
        4 * d * (d * (2 * r' + 5)) * s / r' ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * d)
      linarith
    have h5 : 4 * d * (M + M) / r ≤ 8 * d * ((2 * r + 6) * b₃) / r := by
      refine div_le_div_of_nonneg_right ?_ hrR.le
      have := mul_le_mul_of_nonneg_left hMle (by positivity : (0 : ℝ) ≤ 8 * d)
      linarith
    linarith

/-- **The external global field** ([RN1, proof of prop:rg-small-polymer-representatives]):
`𝒞^b = cut_{n r}(𝒞 - 𝒞(c))`, pushed to the torus, has supremum and difference bounds
`d (2 r + 5) c₂` and `c₂ + 2 d (2 r + 5) c₂ / r` when `𝒞 ∈ 𝔛` with bounds `c₁, c₂`. -/
theorem isDifferenceBounded_coverPush_cutoffField (hc₂ : 0 ≤ c₂) {r : ℕ}
    (hr : 0 < r) (hwrap : 2 * (2 * n * r + 2 * n + 3) < ((n * N : ℕ) : ℝ))
    {CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hC : AbelianGauge.Extraction.IsDifferenceBounded n c₁ c₂ CL) (c : ι → ZMod (n * N))
    {S₁ S₂ : ℝ} (hS₁ : (Fintype.card ι : ℝ) * (2 * r + 5) * c₂ ≤ S₁)
    (hS₂ : c₂ + 2 * ((Fintype.card ι : ℝ) * (2 * r + 5)) * c₂ / r ≤ S₂) :
    AbelianGauge.Extraction.IsDifferenceBounded n S₁ S₂ (coverPush c
      (cutoffField (n * (r : ℝ)) fun x μ ↦ coverLift c CL x μ - coverLift c CL 0 μ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hKbox : coverBox (2 * (n * (r : ℝ)) + 2 * n + 3) ⊆
      coverBox (ι := ι) (2 * n * r + 2 * n + 3) := coverBox_mono (le_of_eq (by ring))
  have hρKn : (2 * n * r + 2 * n + 3) / n ≤ 2 * (r : ℝ) + 5 := by
    rw [div_le_iff₀ hnR]
    have : (2 * r + 5) * (n : ℝ) = 2 * n * r + 5 * n := by ring
    rw [this]
    linarith
  have hcl2 : ∀ x α μ, (n : ℝ) * ‖(n : ℂ) * (coverLift c CL (x + Pi.single α 1) μ -
      coverLift c CL x μ)‖ ≤ c₂ := fun x α μ ↦ by
    simp only [coverLift, coverSite_add_single]
    exact hC.2 _ α μ
  have hρpos : 0 ≤ (2 * n * r + 2 * n + 3 : ℝ) / n := by positivity
  have hG12 := cutoffField_sup_diff (NeZero.pos n) hrR hKbox
    (b := fun x μ ↦ coverLift c CL x μ - coverLift c CL 0 μ)
    (B₀ := (Fintype.card ι : ℝ) * ((2 * n * r + 2 * n + 3) / n) * c₂) (B₁ := c₂)
    (fun x hx μ _ ↦ norm_sub_zero_le_of_diff (NeZero.pos n) hc₂ hcl2 hx μ)
    (fun x _ α _ μ _ _ ↦ by rw [sub_sub_sub_cancel_right]; exact hcl2 x α μ) (by positivity) hc₂
  have hD : (Fintype.card ι : ℝ) * ((2 * n * r + 2 * n + 3) / n) * c₂ ≤
      (Fintype.card ι : ℝ) * (2 * r + 5) * c₂ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρKn hd0) hc₂
  have hS₂' : c₂ + 2 * ((Fintype.card ι : ℝ) * ((2 * n * r + 2 * n + 3) / n) * c₂) / r ≤
      S₂ := by
    have : 2 * ((Fintype.card ι : ℝ) * ((2 * n * r + 2 * n + 3) / n) * c₂) / r ≤
        2 * ((Fintype.card ι : ℝ) * (2 * r + 5)) * c₂ / r :=
      div_le_div_of_nonneg_right (by linarith) hrR.le
    linarith
  have hS₂0 : 0 ≤ S₂ := le_trans (by positivity) hS₂'
  have hnr : 0 ≤ (n : ℝ) * r := by positivity
  set G := cutoffField (n * (r : ℝ)) fun x μ ↦ coverLift c CL x μ - coverLift c CL 0 μ with hG
  have hsupp : ∀ x μ, G x μ ≠ 0 → x ∈ coverBox (2 * (n * (r : ℝ)) + 1) := fun x μ h ↦
    mem_coverBox_of_cutoffField_ne_zero (mul_pos hnR hrR) h
  have hm : 2 * (2 * (n * (r : ℝ)) + 1 + 1) < ((n * N : ℕ) : ℝ) := by linarith
  have h2 : ∀ x α μ, (n : ℝ) * ‖(n : ℂ) * (G (x + Pi.single α 1) μ - G x μ)‖ ≤ S₂ :=
    fun x α μ ↦ (hG12.2 x α μ).trans hS₂'
  refine ⟨fun y μ ↦ (hG12.1 _ μ).trans (hD.trans hS₁), fun y α μ ↦ ?_⟩
  exact norm_coverPush_sub_le (F := G) hsupp hm h2 hS₂0 c y α μ

/-- **The gauge identity on the box** ([RN1, eq:rg-small-polymer-gauge-identity]): on the bonds
whose site lies within `|· - c|_∞ + 1 ≤ n r` the cutoffs are one, and the local identity reads
`𝒜 - ∇(ν + q ∘ off_c) = global field + 𝒜₁(c)`. -/
theorem globalRepresentative_identity {r : ℕ} (hr : 0 < r) {r' : ℝ} (hrr' : (r : ℝ) ≤ r')
    (hm : 2 * ((n : ℝ) * r + 1) < ((n * N : ℕ) : ℝ))
    {AL A₀ A₁ : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hAL : AL = A₀ + A₁)
    (hA₀ : ∀ l, (A₀ l).im = 0) (ν : (ι → ZMod (n * N)) → ℝ) (c : ι → ZMod (n * N))
    {l : LatticeLink (ι → ZMod (n * N)) ι}
    (hl : ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * r) :
    AL l - (gradient (Pi.single · 1) (fun y ↦ ν y + quadraticGauge (repReal A₀ ν c)
        (torusOffset c y)) l : ℂ) =
      coverPush c (globalCoverField n r r' (repReal A₀ ν c) (coverLift c A₁)) l +
        A₁ ⟨c, l.dir⟩ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr'R : 0 < r' := hrR.trans_le hrr'
  obtain ⟨y, μ⟩ := l
  simp only at hl ⊢
  have hxbox : torusOffset c y ∈ coverBox (n * (r : ℝ)) := fun σ ↦ by linarith [hl σ]
  have hy : coverSite c (torusOffset c y) = y := coverSite_torusOffset c y
  have hchart : torusOffset c (y + Pi.single μ 1) = torusOffset c y + Pi.single μ 1 := by
    have := torusOffset_add_of_mem c hm hxbox (s := Pi.single μ (1 : ℤ))
      (fun σ ↦ abs_single_le_one μ σ)
    rwa [intCast_single] at this
  have hcut2 : ∀ σ, |(torusOffset c y σ : ℝ)| + 1 ≤ n * r' := fun σ ↦
    (hl σ).trans (mul_le_mul_of_nonneg_left hrr' hnR.le)
  have hA0 : A₀ ⟨y, μ⟩ = (repReal A₀ ν c (torusOffset c y) μ : ℂ) +
      (gradient (Pi.single · 1) ν ⟨y, μ⟩ : ℂ) := by
    have := congrFun (congrFun (coverLift_sub_gradient hA₀ ν c) (torusOffset c y)) μ
    simp only [coverLift, hy] at this
    rw [← this]
    ring
  have hA1 : A₁ ⟨y, μ⟩ = coverLift c A₁ (torusOffset c y) μ := by simp only [coverLift, hy]
  have hgrad : (gradient (Pi.single · 1) (fun y ↦ ν y + quadraticGauge (repReal A₀ ν c)
      (torusOffset c y)) ⟨y, μ⟩ : ℂ) = (gradient (Pi.single · 1) ν ⟨y, μ⟩ : ℂ) +
        ((quadraticGauge (repReal A₀ ν c) (torusOffset c y + Pi.single μ 1) -
          quadraticGauge (repReal A₀ ν c) (torusOffset c y) : ℝ) : ℂ) := by
    simp only [gradient_apply, LatticeLink.target]
    rw [hchart]
    push_cast
    ring
  have hFx : coverPush c (globalCoverField n r r' (repReal A₀ ν c) (coverLift c A₁)) ⟨y, μ⟩ =
      coverRem (fun x μ ↦ (repReal A₀ ν c x μ : ℂ)) (torusOffset c y) μ +
        coverRem (coverLift c A₁) (torusOffset c y) μ +
          linearPart (repReal A₀ ν c) (coverLift c A₁) (torusOffset c y) μ := by
    simp only [coverPush_apply, globalCoverField, Pi.add_apply]
    rw [cutoffField_eq_self (mul_pos hnR hrR) hl, cutoffField_eq_self (mul_pos hnR hr'R) hcut2]
    rfl
  have hK1 : A₁ ⟨c, μ⟩ = coverLift c A₁ 0 μ := by simp only [coverLift, coverSite_zero]
  have hloc_id := local_taylor_gauge (repReal A₀ ν c) (coverLift c A₁) (torusOffset c y) μ
  rw [hAL, Pi.add_apply, hA0, hA1, hgrad, hFx, hK1]
  linear_combination hloc_id

omit [NeZero N] in
/-- **The external identity on the box**: `𝒞 = 𝒞^b + 𝒞(c)` where the cutoff is one. -/
theorem globalRepresentative_identity_ext {r : ℕ} (hr : 0 < r)
    (CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ) (c : ι → ZMod (n * N))
    {l : LatticeLink (ι → ZMod (n * N)) ι}
    (hl : ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * r) :
    CL l = coverPush c (cutoffField (n * (r : ℝ))
      fun x μ ↦ coverLift c CL x μ - coverLift c CL 0 μ) l + CL ⟨c, l.dir⟩ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨y, μ⟩ := l
  simp only at hl ⊢
  rw [coverPush_apply, cutoffField_eq_self (mul_pos hnR hrR) hl]
  simp only [coverLift, coverSite_torusOffset, coverSite_zero]
  ring

/-- **Global representatives from local real representatives** ([RN1,
prop:rg-small-polymer-representatives], at the fine scale and with explicit bounds): let
`𝒜 = A₀ + A₁` with `A₀` real, `A₁` regular on the torus with the bounds `b₁, b₂, b₃`, and `A₀`
real-gauge equivalent to a field with these bounds on the box of offsets of radius `ρ` around
every site; let `𝒞` have the bounds `c₁, c₂`. For a centre `c` and radii `r ≤ r'` (in units of
the cells of side `n`) with the boxes not wrapping around the torus of side `N`, there are a real
gauge `λ_*`, constants `K₁, K₂` and global fields `𝒜^b, 𝒞^b` with `𝒜 - ∇λ_* = 𝒜^b + K₁`,
`𝒞 = 𝒞^b + K₂` on the bonds whose site lies within `|· - c|_∞ + 1 ≤ n r`, `𝒜^b` regular on
the whole torus with the bounds `T₁, T₂, T₃` and `𝒞^b` of supremum and difference bounds
`S₁, S₂`, provided `Tᵢ, Sᵢ` dominate the bounds of the construction
(`s = 2 min(b₂, d (N/3 + 1) b₃)`, `d = #ι`); `n |K₁| ≤ b₁`, `n |K₂| ≤ c₁`, and `𝒞^b = K₂ = 0`
when `𝒞 = 0`. -/
theorem exists_globalRepresentative (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb₂ : 0 ≤ b₂)
    (hb₃ : 0 ≤ b₃) (hc₂ : 0 ≤ c₂) {r : ℕ} (hr : 0 < r) {r' : ℝ} (hrr' : (r : ℝ) ≤ r')
    (hwrap : 2 * (2 * n * r' + 2 * n + 3) < ((n * N : ℕ) : ℝ)) {ρ : ℝ}
    (hρ : 2 * n * r + 2 * n + 3 ≤ ρ) (hρm : 2 * ρ < ((n * N : ℕ) : ℝ))
    {AL A₀ A₁ CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hAL : AL = A₀ + A₁)
    (hA₀ : ∀ l, (A₀ l).im = 0) (hA₁ : IsLocallyRegular n Set.univ θ b₁ b₂ b₃ A₁)
    (hloc : ∀ y₀, ∃ ν : (ι → ZMod (n * N)) → ℝ, IsLocallyRegular n (offsetBox y₀ ρ) θ b₁ b₂ b₃
      fun l ↦ A₀ l - (gradient (Pi.single · 1) ν l : ℂ))
    (hC : AbelianGauge.Extraction.IsDifferenceBounded n c₁ c₂ CL) {T₁ T₂ T₃ S₁ S₂ : ℝ}
    (hT₁ : 2 * ((Fintype.card ι : ℝ) * (2 * r + 5)) * ((2 * r + 6) * b₃) +
      (Fintype.card ι : ℝ) * (2 * r' + 5) *
        (2 * min b₂ ((Fintype.card ι : ℝ) * (N / 3 + 1) * b₃)) ≤ T₁)
    (hT₂ : 2 * ((2 * r + 6) * b₃) +
      4 * ((Fintype.card ι : ℝ) * (2 * r + 5)) * ((2 * r + 6) * b₃) / r +
      (2 * min b₂ ((Fintype.card ι : ℝ) * (N / 3 + 1) * b₃) +
        2 * ((Fintype.card ι : ℝ) * (2 * r' + 5)) *
          (2 * min b₂ ((Fintype.card ι : ℝ) * (N / 3 + 1) * b₃)) / r') ≤ T₂)
    (hT₃ : 2 * b₃ + 8 * (Fintype.card ι : ℝ) * ((2 * r + 6) * b₃) / r +
      8 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * r + 5)) * ((2 * r + 6) * b₃) /
        r ^ 2 + (4 * (Fintype.card ι : ℝ) * (2 * min b₂ ((Fintype.card ι : ℝ) * (N / 3 + 1) * b₃)) /
          r' + 4 * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (2 * r' + 5)) *
            (2 * min b₂ ((Fintype.card ι : ℝ) * (N / 3 + 1) * b₃)) / r' ^ 2) ≤ T₃)
    (hS₁ : (Fintype.card ι : ℝ) * (2 * r + 5) * c₂ ≤ S₁)
    (hS₂ : c₂ + 2 * ((Fintype.card ι : ℝ) * (2 * r + 5)) * c₂ / r ≤ S₂)
    (c : ι → ZMod (n * N)) :
    ∃ (lam : (ι → ZMod (n * N)) → ℝ) (K₁ K₂ : ι → ℂ)
      (Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ),
      (∀ l : LatticeLink (ι → ZMod (n * N)) ι,
        (∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * r) →
        AL l - (gradient (Pi.single · 1) lam l : ℂ) = Ab l + K₁ l.dir ∧
          CL l = Cb l + K₂ l.dir) ∧
      IsLocallyRegular n Set.univ θ T₁ T₂ T₃ Ab ∧
      AbelianGauge.Extraction.IsDifferenceBounded n S₁ S₂ Cb ∧
      (∀ μ, (n : ℝ) * ‖K₁ μ‖ ≤ b₁) ∧ (∀ μ, (n : ℝ) * ‖K₂ μ‖ ≤ c₁) ∧
      (CL = 0 → Cb = 0 ∧ K₂ = 0) := by
  obtain ⟨ν, hν⟩ := hloc c
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hr'R : 0 < r' := hrR.trans_le hrr'
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hnr : 0 ≤ (n : ℝ) * r := by positivity
  have hnr' : 0 ≤ (n : ℝ) * r' := mul_nonneg hnR.le hr'R.le
  have hnrr' : (n : ℝ) * r ≤ n * r' := mul_le_mul_of_nonneg_left hrr' hnR.le
  have hs0 : 0 ≤ 2 * min b₂ ((Fintype.card ι : ℝ) * (N / 3 + 1) * b₃) :=
    mul_nonneg zero_le_two (le_min hb₂ (by positivity))
  have ha_reg : IsCoverRegular n (coverBox (2 * n * r + 2 * n + 3)) θ b₁ b₂ b₃
      fun x μ ↦ (repReal A₀ ν c x μ : ℂ) := by
    have h := hν.isCoverRegular_coverLift c
    rw [coverLift_sub_gradient hA₀] at h
    exact h.mono (fun x hx ↦ coverSite_mem_offsetBox c (by linarith) hρ hx) le_rfl le_rfl le_rfl
  have hb_reg : IsCoverRegular n (coverBox (2 * n * r + 2 * n + 3)) θ b₁ b₂ b₃
      (coverLift c A₁) :=
    (hA₁.isCoverRegular_coverLift c).mono (fun _ _ ↦ Set.mem_univ _) le_rfl le_rfl le_rfl
  have hFreg := isCoverRegular_globalCoverField hθ0 hθ1 hb₃ hr hrr' hs0 ha_reg hb_reg
    (fun ν' μ ↦ norm_linearSlope_le hA₀ hA₁ (ρ := ρ) (by linarith) (by linarith) hθ0 hb₃ hloc
      hν ν' μ) hT₁ hT₂ hT₃
  have hT₂0 : 0 ≤ T₂ := le_trans (by positivity) hT₂
  have hT₃0 : 0 ≤ T₃ := le_trans (by positivity) hT₃
  have hAb := hFreg.isLocallyRegular_coverPush
    (fun x μ h ↦ mem_coverBox_of_globalCoverField_ne_zero hrR hrr' h) (by linarith) hT₂0 hT₃0 c
  refine ⟨fun y ↦ ν y + quadraticGauge (repReal A₀ ν c) (torusOffset c y), fun μ ↦ A₁ ⟨c, μ⟩,
    fun μ ↦ CL ⟨c, μ⟩, _, _, fun l hl ↦ ⟨globalRepresentative_identity hr hrr' (by linarith)
      hAL hA₀ ν c hl, globalRepresentative_identity_ext hr CL c hl⟩, hAb,
    isDifferenceBounded_coverPush_cutoffField hc₂ hr (by linarith) hC c hS₁ hS₂,
    fun μ ↦ hA₁.1 c trivial μ trivial, fun μ ↦ hC.1 c μ, fun h0 ↦ ⟨?_, ?_⟩⟩
  · subst h0
    funext l
    simp [coverPush, cutoffField, coverLift]
  · funext μ
    simp [h0]

end Representative

end LatticeGauge.Abelian

/-! ### The numerics of [RN1] -/

namespace AbelianGauge.Extraction

variable {M : ℕ}

open LatticeGauge LatticeGauge.Abelian

section Numerics

variable {r E B N b₂ b₃ : ℝ}

theorem rn1_aux_E (hr : 600 ≤ r) (hE : 0 < E) (hrE : r * E ≤ 1 / 80) : E ≤ 1 / 48000 := by
  have := mul_le_mul_of_nonneg_right hr hE.le
  linarith

theorem rn1_rem₁ (hr : 600 ≤ r) (hE : 0 < E) (hrE : r * E ≤ 1 / 80) (hB : 0 < B)
    (hb₃ : b₃ = E ^ 2 * B) : 2 * (3 * (2 * r + 5)) * ((2 * r + 6) * b₃) ≤ 0.02 * B := by
  have hEs := rn1_aux_E hr hE hrE
  have k5 : (2 * r + 5) * E ≤ 2.01 / 80 := by
    have : (2 * r + 5) * E = 2 * (r * E) + 5 * E := by ring
    rw [this]; linarith
  have k6 : (2 * r + 6) * E ≤ 2.01 / 80 := by
    have : (2 * r + 6) * E = 2 * (r * E) + 6 * E := by ring
    rw [this]; linarith
  have hk6 : 0 ≤ (2 * r + 6) * E := mul_nonneg (by linarith) hE.le
  have e : 2 * (3 * (2 * r + 5)) * ((2 * r + 6) * b₃) =
      6 * (((2 * r + 5) * E) * ((2 * r + 6) * E)) * B := by rw [hb₃]; ring
  have h : ((2 * r + 5) * E) * ((2 * r + 6) * E) ≤ (2.01 / 80) * (2.01 / 80) :=
    mul_le_mul k5 k6 hk6 (by norm_num)
  have h' : 6 * (((2 * r + 5) * E) * ((2 * r + 6) * E)) ≤ 0.02 := by
    norm_num at h ⊢; linarith
  rw [e]
  exact mul_le_mul_of_nonneg_right h' hB.le

theorem rn1_rem₂ (hr : 600 ≤ r) (hE : 0 < E) (hrE : r * E ≤ 1 / 80) (hB : 0 < B)
    (hb₃ : b₃ = E ^ 2 * B) :
    2 * ((2 * r + 6) * b₃) + 4 * (3 * (2 * r + 5)) * ((2 * r + 6) * b₃) / r ≤
      1.97 * (E * B) := by
  have hr0 : 0 < r := by linarith
  have hEs := rn1_aux_E hr hE hrE
  have k6 : (2 * r + 6) * E ≤ 2.01 / 80 := by
    have : (2 * r + 6) * E = 2 * (r * E) + 6 * E := by ring
    rw [this]; linarith
  have k5' : (2 * r + 5) / r ≤ 2.01 := by rw [div_le_iff₀ hr0]; linarith
  have hk6 : 0 ≤ (2 * r + 6) * E := mul_nonneg (by linarith) hE.le
  have e : 2 * ((2 * r + 6) * b₃) + 4 * (3 * (2 * r + 5)) * ((2 * r + 6) * b₃) / r =
      (2 * ((2 * r + 6) * E) + 12 * (((2 * r + 5) / r) * ((2 * r + 6) * E))) * (E * B) := by
    rw [hb₃]; field_simp; ring
  have h1 : ((2 * r + 5) / r) * ((2 * r + 6) * E) ≤ 2.01 * (2.01 / 80) :=
    mul_le_mul k5' k6 hk6 (by norm_num)
  have h' : 2 * ((2 * r + 6) * E) + 12 * (((2 * r + 5) / r) * ((2 * r + 6) * E)) ≤ 1.97 := by
    norm_num at h1 k6 ⊢; linarith
  rw [e]
  exact mul_le_mul_of_nonneg_right h' (mul_pos hE hB).le

theorem rn1_rem₃ (hr : 600 ≤ r) (hB : 0 < B) (hb₃ : b₃ = E ^ 2 * B) :
    2 * b₃ + 8 * 3 * ((2 * r + 6) * b₃) / r + 8 * 3 * (3 * (2 * r + 5)) * ((2 * r + 6) * b₃) /
      r ^ 2 ≤ 341.3 * (E ^ 2 * B) := by
  have hr0 : 0 < r := by linarith
  have k5' : (2 * r + 5) / r ≤ 2.01 := by rw [div_le_iff₀ hr0]; linarith
  have k6' : (2 * r + 6) / r ≤ 2.01 := by rw [div_le_iff₀ hr0]; linarith
  have e : 2 * b₃ + 8 * 3 * ((2 * r + 6) * b₃) / r + 8 * 3 * (3 * (2 * r + 5)) *
      ((2 * r + 6) * b₃) / r ^ 2 =
      (2 + 24 * ((2 * r + 6) / r) + 72 * (((2 * r + 5) / r) * ((2 * r + 6) / r))) *
        (E ^ 2 * B) := by
    rw [hb₃]; field_simp; ring
  have h1 : ((2 * r + 5) / r) * ((2 * r + 6) / r) ≤ 2.01 * 2.01 :=
    mul_le_mul k5' k6' (by positivity) (by norm_num)
  have h' : 2 + 24 * ((2 * r + 6) / r) + 72 * (((2 * r + 5) / r) * ((2 * r + 6) / r)) ≤
      341.3 := by
    norm_num at h1 k6' ⊢; linarith
  rw [e]
  exact mul_le_mul_of_nonneg_right h' (by positivity)

/-- The linear contributions for the second radius `r' = 1/E`, with `s ≤ 2 E B`. -/
theorem rn1_lin_small {s : ℝ} (hr : 600 ≤ r) (hE : 0 < E) (hrE : r * E ≤ 1 / 80) (hB : 0 < B)
    (hs : s ≤ 2 * (E * B)) :
    3 * (2 * (1 / E) + 5) * s ≤ 12.01 * B ∧
      s + 2 * (3 * (2 * (1 / E) + 5)) * s / (1 / E) ≤ 26.02 * (E * B) ∧
      4 * 3 * s / (1 / E) + 4 * 3 * (3 * (2 * (1 / E) + 5)) * s / (1 / E) ^ 2 ≤
        168.03 * (E ^ 2 * B) := by
  have hEs := rn1_aux_E hr hE hrE
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 3 * (2 * (1 / E) + 5) * s ≤ 3 * (2 * (1 / E) + 5) * (2 * (E * B)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have e : 3 * (2 * (1 / E) + 5) * (2 * (E * B)) = (12 + 30 * E) * B := by
      field_simp; ring
    have h1 : 12 + 30 * E ≤ 12.01 := by norm_num at hEs ⊢; linarith
    have := mul_le_mul_of_nonneg_right h1 hB.le
    linarith
  · have e : s + 2 * (3 * (2 * (1 / E) + 5)) * s / (1 / E) = s * (13 + 30 * E) := by
      field_simp; ring
    rw [e]
    have h0 : s * (13 + 30 * E) ≤ 2 * (E * B) * (13 + 30 * E) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    have h1 : 2 * (13 + 30 * E) ≤ 26.02 := by norm_num at hEs ⊢; linarith
    have := mul_le_mul_of_nonneg_right h1 (mul_pos hE hB).le
    linarith
  · have e : 4 * 3 * s / (1 / E) + 4 * 3 * (3 * (2 * (1 / E) + 5)) * s / (1 / E) ^ 2 =
        s * E * (84 + 180 * E) := by
      field_simp; ring
    rw [e]
    have h0 : s * E * (84 + 180 * E) ≤ 2 * (E * B) * E * (84 + 180 * E) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hE.le) (by positivity)
    have e2 : 2 * (E * B) * E * (84 + 180 * E) = 2 * (84 + 180 * E) * (E ^ 2 * B) := by ring
    have h1 : 2 * (84 + 180 * E) ≤ 168.03 := by norm_num at hEs ⊢; linarith
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ E ^ 2 * B)
    linarith

/-- The linear contributions for the second radius `r' = N/5`, with `N E ≤ 5` and
`s ≤ 2 (N + 3) E² B`. -/
theorem rn1_lin_large {s : ℝ} (hr : 600 ≤ r) (hE : 0 < E) (hrE : r * E ≤ 1 / 80) (hB : 0 < B)
    (hN : r ≤ N) (hNE : N * E ≤ 5) (hs : s ≤ 2 * ((N + 3) * (E ^ 2 * B))) :
    3 * (2 * (N / 5) + 5) * s ≤ 60.01 * B ∧
      s + 2 * (3 * (2 * (N / 5) + 5)) * s / (N / 5) ≤ 130.02 * (E * B) ∧
      4 * 3 * s / (N / 5) + 4 * 3 * (3 * (2 * (N / 5) + 5)) * s / (N / 5) ^ 2 ≤
        864 * (E ^ 2 * B) := by
  have hEs := rn1_aux_E hr hE hrE
  have hN0 : 0 < N := by linarith
  have hNs : 0 ≤ N * E := mul_nonneg hN0.le hE.le
  refine ⟨?_, ?_, ?_⟩
  · have h0 : 3 * (2 * (N / 5) + 5) * s ≤
        3 * (2 * (N / 5) + 5) * (2 * ((N + 3) * (E ^ 2 * B))) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    have e : 3 * (2 * (N / 5) + 5) * (2 * ((N + 3) * (E ^ 2 * B))) =
        (2.4 * (N * E) ^ 2 + 37.2 * ((N * E) * E) + 90 * (E * E)) * B := by ring
    have h1 : (N * E) ^ 2 ≤ 5 ^ 2 := pow_le_pow_left₀ hNs hNE 2
    have h2 : (N * E) * E ≤ 5 / 48000 := by
      calc (N * E) * E ≤ 5 * E := mul_le_mul_of_nonneg_right hNE hE.le
        _ ≤ 5 / 48000 := by linarith
    have h3 : E * E ≤ 1 / 48000 := by
      calc E * E ≤ 1 * E := mul_le_mul_of_nonneg_right (by linarith) hE.le
        _ ≤ 1 / 48000 := by linarith
    have h4 : 2.4 * (N * E) ^ 2 + 37.2 * ((N * E) * E) + 90 * (E * E) ≤ 60.01 := by
      norm_num at h1 h2 h3 ⊢; linarith
    have := mul_le_mul_of_nonneg_right h4 hB.le
    linarith
  · have e : s + 2 * (3 * (2 * (N / 5) + 5)) * s / (N / 5) = s * (13 + 150 / N) := by
      field_simp; ring
    rw [e]
    have h1 : s * (13 + 150 / N) ≤ 2 * ((N + 3) * (E ^ 2 * B)) * (13 + 150 / N) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    have e2 : 2 * ((N + 3) * (E ^ 2 * B)) * (13 + 150 / N) =
        2 * (13 * (N * E) + 189 * E + 450 * (E / N)) * (E * B) := by
      field_simp; ring
    have h2 : E / N ≤ E / 600 := div_le_div_of_nonneg_left hE.le (by norm_num) (by linarith)
    have h4 : 2 * (13 * (N * E) + 189 * E + 450 * (E / N)) ≤ 130.02 := by
      norm_num at hEs h2 ⊢; linarith
    have := mul_le_mul_of_nonneg_right h4 (mul_pos hE hB).le
    linarith
  · have e : 4 * 3 * s / (N / 5) + 4 * 3 * (3 * (2 * (N / 5) + 5)) * s / (N / 5) ^ 2 =
        s * (420 / N + 4500 / N ^ 2) := by
      field_simp; ring
    rw [e]
    have h1 : s * (420 / N + 4500 / N ^ 2) ≤
        2 * ((N + 3) * (E ^ 2 * B)) * (420 / N + 4500 / N ^ 2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    have e2 : 2 * ((N + 3) * (E ^ 2 * B)) * (420 / N + 4500 / N ^ 2) =
        2 * (420 + 5760 / N + 13500 / N ^ 2) * (E ^ 2 * B) := by
      field_simp; ring
    have hN2 : (600 : ℝ) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have h2 : 5760 / N ≤ 5760 / 600 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 13500 / N ^ 2 ≤ 13500 / 600 ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hN2
    have h4 : 2 * (420 + 5760 / N + 13500 / N ^ 2) ≤ 864 := by norm_num at h2 h3 ⊢; linarith
    have := mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ E ^ 2 * B)
    linarith

/-- **The numerics of the small-polymer construction** ([RN1, proof of
prop:rg-small-polymer-representatives]) in three dimensions (`d = 3`), in the units
`B = Λ₃ θ₁`, `E = e_k^ε`: with `r ≥ 600`, `r E ≤ 1/80`, `r ≤ N`, `b₂ ≤ E B`, `b₃ = E² B` and the
second radius `r' = min(1/E, N/5)`, the bounds of the construction are at most `64 B`,
`137 E B`, `1382 E² B`. -/
theorem rn1_global_bounds {d : ℝ} (hd : d = 3) (hr : 600 ≤ r) (hE : 0 < E)
    (hrE : r * E ≤ 1 / 80) (hB : 0 < B) (hN : r ≤ N) (hb₂ : b₂ ≤ E * B)
    (hb₃ : b₃ = E ^ 2 * B) :
    2 * (d * (2 * r + 5)) * ((2 * r + 6) * b₃) +
        d * (2 * min (1 / E) (N / 5) + 5) * (2 * min b₂ (d * (N / 3 + 1) * b₃)) ≤ 64 * B ∧
      2 * ((2 * r + 6) * b₃) + 4 * (d * (2 * r + 5)) * ((2 * r + 6) * b₃) / r +
        (2 * min b₂ (d * (N / 3 + 1) * b₃) + 2 * (d * (2 * min (1 / E) (N / 5) + 5)) *
          (2 * min b₂ (d * (N / 3 + 1) * b₃)) / min (1 / E) (N / 5)) ≤ 137 * (E * B) ∧
      2 * b₃ + 8 * d * ((2 * r + 6) * b₃) / r + 8 * d * (d * (2 * r + 5)) *
        ((2 * r + 6) * b₃) / r ^ 2 +
          (4 * d * (2 * min b₂ (d * (N / 3 + 1) * b₃)) / min (1 / E) (N / 5) +
            4 * d * (d * (2 * min (1 / E) (N / 5) + 5)) * (2 * min b₂ (d * (N / 3 + 1) * b₃)) /
              min (1 / E) (N / 5) ^ 2) ≤ 1382 * (E ^ 2 * B) := by
  subst hd
  have R₁ := rn1_rem₁ hr hE hrE hB hb₃
  have R₂ := rn1_rem₂ hr hE hrE hB hb₃
  have R₃ := rn1_rem₃ (E := E) hr hB hb₃
  have hEB0 : 0 < E * B := mul_pos hE hB
  have hE2B0 : 0 < E ^ 2 * B := by positivity
  have hN0 : 0 < N := by linarith
  rcases le_total (1 / E) (N / 5) with hcase | hcase
  · rw [min_eq_left hcase]
    obtain ⟨P₁, P₂, P₃⟩ := rn1_lin_small (s := 2 * min b₂ (3 * (N / 3 + 1) * b₃)) hr hE hrE hB
      (by gcongr; exact (min_le_left _ _).trans hb₂)
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [min_eq_right hcase]
    have hNE : N * E ≤ 5 := by
      rw [div_le_div_iff₀ (by norm_num) hE] at hcase; linarith
    obtain ⟨P₁, P₂, P₃⟩ := rn1_lin_large (s := 2 * min b₂ (3 * (N / 3 + 1) * b₃)) hr hE hrE hB
      hN hNE (by gcongr; exact (min_le_right _ _).trans (le_of_eq (by rw [hb₃]; ring)))
    exact ⟨by linarith, by linarith, by linarith⟩

end Numerics

section Parameters

variable {L : ℕ} {ε : ℝ}

/-- The large-`L` condition `L^{1/8 - 3ε̄/2} ≥ 2400` of [RN1, eq:rg-contraction-parameters]
gives `L ≥ 2400`. -/
theorem le_of_le_rpow_large (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) :
    2400 ≤ (L : ℝ) := by
  by_contra h
  push Not at h
  rcases lt_or_ge (L : ℝ) 1 with h1 | h1
  · have := Real.rpow_lt_one (Nat.cast_nonneg L) h1 (by norm_num : (0 : ℝ) < 1 / 8 - 3 / 400)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (1 : ℝ) / 8 - 3 / 400 ≤ 1)
    rw [Real.rpow_one] at this
    linarith

theorem le_rpow_of_le_rpow_large (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (hεbar : ε ≤ 1 / 200) {x : ℝ} (hx : 1 / 8 - 3 * ε / 2 ≤ x) : 2400 ≤ (L : ℝ) ^ x := by
  have hL1 : (1 : ℝ) ≤ L := by linarith [le_of_le_rpow_large hL]
  exact hL.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))

theorem rpow_mul_rpow_le_of_large (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (hεbar : ε ≤ 1 / 200) :
    (L : ℝ) ^ (7 / 4 : ℝ) * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) ≤ 1 / 2400 := by
  have hL0 : (0 : ℝ) < L := by linarith [le_of_le_rpow_large hL]
  rw [← Real.rpow_add hL0,
    show (7 / 4 : ℝ) + (-15 / 8 + 3 * ε / 2) = -(1 / 8 - 3 * ε / 2) by ring,
    Real.rpow_neg hL0.le]
  have h := le_rpow_of_le_rpow_large hL hεbar (x := 1 / 8 - 3 * ε / 2) le_rfl
  exact (inv_anti₀ (by norm_num) h).trans (by norm_num)

theorem mul_rpow_le_of_le_eps {M : ℕ} {e : ℝ} (he : 0 < e) (hε : 0 < ε) (hL1 : (1 : ℝ) ≤ L)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) :
    (2 * L * M : ℝ) * e ^ ε ≤ 1 / 80 := by
  have h1 : (L : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) := Real.self_le_rpow_of_one_le hL1 (by linarith)
  have hME : 0 ≤ (M : ℝ) * e ^ ε :=
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos he ε).le
  have h2 : (L : ℝ) * ((M : ℝ) * e ^ ε) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * ((M : ℝ) * e ^ ε) :=
    mul_le_mul_of_nonneg_right h1 hME
  have e1 : (2 * L * M : ℝ) * e ^ ε = 2 * ((L : ℝ) * ((M : ℝ) * e ^ ε)) := by ring
  have e2 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε =
      160 * ((L : ℝ) ^ (1 + 3 * ε / 2) * ((M : ℝ) * e ^ ε)) := by ring
  rw [e1]
  rw [e2] at h160
  linarith

/-- **The external bounds** ([RN1, proof of prop:rg-small-polymer-representatives]):
`d (2r + 5) c₂ ≤ L^{-7/4} d₁ / 2` and `c₂ + 2 d (2r + 5) c₂ / r ≤ L^{-7/4} d₂ / 2` for `d = 3`,
`c₂ = L^{-2+3ε/2} d₂`, `d₂ = E d₁`. -/
theorem rn1_ext_bounds {d r E d₁ d₂ c₂ : ℝ} (hd : d = 3)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200)
    (hr : 600 ≤ r) (hE : 0 < E) (hrE : r * E ≤ 1 / 80) (hd₁ : 0 < d₁) (hd₂ : d₂ = E * d₁)
    (hc₂ : c₂ = (L : ℝ) ^ (-2 + 3 * ε / 2) * d₂) :
    d * (2 * r + 5) * c₂ ≤ (L : ℝ) ^ (-7 / 4 : ℝ) * d₁ / 2 ∧
      c₂ + 2 * (d * (2 * r + 5)) * c₂ / r ≤ (L : ℝ) ^ (-7 / 4 : ℝ) * d₂ / 2 := by
  subst hd hc₂ hd₂
  have hL1 : (1 : ℝ) ≤ L := by linarith [le_of_le_rpow_large hL]
  have hL0 : (0 : ℝ) < L := by linarith
  have hr0 : 0 < r := by linarith
  have hEs := rn1_aux_E hr hE hrE
  set P := (L : ℝ) ^ (-2 + 3 * ε / 2) with hP
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hsplit : (L : ℝ) ^ (-7 / 4 : ℝ) = P * (L : ℝ) ^ (1 / 4 - 3 * ε / 2) := by
    rw [hP, ← Real.rpow_add hL0]; ring_nf
  have hbig := le_rpow_of_le_rpow_large hL hεbar (x := 1 / 4 - 3 * ε / 2) (by linarith)
  rw [hsplit]
  constructor
  · have k : 3 * (2 * r + 5) * E ≤ 1 / 2 := by
      have : 3 * (2 * r + 5) * E = 6 * (r * E) + 15 * E := by ring
      rw [this]; linarith
    calc 3 * (2 * r + 5) * (P * (E * d₁)) = (3 * (2 * r + 5) * E) * (P * d₁) := by ring
      _ ≤ 1 / 2 * (P * d₁) := mul_le_mul_of_nonneg_right k (by positivity)
      _ ≤ (L : ℝ) ^ (1 / 4 - 3 * ε / 2) / 2 * (P * d₁) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = P * (L : ℝ) ^ (1 / 4 - 3 * ε / 2) * d₁ / 2 := by ring
  · have k : 1 + 6 * ((2 * r + 5) / r) ≤ 13.1 := by
      have : (2 * r + 5) / r ≤ 2.01 := by rw [div_le_iff₀ hr0]; linarith
      linarith
    have e : P * (E * d₁) + 2 * (3 * (2 * r + 5)) * (P * (E * d₁)) / r =
        (1 + 6 * ((2 * r + 5) / r)) * (P * (E * d₁)) := by field_simp; ring
    rw [e]
    calc (1 + 6 * ((2 * r + 5) / r)) * (P * (E * d₁)) ≤ 13.1 * (P * (E * d₁)) :=
          mul_le_mul_of_nonneg_right k (by positivity)
      _ ≤ (L : ℝ) ^ (1 / 4 - 3 * ε / 2) / 2 * (P * (E * d₁)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = P * (L : ℝ) ^ (1 / 4 - 3 * ε / 2) * (E * d₁) / 2 := by ring

/-- **The radii** ([RN1, proof of prop:rg-small-polymer-representatives]): `r = 2 L M ≥ 600`,
`r ≤ ℓ`, `r ≤ r' = min(e^{-ε}, ℓ/5)`, and the boxes of radius `2 r' + 3` and `4 L M + 6` (in
cells) do not wrap around the torus of side `ℓ ≥ 13 L² M`. -/
theorem rn1_radii {n L M N E : ℝ} (hn : 1 ≤ n) (hL : 2400 ≤ L) (hM : 1 ≤ M)
    (hN : 13 * L ^ 2 * M ≤ N) (hE : 0 < E) (hrE : 2 * L * M * E ≤ 1 / 80) :
    600 ≤ 2 * L * M ∧ 2 * L * M ≤ N ∧ 2 * L * M ≤ min (1 / E) (N / 5) ∧
      2 * (2 * n * min (1 / E) (N / 5) + 2 * n + 3) < n * N ∧
      2 * n * (2 * L * M) + 2 * n + 3 ≤ n * (4 * L * M + 6) ∧
      2 * (n * (4 * L * M + 6)) < n * N := by
  have hLM : L ≤ L * M := le_mul_of_one_le_right (by linarith) hM
  have hLM' : L * M ≤ L * (L * M) := le_mul_of_one_le_left (by nlinarith) (by linarith)
  have hL2 : L ^ 2 * M = L * (L * M) := by ring
  have hN' : 13 * (L * M) ≤ N := by nlinarith
  have hmin : 2 * L * M ≤ 1 / E := by rw [le_div_iff₀ hE]; linarith
  refine ⟨by linarith, by linarith, le_min hmin (by linarith), ?_, by linarith, ?_⟩
  · have h1 : min (1 / E) (N / 5) ≤ N / 5 := min_le_right _ _
    have h2 : n * min (1 / E) (N / 5) ≤ n * (N / 5) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : n * 50 < n * N := mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith
  · have h3 : n * (8 * (L * M) + 12) < n * N :=
      mul_lt_mul_of_pos_left (by linarith) (by linarith)
    linarith

/-- **The analytic disk** ([RN1, eq:rg-small-polymer-analytic-disk]): if `X Λ < 1/1382` and
`X Y < 2`, then for `|t| ≤ X` the multiples of fields with the bounds `64, 137, 1382 × Λ θᵢ` and
`Y d₁ / 2, Y d₂ / 2` lie in the global domains (strict bounds) `θᵢ, dᵢ`. -/
theorem rn1_disk {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ}
    {α X Y Λ θ₁ θ₂ θ₃ d₁ d₂ : ℝ} (hΛ : 0 ≤ Λ) (hY : 0 ≤ Y) (hXΛ : X * Λ < 1 / 1382)
    (hXY : X * Y < 2) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) (hd₁ : 0 < d₁)
    (hd₂ : 0 < d₂) {Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hAb : IsLocallyRegular n Set.univ α (64 * Λ * θ₁) (137 * Λ * θ₂) (1382 * Λ * θ₃) Ab)
    (hCb : IsDifferenceBounded n (Y * d₁ / 2) (Y * d₂ / 2) Cb) {t : ℂ} (ht : ‖t‖ ≤ X) :
    (t • Ab, t • Cb) ∈ globalDomain (ι := ι) n N α θ₁ θ₂ θ₃ d₁ d₂ := by
  have hΛt : ‖t‖ * Λ < 1 / 1382 := (mul_le_mul_of_nonneg_right ht hΛ).trans_lt hXΛ
  have hYt : ‖t‖ * Y < 2 := (mul_le_mul_of_nonneg_right ht hY).trans_lt hXY
  have k (c θ : ℝ) (hc : c ≤ 1382) (hθ : 0 < θ) : ‖t‖ * (c * Λ * θ) < θ := by
    have h1 : ‖t‖ * (c * Λ * θ) = (‖t‖ * Λ) * (c * θ) := by ring
    have h2 : (‖t‖ * Λ) * (c * θ) ≤ (‖t‖ * Λ) * (1382 * θ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hθ.le)
        (mul_nonneg (norm_nonneg _) hΛ)
    have h3 : (‖t‖ * Λ) * (1382 * θ) < 1 / 1382 * (1382 * θ) :=
      mul_lt_mul_of_pos_right hΛt (by positivity)
    rw [h1]; linarith
  have k' (θ : ℝ) (hθ : 0 < θ) : ‖t‖ * (Y * θ / 2) < θ := by
    have : ‖t‖ * (Y * θ / 2) = (‖t‖ * Y) * θ / 2 := by ring
    rw [this]
    have := mul_lt_mul_of_pos_right hYt hθ
    linarith
  exact smul_mem_globalDomain n N hAb hCb (k 64 θ₁ (by norm_num) hθ₁)
    (k 137 θ₂ (by norm_num) hθ₂) (k 1382 θ₃ (by norm_num) hθ₃) (k' d₁ hd₁) (k' d₂ hd₂)

/-- Negative powers of a large `L`: `L^x ≤ 1/2400` for `x ≤ -(1/8 - 3ε/2)`. -/
theorem rpow_le_of_le_rpow_large (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (hεbar : ε ≤ 1 / 200) {x : ℝ} (hx : x ≤ -(1 / 8 - 3 * ε / 2)) : (L : ℝ) ^ x ≤ 1 / 2400 := by
  have hL1 : (1 : ℝ) ≤ L := by linarith [le_of_le_rpow_large hL]
  have hL0 : (0 : ℝ) < L := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le hL1 hx).trans ?_
  rw [Real.rpow_neg hL0.le]
  exact (inv_anti₀ (by norm_num) (le_rpow_of_le_rpow_large hL hεbar le_rfl)).trans (by norm_num)

/-- The charge is below one: `160 L^{1+3ε/2} M e^ε ≤ 1` forces `e < 1`. -/
theorem rn1_e_lt_one {M : ℕ} {e : ℝ} (hε : 0 < ε) (hL1 : (1 : ℝ) ≤ L) (hM : (1 : ℝ) ≤ M)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) : e < 1 := by
  by_contra h
  push Not at h
  have h1 : (1 : ℝ) ≤ e ^ ε := Real.one_le_rpow h hε.le
  have h2 : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) := Real.one_le_rpow hL1 (by linarith)
  have h3 : (1 : ℝ) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hM) h1
  have e1 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε =
      160 * ((L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε) := by ring
  linarith

/-- **The first leg bound** ([RN1, proof of prop:rg-small-polymer-kernel-comparison]):
`e b₁ · 9 L M ≤ 1` for `b₁ = L^{-7/8+ε/2} e^{-3/4+ε}`, from `160 L^{1+3ε/2} M e^ε ≤ 1`. -/
theorem rn1_leg₁ {M : ℕ} {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 < ε) (hL1 : (1 : ℝ) ≤ L)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) :
    e * ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε)) * (9 * L * M) ≤ 1 := by
  have hL0 : (0 : ℝ) < L := by linarith
  have h1 : e * e ^ (-3 / 4 + ε) = e ^ ((1 : ℝ) / 4) * e ^ ε := by
    rw [← Real.rpow_add he,
      ← Real.rpow_one_add' he.le (ne_of_gt (by linarith : (0 : ℝ) < 1 + (-3 / 4 + ε)))]
    congr 1
    ring
  have h2 : (L : ℝ) * (L : ℝ) ^ (-7 / 8 + ε / 2) = (L : ℝ) ^ (1 / 8 + ε / 2) := by
    rw [← Real.rpow_one_add' hL0.le
      (ne_of_gt (by linarith : (0 : ℝ) < 1 + (-7 / 8 + ε / 2)))]
    congr 1
    ring
  have h3 : (L : ℝ) ^ (1 / 8 + ε / 2) ≤ (L : ℝ) ^ (1 + 3 * ε / 2) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have h4 : e ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one he.le he1 (by norm_num)
  have hE0 : 0 < e ^ ε := Real.rpow_pos_of_pos he ε
  have e1 : e * ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε)) * (9 * L * M) =
      9 * ((L : ℝ) * (L : ℝ) ^ (-7 / 8 + ε / 2)) * M * (e * e ^ (-3 / 4 + ε)) := by ring
  rw [e1, h1, h2]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h5 : (L : ℝ) ^ (1 / 8 + ε / 2) * M * (e ^ ((1 : ℝ) / 4) * e ^ ε) ≤
      (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by
    have hA : 0 ≤ (L : ℝ) ^ (1 / 8 + ε / 2) := (Real.rpow_pos_of_pos hL0 _).le
    calc (L : ℝ) ^ (1 / 8 + ε / 2) * M * (e ^ ((1 : ℝ) / 4) * e ^ ε)
        ≤ (L : ℝ) ^ (1 / 8 + ε / 2) * M * (1 * e ^ ε) := by gcongr
      _ ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by
          rw [one_mul]; gcongr
  have hB0 : 0 ≤ (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε := by positivity
  have e2 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε =
      160 * ((L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε) := by ring
  have e3 : 9 * (L : ℝ) ^ (1 / 8 + ε / 2) * M * (e ^ ((1 : ℝ) / 4) * e ^ ε) =
      9 * ((L : ℝ) ^ (1 / 8 + ε / 2) * M * (e ^ ((1 : ℝ) / 4) * e ^ ε)) := by ring
  rw [e3]
  linarith

/-- **The second leg bound** ([RN1, proof of prop:rg-small-polymer-kernel-comparison]):
`e c₁ · 9 L M ≤ 1` for `c₁ = L^{-1+ε} e^{-1+2ε}`, from `9 M L^ε e^{2ε} ≤ 1`. -/
theorem rn1_leg₃ {M : ℕ} {e : ℝ} (he : 0 < e) (hε : 0 < ε) (hL0 : (0 : ℝ) < L)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1) :
    e * ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε)) * (9 * L * M) ≤ 1 := by
  have h1 : e * e ^ (-1 + 2 * ε) = e ^ (2 * ε) := by
    rw [← Real.rpow_one_add' he.le (ne_of_gt (by linarith : (0 : ℝ) < 1 + (-1 + 2 * ε)))]
    congr 1
    ring
  have h2 : (L : ℝ) * (L : ℝ) ^ (-1 + ε) = (L : ℝ) ^ ε := by
    rw [← Real.rpow_one_add' hL0.le (ne_of_gt (by linarith : (0 : ℝ) < 1 + (-1 + ε)))]
    congr 1
    ring
  have e1 : e * ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε)) * (9 * L * M) =
      9 * M * ((L : ℝ) * (L : ℝ) ^ (-1 + ε)) * (e * e ^ (-1 + 2 * ε)) := by ring
  rw [e1, h1, h2]
  exact h9

/-- Room for the constants of the first connection: `4 b₁ + 64 Λ₃ θ₁ < θ₁`. -/
theorem rn1_K₁_room (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hε : 0 < ε)
    (hεbar : ε ≤ 1 / 200) {θ : ℝ} (hθ : 0 < θ) :
    4 * ((L : ℝ) ^ (-7 / 8 + ε / 2) * θ) < θ - 64 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * θ := by
  have h1 := rpow_le_of_le_rpow_large hL hεbar (x := -7 / 8 + ε / 2) (by linarith)
  have h2 := rpow_le_of_le_rpow_large hL hεbar (x := -15 / 8 + 3 * ε / 2) (by linarith)
  have h3 : 4 * (L : ℝ) ^ (-7 / 8 + ε / 2) + 64 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) < 1 := by
    linarith
  have := mul_lt_mul_of_pos_right h3 hθ
  linarith

/-- Room for the constants of the external connection: `4 c₁ + L^{-7/4} d₁ / 2 < d₁`. -/
theorem rn1_K₂_room (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (hε : 0 < ε)
    (hεbar : ε ≤ 1 / 200) {d : ℝ} (hd : 0 < d) :
    4 * ((L : ℝ) ^ (-1 + ε) * d) < d - (L : ℝ) ^ (-7 / 4 : ℝ) * d / 2 := by
  have h1 := rpow_le_of_le_rpow_large hL hεbar (x := -1 + ε) (by linarith)
  have h2 := rpow_le_of_le_rpow_large hL hεbar (x := -7 / 4) (by linarith)
  have h3 : 4 * (L : ℝ) ^ (-1 + ε) + (L : ℝ) ^ (-7 / 4 : ℝ) / 2 < 1 := by linarith
  have := mul_lt_mul_of_pos_right h3 hd
  linarith

/-- The scaled thresholds lie below the unscaled ones: `L^x θ ≤ θ` for `x ≤ 0`. -/
theorem rpow_mul_le_self (hL1 : (1 : ℝ) ≤ L) {x θ : ℝ} (hx : x ≤ 0) (hθ : 0 ≤ θ) :
    (L : ℝ) ^ x * θ ≤ θ :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos hL1 hx) hθ).trans
    (le_of_eq (one_mul θ))

theorem two_mul_abs_re_add_abs_im_le (z : ℂ) : 2 * (|z.re| + |z.im|) ≤ 4 * ‖z‖ := by
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  linarith

/-- A reading `q K · y` of a constant with `|K_σ| ≤ B` at a point with `∑ |y_σ| ≤ R` is at most
`1` when `q B R ≤ 1`. -/
theorem abs_mul_sum_le_one {ι : Type*} [Fintype ι] {K y : ι → ℝ} {q B R : ℝ} (hq : 0 ≤ q)
    (hB : 0 ≤ B) (hK : ∀ σ, |K σ| ≤ B) (hy : ∑ σ, |y σ| ≤ R) (hqBR : q * B * R ≤ 1) :
    |q * ∑ σ, K σ * y σ| ≤ 1 := by
  have h1 : |∑ σ, K σ * y σ| ≤ B * ∑ σ, |y σ| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hK σ) (abs_nonneg _)
  rw [abs_mul, abs_of_nonneg hq]
  calc q * |∑ σ, K σ * y σ| ≤ q * (B * R) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hy hB)) hq
    _ = q * B * R := by ring
    _ ≤ 1 := hqBR

end Parameters

/-! ### RNM1 Proposition 5.1 -/

section SmallPolymer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N L M : ℕ} [NeZero n] [NeZero N]
  {ε α e : ℝ}

/-- **The construction of RNM1 Proposition 5.1 at the fine scale** (reduction of [RN1,
prop:rg-small-polymer-representatives] to the scaled thresholds; the proposition at its own
hypotheses `(𝒜, 𝒞) ∈ R̃_{k+1} × 𝔛_{k+1}`, `X` small, is
`exists_smallPolymerRepresentative_of_mem_connectionDomain`): global representatives around a
centre. In three dimensions, under the conditions
`0 < ε ≤ 1/200`, `0 ≤ α ≤ 1`, `L^{1/8 - 3/400} ≥ 2400`, `160 L^{1 + 3ε/2} M e^ε ≤ 1` and
`ℓ ≥ 13 L² M` of [RN1, eq:rg-contraction-parameters] (`ℓ = N` the side of the torus in units of
the cells of side `n`), let the scaled first connection `𝒜_L = A₀ + A₁` have `A₀` real, `A₁`
regular with the bounds `b₁`, `b₂ = L^{-15/8+ε} θ₂`, `b₃ = L^{-15/8+3ε/2} θ₃`
([RN1, eq:rg-scaled-field-thresholds]: `b₁ < L^{-7/8+ε/2} θ₁` there; the construction uses no
bound on `b₁`), and `A₀` real-gauge equivalent to a field with these bounds on the box of offsets
of radius `n (4 L M + 6)` (the box `K(c_*, 2r + 6)`, `r = 2 L M`) around every site; let the
scaled external connection `𝒞_L` have the bounds `c₁`, `L^{-2+3ε/2} d₂`
([RN1, eq:rg-scaled-external-thresholds], `c₁ < L^{-1+ε} d₁` there); `θᵢ = e^{-3/4 + iε}`,
`d₁ = e^{-1+2ε}`, `d₂ = e^{-1+3ε}`. For every centre `c` there are a real gauge `λ_*`, constant
fields `𝒦₁, 𝒦₂` and global fields `𝒜^b, 𝒞^b` with

* `𝒜_L - ∇λ_* = 𝒜^b + 𝒦₁` and `𝒞_L = 𝒞^b + 𝒦₂` on every bond whose site has
  `|· - c|_∞ + 1 ≤ n r` ([RN1, eq:rg-small-polymer-gauge-identity]);
* `𝒜^b` regular on the whole torus with the bounds `64, 137, 1382 × L^{-15/8+3ε/2} θᵢ`, and
  `𝒞^b` with supremum and difference bounds `L^{-7/4} d₁ / 2`, `L^{-7/4} d₂ / 2`
  ([RN1, eq:rg-small-polymer-global-bounds], closed bounds, the external ones halved);
* `n |𝒦₁| ≤ b₁`, `n |𝒦₂| ≤ c₁` ([RN1, eq:rg-small-polymer-constant-bounds] for `b₁`, `c₁` below
  the thresholds);
* `(t 𝒜^b, t 𝒞^b) ∈ R_k × 𝔛_k` for `|t| ≤ 3/2 · L^{7/4}`
  ([RN1, eq:rg-small-polymer-analytic-disk] on a larger disk);
* `𝒞^b = 𝒦₂ = 0` when `𝒞_L = 0`. -/
theorem exists_smallPolymerRepresentative (hι : Fintype.card ι = 3) (hε : 0 < ε)
    (hεbar : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 < e)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1) (hM : 0 < M)
    (hN : 13 * L ^ 2 * M ≤ N)
    {b₁ c₁ : ℝ} {AL A₀ A₁ CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hAL : AL = A₀ + A₁)
    (hA₀ : ∀ l, (A₀ l).im = 0)
    (hA₁ : IsLocallyRegular n Set.univ α b₁ ((L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε))
      ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε)) A₁)
    (hloc : ∀ y₀, ∃ ν : (ι → ZMod (n * N)) → ℝ,
      IsLocallyRegular n (offsetBox y₀ (n * (4 * L * M + 6))) α b₁
        ((L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε))
        ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε))
        fun l ↦ A₀ l - (gradient (Pi.single · 1) ν l : ℂ))
    (hC : IsDifferenceBounded n c₁ ((L : ℝ) ^ (-2 + 3 * ε / 2) * e ^ (-1 + 3 * ε)) CL)
    (c : ι → ZMod (n * N)) :
    ∃ (lam : (ι → ZMod (n * N)) → ℝ) (K₁ K₂ : ι → ℂ)
      (Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ),
      (∀ l : LatticeLink (ι → ZMod (n * N)) ι,
        (∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M)) →
        AL l - (gradient (Pi.single · 1) lam l : ℂ) = Ab l + K₁ l.dir ∧
          CL l = Cb l + K₂ l.dir) ∧
      IsLocallyRegular n Set.univ α
        (64 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε))
        (137 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 2 * ε))
        (1382 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε)) Ab ∧
      IsDifferenceBounded n ((L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 2 * ε) / 2)
        ((L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 3 * ε) / 2) Cb ∧
      (∀ μ, (n : ℝ) * ‖K₁ μ‖ ≤ b₁) ∧ (∀ μ, (n : ℝ) * ‖K₂ μ‖ ≤ c₁) ∧
      (∀ t : ℂ, ‖t‖ ≤ 3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ) →
        (t • Ab, t • Cb) ∈ globalDomain (ι := ι) n N α (e ^ (-3 / 4 + ε))
          (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) ∧
      (CL = 0 → Cb = 0 ∧ K₂ = 0) := by
  have hL2400 := le_of_le_rpow_large hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.one_le
  have hd : (Fintype.card ι : ℝ) = 3 := by rw [hι]; norm_num
  have hE0 : 0 < e ^ ε := Real.rpow_pos_of_pos he ε
  have hθ₁0 : 0 < e ^ (-3 / 4 + ε) := Real.rpow_pos_of_pos he _
  have hd₁0 : 0 < e ^ (-1 + 2 * ε) := Real.rpow_pos_of_pos he _
  have hθ₂ : e ^ (-3 / 4 + 2 * ε) = e ^ ε * e ^ (-3 / 4 + ε) := by
    rw [← Real.rpow_add he]; ring_nf
  have hθ₃ : e ^ (-3 / 4 + 3 * ε) = (e ^ ε) ^ 2 * e ^ (-3 / 4 + ε) := by
    rw [sq, ← Real.rpow_add he, ← Real.rpow_add he]; ring_nf
  have hd₂ : e ^ (-1 + 3 * ε) = e ^ ε * e ^ (-1 + 2 * ε) := by
    rw [← Real.rpow_add he]; ring_nf
  have hΛ₂0 : 0 < (L : ℝ) ^ (-15 / 8 + ε) := Real.rpow_pos_of_pos hL0 _
  have hΛ₃0 : 0 < (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) := Real.rpow_pos_of_pos hL0 _
  have hP0 : 0 < (L : ℝ) ^ (-2 + 3 * ε / 2) := Real.rpow_pos_of_pos hL0 _
  -- the radii
  have hcast : ((2 * L * M : ℕ) : ℝ) = 2 * L * M := by push_cast; ring
  have hnN : ((n * N : ℕ) : ℝ) = n * N := by push_cast; ring
  have hrE : ((2 * L * M : ℕ) : ℝ) * e ^ ε ≤ 1 / 80 := by
    rw [hcast]; exact mul_rpow_le_of_le_eps he hε hL1 h160
  have hNR : (13 : ℝ) * L ^ 2 * M ≤ N := by exact_mod_cast hN
  have hrE' : 2 * (L : ℝ) * M * e ^ ε ≤ 1 / 80 := by rw [← hcast]; exact hrE
  obtain ⟨R₁, R₂, R₃, R₄, R₅, R₆⟩ := rn1_radii hnR hL2400 hMR hNR hE0 hrE'
  -- the numerics
  have hb₂ : (L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε) ≤
      e ^ ε * ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε)) := by
    rw [hθ₂]
    have := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : -15 / 8 + ε ≤ -15 / 8 + 3 * ε / 2))
      (mul_pos hE0 hθ₁0).le
    linarith
  have hb₃ : (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε) =
      (e ^ ε) ^ 2 * ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε)) := by
    rw [hθ₃]; ring
  obtain ⟨g₁, g₂, g₃⟩ := rn1_global_bounds (N := (N : ℝ)) (r := ((2 * L * M : ℕ) : ℝ))
    (b₂ := (L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε)) hd (by rw [hcast]; exact R₁) hE0
    hrE (mul_pos hΛ₃0 hθ₁0) (by rw [hcast]; exact R₂) hb₂ hb₃
  obtain ⟨s₁, s₂⟩ := rn1_ext_bounds (L := L) (r := ((2 * L * M : ℕ) : ℝ)) hd hL hε hεbar
    (by rw [hcast]; exact R₁) hE0 hrE hd₁0 hd₂ rfl
  have hT₁ := g₁.trans (le_of_eq (show 64 * ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) *
    e ^ (-3 / 4 + ε)) = 64 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε) by ring))
  have hT₂ := g₂.trans (le_of_eq (show 137 * (e ^ ε * ((L : ℝ) ^
    (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε))) =
      137 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 2 * ε) by rw [hθ₂]; ring))
  have hT₃ := g₃.trans (le_of_eq (show 1382 * ((e ^ ε) ^ 2 * ((L : ℝ) ^
    (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε))) =
      1382 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε) by rw [hθ₃]; ring))
  obtain ⟨lam, K₁, K₂, Ab, Cb, hid, hAb, hCb, hK₁, hK₂, h0⟩ :=
    LatticeGauge.Abelian.exists_globalRepresentative hα0 hα1 (mul_pos hΛ₂0
      (Real.rpow_pos_of_pos he _)).le (mul_pos hΛ₃0 (Real.rpow_pos_of_pos he _)).le
      (mul_pos hP0 (Real.rpow_pos_of_pos he _)).le (r := 2 * L * M)
      (Nat.mul_pos (Nat.mul_pos two_pos (by exact_mod_cast hL0)) hM) (by rw [hcast]; exact R₃)
      (by rw [hnN]; exact R₄) (by rw [hcast]; exact R₅) (by rw [hnN]; exact R₆) hAL hA₀ hA₁
      hloc hC hT₁ hT₂ hT₃ s₁ s₂ c
  refine ⟨lam, K₁, K₂, Ab, Cb, fun l hl ↦ hid l fun σ ↦ by rw [hcast]; exact hl σ, hAb, hCb,
    hK₁, hK₂, fun t ht ↦ ?_, h0⟩
  have hcanc : (L : ℝ) ^ (7 / 4 : ℝ) * (L : ℝ) ^ (-7 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hL0]; norm_num
  have hXΛ : 3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ) * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) < 1 / 1382 := by
    have := rpow_mul_rpow_le_of_large hL hεbar
    rw [mul_assoc]
    linarith
  have hXY : 3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ) * (L : ℝ) ^ (-7 / 4 : ℝ) < 2 := by
    rw [mul_assoc, hcanc]; norm_num
  exact rn1_disk hΛ₃0.le (Real.rpow_pos_of_pos hL0 _).le hXΛ hXY hθ₁0
    (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _) hd₁0 (Real.rpow_pos_of_pos he _) hAb
    hCb ht

end SmallPolymer

/-! ### The interface of RNM1 Proposition 5.2 -/

section Interface

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N L M : ℕ} [NeZero n] [NeZero N]
  {ε α e : ℝ}

/-- **RNM1 Proposition 5.1 in the form consumed by Proposition 5.2**
(`norm_repr_le_of_mem_activitySpace`): in three dimensions, under the conditions of
[RN1, eq:rg-contraction-parameters] (here `0 < ε ≤ 1/200`, `0 ≤ α ≤ 1`,
`L^{1/8 - 3/400} ≥ 2400`, `160 L^{1+3ε/2} M e^ε ≤ 1`, `9 M L^ε e^{2ε} ≤ 1`, `ℓ ≥ 13 L² M`), let
the scaled first connection lie in the gauge domain with the scaled thresholds `b₁, b₂, b₃` and
the `M`-cubes enlarged by `R₀ ≥ 4 L M + 7` blocks (the scaled coarse `□†`,
`IsLocallyGaugeRegular.scaled`, [RN1, eq:rg-scaled-domain-inclusion]), and the scaled
external connection in `𝔛` with `L^{-1+ε} d₁`, `L^{-2+3ε/2} d₂`. For a centre `c`, bonds
`near X` with `|· - c|_∞ + 1 ≤ 2 n L M` and legs `legs X` with sites within `ℓ¹` distance
`9 n L M` of `c` (the polymer geometry of [RN1, App. B]):

* `(𝒜_L, 𝒞_L)` lies in the connection domain `R̃_k × 𝔛_k` (radius `R₀`);
* there are global fields `𝒜^b` in the gauge domain of every radius with RNM1's printed bounds
  `s₁ = 64 L^{-15/8+3ε/2} θ₁`, `137 L^{-15/8+3ε/2} θ₂`, `1382 L^{-15/8+3ε/2} θ₃` and `𝒞^b` with
  `s₂ = L^{-7/4} d₁ / 2`, `L^{-7/4} d₂ / 2` ([RN1, eq:rg-small-polymer-global-bounds]), real
  constants `K = (K₁ᴿ, K₁ᴵ, K₂ᴿ, K₂ᴵ)` with `2 n (|K₁ᴿ| + |K₁ᴵ|) < θ₁ - s₁`,
  `2 n (|K₂ᴿ| + |K₂ᴵ|) < d₁ - s₂`, leg readings `|e K₁ᴵ · (y - c)|, |e K₂ᴵ · (y - c)| ≤ 1` (the sums
  are `legReading K c (site g) 1`, `legReading K c (site g) 3` by definition), and a real gauge
  `λ` with `𝒜^b + 𝒦₁ = 𝒜_L - ∇λ`, `𝒞^b + 𝒦₂ = 𝒞_L` on the bonds near `X` (the external gauge is
  `λ' = 0`);
* `(t 𝒜^b, t 𝒞^b) ∈ R_k × 𝔛_k` for `|t| ≤ 3/2 · L^{7/4}`;
* `𝒞^b = K₂ᴿ = K₂ᴵ = 0` when `𝒞_L = 0`. -/
theorem exists_smallPolymerRepresentative_premises {C G : Type*} (hι : Fintype.card ι = 3)
    (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (he : 0 < e)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1) (hM : 0 < M) (hN : 13 * L ^ 2 * M ≤ N)
    {R₀ : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀) {AL CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : AL ∈ gaugeDomain n N M R₀ α ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε))
      ((L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε))
      ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε)))
    (hC : CL ∈ differenceDomain n ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε))
      ((L : ℝ) ^ (-2 + 3 * ε / 2) * e ^ (-1 + 3 * ε)))
    (c : ι → ZMod (n * N)) (X : Finset C)
    (near : Finset C → Set (LatticeLink (ι → ZMod (n * N)) ι)) (legs : Finset C → Set G)
    (site : G → ι → ZMod (n * N))
    (hnear : ∀ l ∈ near X, ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M))
    (hlegs : ∀ g ∈ legs X, ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ n * (9 * L * M)) :
    (AL, CL) ∈ connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ∧
    ∃ (Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ) (K : Fin 4 → ι → ℝ)
      (lam : (ι → ZMod (n * N)) → ℝ),
      (∀ R : ℝ, IsLocallyGaugeRegular n N M R α
        (64 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε))
        (137 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 2 * ε))
        (1382 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε)) Ab) ∧
      IsDifferenceBounded n ((L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 2 * ε) / 2)
        ((L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 3 * ε) / 2) Cb ∧
      (∀ μ, (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|)) <
        e ^ (-3 / 4 + ε) - 64 * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + ε)) ∧
      (∀ μ, (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|)) <
        e ^ (-1 + 2 * ε) - (L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 2 * ε) / 2) ∧
      (∀ g ∈ legs X, |e * ∑ σ, K 1 σ * ((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ 1) ∧
      (∀ g ∈ legs X, |e * ∑ σ, K 3 σ * ((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ 1) ∧
      (∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
        AL l - (gradient (Pi.single · 1) lam l : ℂ)) ∧
      (∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) = CL l) ∧
      (∀ t : ℂ, ‖t‖ ≤ 3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ) →
        (t • Ab, t • Cb) ∈ globalDomain (ι := ι) n N α (e ^ (-3 / 4 + ε))
          (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) ∧
      (CL = 0 → Cb = 0 ∧ K 2 = 0 ∧ K 3 = 0) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hL2400 := le_of_le_rpow_large hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hNR : (13 : ℝ) * L ^ 2 * M ≤ N := by exact_mod_cast hN
  have hLM : (L : ℝ) ≤ L * M := le_mul_of_one_le_right (by linarith) hMR
  have hLM2 : (L : ℝ) * M ≤ L ^ 2 * M := by
    have : (L : ℝ) * M ≤ L * (L * M) := le_mul_of_one_le_left (by positivity) hL1
    nlinarith
  have hθ₁0 : 0 < e ^ (-3 / 4 + ε) := Real.rpow_pos_of_pos he _
  have hθ₂0 : 0 < e ^ (-3 / 4 + 2 * ε) := Real.rpow_pos_of_pos he _
  have hθ₃0 : 0 < e ^ (-3 / 4 + 3 * ε) := Real.rpow_pos_of_pos he _
  have hd₁0 : 0 < e ^ (-1 + 2 * ε) := Real.rpow_pos_of_pos he _
  have hd₂0 : 0 < e ^ (-1 + 3 * ε) := Real.rpow_pos_of_pos he _
  -- the local real representatives on boxes of offsets
  have hρn : (n : ℝ) * (4 * L * M + 6) / n + 1 = 4 * L * M + 7 := by field_simp; ring
  have hρN : 2 * ((n : ℝ) * (4 * L * M + 6) / n + 1) ≤ N := by rw [hρn]; linarith
  -- the connection domain
  have hconn : (AL, CL) ∈ connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    connectionDomain_mono (rpow_mul_le_self hL1 (by linarith) hθ₁0.le)
      (rpow_mul_le_self hL1 (by linarith) hθ₂0.le) (rpow_mul_le_self hL1 (by linarith) hθ₃0.le)
      (rpow_mul_le_self hL1 (by linarith) hd₁0.le) (rpow_mul_le_self hL1 (by linarith) hd₂0.le)
      ⟨hA, hC⟩
  -- the closed bounds below the thresholds
  obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hA'⟩ := exists_isLocallyGaugeRegular_of_mem_gaugeDomain hA
  obtain ⟨c₁, hc₁, c₂, hc₂, hC'⟩ := hC
  obtain ⟨A₀, A₁, hAL, hA₀, hA₁, hloc⟩ := (hA'.mono_bounds le_rfl ha₂.le ha₃.le).exists_offsetBox
    hM (by positivity) (by rw [hρn]; exact hR₀) hρN
  obtain ⟨lam, K₁, K₂, Ab, Cb, hid, hAb, hCb, hK₁, hK₂, hdisk, h0⟩ :=
    exists_smallPolymerRepresentative hι hε hεbar hα0 hα1 he hL h160 hM hN hAL hA₀ hA₁ hloc
      (hC'.mono le_rfl hc₂.le) c
  set K : Fin 4 → ι → ℝ := fun j μ ↦ if j = 0 then (K₁ μ).re else if j = 1 then (K₁ μ).im
    else if j = 2 then (K₂ μ).re else (K₂ μ).im with hKdef
  have hK0 (μ : ι) : K 0 μ = (K₁ μ).re := by simp [K]
  have hK1 (μ : ι) : K 1 μ = (K₁ μ).im := by simp [K]
  have hK2 (μ : ι) : K 2 μ = (K₂ μ).re := by simp [K]
  have hK3 (μ : ι) : K 3 μ = (K₂ μ).im := by simp [K]
  have hΛ := rpow_le_of_le_rpow_large hL hεbar (x := -15 / 8 + 3 * ε / 2) (by linarith)
  have he1 : e ≤ 1 := (rn1_e_lt_one hε hL1 hMR h160).le
  refine ⟨hconn, Ab, Cb, K, lam, fun R ↦ ?_, hCb, fun μ ↦ ?_, fun μ ↦ ?_, fun g hg ↦ ?_,
    fun g hg ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, hdisk, fun hC0 ↦ ?_⟩
  · -- `𝒜^b` in the gauge domain with the printed bounds
    exact isLocallyGaugeRegular_of_isLocallyRegular hAb (by positivity) (by positivity)
      (by positivity)
  · -- room for `𝒦₁`
    rw [hK0, hK1]
    have h1 := two_mul_abs_re_add_abs_im_le (K₁ μ)
    have h2 := rn1_K₁_room hL hε hεbar hθ₁0
    have h3 := hK₁ μ
    have h4 := mul_le_mul_of_nonneg_left h1 hnR.le
    linarith
  · -- room for `𝒦₂`
    rw [hK2, hK3]
    have h1 := two_mul_abs_re_add_abs_im_le (K₂ μ)
    have h2 := rn1_K₂_room hL hε hεbar hd₁0
    have h3 := hK₂ μ
    have h4 := mul_le_mul_of_nonneg_left h1 hnR.le
    linarith
  · -- the first leg bound
    have hB : ∀ σ, |K 1 σ| ≤ (L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε) / n := fun σ ↦ by
      rw [hK1, le_div_iff₀ hnR]
      have h1 := hK₁ σ
      have h2 := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (K₁ σ)) hnR.le
      linarith
    refine abs_mul_sum_le_one he.le (by positivity) hB (hlegs g hg) ?_
    have hleg := rn1_leg₁ he he1 hε hL1 h160
    have e1 : e * ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε) / n) * (n * (9 * L * M)) =
        e * ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε)) * (9 * L * M) := by
      field_simp
    rw [e1]
    exact hleg
  · -- the second leg bound
    have hB : ∀ σ, |K 3 σ| ≤ (L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε) / n := fun σ ↦ by
      rw [hK3, le_div_iff₀ hnR]
      have h1 := hK₂ σ
      have h2 := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm (K₂ σ)) hnR.le
      linarith
    refine abs_mul_sum_le_one he.le (by positivity) hB (hlegs g hg) ?_
    have hleg := rn1_leg₃ he hε hL0 h9
    have e1 : e * ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε) / n) * (n * (9 * L * M)) =
        e * ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε)) * (9 * L * M) := by
      field_simp
    rw [e1]
    exact hleg
  · -- the first identity near `X`
    have hKK : ((K 0 l.dir : ℝ) : ℂ) + Complex.I * (K 1 l.dir : ℂ) = K₁ l.dir := by
      rw [hK0, hK1, mul_comm Complex.I]
      exact Complex.re_add_im _
    rw [hKK, (hid l (hnear l hl)).1]
  · -- the second identity near `X`
    have hKK : ((K 2 l.dir : ℝ) : ℂ) + Complex.I * (K 3 l.dir : ℂ) = K₂ l.dir := by
      rw [hK2, hK3, mul_comm Complex.I]
      exact Complex.re_add_im _
    rw [hKK, (hid l (hnear l hl)).2]
  · -- the vanishing external field
    obtain ⟨hCb0, hK₂0⟩ := h0 hC0
    refine ⟨hCb0, funext fun μ ↦ ?_, funext fun μ ↦ ?_⟩
    · rw [hK2, hK₂0]; simp
    · rw [hK3, hK₂0]; simp

end Interface

end AbelianGauge.Extraction
