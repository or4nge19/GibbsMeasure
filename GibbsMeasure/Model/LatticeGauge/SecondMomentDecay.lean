/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CouplingIncrement

/-!
# Second moments of a summable bond kernel read on constant curvature fields

The kernel `K` on the links of `ℤ^ι` is no longer finitely supported: it is only assumed
**moment summable** (`MomentSummable`),
`∑_{b,b'} |K(b,b')| (1 + |x_b|₁ + |x_{b'}|₁)² < ∞`, `x_b` the site of the link `b`. The
numbers of `GibbsMeasure.Model.LatticeGauge.SecondMoment` are read off `K` as absolutely
convergent series:

* the coefficient along the constant curvature field
  `cf = ½ ∑_{b,b'} K(b,b') a_f(b) a_f(b')` (`cfCoeffD`), `a_f` the symmetric-gauge field
  `affineField`;
* the array of second moments `m_{μκ,νλ} = ∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_b)_κ (x_{b'})_λ`
  (`secondMomentD`);
* the translation-invariant kernel `Π_{μν}(u) = ∑_x K((x,μ),(x+u,ν))` (`transKernelD`) and the
  coupling-increment coefficient `∑_u Π_{μν}(u) u_μ u_ν` (`incrementCoeffD`).

## Main results

* `cfCoeffD_eq`: `cf = ⅛ ∑ f_{κμ} f_{λν} m_{μκ,νλ}`.
* `incrementCoeffD_eq`: the coupling-increment coefficient is the second moment
  `∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_{b'} - x_b)_μ (x_{b'} - x_b)_ν` (the pairs of links are fibred
  over the difference `u = x_{b'} - x_b` of their sites).
* `cfCoeffD_eq_quarter_incrementCoeffD_mul`: if the zeroth moments `∑_{b' ∥ ν} K(b,b')` and
  `∑_{b ∥ μ} K(b,b')` vanish and `m` is isotropic,
  `m_{μκ,νλ} = β (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`, then for `μ ≠ ν` the coupling-increment
  coefficient is `β` and `cf = ¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑_{κ,λ} f_{κλ}²`.
* `MomentSummable.of_abs_le_exp`: exponential decay
  `|K(b,b')| ≤ C e^{-m (|x_b|₁ + |x_{b'}|₁)}`, `m > 0`, implies moment summability.
* `MomentSummable.of_support`, `cfCoeffD_eq_cfCoeff`, `secondMomentD_eq_secondMoment`,
  `incrementCoeffD_eq_incrementCoeff`: for a kernel supported in `S × S` the series are the finite
  sums of `GibbsMeasure.Model.LatticeGauge.SecondMoment`.
-/

@[expose] public section

open Finset Real

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Moment summability** of a kernel on the links of `ℤ^ι`:
`∑_{b,b'} |K(b,b')| (1 + |x_b|₁ + |x_{b'}|₁)² < ∞`. -/
def MomentSummable (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ) : Prop :=
  Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
    |K p.1 p.2| * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2

variable (K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ)

/-- **The coefficient along the constant curvature field** `½ ∑_{b,b'} K(b,b') a_f(b) a_f(b')`,
a series over all pairs of links. -/
noncomputable def cfCoeffD (f : ι → ι → ℝ) : ℝ :=
  1 / 2 * ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
    K p.1 p.2 * affineField f p.1 * affineField f p.2

/-- **The array of second moments** `m_{μκ,νλ} = ∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_b)_κ (x_{b'})_λ`,
a series over all pairs of links. -/
noncomputable def secondMomentD (μ κ ν l : ι) : ℝ :=
  ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
    if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site κ : ℝ) * (p.2.site l : ℝ) else 0

/-- The translation-invariant kernel `Π_{μν}(u) = ∑_x K((x,μ),(x+u,ν))` of the sum of the
translates of `K`. -/
noncomputable def transKernelD (μ ν : ι) (u : ι → ℤ) : ℝ :=
  ∑' x : ι → ℤ, K ⟨x, μ⟩ ⟨x + u, ν⟩

/-- **The coupling-increment coefficient** `∑_u Π_{μν}(u) u_μ u_ν`. -/
noncomputable def incrementCoeffD (μ ν : ι) : ℝ :=
  ∑' u : ι → ℤ, transKernelD K μ ν u * (u μ : ℝ) * (u ν : ℝ)

/-! ### Bounds by the quadratic weight -/

omit [DecidableEq ι] in
theorem abs_site_fst_le (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) (κ : ι) :
    |(p.1.site κ : ℝ)| ≤ 1 + oneNorm p.1.site + oneNorm p.2.site := by
  have h1 := abs_le_oneNorm p.1.site κ
  have h2 := oneNorm_nonneg p.2.site
  linarith

omit [DecidableEq ι] in
theorem abs_site_snd_le (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) (κ : ι) :
    |(p.2.site κ : ℝ)| ≤ 1 + oneNorm p.1.site + oneNorm p.2.site := by
  have h1 := abs_le_oneNorm p.2.site κ
  have h2 := oneNorm_nonneg p.1.site
  linarith

omit [DecidableEq ι] in
theorem abs_site_sub_le (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) (κ : ι) :
    |(p.2.site κ : ℝ) - p.1.site κ| ≤ 1 + oneNorm p.1.site + oneNorm p.2.site := by
  have h0 : |(p.2.site κ : ℝ) - p.1.site κ| ≤ |(p.2.site κ : ℝ)| + |(p.1.site κ : ℝ)| := by
    simpa only [sub_zero, zero_sub, abs_neg] using
      abs_sub_le (p.2.site κ : ℝ) 0 (p.1.site κ : ℝ)
  have h1 := abs_le_oneNorm p.1.site κ
  have h2 := abs_le_oneNorm p.2.site κ
  linarith

theorem abs_mul_le_sq {a b T : ℝ} (ha : |a| ≤ T) (hb : |b| ≤ T) : |a * b| ≤ T ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

namespace MomentSummable

variable {K}

omit [DecidableEq ι] in
/-- Comparison with the weighted kernel. -/
theorem summable_of_abs_le (hK : MomentSummable K)
    {g : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ} (c : ℝ)
    (hg : ∀ p, |g p| ≤ c * (|K p.1 p.2| * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2)) :
    Summable g :=
  Summable.of_norm_bounded (hK.mul_left c) fun p ↦ by rw [Real.norm_eq_abs]; exact hg p

/-- A moment of order at most two of a moment-summable kernel converges absolutely. -/
theorem summable_ite_mul_mul (hK : MomentSummable K) (μ ν : ι)
    {a b : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ}
    (ha : ∀ p, |a p| ≤ 1 + oneNorm p.1.site + oneNorm p.2.site)
    (hb : ∀ p, |b p| ≤ 1 + oneNorm p.1.site + oneNorm p.2.site) :
    Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * a p * b p else 0 :=
  hK.summable_of_abs_le 1 fun p ↦ by
    have hw : 0 ≤ |K p.1 p.2| * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 :=
      mul_nonneg (abs_nonneg _) (sq_nonneg _)
    split_ifs
    · rw [one_mul, mul_assoc, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_mul_le_sq (ha p) (hb p)) (abs_nonneg _)
    · rw [abs_zero, one_mul]
      exact hw

end MomentSummable

/-! ### The coefficient along the constant curvature field -/

/-- **The coefficient along the constant curvature field is a contraction of the second
moments**: `cf = ⅛ ∑ f_{κμ} f_{λν} m_{μκ,νλ}`. -/
theorem cfCoeffD_eq {K} (hK : MomentSummable K) (f : ι → ι → ℝ) :
    cfCoeffD K f = 1 / 8 * ∑ κ, ∑ μ, ∑ l, ∑ ν, f κ μ * f l ν * secondMomentD K μ κ ν l := by
  have hterm : ∀ κ μ l ν, HasSum
      (fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
        momentTerm K f p.1 p.2 κ μ l ν) (f κ μ * f l ν * secondMomentD K μ κ ν l) :=
    fun κ μ l ν ↦ ((hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site κ : ℝ))
      (b := fun p ↦ (p.2.site l : ℝ)) (fun p ↦ abs_site_fst_le p κ)
      (fun p ↦ abs_site_snd_le p l)).hasSum.mul_left (f κ μ * f l ν))
  have hsum : HasSum (fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      ∑ κ, ∑ μ, ∑ l, ∑ ν, momentTerm K f p.1 p.2 κ μ l ν)
      (∑ κ, ∑ μ, ∑ l, ∑ ν, f κ μ * f l ν * secondMomentD K μ κ ν l) :=
    hasSum_sum fun κ _ ↦ hasSum_sum fun μ _ ↦ hasSum_sum fun l _ ↦
      hasSum_sum fun ν _ ↦ hterm κ μ l ν
  have hK' : HasSum (fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      K p.1 p.2 * affineField f p.1 * affineField f p.2)
      (1 / 4 * ∑ κ, ∑ μ, ∑ l, ∑ ν, f κ μ * f l ν * secondMomentD K μ κ ν l) := by
    convert hsum.mul_left (1 / 4) using 1
    funext p
    exact mul_affineField_mul K f p.1 p.2
  rw [cfCoeffD, hK'.tsum_eq, ← mul_assoc]
  norm_num

/-! ### The coupling-increment coefficient as a second moment -/

/-- **The coupling-increment coefficient is a second moment**:
`∑_u Π_{μν}(u) u_μ u_ν = ∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_{b'} - x_b)_μ (x_{b'} - x_b)_ν`. -/
theorem incrementCoeffD_eq {K} (hK : MomentSummable K) (μ ν : ι) : incrementCoeffD K μ ν =
    ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * ((p.2.site μ : ℝ) - p.1.site μ) *
        ((p.2.site ν : ℝ) - p.1.site ν) else 0 := by
  obtain ⟨G, hG⟩ : ∃ G : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ, G = fun p ↦
      if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * ((p.2.site μ : ℝ) - p.1.site μ) *
        ((p.2.site ν : ℝ) - p.1.site ν) else 0 := ⟨_, rfl⟩
  have hGs : Summable G := hG ▸ hK.summable_ite_mul_mul μ ν
    (fun p ↦ abs_site_sub_le p μ) (fun p ↦ abs_site_sub_le p ν)
  let j : (ι → ℤ) × (ι → ℤ) → LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι :=
    fun q ↦ (⟨q.2, μ⟩, ⟨q.2 + q.1, ν⟩)
  have hj : Function.Injective j := by
    rintro ⟨u, x⟩ ⟨v, y⟩ h
    simp only [j, Prod.mk.injEq, LatticeLink.mk.injEq, and_true] at h
    obtain ⟨rfl, h2⟩ := h
    rw [add_left_cancel h2]
  have hsupp : Function.support G ⊆ Set.range j := by
    intro p hp
    rw [Function.mem_support, hG] at hp
    by_cases h : p.1.dir = μ ∧ p.2.dir = ν
    · refine ⟨(p.2.site - p.1.site, p.1.site), ?_⟩
      obtain ⟨⟨x, d⟩, ⟨x', d'⟩⟩ := p
      obtain ⟨rfl, rfl⟩ := h
      simp [j]
    · exact (hp (by simp [h])).elim
  have hGj : G ∘ j = fun q ↦ K ⟨q.2, μ⟩ ⟨q.2 + q.1, ν⟩ * (q.1 μ : ℝ) * (q.1 ν : ℝ) := by
    funext q
    simp [hG, j]
  have hF := hGs.comp_injective hj
  rw [hGj] at hF
  rw [← hG, ← hj.tsum_eq hsupp]
  change _ = ∑' q, (G ∘ j) q
  rw [hGj, hF.tsum_prod]
  simp only [incrementCoeffD, transKernelD, tsum_mul_right]

/-! ### The zeroth moments -/

theorem tsum_ite_mul_fst_mul_fst_eq_zero {K} (hK : MomentSummable K)
    (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0) (μ ν κ l : ι) :
    ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site κ : ℝ) * (p.1.site l : ℝ)
        else 0) = 0 := by
  have hs := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site κ : ℝ))
    (b := fun p ↦ (p.1.site l : ℝ)) (fun p ↦ abs_site_fst_le p κ) (fun p ↦ abs_site_fst_le p l)
  have hb : ∀ b : LatticeLink (ι → ℤ) ι, ∑' b' : LatticeLink (ι → ℤ) ι,
      (if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site κ : ℝ) * (b.site l : ℝ) else 0) = 0 := by
    intro b
    by_cases h : b.dir = μ
    · simp only [h, true_and]
      calc ∑' b', (if b'.dir = ν then K b b' * (b.site κ : ℝ) * (b.site l : ℝ) else 0)
          = (∑' b', if b'.dir = ν then K b b' else 0) * ((b.site κ : ℝ) * (b.site l : ℝ)) := by
            rw [← tsum_mul_right]
            exact tsum_congr fun b' ↦ by split_ifs <;> ring
        _ = 0 := by rw [h₁ b ν, zero_mul]
    · simp [h]
  exact hs.tsum_prod.trans ((tsum_congr hb).trans tsum_zero)

theorem tsum_ite_mul_snd_mul_snd_eq_zero {K} (hK : MomentSummable K)
    (h₂ : ∀ b' μ, ∑' b, (if b.dir = μ then K b b' else 0) = 0) (μ ν κ l : ι) :
    ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.2.site κ : ℝ) * (p.2.site l : ℝ)
        else 0) = 0 := by
  have hs := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.2.site κ : ℝ))
    (b := fun p ↦ (p.2.site l : ℝ)) (fun p ↦ abs_site_snd_le p κ) (fun p ↦ abs_site_snd_le p l)
  have hb : ∀ b' : LatticeLink (ι → ℤ) ι, ∑' b : LatticeLink (ι → ℤ) ι,
      (if b.dir = μ ∧ b'.dir = ν then K b b' * (b'.site κ : ℝ) * (b'.site l : ℝ) else 0) = 0 := by
    intro b'
    by_cases h : b'.dir = ν
    · simp only [h, and_true]
      calc ∑' b, (if b.dir = μ then K b b' * (b'.site κ : ℝ) * (b'.site l : ℝ) else 0)
          = (∑' b, if b.dir = μ then K b b' else 0) * ((b'.site κ : ℝ) * (b'.site l : ℝ)) := by
            rw [← tsum_mul_right]
            exact tsum_congr fun b ↦ by split_ifs <;> ring
        _ = 0 := by rw [h₂ b' μ, zero_mul]
    · simp [h]
  rw [← (Equiv.prodComm _ _).tsum_eq]
  exact ((Equiv.prodComm _ _).summable_iff.2 hs).tsum_prod.trans
    ((tsum_congr hb).trans tsum_zero)

/-! ### The coefficient along the constant curvature field is the coupling increment -/

/-- **The coefficient along the constant curvature field is the coupling-increment
coefficient**: for a moment-summable kernel whose zeroth moments vanish and whose second
moments are isotropic, `m_{μκ,νλ} = β (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`, for `μ ≠ ν` the
coupling-increment coefficient `∑_u Π_{μν}(u) u_μ u_ν` is `β`, and
`cf = ¼ β ∑_{κ,λ} f_{κλ}²` for antisymmetric `f`. -/
theorem cfCoeffD_eq_quarter_incrementCoeffD_mul {K} (hK : MomentSummable K)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0)
    (h₂ : ∀ b' μ, ∑' b, (if b.dir = μ then K b b' else 0) = 0) (β : ℝ)
    (hm : ∀ μ κ ν l, secondMomentD K μ κ ν l =
      β * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0)))
    {μ ν : ι} (hμν : μ ≠ ν) :
    incrementCoeffD K μ ν = β ∧
      cfCoeffD K f = 1 / 4 * incrementCoeffD K μ ν * ∑ κ, ∑ l, f κ l ^ 2 := by
  have hinc : incrementCoeffD K μ ν = β := by
    rw [incrementCoeffD_eq hK]
    have hsplit : ∀ p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
        (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * ((p.2.site μ : ℝ) - p.1.site μ) *
          ((p.2.site ν : ℝ) - p.1.site ν) else 0) =
        (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.2.site μ : ℝ) * (p.2.site ν : ℝ)
          else 0) -
        (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site ν : ℝ) * (p.2.site μ : ℝ)
          else 0) -
        (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site μ : ℝ) * (p.2.site ν : ℝ)
          else 0) +
        (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site μ : ℝ) * (p.1.site ν : ℝ)
          else 0) := by
      intro p
      split_ifs <;> ring
    have s1 := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.2.site μ : ℝ))
      (b := fun p ↦ (p.2.site ν : ℝ)) (fun p ↦ abs_site_snd_le p μ) (fun p ↦ abs_site_snd_le p ν)
    have s2 := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site ν : ℝ))
      (b := fun p ↦ (p.2.site μ : ℝ)) (fun p ↦ abs_site_fst_le p ν) (fun p ↦ abs_site_snd_le p μ)
    have s3 := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site μ : ℝ))
      (b := fun p ↦ (p.2.site ν : ℝ)) (fun p ↦ abs_site_fst_le p μ) (fun p ↦ abs_site_snd_le p ν)
    have s4 := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site μ : ℝ))
      (b := fun p ↦ (p.1.site ν : ℝ)) (fun p ↦ abs_site_fst_le p μ) (fun p ↦ abs_site_fst_le p ν)
    rw [tsum_congr hsplit, (((s1.hasSum.sub s2.hasSum).sub s3.hasSum).add s4.hasSum).tsum_eq,
      tsum_ite_mul_fst_mul_fst_eq_zero hK h₁, tsum_ite_mul_snd_mul_snd_eq_zero hK h₂]
    have e1 := hm μ ν ν μ
    have e2 := hm μ μ ν ν
    simp only [secondMomentD] at e1 e2
    rw [e1, e2]
    simp [hμν, Ne.symm hμν]
  refine ⟨hinc, ?_⟩
  rw [hinc, cfCoeffD_eq hK]
  simp only [hm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_and,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]
  have h2 : ∑ κ, ∑ μ', f κ μ' * f μ' κ * β = -(β * ∑ κ, ∑ μ', f κ μ' ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ' _ ↦ ?_
    rw [hf κ μ']
    ring
  have h1 : ∑ κ, ∑ μ', f κ μ' * f κ μ' * β = β * ∑ κ, ∑ μ', f κ μ' ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ' _ ↦ by ring
  rw [h1, h2]
  ring

/-! ### Exponential decay implies moment summability -/

/-- `(1 + t)² e^{-m t} ≤ (1 + 4/m)² e^{-(m/2) t}` for `t ≥ 0`, `m > 0`. -/
theorem one_add_sq_mul_exp_neg_le {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    (1 + t) ^ 2 * exp (-m * t) ≤ (1 + 4 / m) ^ 2 * exp (-(m / 2) * t) := by
  have h1 : 1 + m / 4 * t ≤ exp (m / 4 * t) := by linarith [add_one_le_exp (m / 4 * t)]
  have h4 : 0 ≤ 4 / m := by positivity
  have h5 : 0 ≤ m / 4 * t := by positivity
  have h2 : 1 + t ≤ (1 + 4 / m) * exp (m / 4 * t) :=
    calc 1 + t ≤ (1 + 4 / m) * (1 + m / 4 * t) := by
          have he : (1 + 4 / m) * (1 + m / 4 * t) = 1 + t + 4 / m + m / 4 * t := by
            field_simp
            ring
          rw [he]
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (1 + t) ^ 2 ≤ (1 + 4 / m) ^ 2 * exp (m / 2 * t) :=
    calc (1 + t) ^ 2 ≤ ((1 + 4 / m) * exp (m / 4 * t)) ^ 2 := pow_le_pow_left₀ (by linarith) h2 2
      _ = _ := by
          rw [mul_pow, sq (exp _), ← exp_add]
          congr 2
          ring
  calc (1 + t) ^ 2 * exp (-m * t) ≤ (1 + 4 / m) ^ 2 * exp (m / 2 * t) * exp (-m * t) :=
        mul_le_mul_of_nonneg_right h3 (exp_pos _).le
    _ = _ := by
        rw [mul_assoc, ← exp_add]
        congr 2
        ring

omit [DecidableEq ι] in
/-- `∑_b e^{-m |x_b|₁} < ∞` over the links of `ℤ^ι`, `m > 0`. -/
theorem summable_exp_neg_mul_oneNorm_site {m : ℝ} (hm : 0 < m) :
    Summable fun b : LatticeLink (ι → ℤ) ι ↦ exp (-m * oneNorm b.site) := by
  have h1 : Summable fun w : ι → ℤ ↦ exp (-m * oneNorm w) := summable_exp_neg_mul_oneNorm hm
  have h2 : Summable fun _ : ι ↦ (1 : ℝ) := Summable.of_finite
  have h : Summable fun q : (ι → ℤ) × ι ↦ exp (-m * oneNorm q.1) := by
    simpa only [mul_one] using
      h1.mul_of_nonneg h2 (fun _ ↦ (exp_pos _).le) (fun _ ↦ zero_le_one)
  exact (LatticeLink.equivProd.summable_iff.2 h).congr fun b ↦ rfl

namespace MomentSummable

variable {K}

omit [DecidableEq ι] in
/-- **Exponential decay implies moment summability**: if
`|K(b,b')| ≤ C e^{-m (|x_b|₁ + |x_{b'}|₁)}` with `m > 0`, then `K` is moment summable. -/
theorem of_abs_le_exp {C m : ℝ} (hm : 0 < m)
    (hK : ∀ b b', |K b b'| ≤ C * exp (-m * (oneNorm b.site + oneNorm b'.site))) :
    MomentSummable K := by
  have hE := summable_exp_neg_mul_oneNorm_site (ι := ι) (half_pos hm)
  have hP : Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      exp (-(m / 2) * oneNorm p.1.site) * exp (-(m / 2) * oneNorm p.2.site) :=
    hE.mul_of_nonneg hE (fun _ ↦ (exp_pos _).le) (fun _ ↦ (exp_pos _).le)
  refine Summable.of_nonneg_of_le (fun p ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun p ↦ ?_) (hP.mul_left (|C| * (1 + 4 / m) ^ 2))
  obtain ⟨t, ht⟩ : ∃ t, t = oneNorm p.1.site + oneNorm p.2.site := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ add_nonneg (oneNorm_nonneg _) (oneNorm_nonneg _)
  have hK' : |K p.1 p.2| ≤ |C| * exp (-m * t) := ht ▸
    (hK p.1 p.2).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (exp_pos _).le)
  have hw : (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 = (1 + t) ^ 2 := by
    rw [ht, add_assoc]
  have he : exp (-(m / 2) * oneNorm p.1.site) * exp (-(m / 2) * oneNorm p.2.site) =
      exp (-(m / 2) * t) := by
    rw [← exp_add, ht]
    congr 1
    ring
  rw [hw, he]
  calc |K p.1 p.2| * (1 + t) ^ 2 ≤ |C| * exp (-m * t) * (1 + t) ^ 2 :=
        mul_le_mul_of_nonneg_right hK' (sq_nonneg _)
    _ = |C| * ((1 + t) ^ 2 * exp (-m * t)) := by ring
    _ ≤ |C| * ((1 + 4 / m) ^ 2 * exp (-(m / 2) * t)) :=
        mul_le_mul_of_nonneg_left (one_add_sq_mul_exp_neg_le hm ht0) (abs_nonneg _)
    _ = _ := by ring

omit [DecidableEq ι] in
/-- A kernel supported in `S × S`, `S` finite, is moment summable. -/
theorem of_support (S : Finset (LatticeLink (ι → ℤ) ι))
    (hS : ∀ b b', K b b' ≠ 0 → b ∈ S ∧ b' ∈ S) : MomentSummable K :=
  summable_of_ne_finset_zero (s := S ×ˢ S) fun p hp ↦ by
    have h : K p.1 p.2 = 0 := by
      by_contra h
      exact hp (Finset.mem_product.2 (hS _ _ h))
    rw [h, abs_zero, zero_mul]

end MomentSummable

/-! ### Finitely supported kernels -/

section Finite

variable {K} (S : Finset (LatticeLink (ι → ℤ) ι)) (hS : ∀ b b', K b b' ≠ 0 → b ∈ S ∧ b' ∈ S)
include hS

omit [DecidableEq ι] in
theorem cfCoeffD_eq_cfCoeff (f : ι → ι → ℝ) : cfCoeffD K f = cfCoeff K S f := by
  rw [cfCoeffD, cfCoeff, tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ ?_, Finset.sum_product]
  have h : K p.1 p.2 = 0 := by
    by_contra h
    exact hp (Finset.mem_product.2 (hS _ _ h))
  rw [h, zero_mul, zero_mul]

omit [Fintype ι] in
theorem secondMomentD_eq_secondMoment (μ κ ν l : ι) :
    secondMomentD K μ κ ν l = secondMoment K S μ κ ν l := by
  rw [secondMomentD, secondMoment, tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ ?_, Finset.sum_product]
  have h : K p.1 p.2 = 0 := by
    by_contra h
    exact hp (Finset.mem_product.2 (hS _ _ h))
  simp [h]

theorem incrementCoeffD_eq_incrementCoeff (μ ν : ι) :
    incrementCoeffD K μ ν = incrementCoeff K S μ ν := by
  rw [incrementCoeffD_eq (MomentSummable.of_support S hS), incrementCoeff_eq,
    tsum_eq_sum (s := S ×ˢ S) fun p hp ↦ ?_, Finset.sum_product]
  have h : K p.1 p.2 = 0 := by
    by_contra h
    exact hp (Finset.mem_product.2 (hS _ _ h))
  simp [h]

end Finite

end LatticeGauge
