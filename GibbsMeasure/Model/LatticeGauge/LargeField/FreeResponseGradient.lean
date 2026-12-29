/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FreeResponse
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Poincare
public import GibbsMeasure.Mathlib.Analysis.PSeries.LatticeExp

/-!
# The response of a coarse gradient is a fine gradient

`YM3/YM3_main.tex` @5d883a6, the gradient property of the free response (II-129-31,
L42873–42895): "If a coarse site function `λ` has finite support, let `λ^♭` be constant with value
`λ(y)` on `B^j(y)`. Then `Q d λ^♭ = ∂λ`. For `E = 𝖧^{[j]} ∂λ - d λ^♭` one has `QE = 0` and
`Dᵀ D E = Qᵀ ω`. Pairing gives `DE = 0`. … A curl-free form on the infinite cubic lattice has a
primitive … Thus `𝖧^{[j]} ∂λ = dθ`."

* `tsum_mul_fineCurlTranspose`: **summation by parts for the fine curl** on `ℤ^ι`,
  `∑_b E(b) (Dᵀ F)(b) = ∑_p (D E)(p) F(p)` for an absolutely summable `E` and a bounded `F`;
* `tsum_straightAverage_mul_of_summable`: the pairing identity of `Qᵀ`
  (`tsum_straightAverage_mul`) for a field `h` with the pairing family summable (in place of
  finite support);
* `fineCurl_eq_zero_of_straightAverage_eq_zero`: **the pairing argument**: an absolutely summable
  `E` with `Q E = 0` and `Dᵀ D E = Qᵀ Ω` has `D E = 0` (`Ω` is bounded, read at the top bonds of
  the straight paths);
* `exists_fineGradient_eq_of_fineCurl_eq_zero`: a curl-free field on `ℤ^ι` is a fine gradient
  (the Poincaré lemma `CubicalCochain.exists_coboundary_eq`);
* `exists_fineGradient_eq_sum_freeResponseKernel_sub`: **II-129-31 at `λ = δ_x`**: where the free
  response columns exist and are unique (`freeResponseDefined`; uniqueness is
  `eq_of_isFreeResponseColumn`, existence is `exists_isFreeResponseColumn`),
  `∑_ν (𝔨^{⟨x - e_ν, ν⟩} - 𝔨^{⟨x, ν⟩}) = ∇^ξ θ` for some `θ`.
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Sums over the links and plaquettes of `ℤ^ι` -/

section Sums

/-- A product with a bounded factor of an absolutely summable family is summable. -/
theorem summable_mul_of_abs_le {α : Type*} {f g : α → ℝ} (hf : Summable fun x ↦ |f x|) {M : ℝ}
    (hg : ∀ x, |g x| ≤ M) : Summable fun x ↦ f x * g x :=
  Summable.of_norm_bounded (hf.mul_right M) fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)

omit [LinearOrder ι] in
/-- A sum over the links of `ℤ^ι` is the sum over the directions of the sums over the sites. -/
theorem tsum_latticeLink_eq_sum_tsum {g : LatticeLink (ι → ℤ) ι → ℝ} (hg : Summable g) :
    ∑' b, g b = ∑ μ, ∑' x : ι → ℤ, g ⟨x, μ⟩ := by
  set e : LatticeLink (ι → ℤ) ι ≃ ι × (ι → ℤ) :=
    LatticeLink.equivProd.trans (Equiv.prodComm _ _) with he
  have h1 : Summable fun q : ι × (ι → ℤ) ↦ g (e.symm q) := e.symm.summable_iff.2 hg
  rw [← e.symm.tsum_eq, h1.tsum_prod, tsum_fintype]
  rfl

/-- `∑_{μ < ν} G(μ, ν) = ∑_μ ∑_ν [μ < ν] G(μ, ν)`. -/
theorem sum_subtype_lt_eq_sum_sum_dite {M : Type*} [AddCommMonoid M]
    (G : {q : ι × ι // q.1 < q.2} → M) :
    ∑ q, G q = ∑ μ, ∑ ν, if h : μ < ν then G ⟨(μ, ν), h⟩ else 0 := by
  rw [← Fintype.sum_prod_type' (f := fun μ ν ↦ if h : μ < ν then G ⟨(μ, ν), h⟩ else 0)]
  set f : ι × ι → M := fun q ↦ if h : q.1 < q.2 then G ⟨q, h⟩ else 0 with hf
  have h1 : ∑ q : {q : ι × ι // q.1 < q.2}, G q = ∑ q : {q : ι × ι // q.1 < q.2}, f q.1 :=
    Finset.sum_congr rfl fun q _ ↦ by simp [hf, q.2]
  rw [h1, ← Finset.sum_subtype (univ.filter fun q : ι × ι ↦ q.1 < q.2) (by simp) f]
  refine Finset.sum_filter_of_ne fun q _ hq ↦ ?_
  by_contra h
  exact hq (by simp [hf, h])

/-- A sum over the plaquettes of `ℤ^ι` is the sum over the ordered pairs of directions of the
sums over the sites. -/
theorem tsum_latticePlaquette_eq_sum_sum {g : LatticePlaquette (ι → ℤ) ι → ℝ} (hg : Summable g) :
    ∑' p, g p = ∑ μ, ∑ ν, if h : μ < ν then ∑' x : ι → ℤ, g ⟨x, μ, ν, h⟩ else 0 := by
  set e : LatticePlaquette (ι → ℤ) ι ≃ {q : ι × ι // q.1 < q.2} × (ι → ℤ) :=
    LatticePlaquette.equivProd.trans (Equiv.prodComm _ _) with he
  have h1 : Summable fun q : {q : ι × ι // q.1 < q.2} × (ι → ℤ) ↦ g (e.symm q) :=
    e.symm.summable_iff.2 hg
  rw [← e.symm.tsum_eq, h1.tsum_prod, tsum_fintype,
    sum_subtype_lt_eq_sum_sum_dite (fun q ↦ ∑' x, g (e.symm (q, x)))]
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- **One pair of directions of the summation by parts**: for absolutely summable `f₁, f₂` and a
bounded `g`, `∑_x (f₁(x)(g(x) - g(x - b)) + f₂(x)(g(x - a) - g(x)))
= ∑_x (f₁(x) + f₂(x + a) - f₁(x + b) - f₂(x)) g(x)`. -/
theorem tsum_shift_pair {f₁ f₂ g : (ι → ℤ) → ℝ} (hf₁ : Summable fun x ↦ |f₁ x|)
    (hf₂ : Summable fun x ↦ |f₂ x|) {M : ℝ} (hg : ∀ x, |g x| ≤ M) (a b : ι → ℤ) :
    ∑' x, (f₁ x * (g x - g (x - b)) + f₂ x * (g (x - a) - g x)) =
      ∑' x, (f₁ x + f₂ (x + a) - f₁ (x + b) - f₂ x) * g x := by
  have hsh (f : (ι → ℤ) → ℝ) (hf : Summable fun x ↦ |f x|) (c : ι → ℤ) :
      Summable fun x ↦ |f (x + c)| :=
    hf.comp_injective (add_left_injective c)
  have hg' (c : ι → ℤ) : ∀ x, |g (x - c)| ≤ M := fun x ↦ hg _
  have s1 := summable_mul_of_abs_le hf₁ hg
  have s2 := summable_mul_of_abs_le hf₁ (hg' b)
  have s3 := summable_mul_of_abs_le hf₂ (hg' a)
  have s4 := summable_mul_of_abs_le hf₂ hg
  have s5 := summable_mul_of_abs_le (hsh f₂ hf₂ a) hg
  have s6 := summable_mul_of_abs_le (hsh f₁ hf₁ b) hg
  have e1 : ∑' x, f₁ x * g (x - b) = ∑' x, f₁ (x + b) * g x := by
    rw [← (Equiv.addRight b).tsum_eq (fun x ↦ f₁ x * g (x - b))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have e2 : ∑' x, f₂ x * g (x - a) = ∑' x, f₂ (x + a) * g x := by
    rw [← (Equiv.addRight a).tsum_eq (fun x ↦ f₂ x * g (x - a))]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hl : (fun x ↦ f₁ x * (g x - g (x - b)) + f₂ x * (g (x - a) - g x)) =
      fun x ↦ (f₁ x * g x - f₁ x * g (x - b)) + (f₂ x * g (x - a) - f₂ x * g x) := by
    funext x
    ring
  have hr : (fun x ↦ (f₁ x + f₂ (x + a) - f₁ (x + b) - f₂ x) * g x) =
      fun x ↦ ((f₁ x * g x + f₂ (x + a) * g x) - f₁ (x + b) * g x) - f₂ x * g x := by
    funext x
    ring
  rw [hl, hr, (s1.sub s2).tsum_add (s3.sub s4), s1.tsum_sub s2, s3.tsum_sub s4,
    ((s1.add s5).sub s6).tsum_sub s4, (s1.add s5).tsum_sub s6, s1.tsum_add s5, e1, e2]
  ring

omit [Fintype ι] in
/-- A field on the plaquettes of `ℤ^ι` whose restriction to each pair of directions is summable
over the sites is summable. -/
theorem summable_latticePlaquette_of_forall [Finite ι] {g : LatticePlaquette (ι → ℤ) ι → ℝ}
    (hg : ∀ μ ν (h : μ < ν), Summable fun x : ι → ℤ ↦ g ⟨x, μ, ν, h⟩) : Summable g := by
  set e : LatticePlaquette (ι → ℤ) ι ≃ {q : ι × ι // q.1 < q.2} × (ι → ℤ) :=
    LatticePlaquette.equivProd.trans (Equiv.prodComm _ _) with he
  rw [← summable_abs_iff, ← e.symm.summable_iff]
  refine (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).2 ⟨fun q ↦ ?_, Summable.of_finite⟩
  exact (hg q.1.1 q.1.2 q.2).abs

end Sums

/-! ### Summation by parts for the fine curl -/

section Curl

variable (L j : ℕ)

/-- `|Dᵀ F| ≤ |ξ⁻¹| d (2 |M|)` for `|F| ≤ M`. -/
theorem abs_fineCurlTranspose_le {F : LatticePlaquette (ι → ℤ) ι → ℝ} {M : ℝ}
    (hF : ∀ p, |F p| ≤ M) (b : LatticeLink (ι → ℤ) ι) :
    |fineCurlTranspose L j F b| ≤ |(levelSpacing L j)⁻¹| * (Fintype.card ι * (2 * |M|)) := by
  have hM : ∀ p, |F p| ≤ |M| := fun p ↦ (hF p).trans (le_abs_self M)
  have h2 : ∀ p p', |F p - F p'| ≤ 2 * |M| := fun p p' ↦
    (abs_sub _ _).trans (by linarith [hM p, hM p'])
  rw [fineCurlTranspose, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  refine (Finset.sum_le_sum (g := fun _ ↦ 2 * |M|) fun ν _ ↦ ?_).trans (le_of_eq (by simp))
  split_ifs
  · exact h2 _ _
  · exact h2 _ _
  · rw [abs_zero]
    positivity

omit [Fintype ι] in
/-- The fine curl of an absolutely summable field is absolutely summable over each pair of
directions: `|D E (x; μ, ν)| ≤ |ξ⁻¹| (|E| + |E| + |E| + |E|)` at four shifted links. -/
theorem summable_abs_fineCurl {E : LatticeLink (ι → ℤ) ι → ℝ} (hE : Summable fun b ↦ |E b|)
    (μ ν : ι) (h : μ < ν) : Summable fun x : ι → ℤ ↦ |fineCurl L j E ⟨x, μ, ν, h⟩| := by
  have hEμ (μ : ι) (a : ι → ℤ) : Summable fun x : ι → ℤ ↦ |E ⟨x + a, μ⟩| :=
    hE.comp_injective fun x y h ↦ add_right_cancel (congrArg LatticeLink.site h)
  have hE0 (μ : ι) : Summable fun x : ι → ℤ ↦ |E ⟨x, μ⟩| := by simpa using hEμ μ 0
  refine ((((hE0 μ).add (hEμ ν (Pi.single μ 1))).add ((hEμ μ (Pi.single ν 1)).add
    (hE0 ν))).mul_left
    |(levelSpacing L j)⁻¹|).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun x ↦ ?_
  rw [fineCurl, Abelian.curl_apply, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := abs_sub (E ⟨x, μ⟩ + E ⟨x + Pi.single μ 1, ν⟩ - E ⟨x + Pi.single ν 1, μ⟩) (E ⟨x, ν⟩)
  have := abs_sub (E ⟨x, μ⟩ + E ⟨x + Pi.single μ 1, ν⟩) (E ⟨x + Pi.single ν 1, μ⟩)
  have := abs_add_le (E ⟨x, μ⟩) (E ⟨x + Pi.single μ 1, ν⟩)
  dsimp only
  linarith

omit [Fintype ι] in
/-- `p ↦ (D E)(p) F(p)` is summable for an absolutely summable `E` and a bounded `F`. -/
theorem summable_fineCurl_mul [Finite ι] {E : LatticeLink (ι → ℤ) ι → ℝ}
    {F : LatticePlaquette (ι → ℤ) ι → ℝ} (hE : Summable fun b ↦ |E b|) {M : ℝ}
    (hF : ∀ p, |F p| ≤ M) : Summable fun p ↦ fineCurl L j E p * F p :=
  summable_latticePlaquette_of_forall fun μ ν h ↦
    summable_mul_of_abs_le (summable_abs_fineCurl L j hE μ ν h) fun _ ↦ hF _

/-- **Summation by parts for the fine curl** on `ℤ^ι` (the pairing step of YM3 L42877–42879):
for an absolutely summable field `E` on the links and a bounded field `F` on the plaquettes,
`∑_b E(b) (Dᵀ F)(b) = ∑_p (D E)(p) F(p)`. -/
theorem tsum_mul_fineCurlTranspose {E : LatticeLink (ι → ℤ) ι → ℝ}
    {F : LatticePlaquette (ι → ℤ) ι → ℝ} (hE : Summable fun b ↦ |E b|) {M : ℝ}
    (hF : ∀ p, |F p| ≤ M) :
    ∑' b, E b * fineCurlTranspose L j F b = ∑' p, fineCurl L j E p * F p := by
  set ξ := levelSpacing L j with hξ
  have hM : ∀ p, |F p| ≤ |M| := fun p ↦ (hF p).trans (le_abs_self M)
  have h2 : ∀ p p', |F p - F p'| ≤ 2 * |M| := fun p p' ↦
    (abs_sub _ _).trans (by linarith [hM p, hM p'])
  set T : LatticeLink (ι → ℤ) ι → ι → ℝ := fun b ν ↦ if h : b.dir < ν then
      F ⟨b.site, b.dir, ν, h⟩ - F ⟨b.site - Pi.single ν 1, b.dir, ν, h⟩
    else if h' : ν < b.dir then
      F ⟨b.site - Pi.single ν 1, ν, b.dir, h'⟩ - F ⟨b.site, ν, b.dir, h'⟩
    else 0 with hT
  have hDT : ∀ b, fineCurlTranspose L j F b = ξ⁻¹ * ∑ ν, T b ν := fun b ↦ rfl
  have hTb : ∀ b ν, |T b ν| ≤ 2 * |M| := by
    intro b ν
    simp only [hT]
    split_ifs
    · exact h2 _ _
    · exact h2 _ _
    · rw [abs_zero]
      positivity
  have hDF := abs_fineCurlTranspose_le L j hF
  have hEμ (μ : ι) (a : ι → ℤ) : Summable fun x : ι → ℤ ↦ |E ⟨x + a, μ⟩| :=
    hE.comp_injective fun x y h ↦ add_right_cancel (congrArg LatticeLink.site h)
  have hE0 (μ : ι) : Summable fun x : ι → ℤ ↦ |E ⟨x, μ⟩| := by simpa using hEμ μ 0
  rw [tsum_latticeLink_eq_sum_tsum (summable_mul_of_abs_le hE hDF)]
  -- the left side, direction by direction
  have hL1 (μ : ι) : ∑' x : ι → ℤ, E ⟨x, μ⟩ * fineCurlTranspose L j F ⟨x, μ⟩ =
      ξ⁻¹ * ∑ ν, ∑' x : ι → ℤ, E ⟨x, μ⟩ * T ⟨x, μ⟩ ν := by
    have e : ∀ x : ι → ℤ, E ⟨x, μ⟩ * fineCurlTranspose L j F ⟨x, μ⟩ =
        ξ⁻¹ * ∑ ν, E ⟨x, μ⟩ * T ⟨x, μ⟩ ν := fun x ↦ by
      rw [hDT, mul_left_comm, Finset.mul_sum]
    simp_rw [e]
    rw [tsum_mul_left, Summable.tsum_finsetSum fun ν _ ↦
      summable_mul_of_abs_le (hE0 μ) fun x ↦ hTb ⟨x, μ⟩ ν]
  have hAB (μ ν : ι) : ∑' x : ι → ℤ, E ⟨x, μ⟩ * T ⟨x, μ⟩ ν =
      (if h : μ < ν then ∑' x : ι → ℤ, E ⟨x, μ⟩ *
        (F ⟨x, μ, ν, h⟩ - F ⟨x - Pi.single ν 1, μ, ν, h⟩) else 0) +
      (if h : ν < μ then ∑' x : ι → ℤ, E ⟨x, μ⟩ *
        (F ⟨x - Pi.single ν 1, ν, μ, h⟩ - F ⟨x, ν, μ, h⟩) else 0) := by
    by_cases h1 : μ < ν
    · have h2 : ¬ν < μ := lt_asymm h1
      simp [hT, h1, h2]
    · by_cases h2 : ν < μ
      · simp [hT, h1, h2]
      · simp [hT, h1, h2]
  have hswap : ∀ A B : ι → ι → ℝ,
      ∑ μ, ∑ ν, A μ ν + ∑ μ, ∑ ν, B μ ν = ∑ μ, ∑ ν, (A μ ν + B ν μ) := fun A B ↦ by
    rw [Finset.sum_comm (f := B)]
    simp_rw [← Finset.sum_add_distrib]
  simp_rw [hL1, hAB, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hswap]
  -- the right side, pair by pair
  have hDE (μ ν : ι) (h : μ < ν) (x : ι → ℤ) : fineCurl L j E ⟨x, μ, ν, h⟩ =
      ξ⁻¹ * (E ⟨x, μ⟩ + E ⟨x + Pi.single μ 1, ν⟩ - E ⟨x + Pi.single ν 1, μ⟩ - E ⟨x, ν⟩) := by
    rw [fineCurl, Abelian.curl_apply]
  rw [tsum_latticePlaquette_eq_sum_sum (summable_fineCurl_mul L j hE hF), Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  by_cases h : μ < ν
  · simp only [h, dite_true]
    rw [← Summable.tsum_add (summable_mul_of_abs_le (hE0 μ) fun x ↦ h2 _ _)
      (summable_mul_of_abs_le (hE0 ν) fun x ↦ h2 _ _),
      tsum_shift_pair (hE0 μ) (hE0 ν) (fun x ↦ hM ⟨x, μ, ν, h⟩) (Pi.single μ 1) (Pi.single ν 1),
      ← tsum_mul_left]
    refine tsum_congr fun x ↦ ?_
    rw [hDE μ ν h]
    ring
  · simp [h]

end Curl

/-! ### Linearity of the fine operators -/

section Linear

variable (L j : ℕ)

theorem straightAverage_add (f g : LatticeLink (ι → ℤ) ι → ℝ) (c : LatticeLink (ι → ℤ) ι) :
    straightAverage L j (f + g) c = straightAverage L j f c + straightAverage L j g c := by
  simp only [straightAverage, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem straightAverage_sub (f g : LatticeLink (ι → ℤ) ι → ℝ) (c : LatticeLink (ι → ℤ) ι) :
    straightAverage L j (f - g) c = straightAverage L j f c - straightAverage L j g c := by
  simp only [straightAverage, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

theorem straightAverage_sum {α : Type*} (s : Finset α) (F : α → LatticeLink (ι → ℤ) ι → ℝ)
    (c : LatticeLink (ι → ℤ) ι) :
    straightAverage L j (∑ a ∈ s, F a) c = ∑ a ∈ s, straightAverage L j (F a) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [straightAverage]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, straightAverage_add, ih]

theorem straightAverageTranspose_add (f g : LatticeLink (ι → ℤ) ι → ℝ)
    (b : LatticeLink (ι → ℤ) ι) : straightAverageTranspose L j (f + g) b =
      straightAverageTranspose L j f b + straightAverageTranspose L j g b := by
  simp only [straightAverageTranspose, Pi.add_apply, Finset.sum_add_distrib, mul_add]

theorem straightAverageTranspose_sub (f g : LatticeLink (ι → ℤ) ι → ℝ)
    (b : LatticeLink (ι → ℤ) ι) : straightAverageTranspose L j (f - g) b =
      straightAverageTranspose L j f b - straightAverageTranspose L j g b := by
  simp only [straightAverageTranspose, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

theorem straightAverageTranspose_sum {α : Type*} (s : Finset α)
    (F : α → LatticeLink (ι → ℤ) ι → ℝ) (b : LatticeLink (ι → ℤ) ι) :
    straightAverageTranspose L j (∑ a ∈ s, F a) b =
      ∑ a ∈ s, straightAverageTranspose L j (F a) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [straightAverageTranspose]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, straightAverageTranspose_add, ih]

omit [Fintype ι] in
theorem fineCurl_sub (f g : LatticeLink (ι → ℤ) ι → ℝ) (p : LatticePlaquette (ι → ℤ) ι) :
    fineCurl L j (f - g) p = fineCurl L j f p - fineCurl L j g p := by
  simp only [fineCurl, map_sub, Pi.sub_apply, mul_sub]

omit [Fintype ι] in
theorem fineCurl_sum {α : Type*} (s : Finset α) (F : α → LatticeLink (ι → ℤ) ι → ℝ)
    (p : LatticePlaquette (ι → ℤ) ι) :
    fineCurl L j (∑ a ∈ s, F a) p = ∑ a ∈ s, fineCurl L j (F a) p := by
  simp only [fineCurl, map_sum, Finset.sum_apply, Finset.mul_sum]

theorem fineCurlTranspose_add (F G : LatticePlaquette (ι → ℤ) ι → ℝ)
    (b : LatticeLink (ι → ℤ) ι) : fineCurlTranspose L j (F + G) b =
      fineCurlTranspose L j F b + fineCurlTranspose L j G b := by
  simp only [fineCurlTranspose, Pi.add_apply]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> ring

theorem fineCurlTranspose_sub (F G : LatticePlaquette (ι → ℤ) ι → ℝ)
    (b : LatticeLink (ι → ℤ) ι) : fineCurlTranspose L j (F - G) b =
      fineCurlTranspose L j F b - fineCurlTranspose L j G b := by
  simp only [fineCurlTranspose, Pi.sub_apply]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> ring

theorem fineCurlTranspose_sum {α : Type*} (s : Finset α)
    (F : α → LatticePlaquette (ι → ℤ) ι → ℝ) (b : LatticeLink (ι → ℤ) ι) :
    fineCurlTranspose L j (∑ a ∈ s, F a) b = ∑ a ∈ s, fineCurlTranspose L j (F a) b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fineCurlTranspose]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, fineCurlTranspose_add, ih]

omit [Fintype ι] in
/-- The fine gradient is the lattice gradient of `ξ⁻¹ φ`. -/
theorem fineGradient_eq_gradient (φ : (ι → ℤ) → ℝ) :
    fineGradient L j φ = Abelian.gradient (Pi.single · 1) ((levelSpacing L j)⁻¹ • φ) := by
  funext b
  rw [fineGradient, map_smul, Pi.smul_apply, smul_eq_mul]

omit [Fintype ι] in
/-- **`D d = 0`**: the fine curl of a fine gradient vanishes. -/
theorem fineCurl_fineGradient (φ : (ι → ℤ) → ℝ) (p : LatticePlaquette (ι → ℤ) ι) :
    fineCurl L j (fineGradient L j φ) p = 0 := by
  rw [fineCurl, fineGradient_eq_gradient, Abelian.curl_gradient, Pi.zero_apply, mul_zero]

omit [Fintype ι] in
theorem fineGradient_add (φ ψ : (ι → ℤ) → ℝ) (b : LatticeLink (ι → ℤ) ι) :
    fineGradient L j (φ + ψ) b = fineGradient L j φ b + fineGradient L j ψ b := by
  simp only [fineGradient, map_add, Pi.add_apply, mul_add]

end Linear

/-! ### The pairing argument -/

section Pairing

variable (L j : ℕ)

/-- **The pairing identity of `Qᵀ` for a summable pairing family** (YM3 L42644,
`tsum_straightAverage_mul` with its finite-support hypothesis replaced by the summability of the
family `(b, k) ↦ h(b) ω(⟨y_k, μ⟩)` over the fine bonds and the steps of the straight paths):
`∑_c (Q h)(c) ω(c) = ξ³ ∑_b h(b) (Qᵀ ω)(b)`. -/
theorem tsum_straightAverage_mul_of_summable [NeZero L] (h ω : LatticeLink (ι → ℤ) ι → ℝ)
    (hG : Summable fun q : LatticeLink (ι → ℤ) ι × Fin (L ^ j) ↦ h q.1 *
      ω ⟨intBlockIndex (L ^ j) (q.1.site - ((q.2 : ℕ) : ℤ) • Pi.single q.1.dir 1), q.1.dir⟩) :
    ∑' c, straightAverage L j h c * ω c =
      levelSpacing L j ^ 3 * ∑' b, h b * straightAverageTranspose L j ω b := by
  have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hξ : levelSpacing L j ≠ 0 := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j).ne'
  obtain ⟨G, hGd⟩ : ∃ G : LatticeLink (ι → ℤ) ι × Fin (L ^ j) → ℝ, G = fun q ↦ h q.1 *
      ω ⟨intBlockIndex (L ^ j) (q.1.site - ((q.2 : ℕ) : ℤ) • Pi.single q.1.dir 1), q.1.dir⟩ :=
    ⟨_, rfl⟩
  have hGs : Summable G := by rw [hGd]; exact hG
  have hFs : Summable (G ∘ straightPathEquiv (ι := ι) hS) :=
    (straightPathEquiv (ι := ι) hS).summable_iff.2 hGs
  have h1 : ∑' c, straightAverage L j h c * ω c =
      levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ *
        ∑' c, ∑' q, (G ∘ straightPathEquiv (ι := ι) hS) (c, q) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun c ↦ straightAverage_mul_eq_tsum_straightPathEquiv L j hS G h ω hGd c
  have h2 : ∑' c, ∑' q, (G ∘ straightPathEquiv (ι := ι) hS) (c, q) =
      ∑' b, ∑' k, G (b, k) := by
    have hT : ∑' p, (G ∘ straightPathEquiv (ι := ι) hS) p = ∑' q, G q :=
      (straightPathEquiv (ι := ι) hS).tsum_eq G
    rw [← hFs.tsum_prod' fun c ↦ hFs.comp_injective (Prod.mk_right_injective c), hT]
    exact hGs.tsum_prod' fun b ↦ hGs.comp_injective (Prod.mk_right_injective b)
  have key (x y : ℝ) : levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ * (x * y) =
      levelSpacing L j ^ 3 * (x * ((levelSpacing L j ^ 3)⁻¹ *
        (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) * y)) := by
    rw [show levelSpacing L j ^ 3 * (x * ((levelSpacing L j ^ 3)⁻¹ *
        (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) * y)) =
        levelSpacing L j ^ 3 * (levelSpacing L j ^ 3)⁻¹ *
          (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ * (x * y)) by ring,
      mul_inv_cancel₀ (pow_ne_zero 3 hξ), one_mul]
  have h3 (b : LatticeLink (ι → ℤ) ι) :
      levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ * ∑' k, G (b, k) =
        levelSpacing L j ^ 3 * (h b * straightAverageTranspose L j ω b) := by
    have hk : ∑ k : Fin (L ^ j), G (b, k) = ∑ k ∈ range (L ^ j), h b *
        ω ⟨intBlockIndex (L ^ j) (b.site - (k : ℤ) • Pi.single b.dir 1), b.dir⟩ := by
      rw [hGd]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ h b *
        ω ⟨intBlockIndex (L ^ j) (b.site - (k : ℤ) • Pi.single b.dir 1), b.dir⟩) (L ^ j)
    rw [tsum_fintype, hk, straightAverageTranspose]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ key _ _
  rw [h1, h2, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr h3

/-- **`Qᵀ` at the top bond of the straight paths of `c`**: every one of the `L^j` steps
`u - k e_μ` from `u = L^j y + (L^j - 1 - ⌊L^j/2⌋) e_μ` lies in the block of `y`
(`c = ⟨y, μ⟩`), so `(Qᵀ ω)(⟨u, μ⟩) = ξ⁻³ ξ L^{-dj} L^j ω(c)`. -/
theorem straightAverageTranspose_topLink [NeZero L] (ω : LatticeLink (ι → ℤ) ι → ℝ)
    (c : LatticeLink (ι → ℤ) ι) :
    straightAverageTranspose L j ω ⟨((L ^ j : ℕ) : ℤ) • c.site +
      Pi.single c.dir (((L ^ j : ℕ) : ℤ) - 1 - ((L ^ j / 2 : ℕ) : ℤ)), c.dir⟩ =
      (levelSpacing L j ^ 3)⁻¹ * (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) *
        ((L ^ j : ℕ) : ℝ) * ω c := by
  have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have key : ∀ k ∈ range (L ^ j), ω ⟨intBlockIndex (L ^ j) ((((L ^ j : ℕ) : ℤ) • c.site +
      Pi.single c.dir (((L ^ j : ℕ) : ℤ) - 1 - ((L ^ j / 2 : ℕ) : ℤ))) -
        (k : ℤ) • Pi.single c.dir 1), c.dir⟩ = ω c := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hm : (Pi.single c.dir (((L ^ j : ℕ) : ℤ) - 1 - ((L ^ j / 2 : ℕ) : ℤ) - k) : ι → ℤ) ∈
        (blockOffsets (L ^ j) : Finset (ι → ℤ)) := by
      refine mem_blockOffsets.2 fun ν ↦ ?_
      by_cases hν : ν = c.dir
      · subst hν
        rw [Pi.single_eq_same]
        generalize L ^ j = S at hk ⊢
        constructor <;> omega
      · rw [Pi.single_eq_of_ne hν]
        generalize L ^ j = S at hS ⊢
        constructor <;> omega
    have he : ((L ^ j : ℕ) : ℤ) • c.site + Pi.single c.dir (((L ^ j : ℕ) : ℤ) - 1 -
        ((L ^ j / 2 : ℕ) : ℤ)) - (k : ℤ) • Pi.single c.dir 1 = ((L ^ j : ℕ) : ℤ) • c.site +
          Pi.single c.dir (((L ^ j : ℕ) : ℤ) - 1 - ((L ^ j / 2 : ℕ) : ℤ) - k) := by
      funext ν
      by_cases hν : ν = c.dir
      · subst hν
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]
        ring
      · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hν,
          smul_eq_mul, mul_zero, sub_zero, add_zero]
    rw [he, intBlockIndex_smul_add hS c.site _ hm]
  rw [straightAverageTranspose, Finset.sum_congr rfl key, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  ring

/-- **The pairing argument** (YM3 L42877–42879, "Pairing gives `DE = 0`"): an absolutely
summable field `E` on the fine bonds with `Q E = 0` and `Dᵀ D E = Qᵀ Ω` is curl free. `Ω` is
bounded (read at the top bonds, `straightAverageTranspose_topLink`), so the pairing identity
gives `∑_b E(b) (Dᵀ D E)(b) = ξ⁻³ ∑_c (Q E)(c) Ω(c) = 0`, and summation by parts
`∑_p (D E)(p)² = 0`. -/
theorem fineCurl_eq_zero_of_straightAverage_eq_zero [NeZero L]
    {E Ω : LatticeLink (ι → ℤ) ι → ℝ} (hE : Summable fun b ↦ |E b|)
    (hQ : ∀ c, straightAverage L j E c = 0)
    (hDD : ∀ b, fineCurlTranspose L j (fineCurl L j E) b = straightAverageTranspose L j Ω b)
    (p : LatticePlaquette (ι → ℤ) ι) : fineCurl L j E p = 0 := by
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  set B := ∑' b, |E b|
  have hEb : ∀ b, |E b| ≤ B := fun b ↦ hE.le_tsum b fun _ _ ↦ abs_nonneg _
  have hDE : ∀ p, |fineCurl L j E p| ≤ |(levelSpacing L j)⁻¹| * (4 * B) := by
    intro p
    rw [fineCurl, Abelian.curl_apply, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := abs_sub (E ⟨p.site, p.dir1⟩ + E ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
      E ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (E ⟨p.site, p.dir2⟩)
    have := abs_sub (E ⟨p.site, p.dir1⟩ + E ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      (E ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
    have := abs_add_le (E ⟨p.site, p.dir1⟩) (E ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
    linarith [hEb ⟨p.site, p.dir1⟩, hEb ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
      hEb ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, hEb ⟨p.site, p.dir2⟩]
  have hDDb := abs_fineCurlTranspose_le L j hDE
  set K₂ := |(levelSpacing L j)⁻¹| * (Fintype.card ι * (2 * |(|(levelSpacing L j)⁻¹| * (4 * B))|))
  set K : ℝ := (levelSpacing L j ^ 3)⁻¹ * (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) *
    ((L ^ j : ℕ) : ℝ) with hKd
  have hK : 0 < K := by
    have : (0 : ℝ) < ((L ^ j : ℕ) : ℝ) :=
      Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j)
    exact mul_pos (mul_pos (inv_pos.2 (pow_pos hξ 3)) (mul_pos hξ (inv_pos.2 (pow_pos hL _))))
      this
  have hΩ : ∀ c, |Ω c| ≤ K⁻¹ * K₂ := fun c ↦ by
    have h1 := straightAverageTranspose_topLink L j Ω c
    rw [← hDD] at h1
    have h2 := hDDb ⟨((L ^ j : ℕ) : ℤ) • c.site +
      Pi.single c.dir (((L ^ j : ℕ) : ℤ) - 1 - ((L ^ j / 2 : ℕ) : ℤ)), c.dir⟩
    rw [h1, abs_mul, abs_of_pos hK] at h2
    rw [le_inv_mul_iff₀ hK]
    exact h2
  have h1 : Summable fun q : LatticeLink (ι → ℤ) ι × Fin (L ^ j) ↦ |E q.1| := by
    simpa only [mul_one] using hE.mul_of_nonneg
      (Summable.of_finite (f := fun _ : Fin (L ^ j) ↦ (1 : ℝ))) (fun _ ↦ abs_nonneg _)
      (fun _ ↦ zero_le_one)
  have hpair := tsum_straightAverage_mul_of_summable L j E Ω
    (summable_mul_of_abs_le h1 fun q ↦ hΩ _)
  simp only [hQ, zero_mul, tsum_zero] at hpair
  have h0 : ∑' b, E b * straightAverageTranspose L j Ω b = 0 := by
    rcases mul_eq_zero.1 hpair.symm with h | h
    · exact absurd h (pow_ne_zero 3 hξ.ne')
    · exact h
  simp_rw [← hDD] at h0
  rw [tsum_mul_fineCurlTranspose L j hE hDE] at h0
  have hs := summable_fineCurl_mul L j hE hDE
  have hz := (hasSum_zero_iff_of_nonneg fun p ↦ mul_self_nonneg (fineCurl L j E p)).1
    (h0 ▸ hs.hasSum)
  exact mul_self_eq_zero.1 (congrFun hz p)

omit [Fintype ι] in
/-- **A curl-free field on `ℤ^ι` is a fine gradient** (YM3 L42891–42894, "A curl-free form on
the infinite cubic lattice has a primitive"): the Poincaré lemma
`CubicalCochain.exists_coboundary_eq` in degree one. -/
theorem exists_fineGradient_eq_of_fineCurl_eq_zero [Finite ι] [NeZero L]
    {E : LatticeLink (ι → ℤ) ι → ℝ}
    (hE : ∀ p, fineCurl L j E p = 0) : ∃ θ : (ι → ℤ) → ℝ, ∀ l, E l = fineGradient L j θ l := by
  have : Fintype ι := Fintype.ofFinite ι
  have hξ : levelSpacing L j ≠ 0 :=
    (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j).ne'
  have hc : ∀ p, Abelian.curl (Pi.single · 1) E p = 0 := fun p ↦ by
    have h := hE p
    rw [fineCurl, mul_eq_zero] at h
    exact h.resolve_left (inv_ne_zero hξ)
  have hu : CubicalCochain.coboundary (fun i ↦ (Pi.single i 1 : ι → ℤ)) 1
      (E ∘ LatticeLink.equivCubicalCell.symm) = 0 := by
    funext σ
    obtain ⟨p, rfl⟩ := LatticePlaquette.equivCubicalCell.surjective σ
    rw [← Abelian.curl_apply_eq_coboundary]
    exact hc p
  obtain ⟨v, hv⟩ := CubicalCochain.exists_coboundary_eq (k := 0) hu
  refine ⟨levelSpacing L j • (v ∘ CubicalCell.vertexEquiv), fun l ↦ ?_⟩
  rw [fineGradient, map_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hξ,
    one_mul, Abelian.gradient_apply_eq_coboundary]
  have h1 : (v ∘ CubicalCell.vertexEquiv) ∘ CubicalCell.vertexEquiv.symm = v := by
    funext σ
    simp
  rw [h1, hv]
  simp

end Pairing

/-! ### II-129-31 at `λ = δ_x` -/

section Gradient

variable (L j : ℕ)

omit [LinearOrder ι] in
/-- An exponentially decaying field on the links of `ℤ^ι` is absolutely summable. -/
theorem summable_abs_of_le_exp {h : LatticeLink (ι → ℤ) ι → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ b, |h b| ≤ C * Real.exp (-δ * ‖b.site‖)) : Summable fun b ↦ |h b| := by
  have h1 : Summable fun w : ι → ℤ ↦ Real.exp (-(δ * ‖w‖)) := summable_exp_neg_mul_norm_int hδ
  have h2 : Summable fun q : (ι → ℤ) × ι ↦ Real.exp (-(δ * ‖q.1‖)) := by
    simpa only [mul_one] using h1.mul_of_nonneg (Summable.of_finite (f := fun _ : ι ↦ (1 : ℝ)))
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ zero_le_one)
  have h3 : Summable fun b : LatticeLink (ι → ℤ) ι ↦ Real.exp (-(δ * ‖b.site‖)) :=
    (LatticeLink.equivProd.summable_iff.2 h2).congr fun b ↦ rfl
  refine (h3.mul_left C).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun b ↦ ?_
  rw [neg_mul_eq_neg_mul]
  exact hh b

omit [Fintype ι] in
/-- The block `B^j(x)` of a coarse site is finite. -/
theorem finite_setOf_intBlockIndex_eq [Finite ι] {S : ℕ} (hS : 0 < S) (x : ι → ℤ) :
    {z : ι → ℤ | intBlockIndex S z = x}.Finite := by
  have : Fintype ι := Fintype.ofFinite ι
  have hfin : ((fun m ↦ (S : ℤ) • x + m) ''
      ((blockOffsets S : Finset (ι → ℤ)) : Set (ι → ℤ))).Finite :=
    (Finset.finite_toSet _).image _
  refine hfin.subset fun z hz ↦ ⟨z - (S : ℤ) • x, ?_, by simp⟩
  have hz' : intBlockIndex S z = x := hz
  have h := sub_smul_intBlockIndex_mem hS z
  rw [hz'] at h
  exact Finset.mem_coe.2 h

/-- **The block average of the block indicator**: `Q'(1_{B^j(x)})(y) = δ_{xy}`. -/
theorem scalarAverage_blockIndicator [NeZero L] (x y : ι → ℤ) :
    scalarAverage L j (fun z ↦ if intBlockIndex (L ^ j) z = x then (1 : ℝ) else 0) y =
      if y = x then 1 else 0 := by
  have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  rw [scalarAverage, Finset.sum_congr rfl fun m hm ↦ by
    rw [intBlockIndex_smul_add hS y m hm], Finset.sum_const, card_blockOffsets, nsmul_eq_mul]
  have hc : (((L ^ j) ^ Fintype.card ι : ℕ) : ℝ) = (L : ℝ) ^ (j * Fintype.card ι) := by
    rw [Nat.cast_pow, Nat.cast_pow, ← pow_mul]
  rw [hc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hL.ne'), one_mul]

/-- `∑_ν [⟨s, μ⟩ = ⟨x - e_ν, ν⟩] = [s + e_μ = x]`. -/
theorem sum_ite_link_eq_sub_single (s x : ι → ℤ) (μ : ι) :
    ∑ ν, (if (⟨s, μ⟩ : LatticeLink (ι → ℤ) ι) = ⟨x - Pi.single ν 1, ν⟩ then (1 : ℝ) else 0) =
      if s + Pi.single μ 1 = x then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single μ (fun ν _ hν ↦ ite_eq_right (fun h ↦
    hν (congrArg LatticeLink.dir h).symm)) (by simp)]
  simp only [LatticeLink.mk.injEq, and_true, eq_sub_iff_add_eq]

/-- `∑_ν [⟨s, μ⟩ = ⟨x, ν⟩] = [s = x]`. -/
theorem sum_ite_link_eq (s x : ι → ℤ) (μ : ι) :
    ∑ ν, (if (⟨s, μ⟩ : LatticeLink (ι → ℤ) ι) = ⟨x, ν⟩ then (1 : ℝ) else 0) =
      if s = x then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single μ (fun ν _ hν ↦ ite_eq_right (fun h ↦
    hν (congrArg LatticeLink.dir h).symm)) (by simp)]
  simp only [LatticeLink.mk.injEq, and_true]

/-- **The response of a coarse gradient is a fine gradient** (YM3 (II-129-31), L42873–42895, at
`λ = δ_x`): where the free response columns exist and are unique (the first clause of
`freeResponseDefined`; their uniqueness is `eq_of_isFreeResponseColumn`, their existence is
`exists_isFreeResponseColumn`), the response
`𝖧^{[j]} ∂δ_x = ∑_ν (𝔨^{⟨x - e_ν, ν⟩} - 𝔨^{⟨x, ν⟩})` is the fine gradient `∇^ξ θ` of a fine site
function `θ`. The source's proof: with `λ^♭ = 1_{B^j(x)}`,
`E = 𝖧^{[j]} ∂δ_x - d λ^♭` has `Q E = 0` and `Dᵀ D E = Qᵀ ω`, the pairing gives `D E = 0`
(`fineCurl_eq_zero_of_straightAverage_eq_zero`) and a curl-free form on `ℤ^ι` has a primitive
(`exists_fineGradient_eq_of_fineCurl_eq_zero`). -/
theorem exists_fineGradient_eq_sum_freeResponseKernel_sub [NeZero L]
    (hcol : ∀ c : LatticeLink (ι → ℤ) ι,
      ∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
        IsFreeResponseColumn L j c hω.1 hω.2) (x : ι → ℤ) :
    ∃ θ : (ι → ℤ) → ℝ, ∀ l, ∑ ν, (freeResponseKernel L j ⟨x - Pi.single ν 1, ν⟩ l -
      freeResponseKernel L j ⟨x, ν⟩ l) = fineGradient L j θ l := by
  have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  set col : LatticeLink (ι → ℤ) ι → (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ) :=
    fun c ↦ (hcol c).exists.choose with hcold
  have hcs : ∀ c, IsFreeResponseColumn L j c (col c).1 (col c).2 := fun c ↦
    (hcol c).exists.choose_spec
  have hk : ∀ c, freeResponseKernel L j c = (col c).1 := fun c ↦ by
    funext b
    rw [freeResponseKernel, dite_eq_left (hcol c)]
  set H : LatticeLink (ι → ℤ) ι → ℝ :=
    ∑ ν, ((col ⟨x - Pi.single ν 1, ν⟩).1 - (col ⟨x, ν⟩).1) with hH
  set Ω : LatticeLink (ι → ℤ) ι → ℝ :=
    ∑ ν, ((col ⟨x - Pi.single ν 1, ν⟩).2 - (col ⟨x, ν⟩).2) with hΩ
  set lam : (ι → ℤ) → ℝ := fun z ↦ if intBlockIndex (L ^ j) z = x then 1 else 0 with hlam
  set E : LatticeLink (ι → ℤ) ι → ℝ := H - fineGradient L j lam with hEd
  -- `Q E = 0`
  have hQ : ∀ c, straightAverage L j E c = 0 := by
    rintro ⟨s, μ⟩
    rw [hEd, straightAverage_sub, hH, straightAverage_sum, straightAverage_fineGradient,
      scalarAverage_blockIndicator, scalarAverage_blockIndicator]
    simp only [straightAverage_sub, (hcs _).2.2.1]
    rw [Finset.sum_sub_distrib, sum_ite_link_eq_sub_single, sum_ite_link_eq]
    ring
  -- `Dᵀ D E = Qᵀ Ω`
  have hDD : ∀ b, fineCurlTranspose L j (fineCurl L j E) b = straightAverageTranspose L j Ω b := by
    intro b
    have hc : fineCurl L j E = ∑ ν, (fineCurl L j (col ⟨x - Pi.single ν 1, ν⟩).1 -
        fineCurl L j (col ⟨x, ν⟩).1) := by
      funext p
      rw [hEd, fineCurl_sub, fineCurl_fineGradient, sub_zero, hH, fineCurl_sum,
        Finset.sum_apply]
      simp only [fineCurl_sub, Pi.sub_apply]
    rw [hc, fineCurlTranspose_sum, hΩ, straightAverageTranspose_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [fineCurlTranspose_sub, straightAverageTranspose_sub, (hcs _).2.1, (hcs _).2.1]
  -- `E` is absolutely summable
  have hcol1 : ∀ c, Summable fun b ↦ |(col c).1 b| := fun c ↦ by
    obtain ⟨C, δ, hδ, hb⟩ := (hcs c).1
    exact summable_abs_of_le_exp hδ hb
  have hG : Summable fun b ↦ |fineGradient L j lam b| := by
    refine summable_of_hasFiniteSupport ?_
    have hB := finite_setOf_intBlockIndex_eq hS x
    refine (Set.finite_iUnion fun μ : ι ↦ ((hB.union (hB.image
      fun z ↦ z - Pi.single μ 1)).image fun z ↦ (⟨z, μ⟩ : LatticeLink (ι → ℤ) ι))).subset ?_
    intro l hl
    rw [Function.mem_support] at hl
    refine Set.mem_iUnion.2 ⟨l.dir, l.site, ?_, rfl⟩
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, not_or, not_exists,
      not_and] at hn
    apply hl
    have h1 : lam l.site = 0 := by simp only [hlam, hn.1, ite_false]
    have h2 : lam (l.site + Pi.single l.dir 1) = 0 := by
      have h3 := hn.2 (l.site + Pi.single l.dir 1)
      simp only [add_sub_cancel_right, not_true_eq_false, imp_false] at h3
      simp only [hlam, h3, ite_false]
    rw [fineGradient, Abelian.gradient_apply, LatticeLink.target, h1, h2, sub_zero, mul_zero,
      abs_zero]
  have hE : Summable fun b ↦ |E b| := by
    have hsum : Summable fun b ↦ ∑ ν, (|(col ⟨x - Pi.single ν 1, ν⟩).1 b| +
        |(col ⟨x, ν⟩).1 b|) + |fineGradient L j lam b| :=
      (summable_sum fun ν _ ↦ (hcol1 _).add (hcol1 _)).add hG
    refine hsum.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun b ↦ ?_
    rw [hEd, Pi.sub_apply, hH, Finset.sum_apply]
    refine (abs_sub _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun ν _ ↦ ?_)) le_rfl)
    rw [Pi.sub_apply]
    exact abs_sub _ _
  obtain ⟨θ', hθ'⟩ := exists_fineGradient_eq_of_fineCurl_eq_zero L j
    (fineCurl_eq_zero_of_straightAverage_eq_zero L j hE hQ hDD)
  refine ⟨θ' + lam, fun l ↦ ?_⟩
  have h1 : ∑ ν, (freeResponseKernel L j ⟨x - Pi.single ν 1, ν⟩ l -
      freeResponseKernel L j ⟨x, ν⟩ l) = H l := by
    rw [hH, Finset.sum_apply]
    simp only [hk, Pi.sub_apply]
  have h2 : H l = E l + fineGradient L j lam l := by
    rw [hEd, Pi.sub_apply, sub_add_cancel]
  rw [h1, h2, hθ' l, fineGradient_add]

end Gradient

end LatticeGauge.LargeField
