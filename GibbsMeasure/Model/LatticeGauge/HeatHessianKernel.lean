/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SecondMomentSymmetry

/-!
# The heat Hessian kernel: gauge invariance and decay

The heat Hessian kernel `K_σ(b, b') = hessHeat F σ b b' = ∑_N (-σ)^N/N! hessN F N b b'` of a
local family `F` of link monomials: the second derivative at `B = 0` of the pointed heat trace
`tr (e^{-σ H_B})(0, 0)` in the directions `δ_b`, `δ_{b'}`.

* `LinkFamily.exists_bounds`: every local family has bounded displacements, chain sites and chain
  masses, so every statement below holds for every local family.
* `tsum_mul_linkGrad_hessN`, `tsum_mul_linkGrad_hessHeat`, `tsum_re_hessHeat_mul_linkGrad`:
  **the kernel of a covariant family annihilates every gradient** (of polynomial growth at the
  heat level), `∑_{b'} K_σ(b, b') (dλ)(b') = 0`: the vanishing zeroth moments are the case
  `λ = x_ν`, and the quadratic case `λ = x_ν x_λ` makes the second moments antisymmetric.
* `re_heatCoeff_two_eq_quarter_incrementCoeffD_of_invariant`: **the coefficient of `s²` of the
  heat trace per cell of a covariant family is `¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑ f²` as soon as the
  second moments of `Re K_σ` are invariant under the permutations and reflections of the axes.**
* `hessN_eq_zero_of_lt`, `norm_hessN_le`, `exists_norm_hessHeat_le`: **the kernel decays faster
  than every exponential**, `‖K_σ(b, b')‖ ≤ C_δ e^{-δ(|x_b|₁ + |x_{b'}|₁)}` for every `δ ≥ 0`;
  `LinkFamily.exists_norm_hessHeat_le_exp`, `LinkFamily.IsCovariant.tsum_re_hessHeat_mul_linkGrad`:
  the same for every local family, with no further hypothesis.
-/

@[expose] public section

open Finset Nat MagneticKernel
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K n : Type*} [Fintype K] [Fintype n] [DecidableEq n] {F : LinkFamily K ι n}

/-! ### Bounds of a local family -/

omit [DecidableEq ι] in
/-- **Every local family is bounded**: its displacements and the sites of its chains have
bounded `ℓ¹` norm, and its chains bounded `ℓ¹` mass. -/
theorem LinkFamily.exists_bounds {K n : Type*} [Finite K] (F : LinkFamily K ι n) :
    ∃ R Γ : ℝ, 0 ≤ R ∧ 0 ≤ Γ ∧ (∀ m, oneNorm (F.v m) ≤ R) ∧
      (∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) ∧ ∀ m, chainL1 (F.γ m) ≤ Γ := by
  classical
  have := Fintype.ofFinite K
  have h1 : 0 ≤ ∑ m, oneNorm (F.v m) := Finset.sum_nonneg fun _ _ ↦ oneNorm_nonneg _
  have h2 : 0 ≤ ∑ m, ∑ l ∈ (F.γ m).support, oneNorm l.site :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ oneNorm_nonneg _
  refine ⟨∑ m, oneNorm (F.v m) + ∑ m, ∑ l ∈ (F.γ m).support, oneNorm l.site,
    ∑ m, chainL1 (F.γ m), by positivity, Finset.sum_nonneg fun m _ ↦ chainL1_nonneg _,
    fun m ↦ ?_, fun m l hl ↦ ?_, fun m ↦ ?_⟩
  · have := Finset.single_le_sum (f := fun m ↦ oneNorm (F.v m)) (fun _ _ ↦ oneNorm_nonneg _)
      (Finset.mem_univ m)
    linarith
  · have h3 := Finset.single_le_sum (f := fun l ↦ oneNorm l.site) (fun _ _ ↦ oneNorm_nonneg _) hl
    have h4 := Finset.single_le_sum (f := fun m ↦ ∑ l ∈ (F.γ m).support, oneNorm l.site)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ oneNorm_nonneg _) (Finset.mem_univ m)
    linarith
  · exact Finset.single_le_sum (f := fun m ↦ chainL1 (F.γ m)) (fun _ _ ↦ chainL1_nonneg _)
      (Finset.mem_univ m)

/-! ### Gauge invariance -/

/-- **The pointed Hessian kernel of a covariant family annihilates every gradient**:
`∑_{b'} hessN F N b b' (dλ)(b') = 0`. -/
theorem tsum_mul_linkGrad_hessN {q : ℝ} (hF : F.IsCovariant q) (N : ℕ)
    (b : LatticeLink (ι → ℤ) ι) (lam : (ι → ℤ) → ℝ) :
    ∑' b', F.hessN N b b' * (linkGrad lam b' : ℂ) = 0 := by
  classical
  set S : Finset (LatticeLink (ι → ℤ) ι) := Finset.univ.biUnion fun w : Fin N → K ↦
    (F.wordChain 0 w).support
  have hmem (w : Fin N → K) {l : LatticeLink (ι → ℤ) ι} (hl : l ∉ S) : F.wordChain 0 w l = 0 := by
    by_contra h
    exact hl (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finsupp.mem_support_iff.2 h⟩)
  rw [tsum_eq_sum (s := S) fun b' hb' ↦ by
    unfold LinkFamily.hessN
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    simp [hmem w hb']]
  have hw (w : Fin N → K) (hw : wordSum F.v w = 0) :
      ∑ b' ∈ S, (F.wordChain 0 w b' : ℂ) * (linkGrad lam b' : ℂ) = 0 := by
    have h := LinkFamily.chainPair_wordChain_linkGrad hF lam 0 w
    rw [hw, sub_zero, sub_self, mul_zero] at h
    have hsub : (F.wordChain 0 w).support ⊆ S :=
      fun l hl ↦ Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, hl⟩
    have h' : chainPair (F.wordChain 0 w) (linkGrad lam) =
        ∑ b' ∈ S, F.wordChain 0 w b' * linkGrad lam b' := by
      rw [chainPair, Finsupp.sum]
      exact Finset.sum_subset hsub (fun l _ hl ↦ by simp [Finsupp.notMem_support_iff.1 hl])
    rw [h'] at h
    exact_mod_cast h
  simp only [LinkFamily.hessN, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hc : wordSum F.v w = 0
  · simp only [hc, ↓reduceIte]
    have e : ∀ b' ∈ S, -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ) *
        (F.wordChain 0 w b' : ℂ)) * (linkGrad lam b' : ℂ) =
        -((wordProd F.M w).trace * (F.wordChain 0 w b : ℂ)) *
          ((F.wordChain 0 w b' : ℂ) * (linkGrad lam b' : ℂ)) := fun _ _ ↦ by ring
    rw [Finset.sum_congr rfl e, ← Finset.mul_sum, hw w hc, mul_zero]
  · simp [hc]

/-- **The heat Hessian kernel of a covariant family annihilates every gradient of polynomial
growth**: `∑_{b'} hessHeat F σ b b' (dλ)(b') = 0` when `|dλ(l)| ≤ A (1 + |x_l|₁)^k`. -/
theorem tsum_mul_linkGrad_hessHeat {q : ℝ} (hF : F.IsCovariant q) {R Γ : ℝ} (hR : 0 ≤ R)
    (hv : ∀ m, oneNorm (F.v m) ≤ R) (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R)
    (hΓ0 : 0 ≤ Γ) (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) {A : ℝ} {k : ℕ} (lam : (ι → ℤ) → ℝ)
    (hlam : ∀ l, |linkGrad lam l| ≤ A * (1 + oneNorm l.site) ^ k) (σ : ℝ)
    (b : LatticeLink (ι → ℤ) ι) :
    Summable (fun b' ↦ hessHeat F σ b b' * (linkGrad lam b' : ℂ)) ∧
      ∑' b', hessHeat F σ b b' * (linkGrad lam b' : ℂ) = 0 := by
  set ω : LatticeLink (ι → ℤ) ι → ℝ := fun l ↦ (1 + oneNorm l.site) ^ k
  have hω1 (l : LatticeLink (ι → ℤ) ι) : 1 ≤ ω l :=
    one_le_pow₀ (by linarith [oneNorm_nonneg l.site])
  have hω (l : LatticeLink (ι → ℤ) ι) : |ω l| ≤ 1 * (1 + oneNorm l.site) ^ k := by
    rw [one_mul, abs_of_nonneg (by linarith [hω1 l])]
  have hS := summable_heat_hessN hR hv hγ hΓ0 hΓ zero_le_one ω hω σ
  set g : LatticeLink (ι → ℤ) ι → ℕ → ℂ := fun b' N ↦
    (((-σ) ^ N / N ! : ℝ) : ℂ) * (F.hessN N b b' * (linkGrad lam b' : ℂ))
  have hg : Summable (Function.uncurry g) := by
    have hinj : Function.Injective fun x : LatticeLink (ι → ℤ) ι × ℕ ↦ (x.2, (b, x.1)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.1
    refine Summable.of_norm_bounded ((hS.comp_injective hinj).mul_left |A|) fun x ↦ ?_
    simp only [Function.uncurry, g, Function.comp_apply, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    have h1 : |linkGrad lam x.1| ≤ |A| * (|ω b| * |ω x.1|) := by
      have h0b : 0 ≤ ω b := zero_le_one.trans (hω1 b)
      have h0x : 0 ≤ ω x.1 := zero_le_one.trans (hω1 x.1)
      rw [abs_of_nonneg h0b, abs_of_nonneg h0x]
      calc |linkGrad lam x.1| ≤ A * ω x.1 := hlam x.1
        _ ≤ |A| * ω x.1 := mul_le_mul_of_nonneg_right (le_abs_self A) h0x
        _ ≤ |A| * (ω b * ω x.1) := mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left h0x (hω1 b)) (abs_nonneg A)
    calc |(-σ) ^ x.2 / x.2 !| * (‖F.hessN x.2 b x.1‖ * |linkGrad lam x.1|)
        ≤ |(-σ) ^ x.2 / x.2 !| * (‖F.hessN x.2 b x.1‖ * (|A| * (|ω b| * |ω x.1|))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
            (abs_nonneg _)
      _ = |A| * (|(-σ) ^ x.2 / x.2 !| * (|ω b| * |ω x.1| * ‖F.hessN x.2 b x.1‖)) := by ring
  have hfib (b' : LatticeLink (ι → ℤ) ι) :
      ∑' N, g b' N = hessHeat F σ b b' * (linkGrad lam b' : ℂ) := by
    rw [hessHeat, ← tsum_mul_right]
    exact tsum_congr fun N ↦ by simp only [g]; ring
  refine ⟨(hg.prod).congr hfib, ?_⟩
  rw [← tsum_congr hfib, ← hg.tsum_comm]
  refine (tsum_congr fun N ↦ ?_).trans tsum_zero
  simp only [g]
  rw [tsum_mul_left, tsum_mul_linkGrad_hessN hF N b lam, mul_zero]

/-- The real part of the heat Hessian kernel annihilates every gradient of polynomial growth. -/
theorem tsum_re_hessHeat_mul_linkGrad {q : ℝ} (hF : F.IsCovariant q) {R Γ : ℝ} (hR : 0 ≤ R)
    (hv : ∀ m, oneNorm (F.v m) ≤ R) (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R)
    (hΓ0 : 0 ≤ Γ) (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) {A : ℝ} {k : ℕ} (lam : (ι → ℤ) → ℝ)
    (hlam : ∀ l, |linkGrad lam l| ≤ A * (1 + oneNorm l.site) ^ k) (σ : ℝ)
    (b : LatticeLink (ι → ℤ) ι) :
    ∑' b', (hessHeat F σ b b').re * linkGrad lam b' = 0 := by
  obtain ⟨hs, h0⟩ := tsum_mul_linkGrad_hessHeat hF hR hv hγ hΓ0 hΓ lam hlam σ b
  have := congrArg Complex.re h0
  rw [Complex.re_tsum hs, Complex.zero_re] at this
  refine (tsum_congr fun b' ↦ ?_).trans this
  rw [Complex.re_mul_ofReal]

/-- **The coefficient of `s²` of the heat trace per cell of a covariant family is `¼` of the
coupling-increment coefficient of its heat Hessian kernel times `∑ f²` as soon as the second
moments of the kernel are invariant under the permutations and the reflections of the axes**:
the vanishing zeroth moments and the antisymmetry of the second moments come from the covariance
of the family (`tsum_mul_linkGrad_hessHeat`), the isotropy from the hypercubic invariance
(`exists_isotropic_of_invariant`). -/
theorem re_heatCoeff_two_eq_quarter_incrementCoeffD_of_invariant {q : ℝ}
    (hF : F.IsCovariant q) {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (J : KJet ι n) {r : ℕ}
    (hJ : ∀ i, ∀ v ∈ (J.comp i).support, rad v ≤ r)
    (hsupp : ∀ s, |s| ≤ 1 → ∀ v ∈ (LinkFamily.affineFamily F (affineField f) s).support,
      rad v ≤ r) {B : ℝ}
    (hB : ∀ s, |s| ≤ 1 →
      l1 (LinkFamily.affineFamily F (affineField f) s - J.eval s) ≤ B * |s| ^ 3)
    {R Γ : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (σ : ℝ)
    (hperm : ∀ (π : Equiv.Perm ι) μ κ ν l,
      secondMomentD (fun b b' ↦ (hessHeat F σ b b').re) (π μ) (π κ) (π ν) (π l) =
        secondMomentD (fun b b' ↦ (hessHeat F σ b b').re) μ κ ν l)
    (hsign : ∀ ρ μ κ ν l, secondMomentD (fun b b' ↦ (hessHeat F σ b b').re) μ κ ν l =
      (if μ = ρ then -1 else 1) * (if κ = ρ then -1 else 1) * (if ν = ρ then -1 else 1) *
        (if l = ρ then -1 else 1) * secondMomentD (fun b b' ↦ (hessHeat F σ b b').re) μ κ ν l)
    {μ ν : ι} (hμν : μ ≠ ν) :
    (heatCoeff (fun a b ↦ q * (f a b / 2)) J σ 2).re =
      1 / 4 * incrementCoeffD (fun b b' ↦ (hessHeat F σ b b').re) μ ν *
        ∑ κ, ∑ l, f κ l ^ 2 := by
  have hK := momentSummable_re_hessHeat hR hv hγ hΓ0 hΓ σ
  have hsymm (b b' : LatticeLink (ι → ℤ) ι) :
      (hessHeat F σ b b').re = (hessHeat F σ b' b).re := by
    rw [hessHeat, hessHeat]
    exact congrArg Complex.re (tsum_congr fun N ↦ by rw [hessN_comm])
  have h₁ (b : LatticeLink (ι → ℤ) ι) (ν' : ι) :
      ∑' b', (if b'.dir = ν' then (hessHeat F σ b b').re else 0) = 0 := by
    have := tsum_re_hessHeat_mul_linkGrad hF hR hv hγ hΓ0 hΓ (A := 1) (k := 0)
      (fun x ↦ (x ν' : ℝ)) (fun l ↦ by rw [linkGrad_coord]; split_ifs <;> simp) σ b
    refine (tsum_congr fun b' ↦ ?_).trans this
    rw [linkGrad_coord]
    split_ifs <;> simp
  have hq (b : LatticeLink (ι → ℤ) ι) (ν' l : ι) :
      ∑' b', (hessHeat F σ b b').re * linkGrad (fun x : ι → ℤ ↦ (x ν' : ℝ) * x l) b' = 0 := by
    refine tsum_re_hessHeat_mul_linkGrad hF hR hv hγ hΓ0 hΓ (A := 2) (k := 1) _ (fun b' ↦ ?_) σ b
    rw [linkGrad_quadratic]
    have h1 := abs_le_oneNorm b'.site l
    have h2 := abs_le_oneNorm b'.site ν'
    refine (abs_add_three _ _ _).trans ?_
    have e1 : |(if b'.dir = ν' then (b'.site l : ℝ) else 0)| ≤ oneNorm b'.site := by
      split_ifs <;> simp [h1, oneNorm_nonneg]
    have e2 : |(if b'.dir = l then (b'.site ν' : ℝ) else 0)| ≤ oneNorm b'.site := by
      split_ifs <;> simp [h2, oneNorm_nonneg]
    have e3 : |(if b'.dir = ν' ∧ b'.dir = l then (1 : ℝ) else 0)| ≤ 1 := by
      split_ifs <;> simp
    linarith
  rw [re_heatCoeff_two_eq_cfCoeffD hF f J hJ hsupp hB hR hv hγ hΓ0 hΓ σ]
  exact cfCoeffD_eq_quarter_incrementCoeffD_mul_of_invariant hK hf hsymm h₁ hq hperm hsign hμν

/-! ### Decay -/

omit [DecidableEq ι] in
/-- The pointed Hessian kernel of order `N` vanishes unless both links are within `NR + R` of the
origin. -/
theorem hessN_eq_zero_of_lt {R : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (N : ℕ)
    (b b' : LatticeLink (ι → ℤ) ι)
    (h : N * R + R < oneNorm b.site ∨ N * R + R < oneNorm b'.site) : F.hessN N b b' = 0 := by
  classical
  have h0 : oneNorm (0 : ι → ℤ) = 0 := by simp [oneNorm]
  have hz (w : Fin N → K) (l : LatticeLink (ι → ℤ) ι) (hl : N * R + R < oneNorm l.site) :
      F.wordChain 0 w l = 0 := by
    by_contra hne
    have := oneNorm_site_le_of_mem_wordChain hR hv hγ 0 w l (Finsupp.mem_support_iff.2 hne)
    rw [h0] at this
    linarith
  unfold LinkFamily.hessN
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  split_ifs
  · rcases h with h | h
    · simp [hz w b h]
    · simp [hz w b' h]
  · rfl

omit [DecidableEq ι] in
theorem norm_hessN_le {R Γ : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (N : ℕ) (b b' : LatticeLink (ι → ℤ) ι) :
    ‖F.hessN N b b'‖ ≤ Fintype.card n * (∑ m, ‖F.M m‖) ^ N * (N * Γ) ^ 2 := by
  have := sum_abs_mul_norm_hessN_le hR hv hγ hΓ0 hΓ zero_le_one (k := 0) (fun _ ↦ 1)
    (fun _ ↦ by simp) N {(b, b')}
  simpa using this

omit [DecidableEq ι] in
/-- **The heat Hessian kernel decays faster than every exponential**: for every `δ ≥ 0` there is
`C` with `‖hessHeat F σ b b'‖ ≤ C e^{-δ (|x_b|₁ + |x_{b'}|₁)}`. -/
theorem exists_norm_hessHeat_le {R Γ : ℝ} (hR : 0 ≤ R) (hv : ∀ m, oneNorm (F.v m) ≤ R)
    (hγ : ∀ m, ∀ l ∈ (F.γ m).support, oneNorm l.site ≤ R) (hΓ0 : 0 ≤ Γ)
    (hΓ : ∀ m, chainL1 (F.γ m) ≤ Γ) (σ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C, 0 ≤ C ∧ ∀ b b' : LatticeLink (ι → ℤ) ι,
      ‖hessHeat F σ b b'‖ ≤ C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) := by
  set Λ : ℝ := ∑ m, ‖F.M m‖
  have hΛ : 0 ≤ Λ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set a : ℕ → ℝ := fun N ↦ |σ| ^ N / N ! * (Fintype.card n * Λ ^ N * (N * Γ) ^ 2) *
    Real.exp (2 * δ * (N * R + R))
  have ha0 (N : ℕ) : 0 ≤ a N := by positivity
  set y : ℝ := |σ| * Λ * Real.exp (2 * δ * R)
  have hy : 0 ≤ y := by positivity
  set K0 : ℝ := Fintype.card n * Γ ^ 2 * Real.exp (2 * δ * R)
  have hK0 : 0 ≤ K0 := by positivity
  have hsa : Summable a := by
    refine ((Real.summable_pow_div_factorial (4 * y)).mul_left K0).of_nonneg_of_le ha0
      fun N ↦ ?_
    have e : a N = K0 * ((N : ℝ) ^ 2 * y ^ N / N !) := by
      simp only [a, K0, y]
      rw [show 2 * δ * (N * R + R) = N * (2 * δ * R) + 2 * δ * R by ring, Real.exp_add,
        Real.exp_nat_mul, mul_pow, mul_pow]
      ring
    have hN : (N : ℝ) ^ 2 ≤ 4 ^ N := by
      have h1 : (N : ℝ) ≤ 2 ^ N := by exact_mod_cast N.lt_two_pow_self.le
      calc (N : ℝ) ^ 2 ≤ (2 ^ N) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) h1 2
        _ = 4 ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [e, mul_pow (4 : ℝ) y N]
    refine mul_le_mul_of_nonneg_left ?_ hK0
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right hN (pow_nonneg hy N)
  refine ⟨∑' N, a N, tsum_nonneg ha0, fun b b' ↦ ?_⟩
  set E := Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site)))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hterm (N : ℕ) : ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N b b'‖ ≤ a N * E := by
    by_cases h : N * R + R < oneNorm b.site ∨ N * R + R < oneNorm b'.site
    · rw [hessN_eq_zero_of_lt hR hv hγ N b b' h, mul_zero, norm_zero]
      exact mul_nonneg (ha0 N) hE
    · push Not at h
      have hEge : 1 ≤ Real.exp (2 * δ * (N * R + R)) * E := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        nlinarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg,
        Nat.abs_cast]
      calc |σ| ^ N / N ! * ‖F.hessN N b b'‖
          ≤ |σ| ^ N / N ! * (Fintype.card n * Λ ^ N * (N * Γ) ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_hessN_le hR hv hγ hΓ0 hΓ N b b') (by positivity)
        _ ≤ |σ| ^ N / N ! * (Fintype.card n * Λ ^ N * (N * Γ) ^ 2) *
            (Real.exp (2 * δ * (N * R + R)) * E) :=
            le_mul_of_one_le_right (by positivity) hEge
        _ = a N * E := by simp only [a]; ring
  have hsum : Summable fun N ↦ ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N b b'‖ :=
    (hsa.mul_right E).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [hessHeat]
  calc ‖∑' N, (((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N b b'‖
      ≤ ∑' N, ‖(((-σ) ^ N / N ! : ℝ) : ℂ) * F.hessN N b b'‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' N, a N * E := hsum.tsum_le_tsum hterm (hsa.mul_right E)
    _ = (∑' N, a N) * E := tsum_mul_right

/-! ### Every local family -/

omit [DecidableEq ι] in
/-- **The heat Hessian kernel of every local family decays faster than every exponential.** -/
theorem LinkFamily.exists_norm_hessHeat_le_exp (F : LinkFamily K ι n) (σ : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) : ∃ C, 0 ≤ C ∧ ∀ b b' : LatticeLink (ι → ℤ) ι,
      ‖hessHeat F σ b b'‖ ≤ C * Real.exp (-(δ * (oneNorm b.site + oneNorm b'.site))) := by
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := F.exists_bounds
  exact exists_norm_hessHeat_le hR hv hγ hΓ0 hΓ σ hδ

/-- **The heat Hessian kernel of every covariant family annihilates every gradient of polynomial
growth.** -/
theorem LinkFamily.IsCovariant.tsum_re_hessHeat_mul_linkGrad {q : ℝ} (hF : F.IsCovariant q)
    {A : ℝ} {k : ℕ} (lam : (ι → ℤ) → ℝ)
    (hlam : ∀ l, |linkGrad lam l| ≤ A * (1 + oneNorm l.site) ^ k) (σ : ℝ)
    (b : LatticeLink (ι → ℤ) ι) : ∑' b', (hessHeat F σ b b').re * linkGrad lam b' = 0 := by
  obtain ⟨R, Γ, hR, hΓ0, hv, hγ, hΓ⟩ := F.exists_bounds
  exact LatticeGauge.tsum_re_hessHeat_mul_linkGrad hF hR hv hγ hΓ0 hΓ lam hlam σ b

end LatticeGauge
