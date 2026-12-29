/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalizedHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.FreeResponse
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.PlaneShift

/-!
# The usable norm of the pairs on a domain and the decay of the response directions

YM3_main.tex @5d883a6, L42678–42682: for a localisation domain `X`, `𝔙(X)` is the space of
independent pairs `v = (A, 𝐉)` on the incident fine bonds `Bd(X)` (`IncidentPairSpace`), with norm
`‖v‖_X = max {sup |A|, sup |∇^ξ A|, sup |𝐉|}`, only differences defined on those bonds entering the
maximum; `|·|` is the operator norm on `𝔤^c` (L824).

* `gradientPairs L M j X`: the pairs `(l, l + e_ν)` of incident fine links, on which the fine
  gradient `∇^ξ_ν A(l) = ξ⁻¹ (A(l + e_ν) - A(l))`, `ξ = L^{-j}`, is defined;
* `usableNorm n L M j X`: `‖·‖_X` as a `Seminorm` of `𝔙(X)` (the sup of the three families of
  seminorms); `usableNorm_le` (bound from its three parts), `norm_fst_le_usableNorm`,
  `norm_snd_le_usableNorm`, `gradient_le_usableNorm` (each part is controlled),
  `eq_zero_of_usableNorm_eq_zero` (it is a norm);
* `freeResponseInfinite_single`: `𝖧^{[j]}(t δ_c) = 𝔨^c ⊗ t` (II-56-6, L42665–42666);
* `cubeDist_le_supDist_incidentFineLinks`: a bond of `Bd(X)` at sup distance `ρ` from the coarse
  site of `c` gives `M cubeDist(c, X) ≤ d (ρ + 2M + 1)`;
* `usableNorm_responsePair_le`: from the three pointwise bounds of II-56-6 on the actual kernel
  `freeResponseKernel` (`|𝔨^c(x)|, |∇^ξ_ν 𝔨^c(x)|, |(Dᵀ D 𝔨^c)(x)| ≤ C_𝖧 e^{-δ_𝖧 |x - c₋|_∞}`),
  `‖𝔥_X(t δ_c)‖_X ≤ |t| C_𝖧 e^{δ_𝖧 (2M + 1)} e^{-(δ_𝖧 M / d) cubeDist(c, X)}` (L42964–42970,
  in the cube distance of the carrier).

`fineCurlTranspose_fineCurl_eq`: the source's `Dᵀ D` on the infinite fine lattice, the flat
(I-2-5) after the flat (I-2-4) (`fineCurlTranspose ∘ fineCurl` of `FreeResponse`, the operators
of the free-response system), is `L^{2j} d* d` with the cubical coboundary and codifferential,
the reading in `responsePair`; II-56-6 is stated at the source operator. The bounds II-56-6
themselves are `exists_freeResponseKernel_bounds` (`FreeResponseExistence`).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator NNReal

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

open Classical in
/-- **The gradient pairs of `Bd(X)`** (YM3 L42680–42681): the pairs `(l, l')` of incident fine
links with `l' = l + e_ν` for some direction `ν`, on which the fine gradient of a form on `Bd(X)`
is defined. -/
def gradientPairs (L M j : ℕ) (X : Finset (ι → ℤ)) :
    Finset (↥(incidentFineLinks (ι := ι) L M j X) × ↥(incidentFineLinks (ι := ι) L M j X)) :=
  Finset.univ.filter fun g ↦ ∃ ν : ι,
    (g.2 : LatticeLink (ι → ℤ) ι) = ⟨(g.1 : LatticeLink (ι → ℤ) ι).site + Pi.single ν 1,
      (g.1 : LatticeLink (ι → ℤ) ι).dir⟩

variable (n) in
/-- **The usable norm** `‖v‖_X = max {sup |A|, sup |∇^ξ A|, sup |𝐉|}` of YM3 L42678–42682 on the
pairs `v = (A, 𝐉) ∈ 𝔙(X)`: `|·|` the operator norm on `𝔤^c`, `∇^ξ_ν A(l) = L^j (A(l + e_ν) - A(l))`
on the gradient pairs of `Bd(X)` (`gradientPairs`). -/
def usableNorm (L M j : ℕ) (X : Finset (ι → ℤ)) :
    Seminorm ℂ (IncidentPairSpace (ι := ι) n L M j X) :=
  ((Finset.univ.sup fun l ↦ (normSeminorm ℂ (tracelessSubmodule n)).comp
      ((LinearMap.proj l).comp (LinearMap.fst ℂ _ _))) ⊔
    (gradientPairs L M j X).sup fun g ↦ ((L : ℝ≥0) ^ j) •
      (normSeminorm ℂ (tracelessSubmodule n)).comp
        ((LinearMap.proj (R := ℂ) (φ := fun _ ↦ tracelessSubmodule n) g.2 -
          LinearMap.proj (R := ℂ) (φ := fun _ ↦ tracelessSubmodule n) g.1).comp
            (LinearMap.fst ℂ _ _))) ⊔
    Finset.univ.sup fun l ↦ (normSeminorm ℂ (tracelessSubmodule n)).comp
      ((LinearMap.proj l).comp (LinearMap.snd ℂ _ _))

variable {L M j : ℕ} {X : Finset (ι → ℤ)}

/-- **A bound on the usable norm from its three parts.** -/
theorem usableNorm_le {v : IncidentPairSpace (ι := ι) n L M j X} {a : ℝ} (ha : 0 ≤ a)
    (hA : ∀ l, ‖v.1 l‖ ≤ a)
    (hG : ∀ g ∈ gradientPairs L M j X, (L : ℝ) ^ j * ‖v.1 g.2 - v.1 g.1‖ ≤ a)
    (hJ : ∀ l, ‖v.2 l‖ ≤ a) : usableNorm n L M j X v ≤ a := by
  rw [usableNorm, Seminorm.sup_apply, Seminorm.sup_apply]
  refine max_le (max_le (Seminorm.finset_sup_apply_le ha fun l _ ↦ hA l)
    (Seminorm.finset_sup_apply_le ha fun g hg ↦ ?_)) (Seminorm.finset_sup_apply_le ha
      fun l _ ↦ hJ l)
  rw [smul_apply, Seminorm.comp_apply]
  simpa [NNReal.smul_def] using hG g hg

/-- The usable norm controls `|A(l)|`. -/
theorem norm_fst_le_usableNorm (v : IncidentPairSpace (ι := ι) n L M j X)
    (l : ↥(incidentFineLinks (ι := ι) L M j X)) : ‖v.1 l‖ ≤ usableNorm n L M j X v := by
  rw [usableNorm, Seminorm.sup_apply, Seminorm.sup_apply]
  refine le_max_of_le_left (le_max_of_le_left ?_)
  refine le_trans ?_ (Seminorm.le_finset_sup_apply (Finset.mem_univ l))
  exact le_rfl

/-- The usable norm controls `|𝐉(l)|`. -/
theorem norm_snd_le_usableNorm (v : IncidentPairSpace (ι := ι) n L M j X)
    (l : ↥(incidentFineLinks (ι := ι) L M j X)) : ‖v.2 l‖ ≤ usableNorm n L M j X v := by
  rw [usableNorm, Seminorm.sup_apply]
  refine le_max_of_le_right ?_
  refine le_trans ?_ (Seminorm.le_finset_sup_apply (Finset.mem_univ l))
  exact le_rfl

/-- The usable norm controls the fine gradient `|∇^ξ_ν A(l)| = L^j |A(l + e_ν) - A(l)|`. -/
theorem gradient_le_usableNorm (v : IncidentPairSpace (ι := ι) n L M j X)
    {g : ↥(incidentFineLinks (ι := ι) L M j X) × ↥(incidentFineLinks (ι := ι) L M j X)}
    (hg : g ∈ gradientPairs L M j X) :
    (L : ℝ) ^ j * ‖v.1 g.2 - v.1 g.1‖ ≤ usableNorm n L M j X v := by
  rw [usableNorm, Seminorm.sup_apply, Seminorm.sup_apply]
  refine le_max_of_le_left (le_max_of_le_right ?_)
  refine le_trans (le_of_eq ?_) (Seminorm.le_finset_sup_apply hg)
  rw [smul_apply, Seminorm.comp_apply]
  simp [NNReal.smul_def]

/-- **The usable norm is a norm**: `‖v‖_X = 0` only at `v = 0`. -/
theorem eq_zero_of_usableNorm_eq_zero {v : IncidentPairSpace (ι := ι) n L M j X}
    (h : usableNorm n L M j X v = 0) : v = 0 := by
  refine Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_)
  · exact norm_le_zero_iff.1 ((norm_fst_le_usableNorm v l).trans h.le)
  · exact norm_le_zero_iff.1 ((norm_snd_le_usableNorm v l).trans h.le)

/-! ### The response directions -/

omit [Fintype n] [DecidableEq n] in
/-- **The source's `Dᵀ D` is `L^{2j} d* d`** (YM3 L42636–42645: `D = ξ⁻¹ d`, `Dᵀ = ξ⁻¹ d*`,
`ξ = L^{-j}`): the transpose of the fine curl of the fine curl (`fineCurlTranspose`, `fineCurl`,
the flat (I-2-5) and (I-2-4)) is `L^{2j}` times the cubical codifferential of the cubical
coboundary, the reading of `Dᵀ D` in `responsePair`. -/
theorem fineCurlTranspose_fineCurl_eq (L j : ℕ) (h : LatticeLink (ι → ℤ) ι → ℝ)
    (b : LatticeLink (ι → ℤ) ι) :
    fineCurlTranspose L j (fineCurl L j h) b = (L : ℝ) ^ (2 * j) *
      CubicalCochain.codiff (fun μ ↦ Pi.single μ 1) 1 (CubicalCochain.coboundary
        (fun μ ↦ Pi.single μ 1) 1 (h ∘ LatticeLink.equivCubicalCell.symm))
          (LatticeLink.equivCubicalCell b) := by
  obtain ⟨x, μ⟩ := b
  rw [LatticeLink.equivCubicalCell_apply, CubicalCochain.codiff_coboundary_one_apply]
  simp only [Function.comp_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  simp only [fineCurlTranspose, fineCurl, levelSpacing, inv_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have e1 : x - Pi.single ν 1 + Pi.single μ 1 = x + Pi.single μ 1 - Pi.single ν 1 := by abel
  rcases lt_trichotomy μ ν with hμν | rfl | hνμ
  · rw [dite_eq_left hμν, Abelian.curl_apply, Abelian.curl_apply]
    simp only [sub_add_cancel, e1]
    ring
  · rw [dite_eq_right (lt_irrefl μ), dite_eq_right (lt_irrefl μ), add_sub_cancel_right]
    ring
  · rw [dite_eq_right hνμ.not_gt, dite_eq_left hνμ, Abelian.curl_apply, Abelian.curl_apply]
    simp only [sub_add_cancel, e1]
    ring

omit [DecidableEq n] in
/-- **The response to one coarse bond** (II-56-6, L42665–42666):
`𝖧^{[j]}(t δ_c)(b) = 𝔨^c(b) t`. -/
theorem freeResponseInfinite_single (D : ConstructionData ι n) (j : ℕ)
    (c : LatticeLink (ι → ℤ) ι) (t : tracelessSubmodule n) (b : LatticeLink (ι → ℤ) ι) :
    freeResponseInfinite D j (Pi.single c t) b = freeResponseKernel D.L j c b • t := by
  unfold freeResponseInfinite
  rw [tsum_eq_single c fun c' hc' ↦ by rw [Pi.single_eq_of_ne hc', smul_zero],
    Pi.single_eq_same]

omit [DecidableEq n] in
/-- **A bond of `Bd(X)` far from a coarse bond** (the geometry of L42964–42967): for an incident
fine link `l` of `X` and a coarse link `c`, with `ρ = |l/L^j - c₋|_∞` the sup distance of the base
points in coarse units, `M cubeDist(c, X) ≤ d (ρ + 2M + 1)`, `d = #ι`. -/
theorem mul_cubeDist_le_supDist (hL : 0 < L) (hM : 0 < M) {l : LatticeLink (ι → ℤ) ι}
    (hl : l ∈ incidentFineLinks (ι := ι) L M j X) (c : LatticeLink (ι → ℤ) ι) :
    (M : ℝ) * cubeDist M c X ≤ Fintype.card ι *
      (‖fun i ↦ (l.site i : ℝ) / (L : ℝ) ^ j - c.site i‖ + 2 * M + 1) := by
  simp only [incidentFineLinks, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton] at hl
  obtain ⟨u, ⟨q, hq, hu⟩, μ, hlu⟩ := hl
  have hcd : cubeDist M c X ≤ oneNorm (cubeOf M c.site - q) :=
    csInf_le ⟨0, by rintro _ ⟨n', _, rfl⟩; exact oneNorm_nonneg _⟩ ⟨q, hq, rfl⟩
  set ρ := ‖fun i ↦ (l.site i : ℝ) / (L : ℝ) ^ j - c.site i‖ with hρ
  set P : ℝ := (L : ℝ) ^ j with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by exact_mod_cast hL)
  have hP0 : 0 < P := by linarith
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hcoord : ∀ i, (M : ℝ) * |(cubeOf M c.site i : ℝ) - q i| ≤ ρ + 2 * M + 1 := fun i ↦ by
    have hui := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hu i)
    have hli : l.site i = u i ∨ l.site i = u i - 1 := by
      rcases hlu with rfl | rfl
      · exact Or.inl rfl
      · by_cases h : i = μ
        · subst h; simp
        · simp [Pi.single_eq_of_ne h]
    obtain ⟨hN, hhN⟩ : ∃ hN : ℕ, hN = M * L ^ j / 2 := ⟨_, rfl⟩
    rw [← hhN] at hui
    have hS : ((M * L ^ j : ℕ) : ℝ) = M * P := by rw [hP]; push_cast; ring
    have hh : (hN : ℝ) ≤ (M * P) / 2 := by
      have := Nat.cast_div_le (α := ℝ) (m := M * L ^ j) (n := 2)
      rw [← hhN, hS] at this
      simpa using this
    have hh0 : (0 : ℝ) ≤ hN := Nat.cast_nonneg _
    have h1 : (M * P) * q i - hN - 1 ≤ (l.site i : ℝ) := by
      have a : ((M * L ^ j : ℕ) : ℤ) * q i - (hN : ℤ) - 1 ≤ l.site i := by
        rcases hli with h | h <;> rw [h] <;> omega
      rw [← hS]
      exact_mod_cast a
    have h2 : (l.site i : ℝ) ≤ (M * P) * q i + M * P := by
      have a : l.site i ≤ ((M * L ^ j : ℕ) : ℤ) * q i + ((M * L ^ j : ℕ) : ℤ) := by
        rcases hli with h | h <;> rw [h] <;> omega
      rw [← hS]
      exact_mod_cast a
    have h3 : (M : ℝ) * q i - M / 2 - 1 ≤ (l.site i : ℝ) / P := by
      rw [le_div_iff₀ hP0]
      nlinarith
    have h4 : (l.site i : ℝ) / P ≤ M * q i + M := by
      rw [div_le_iff₀ hP0]
      nlinarith
    have h5 := abs_sub_mul_cubeOf_le hM c.site i
    have h6 : |(l.site i : ℝ) / P - c.site i| ≤ ρ := by
      have := norm_le_pi_norm (fun i ↦ (l.site i : ℝ) / P - c.site i) i
      rwa [Real.norm_eq_abs] at this
    rw [abs_le] at h5 h6
    have key : -(ρ + 2 * M + 1) ≤ (M : ℝ) * ((cubeOf M c.site i : ℝ) - q i) ∧
        (M : ℝ) * ((cubeOf M c.site i : ℝ) - q i) ≤ ρ + 2 * M + 1 := by
      constructor <;> linarith
    calc (M : ℝ) * |(cubeOf M c.site i : ℝ) - q i|
        = |(M : ℝ) * ((cubeOf M c.site i : ℝ) - q i)| := by rw [abs_mul, abs_of_pos hMr]
      _ ≤ ρ + 2 * M + 1 := abs_le.2 key
  calc (M : ℝ) * cubeDist M c X ≤ M * oneNorm (cubeOf M c.site - q) :=
        mul_le_mul_of_nonneg_left hcd hMr.le
    _ = ∑ i, (M : ℝ) * |(cubeOf M c.site i : ℝ) - q i| := by
        rw [oneNorm, Finset.mul_sum]
        simp
    _ ≤ ∑ _i : ι, (ρ + 2 * M + 1) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = Fintype.card ι * (ρ + 2 * M + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [DecidableEq n] in
/-- **The decay factor of a bond of `Bd(X)`**: `e^{-δ_𝖧 ρ} ≤ e^{δ_𝖧 (2M + 1)}
e^{-(δ_𝖧 M / d) cubeDist(c, X)}` (`mul_cubeDist_le_supDist`). -/
theorem exp_neg_supDist_le (hL : 0 < L) (hM : 0 < M) {δH : ℝ} (hδ : 0 ≤ δH)
    {l : LatticeLink (ι → ℤ) ι} (hl : l ∈ incidentFineLinks (ι := ι) L M j X)
    (c : LatticeLink (ι → ℤ) ι) :
    Real.exp (-δH * ‖fun i ↦ (l.site i : ℝ) / (L : ℝ) ^ j - c.site i‖) ≤
      Real.exp (δH * (2 * M + 1)) *
        Real.exp (-(δH * M / Fintype.card ι) * cubeDist M c X) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := mul_cubeDist_le_supDist hL hM hl c
  set ρ := ‖fun i ↦ (l.site i : ℝ) / (L : ℝ) ^ j - c.site i‖
  have hρ : 0 ≤ ρ := norm_nonneg _
  have hcd := cubeDist_nonneg M c X
  rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)).eq_or_lt with hd | hd
  · rw [← hd, div_zero, neg_zero, zero_mul, add_zero]
    nlinarith
  · have key : δH * M / Fintype.card ι * cubeDist M c X ≤ δH * (ρ + 2 * M + 1) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hd]
      have := mul_le_mul_of_nonneg_left h hδ
      nlinarith
    nlinarith

omit [Fintype ι] [LinearOrder ι] in
/-- `‖s t‖ = |s| ‖t‖` for a real scalar `s` and a traceless matrix `t` (operator norm). -/
theorem norm_real_smul_tracelessSubmodule (s : ℝ) (t : tracelessSubmodule n) :
    ‖s • t‖ = |s| * ‖t‖ := by
  have h : ((s • t : tracelessSubmodule n) : Matrix n n ℂ) = (s : ℂ) • (t : Matrix n n ℂ) := by
    ext a b
    simp [Complex.real_smul]
  change ‖((s • t : tracelessSubmodule n) : Matrix n n ℂ)‖ = |s| * ‖(t : Matrix n n ℂ)‖
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs]

omit [Fintype ι] [LinearOrder ι] in
/-- `‖s t - s' t‖ = |s - s'| ‖t‖` for real scalars `s, s'` and a traceless matrix `t`. -/
theorem norm_real_smul_sub_real_smul_tracelessSubmodule (s s' : ℝ) (t : tracelessSubmodule n) :
    ‖s • t - s' • t‖ = |s - s'| * ‖t‖ := by
  have h : ((s • t - s' • t : tracelessSubmodule n) : Matrix n n ℂ) =
      ((s - s' : ℝ) : ℂ) • (t : Matrix n n ℂ) := by
    ext a b
    simp [Complex.real_smul, sub_mul]
  change ‖((s • t - s' • t : tracelessSubmodule n) : Matrix n n ℂ)‖ =
    |s - s'| * ‖(t : Matrix n n ℂ)‖
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs]

omit [Fintype ι] [LinearOrder ι] in
/-- `‖x (s t)‖ = |x s| ‖t‖` for real `x, s` and a traceless matrix `t`. -/
theorem norm_ofReal_smul_real_smul_tracelessSubmodule (x s : ℝ) (t : tracelessSubmodule n) :
    ‖(x : ℂ) • (s • t)‖ = |x * s| * ‖t‖ := by
  have h : (((x : ℂ) • (s • t) : tracelessSubmodule n) : Matrix n n ℂ) =
      ((x * s : ℝ) : ℂ) • (t : Matrix n n ℂ) := by
    ext a b
    simp [Complex.real_smul, mul_assoc]
  change ‖(((x : ℂ) • (s • t) : tracelessSubmodule n) : Matrix n n ℂ)‖ =
    |x * s| * ‖(t : Matrix n n ℂ)‖
  rw [h, norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- **The response directions decay in the usable norm** (L42964–42970, from II-56-6): if the
actual kernel obeys the three pointwise bounds of II-56-6 at level `j`,
`|𝔨^c(b)|, L^j |𝔨^c(b + e_ν) - 𝔨^c(b)|, |(Dᵀ D 𝔨^c)(b)| ≤ C_𝖧 e^{-δ_𝖧 |b/L^j - c₋|_∞}`, with
`Dᵀ D` the source operator `fineCurlTranspose ∘ fineCurl` (= `L^{2j} d* d`,
`fineCurlTranspose_fineCurl_eq`), then
`‖𝔥_X(t δ_c)‖_X ≤ |t| C_𝖧 e^{δ_𝖧 (2M + 1)} e^{-(δ_𝖧 M / d) cubeDist(c, X)}`. -/
theorem usableNorm_responsePair_le (D : ConstructionData ι n) [NeZero D.L] (hM : 0 < M)
    {CH δH : ℝ} (hCH : 0 ≤ CH) (hδ : 0 ≤ δH)
    (hk : ∀ c b : LatticeLink (ι → ℤ) ι, |freeResponseKernel D.L j c b| ≤
      CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ j - c.site i‖))
    (hg : ∀ (c b : LatticeLink (ι → ℤ) ι) (ν : ι), (D.L : ℝ) ^ j *
      |freeResponseKernel D.L j c ⟨b.site + Pi.single ν 1, b.dir⟩ - freeResponseKernel D.L j c b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ j - c.site i‖))
    (hDD : ∀ c b : LatticeLink (ι → ℤ) ι,
      |fineCurlTranspose D.L j (fineCurl D.L j (freeResponseKernel D.L j c)) b| ≤
        CH * Real.exp (-δH * ‖fun i ↦ (b.site i : ℝ) / (D.L : ℝ) ^ j - c.site i‖))
    (c : LatticeLink (ι → ℤ) ι) (t : tracelessSubmodule n) :
    usableNorm n D.L M j X (responsePair D.L M j X (freeResponseInfinite D j) (Pi.single c t)) ≤
      ‖t‖ * CH * Real.exp (δH * (2 * M + 1)) *
        Real.exp (-(δH * M / Fintype.card ι) * cubeDist M c X) := by
  have hL : 0 < D.L := Nat.pos_of_ne_zero (NeZero.ne D.L)
  set a := ‖t‖ * CH * Real.exp (δH * (2 * M + 1)) *
    Real.exp (-(δH * M / Fintype.card ι) * cubeDist M c X) with ha
  have hbond : ∀ l : LatticeLink (ι → ℤ) ι, l ∈ incidentFineLinks (ι := ι) D.L M j X →
      ∀ s : ℝ, |s| ≤ CH * Real.exp (-δH * ‖fun i ↦ (l.site i : ℝ) / (D.L : ℝ) ^ j - c.site i‖) →
        |s| * ‖t‖ ≤ a := fun l hl s hs ↦ by
    have he := exp_neg_supDist_le hL hM hδ hl c
    calc |s| * ‖t‖ ≤ CH * Real.exp (-δH *
          ‖fun i ↦ (l.site i : ℝ) / (D.L : ℝ) ^ j - c.site i‖) * ‖t‖ :=
          mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ ≤ CH * (Real.exp (δH * (2 * M + 1)) *
          Real.exp (-(δH * M / Fintype.card ι) * cubeDist M c X)) * ‖t‖ := by gcongr
      _ = a := by rw [ha]; ring
  have hH : freeResponseInfinite D j (Pi.single c t) =
      fun b ↦ freeResponseKernel D.L j c b • t :=
    funext (freeResponseInfinite_single D j c t)
  have h0 : 0 ≤ a := by rw [ha]; positivity
  refine usableNorm_le h0 (fun l ↦ ?_) (fun g hg' ↦ ?_) fun l ↦ ?_
  · change ‖freeResponseInfinite D j (Pi.single c t) l‖ ≤ a
    rw [freeResponseInfinite_single, norm_real_smul_tracelessSubmodule]
    exact hbond _ l.2 _ (hk c l)
  · change (D.L : ℝ) ^ j * ‖freeResponseInfinite D j (Pi.single c t) g.2 -
      freeResponseInfinite D j (Pi.single c t) g.1‖ ≤ a
    obtain ⟨ν, hν⟩ := (Finset.mem_filter.1 hg').2
    have hLj : (0 : ℝ) < (D.L : ℝ) ^ j := pow_pos (Nat.cast_pos.2 hL) j
    rw [freeResponseInfinite_single, freeResponseInfinite_single,
      norm_real_smul_sub_real_smul_tracelessSubmodule, hν, ← mul_assoc,
      ← abs_of_pos hLj, ← abs_mul]
    refine hbond _ g.1.2 _ ?_
    rw [abs_mul, abs_of_pos hLj]
    exact hg c g.1 ν
  · change ‖((D.L : ℂ) ^ (2 * j)) • CubicalCochain.codiff (fun μ ↦ Pi.single μ 1) 1
      (CubicalCochain.coboundary (fun μ ↦ Pi.single μ 1) 1
        (freeResponseInfinite D j (Pi.single c t) ∘ LatticeLink.equivCubicalCell.symm))
          (LatticeLink.equivCubicalCell (l : LatticeLink (ι → ℤ) ι))‖ ≤ a
    have hcomp : freeResponseInfinite D j (Pi.single c t) ∘ LatticeLink.equivCubicalCell.symm =
        fun e ↦ (LinearMap.toSpanSingleton ℝ (tracelessSubmodule n) t)
          ((freeResponseKernel D.L j c ∘ LatticeLink.equivCubicalCell.symm) e) := by
      funext e
      simp [hH, LinearMap.toSpanSingleton_apply]
    rw [hcomp, CubicalCochain.coboundary_map_linearMap, CubicalCochain.codiff_map_linearMap]
    simp only [LinearMap.toSpanSingleton_apply]
    have hc : ((D.L : ℂ) ^ (2 * j)) = (((D.L : ℝ) ^ (2 * j) : ℝ) : ℂ) := by push_cast; rfl
    rw [hc, norm_ofReal_smul_real_smul_tracelessSubmodule]
    exact hbond _ l.2 _ ((fineCurlTranspose_fineCurl_eq D.L j _ (l : LatticeLink (ι → ℤ) ι)) ▸
      hDD c l)

end LatticeGauge.LargeField
