/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PointedHessian

/-!
# Isotropy of the second moments from gauge invariance and hypercubic symmetry

The array of second moments `m_{μκ,νλ} = ∑_{b ∥ μ, b' ∥ ν} K(b,b') (x_b)_κ (x_{b'})_λ`
(`secondMomentD`) of a moment-summable kernel `K` on the links of `ℤ^ι`.

* `exists_isotropic_of_invariant`: **an array of rank four invariant under the permutations and
  the reflections of the axes and antisymmetric in each pair of indices is isotropic**,
  `m_{μκ,νλ} = β (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`.
* `secondMomentD_eq_neg_swap`: **gauge invariance makes the array antisymmetric in its second
  pair**: if `K` annihilates the gradients of the linear functions `x ↦ x_ν` (vanishing zeroth
  moments) and of the quadratic functions `x ↦ x_ν x_λ`, then `m_{μκ,νλ} = -m_{μκ,λν}`;
  `secondMomentD_comm`: for symmetric `K`, `m_{μκ,νλ} = m_{νλ,μκ}`.
* `cfCoeffD_eq_quarter_incrementCoeffD_mul_of_invariant`: hence for a symmetric gauge-invariant
  kernel whose second moments are invariant under the hypercubic group, the coefficient along the
  constant curvature field is `¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑_{κ,λ} f_{κλ}²`, `μ ≠ ν`.
* `cfCoeffD_finset_sum`, `incrementCoeffD_finset_sum`: both coefficients are additive in the
  kernel; `sum_cfCoeffD_eq_quarter_sum_incrementCoeffD_mul`: **for a finite family of pointed
  kernels with vanishing zeroth moments, only the total second moments need be isotropic** — the
  case of kernels pointed at the residues of a sublattice of translations `Mℤ^ι`, when only the
  sublattice acts.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Invariant arrays of rank four -/

omit [Fintype ι] in
theorem exists_perm_apply_eq_apply_eq {μ κ μ' κ' : ι} (h : μ ≠ κ) (h' : μ' ≠ κ') :
    ∃ π : Equiv.Perm ι, π μ = μ' ∧ π κ = κ' := by
  set σ := Equiv.swap μ μ'
  have hσμ : σ μ = μ' := Equiv.swap_apply_left μ μ'
  refine ⟨Equiv.swap (σ κ) κ' * σ, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσμ]
    have h1 : μ' ≠ σ κ := by
      intro e
      rw [← hσμ] at e
      exact h (σ.injective e)
    exact Equiv.swap_apply_of_ne_of_ne h1 h'
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    exact Equiv.swap_apply_left _ _

omit [Fintype ι] in
/-- **An array of rank four invariant under the permutations and the reflections of the axes and
antisymmetric in each pair of indices is isotropic**:
`m_{μκ,νλ} = β (δ_{μν} δ_{κλ} - δ_{μλ} δ_{κν})`. -/
theorem exists_isotropic_of_invariant {m : ι → ι → ι → ι → ℝ}
    (hperm : ∀ (π : Equiv.Perm ι) μ κ ν l, m (π μ) (π κ) (π ν) (π l) = m μ κ ν l)
    (hsign : ∀ ρ μ κ ν l, m μ κ ν l = (if μ = ρ then -1 else 1) * (if κ = ρ then -1 else 1) *
      (if ν = ρ then -1 else 1) * (if l = ρ then -1 else 1) * m μ κ ν l)
    (h12 : ∀ μ κ ν l, m μ κ ν l = -m κ μ ν l) (h34 : ∀ μ κ ν l, m μ κ ν l = -m μ κ l ν) :
    ∃ β, ∀ μ κ ν l, m μ κ ν l =
      β * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0)) := by
  have hodd (ρ μ κ ν l : ι) (h : (if μ = ρ then (-1 : ℝ) else 1) * (if κ = ρ then -1 else 1) *
      (if ν = ρ then -1 else 1) * (if l = ρ then -1 else 1) = -1) : m μ κ ν l = 0 := by
    have := hsign ρ μ κ ν l
    rw [h] at this
    linarith
  have hpair (μ κ μ' κ' : ι) (h : μ ≠ κ) (h' : μ' ≠ κ') : m μ' κ' μ' κ' = m μ κ μ κ := by
    obtain ⟨π, hπ1, hπ2⟩ := exists_perm_apply_eq_apply_eq h h'
    rw [← hπ1, ← hπ2]
    exact hperm π μ κ μ κ
  by_cases hex : ∃ μ₀ κ₀ : ι, μ₀ ≠ κ₀
  · obtain ⟨μ₀, κ₀, h₀⟩ := hex
    refine ⟨m μ₀ κ₀ μ₀ κ₀, fun μ κ ν l ↦ ?_⟩
    by_cases hμκ : μ = κ
    · subst hμκ
      have : m μ μ ν l = 0 := by linarith [h12 μ μ ν l]
      rw [this]
      by_cases h1 : μ = ν <;> by_cases h2 : μ = l <;> simp [h1, h2]
    by_cases hνl : ν = l
    · subst hνl
      have : m μ κ ν ν = 0 := by linarith [h34 μ κ ν ν]
      rw [this]
      by_cases h1 : μ = ν <;> by_cases h2 : κ = ν <;> simp [h1, h2]
    by_cases hA : μ = ν ∧ κ = l
    · obtain ⟨rfl, rfl⟩ := hA
      rw [hpair μ₀ κ₀ μ κ h₀ hμκ]
      simp [hμκ]
    by_cases hB : μ = l ∧ κ = ν
    · obtain ⟨rfl, rfl⟩ := hB
      rw [h34, hpair μ₀ κ₀ μ κ h₀ hμκ]
      simp [hμκ, Ne.symm hμκ]
    have : m μ κ ν l = 0 := by
      by_cases h1 : ν = μ
      · subst h1
        have hlκ : l ≠ κ := fun e ↦ hA ⟨rfl, e.symm⟩
        exact hodd κ ν κ ν l (by simp [hμκ, hlκ])
      by_cases h2 : l = μ
      · subst h2
        have hνκ : ν ≠ κ := fun e ↦ hB ⟨rfl, e.symm⟩
        exact hodd κ l κ ν l (by simp [hμκ, hνκ])
      exact hodd μ μ κ ν l (by simp [Ne.symm hμκ, h1, h2])
    rw [this]
    simp [hA, hB]
  · push Not at hex
    refine ⟨0, fun μ κ ν l ↦ ?_⟩
    obtain rfl := hex μ κ
    rw [zero_mul]
    linarith [h12 μ μ ν l]

/-! ### Gauge invariance: antisymmetry of the second moments -/

omit [Fintype ι] in
theorem linkGrad_quadratic (ν l : ι) (b : LatticeLink (ι → ℤ) ι) :
    linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b =
      (if b.dir = ν then (b.site l : ℝ) else 0) + (if b.dir = l then (b.site ν : ℝ) else 0) +
        (if b.dir = ν ∧ b.dir = l then 1 else 0) := by
  obtain ⟨x, d⟩ := b
  simp only [linkGrad_apply, Pi.add_apply, Int.cast_add, Pi.single_apply]
  by_cases h1 : d = ν
  · subst h1
    by_cases h2 : d = l
    · subst h2
      simp only [↓reduceIte, and_self, Int.cast_one]
      ring
    · simp only [↓reduceIte, Ne.symm h2, h2, and_false, Int.cast_one, Int.cast_zero]
      ring
  · by_cases h2 : d = l
    · subst h2
      simp only [↓reduceIte, Ne.symm h1, h1, false_and, Int.cast_one, Int.cast_zero]
      ring
    · simp only [Ne.symm h1, h1, Ne.symm h2, h2, ↓reduceIte, and_false, Int.cast_zero]
      ring

theorem tsum_ite_mul_fst_eq_zero {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hK : MomentSummable K) (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0)
    (μ ν κ : ι) :
    ∑' p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι,
      (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site κ : ℝ) * 1 else 0) = 0 := by
  have hs := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site κ : ℝ)) (b := fun _ ↦ 1)
    (fun p ↦ abs_site_fst_le p κ) (fun p ↦ by
      rw [abs_one]
      linarith [oneNorm_nonneg p.1.site, oneNorm_nonneg p.2.site])
  have hb : ∀ b : LatticeLink (ι → ℤ) ι, ∑' b' : LatticeLink (ι → ℤ) ι,
      (if b.dir = μ ∧ b'.dir = ν then K b b' * (b.site κ : ℝ) * 1 else 0) = 0 := by
    intro b
    by_cases h : b.dir = μ
    · simp only [h, true_and]
      calc ∑' b', (if b'.dir = ν then K b b' * (b.site κ : ℝ) * 1 else 0)
          = (∑' b', if b'.dir = ν then K b b' else 0) * (b.site κ : ℝ) := by
            rw [← tsum_mul_right]
            exact tsum_congr fun b' ↦ by split_ifs <;> ring
        _ = 0 := by rw [h₁ b ν, zero_mul]
    · simp [h]
  exact hs.tsum_prod.trans ((tsum_congr hb).trans tsum_zero)

/-- **Gauge invariance makes the second moments antisymmetric in the second pair**: if a
moment-summable kernel has vanishing zeroth moments and annihilates the gradients of the quadratic
functions `x ↦ x_ν x_λ`, then `m_{μκ,νλ} = -m_{μκ,λν}`. -/
theorem secondMomentD_eq_neg_swap {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hK : MomentSummable K) (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0)
    (hq : ∀ b ν l, ∑' b', K b b' * linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b' = 0)
    (μ κ ν l : ι) : secondMomentD K μ κ ν l = -secondMomentD K μ κ l ν := by
  set A1 : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ := fun p ↦
    if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site κ : ℝ) * (p.2.site l : ℝ) else 0
  set A2 : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ := fun p ↦
    if p.1.dir = μ ∧ p.2.dir = l then K p.1 p.2 * (p.1.site κ : ℝ) * (p.2.site ν : ℝ) else 0
  set A3 : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ := fun p ↦
    if ν = l then (if p.1.dir = μ ∧ p.2.dir = ν then K p.1 p.2 * (p.1.site κ : ℝ) * 1 else 0)
      else 0
  have s1 : Summable A1 := hK.summable_ite_mul_mul μ ν (fun p ↦ abs_site_fst_le p κ)
    (fun p ↦ abs_site_snd_le p l)
  have s2 : Summable A2 := hK.summable_ite_mul_mul μ l (fun p ↦ abs_site_fst_le p κ)
    (fun p ↦ abs_site_snd_le p ν)
  have s3' := hK.summable_ite_mul_mul μ ν (a := fun p ↦ (p.1.site κ : ℝ)) (b := fun _ ↦ 1)
    (fun p ↦ abs_site_fst_le p κ) (fun p ↦ by
      rw [abs_one]
      linarith [oneNorm_nonneg p.1.site, oneNorm_nonneg p.2.site])
  have s3 : Summable A3 := by
    by_cases h : ν = l
    · simpa only [A3, h, ↓reduceIte] using s3'
    · simpa only [A3, h, ↓reduceIte] using summable_zero
  set G : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι → ℝ := fun p ↦
    if p.1.dir = μ then K p.1 p.2 * (p.1.site κ : ℝ) *
      linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) p.2 else 0
  have hpt (p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι) : G p = A1 p + A2 p + A3 p := by
    simp only [G, A1, A2, A3, linkGrad_quadratic]
    by_cases h4 : ν = l
    · subst h4
      by_cases h1 : p.1.dir = μ <;> by_cases h2 : p.2.dir = ν <;> simp [h1, h2]
      ring
    · have h4' : l ≠ ν := Ne.symm h4
      by_cases h1 : p.1.dir = μ
      · by_cases h2 : p.2.dir = ν
        · simp [h1, h2, h4]
        · by_cases h3 : p.2.dir = l
          · simp [h1, h3, h4, h4']
          · simp [h1, h2, h3]
      · simp [h1]
  have hG : Summable G := ((s1.add s2).add s3).congr fun p ↦ (hpt p).symm
  have h0 : ∑' p, G p = 0 := by
    rw [hG.tsum_prod]
    refine (tsum_congr fun b ↦ ?_).trans tsum_zero
    by_cases h : b.dir = μ
    · simp only [G, h, ↓reduceIte]
      calc ∑' b', K b b' * (b.site κ : ℝ) * linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b'
          = (b.site κ : ℝ) * ∑' b', K b b' * linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b' := by
            rw [← tsum_mul_left]
            exact tsum_congr fun b' ↦ by ring
        _ = 0 := by rw [hq, mul_zero]
    · simp [G, h]
  have e3 : ∑' p, A3 p = 0 := by
    by_cases h : ν = l
    · simpa only [A3, h, ↓reduceIte] using tsum_ite_mul_fst_eq_zero hK h₁ μ l κ
    · simp [A3, h]
  have e : ∑' p, A1 p + ∑' p, A2 p + ∑' p, A3 p = 0 := by
    rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3, ← h0]
    exact tsum_congr fun p ↦ (hpt p).symm
  have e1 : secondMomentD K μ κ ν l = ∑' p, A1 p := rfl
  have e2 : secondMomentD K μ κ l ν = ∑' p, A2 p := rfl
  rw [e1, e2]
  linarith

omit [Fintype ι] in
/-- The second moments of a symmetric kernel are symmetric under the exchange of the pairs. -/
theorem secondMomentD_comm {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hsymm : ∀ b b', K b b' = K b' b) (μ κ ν l : ι) :
    secondMomentD K μ κ ν l = secondMomentD K ν l μ κ := by
  unfold secondMomentD
  rw [← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, hsymm p.2 p.1]
  by_cases h1 : p.1.dir = ν <;> by_cases h2 : p.2.dir = μ <;> simp [h1, h2]
  ring

/-- **The second moments of a symmetric gauge-invariant kernel are isotropic as soon as they are
invariant under the permutations and the reflections of the axes**, and then the coefficient
along the constant curvature field is the coupling-increment coefficient:
`cf = ¼ (∑_u Π_{μν}(u) u_μ u_ν) ∑_{κ,λ} f_{κλ}²` for `μ ≠ ν` and antisymmetric `f`. -/
theorem cfCoeffD_eq_quarter_incrementCoeffD_mul_of_invariant
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ} (hK : MomentSummable K)
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b) (hsymm : ∀ b b', K b b' = K b' b)
    (h₁ : ∀ b ν, ∑' b', (if b'.dir = ν then K b b' else 0) = 0)
    (hq : ∀ b ν l, ∑' b', K b b' * linkGrad (fun x : ι → ℤ ↦ (x ν : ℝ) * x l) b' = 0)
    (hperm : ∀ (π : Equiv.Perm ι) μ κ ν l,
      secondMomentD K (π μ) (π κ) (π ν) (π l) = secondMomentD K μ κ ν l)
    (hsign : ∀ ρ μ κ ν l, secondMomentD K μ κ ν l =
      (if μ = ρ then -1 else 1) * (if κ = ρ then -1 else 1) * (if ν = ρ then -1 else 1) *
        (if l = ρ then -1 else 1) * secondMomentD K μ κ ν l)
    {μ ν : ι} (hμν : μ ≠ ν) :
    cfCoeffD K f = 1 / 4 * incrementCoeffD K μ ν * ∑ κ, ∑ l, f κ l ^ 2 := by
  have h34 := secondMomentD_eq_neg_swap hK h₁ hq
  have h12 (μ κ ν l : ι) : secondMomentD K μ κ ν l = -secondMomentD K κ μ ν l := by
    rw [secondMomentD_comm hsymm, h34, secondMomentD_comm hsymm ν l κ μ]
  have h₂ (b' : LatticeLink (ι → ℤ) ι) (μ' : ι) :
      ∑' b, (if b.dir = μ' then K b b' else 0) = 0 := by
    simp_rw [hsymm _ b']
    exact h₁ b' μ'
  obtain ⟨β, hβ⟩ := exists_isotropic_of_invariant hperm hsign h12 h34
  exact (cfCoeffD_eq_quarter_incrementCoeffD_mul hK hf h₁ h₂ β hβ hμν).2

/-! ### Finite families of pointed kernels -/

section Average

variable {Z : Type*} (t : Finset Z) {K : Z → LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}

omit [DecidableEq ι] in
theorem MomentSummable.finset_sum (h : ∀ z ∈ t, MomentSummable (K z)) :
    MomentSummable fun b b' ↦ ∑ z ∈ t, K z b b' := by
  unfold MomentSummable
  refine (summable_sum fun z hz ↦ h z hz).of_nonneg_of_le (fun _ ↦ by positivity) fun p ↦ ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

omit [DecidableEq ι] in
theorem summable_mul_affineField {L : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hL : MomentSummable L) (f : ι → ι → ℝ) :
    Summable fun p : LatticeLink (ι → ℤ) ι × LatticeLink (ι → ℤ) ι ↦
      L p.1 p.2 * affineField f p.1 * affineField f p.2 := by
  set Φ : ℝ := ∑ a, ∑ b, |f a b|
  have hΦ : 0 ≤ Φ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine hL.summable_of_abs_le (Φ ^ 2) fun p ↦ ?_
  have h1 := abs_affineField_le f p.1
  have h2 := abs_affineField_le f p.2
  rw [pow_one] at h1 h2
  have n1 := oneNorm_nonneg p.1.site
  have n2 := oneNorm_nonneg p.2.site
  rw [abs_mul, abs_mul]
  have hb : |affineField f p.1| * |affineField f p.2| ≤
      Φ ^ 2 * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := by
    calc |affineField f p.1| * |affineField f p.2|
        ≤ (Φ * (1 + oneNorm p.1.site)) * (Φ * (1 + oneNorm p.2.site)) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ ≤ Φ ^ 2 * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := by
          have : (1 + oneNorm p.1.site) * (1 + oneNorm p.2.site) ≤
              (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2 := by nlinarith
          calc Φ * (1 + oneNorm p.1.site) * (Φ * (1 + oneNorm p.2.site))
              = Φ ^ 2 * ((1 + oneNorm p.1.site) * (1 + oneNorm p.2.site)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  calc |L p.1 p.2| * |affineField f p.1| * |affineField f p.2|
      = |L p.1 p.2| * (|affineField f p.1| * |affineField f p.2|) := by ring
    _ ≤ |L p.1 p.2| * (Φ ^ 2 * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = Φ ^ 2 * (|L p.1 p.2| * (1 + oneNorm p.1.site + oneNorm p.2.site) ^ 2) := by ring

omit [DecidableEq ι] in
/-- The coefficient along the constant curvature field is additive in the kernel. -/
theorem cfCoeffD_finset_sum (h : ∀ z ∈ t, MomentSummable (K z)) (f : ι → ι → ℝ) :
    cfCoeffD (fun b b' ↦ ∑ z ∈ t, K z b b') f = ∑ z ∈ t, cfCoeffD (K z) f := by
  simp only [cfCoeffD, ← Finset.mul_sum]
  congr 1
  rw [← Summable.tsum_finsetSum fun z hz ↦ summable_mul_affineField (h z hz) f]
  refine tsum_congr fun p ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]

/-- The coupling-increment coefficient is additive in the kernel. -/
theorem incrementCoeffD_finset_sum (h : ∀ z ∈ t, MomentSummable (K z)) (μ ν : ι) :
    incrementCoeffD (fun b b' ↦ ∑ z ∈ t, K z b b') μ ν = ∑ z ∈ t, incrementCoeffD (K z) μ ν := by
  rw [incrementCoeffD_eq (MomentSummable.finset_sum t h)]
  rw [Finset.sum_congr rfl fun z hz ↦ incrementCoeffD_eq (h z hz) μ ν]
  rw [← Summable.tsum_finsetSum fun z hz ↦ (h z hz).summable_ite_mul_mul μ ν
    (fun p ↦ abs_site_sub_le p μ) (fun p ↦ abs_site_sub_le p ν)]
  refine tsum_congr fun p ↦ ?_
  split_ifs
  · rw [Finset.sum_mul, Finset.sum_mul]
  · simp

theorem summable_ite_fiber {L : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hL : MomentSummable L) (b : LatticeLink (ι → ℤ) ι) (ν : ι) :
    Summable fun b' : LatticeLink (ι → ℤ) ι ↦ if b'.dir = ν then L b b' else 0 := by
  have hinj : Function.Injective fun b' : LatticeLink (ι → ℤ) ι ↦ (b, b') :=
    fun x y h ↦ (Prod.ext_iff.1 h).2
  refine Summable.of_norm_bounded (hL.comp_injective hinj) fun b' ↦ ?_
  simp only [Function.comp_apply, Real.norm_eq_abs]
  have hw : 1 ≤ (1 + oneNorm b.site + oneNorm b'.site) ^ 2 :=
    one_le_pow₀ (by linarith [oneNorm_nonneg b.site, oneNorm_nonneg b'.site])
  split_ifs
  · exact le_mul_of_one_le_right (abs_nonneg _) hw
  · rw [abs_zero]
    positivity

/-- **The coefficient along the constant curvature field of a finite family of pointed kernels is
`¼` of their total coupling-increment coefficient times `∑ f²`** when each kernel has vanishing
zeroth moments and the **total** second moments are isotropic: no isotropy of the individual
kernels is needed. For pointed kernels covariant only under a sublattice of translations, the
family of the kernels pointed at the residues of the sublattice is such a family. -/
theorem sum_cfCoeffD_eq_quarter_sum_incrementCoeffD_mul (h : ∀ z ∈ t, MomentSummable (K z))
    {f : ι → ι → ℝ} (hf : ∀ a b, f b a = -f a b)
    (h₁ : ∀ z ∈ t, ∀ b ν, ∑' b', (if b'.dir = ν then K z b b' else 0) = 0)
    (h₂ : ∀ z ∈ t, ∀ b' μ, ∑' b, (if b.dir = μ then K z b b' else 0) = 0) (β : ℝ)
    (hm : ∀ μ κ ν l, ∑ z ∈ t, secondMomentD (K z) μ κ ν l =
      β * ((if μ = ν ∧ κ = l then 1 else 0) - (if μ = l ∧ κ = ν then 1 else 0)))
    {μ ν : ι} (hμν : μ ≠ ν) :
    ∑ z ∈ t, incrementCoeffD (K z) μ ν = β ∧
      ∑ z ∈ t, cfCoeffD (K z) f =
        1 / 4 * (∑ z ∈ t, incrementCoeffD (K z) μ ν) * ∑ κ, ∑ l, f κ l ^ 2 := by
  have hS := MomentSummable.finset_sum t h
  have hS₁ (b : LatticeLink (ι → ℤ) ι) (ν' : ι) :
      ∑' b', (if b'.dir = ν' then ∑ z ∈ t, K z b b' else 0) = 0 := by
    have e : (fun b' : LatticeLink (ι → ℤ) ι ↦ if b'.dir = ν' then ∑ z ∈ t, K z b b' else 0) =
        fun b' ↦ ∑ z ∈ t, if b'.dir = ν' then K z b b' else 0 := by
      funext b'
      split_ifs <;> simp
    have hs := Summable.tsum_finsetSum (f := fun z b' ↦ if b'.dir = ν' then K z b b' else 0)
      (s := t) fun z hz ↦ summable_ite_fiber (h z hz) b ν'
    rw [e, hs]
    exact Finset.sum_eq_zero fun z hz ↦ h₁ z hz b ν'
  have hS₂ (b' : LatticeLink (ι → ℤ) ι) (μ' : ι) :
      ∑' b, (if b.dir = μ' then ∑ z ∈ t, K z b b' else 0) = 0 := by
    have hsw (z : Z) (hz : z ∈ t) : Summable fun b : LatticeLink (ι → ℤ) ι ↦
        if b.dir = μ' then K z b b' else 0 := by
      have hinj : Function.Injective fun b : LatticeLink (ι → ℤ) ι ↦ (b, b') :=
        fun x y h ↦ (Prod.ext_iff.1 h).1
      refine Summable.of_norm_bounded ((h z hz).comp_injective hinj) fun b ↦ ?_
      simp only [Function.comp_apply, Real.norm_eq_abs]
      have hw : 1 ≤ (1 + oneNorm b.site + oneNorm b'.site) ^ 2 :=
        one_le_pow₀ (by linarith [oneNorm_nonneg b.site, oneNorm_nonneg b'.site])
      split_ifs
      · exact le_mul_of_one_le_right (abs_nonneg _) hw
      · rw [abs_zero]
        positivity
    have e : (fun b : LatticeLink (ι → ℤ) ι ↦ if b.dir = μ' then ∑ z ∈ t, K z b b' else 0) =
        fun b ↦ ∑ z ∈ t, if b.dir = μ' then K z b b' else 0 := by
      funext b
      split_ifs <;> simp
    have hs := Summable.tsum_finsetSum (f := fun z b ↦ if b.dir = μ' then K z b b' else 0)
      (s := t) hsw
    rw [e, hs]
    exact Finset.sum_eq_zero fun z hz ↦ h₂ z hz b' μ'
  have hmS (μ κ ν l : ι) : secondMomentD (fun b b' ↦ ∑ z ∈ t, K z b b') μ κ ν l =
      ∑ z ∈ t, secondMomentD (K z) μ κ ν l := by
    unfold secondMomentD
    rw [← Summable.tsum_finsetSum fun z hz ↦ (h z hz).summable_ite_mul_mul μ ν
      (fun p ↦ abs_site_fst_le p κ) (fun p ↦ abs_site_snd_le p l)]
    refine tsum_congr fun p ↦ ?_
    split_ifs
    · rw [Finset.sum_mul, Finset.sum_mul]
    · simp
  obtain ⟨hinc, hcf⟩ := cfCoeffD_eq_quarter_incrementCoeffD_mul hS hf hS₁ hS₂ β
    (fun μ κ ν l ↦ by rw [hmS]; exact hm μ κ ν l) hμν
  rw [incrementCoeffD_finset_sum t h] at hinc hcf
  rw [cfCoeffD_finset_sum t h] at hcf
  exact ⟨hinc, hcf⟩

end Average

end LatticeGauge
