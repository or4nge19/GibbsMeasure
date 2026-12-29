/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette

/-!
# The coarse plaquette of any average with the linear part of (0.4)

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, proof of
Proposition 1, (47)–(50), with the averaging operation a VARIABLE: the steps that do not depend on
the average. For a coarse unitary field `W` whose four links on a coarse plaquette `p'` are
`1 + i Q Z` to within `E` (`Q = linearAverageC`, the linearisation of the double-contour average
(0.4) of CMP 109: line sums plus the coarse difference of the mean contour potential), and a fine
field `V = exp (i Z)` on the `L × L` squares of identity (48) with plaquettes within `δ` of `1`,
the coarse plaquette of `W` is within `L² (δ + 12 s²) + 4 E + 8 r² + 4 r³ + r⁴` of `1`
(`‖Z‖ ≤ s`, `‖W - 1‖ ≤ r` on the four links). The leading term `L² δ` is the sharp one of (51):
it is the row sum of the kernel of (48).

* `norm_curlC_linearAverageC_le_of_squares`: **(48) with (49) on the squares of (48)**: the curl
  of `Q Z` on `p'` is the block average of the curls of `Z` over the `L × L` squares
  (`curlC_linearAverageC`), each within `δ + 12 s²` (`norm_curlC_le_of_eq_exp`), so it is at most
  `L² (δ + 12 s²)`. The hypotheses are on the squares of (48) only (they lie in the four blocks
  of `p'`, Bałaban's `Δ(p')` (46)); `norm_curlC_linearAverageC_le` is the ball form.
* `norm_plaquetteHolonomy_sub_one_le_of_linearAverageC`: **(47)–(50) for any coarse field** whose
  four links are `1 + i Q Z` to within `E` (the plaquette of four links,
  `norm_mul_mul_inv_mul_inv_sub_le`, and the curl above). For a member of a class of averages the
  premise is its one-step expansion to second order; nothing else of the average is used.
* `norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_exp` (witness): the double-contour
  average (0.4) of every field `exp (i Z)` small near the block satisfies the premises, with
  `E = 42 (ℓ s)²`, `r = 2 ℓ s + E`, `ℓ = 2 d L + 2 L` (`norm_torusBlockAverageMap_sub_one_sub_le`,
  `norm_linearAverageC_le`).
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L]
  [NeZero N]

/-- **Identity (48) with (49), on the squares of (48)** (T. Bałaban, CMP 98 (1985), 17): if on
every `L × L` square `p` of (48) at the coarse plaquette `(z; μ ν)` (site
`y + n + i e_μ + j e_ν`, `y` the centre of the block `z`, `n` an offset of the block,
`i, j < L`) the plaquette of `V` is within `δ` of `1` and `V = exp (i Z)` with `‖Z‖ ≤ s` on its
links, `4 s ≤ 1`, then the curl of the linearised average `Q Z` on `(z; μ ν)` is at most
`L² (δ + 12 s²)`. -/
theorem norm_curlC_linearAverageC_le_of_squares (V : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν)
    {δ s : ℝ} (hs : 4 * s ≤ 1)
    (hsq : ∀ n ∈ blockOffsets (ι := ι) L, ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        p = ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + i • Pi.single μ 1 +
          j • Pi.single ν 1, μ, ν, hμν⟩ →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ ∧
          ∀ l ∈ pathLinks (Pi.single · (1 : ZMod (L * N))) p.site (plaquetteWord p),
            (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s) :
    ‖curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩‖ ≤
      L ^ 2 * (δ + 12 * s ^ 2) := by
  have hfine : ∀ n ∈ blockOffsets (ι := ι) L, ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      ‖curlC (Pi.single · 1) Z ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 +
        i • Pi.single μ 1 + j • Pi.single ν 1, μ, ν, hμν⟩‖ ≤ δ + 12 * s ^ 2 := by
    intro n hn i hi j hj
    obtain ⟨hpl, hl⟩ := hsq n hn i hi j hj _ rfl
    have h := norm_curlC_le_of_eq_exp (Pi.single · 1) V Z _ hl hs
    linarith
  rw [curlC_linearAverageC Z z hμν]
  refine (norm_sum_le _ _).trans ?_
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
    positivity
  have hrow (n : ι → ℤ) (hn : n ∈ blockOffsets (ι := ι) L) :
      ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ i ∈ Finset.range L, ∑ j ∈ Finset.range L,
        curlC (Pi.single · 1) Z ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 +
          i • Pi.single μ 1 + j • Pi.single ν 1, μ, ν, hμν⟩‖ ≤
        ((L : ℝ) ^ Fintype.card ι)⁻¹ * (L * (L * (δ + 12 * s ^ 2))) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_sum_le _ _).trans ?_
    have hin (i : ℕ) (hi : i ∈ Finset.range L) :
        ‖∑ j ∈ Finset.range L, curlC (Pi.single · 1) Z ⟨torusBlockCenter L N z +
          ∑ κ, n κ • Pi.single κ 1 + i • Pi.single μ 1 + j • Pi.single ν 1, μ, ν, hμν⟩‖ ≤
          L * (δ + 12 * s ^ 2) := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j hj ↦ hfine n hn i hi j hj).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (Finset.sum_le_sum hin).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (Finset.sum_le_sum hrow).trans (le_of_eq ?_)
  rw [Finset.sum_const, card_blockOffsets, nsmul_eq_mul, Nat.cast_pow, ← mul_assoc,
    mul_inv_cancel₀ hLd.ne', one_mul]
  ring

/-- **CMP 98 (47)–(50) for any coarse field with the linear part of (0.4)** (T. Bałaban, CMP 98
(1985), 17, proof of Proposition 1, the average a variable): if on the four links `c` of the
coarse plaquette `(z; μ ν)` the coarse unitary field `W` satisfies `‖W(c) - 1 - i Q Z(c)‖ ≤ E` and
`‖W(c) - 1‖ ≤ r` (`Q = linearAverageC`), and the fine field `V = exp (i Z)` satisfies the
hypotheses of `norm_curlC_linearAverageC_le_of_squares` (plaquettes within `δ`, `‖Z‖ ≤ s`,
`4 s ≤ 1`, on the squares of (48)), then the coarse plaquette of `W` is within
`L² (δ + 12 s²) + 4 E + 8 r² + 4 r³ + r⁴` of `1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_linearAverageC
    (W : LatticeLink (ι → ZMod N) ι → unitary A) (V : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (Z : LatticeLink (ι → ZMod (L * N)) ι → A) (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν)
    {δ s E r : ℝ} (hs : 4 * s ≤ 1)
    (hsq : ∀ n ∈ blockOffsets (ι := ι) L, ∀ i ∈ Finset.range L, ∀ j ∈ Finset.range L,
      ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
        p = ⟨torusBlockCenter L N z + ∑ κ, n κ • Pi.single κ 1 + i • Pi.single μ 1 +
          j • Pi.single ν 1, μ, ν, hμν⟩ →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ ∧
          ∀ l ∈ pathLinks (Pi.single · (1 : ZMod (L * N))) p.site (plaquetteWord p),
            (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s)
    (hW : ∀ c ∈ (⟨z, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod N) ι).links (Pi.single · 1),
      ‖(W c : A) - 1 - I • linearAverageC L N Z c‖ ≤ E ∧ ‖(W c : A) - 1‖ ≤ r) :
    ‖((plaquetteHolonomy (Pi.single · 1) W ⟨z, μ, ν, hμν⟩ : unitary A) : A) - 1‖ ≤
      L ^ 2 * (δ + 12 * s ^ 2) + (4 * E + 8 * r ^ 2 + 4 * r ^ 3 + r ^ 4) := by
  obtain ⟨h₁, r₁⟩ := hW ⟨z, μ⟩ (LatticePlaquette.mem_links.2 (Or.inl rfl))
  obtain ⟨h₂, r₂⟩ := hW ⟨z + Pi.single μ 1, ν⟩ (LatticePlaquette.mem_links.2 (Or.inr (Or.inl rfl)))
  obtain ⟨h₃, r₃⟩ := hW ⟨z + Pi.single ν 1, μ⟩
    (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨h₄, r₄⟩ := hW ⟨z, ν⟩ (LatticePlaquette.mem_links.2 (Or.inr (Or.inr (Or.inr rfl))))
  have hsq4 := norm_mul_mul_inv_mul_inv_sub_le _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ r₁ r₂ r₃ r₄
  have hsq' : ‖((plaquetteHolonomy (Pi.single · 1) W ⟨z, μ, ν, hμν⟩ : unitary A) : A) - 1 -
      (I • linearAverageC L N Z ⟨z, μ⟩ + I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
        I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩)‖ ≤
      4 * E + 8 * r ^ 2 + 4 * r ^ 3 + r ^ 4 := hsq4
  have hcurl : I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩ =
      I • curlC (Pi.single · 1) (linearAverageC L N Z) ⟨z, μ, ν, hμν⟩ := by
    rw [curlC_eq_sub]
    simp only [smul_sub, smul_add]
  have hS : ‖I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩‖ ≤
      L ^ 2 * (δ + 12 * s ^ 2) := by
    rw [hcurl, norm_smul, Complex.norm_I, one_mul]
    exact norm_curlC_linearAverageC_le_of_squares V Z z hμν hs hsq
  refine (norm_le_insert' _ (I • linearAverageC L N Z ⟨z, μ⟩ +
      I • linearAverageC L N Z ⟨z + Pi.single μ 1, ν⟩ -
      I • linearAverageC L N Z ⟨z + Pi.single ν 1, μ⟩ - I • linearAverageC L N Z ⟨z, ν⟩)).trans ?_
  linarith

/-- **Witness: the double-contour average (0.4) satisfies the premises** of
`norm_plaquetteHolonomy_sub_one_le_of_linearAverageC` at every field `V = exp (i Z)` with
`‖Z‖ ≤ s` on the links within `(2 d + 3) L` of the centre `y` of the block `z`, plaquettes
within `δ` of `1` within `d L + 2 L` of `y`, and `π ℓ s ≤ 1`, `ℓ = 2 d L + 2 L`: with
`E = 42 (ℓ s)²` (`norm_torusBlockAverageMap_sub_one_sub_le`, the one step to first order) and
`r = 2 ℓ s + 42 (ℓ s)²` (`norm_linearAverageC_le`). -/
theorem norm_plaquetteHolonomy_torusBlockAverageMap_sub_one_le_of_exp
    (V : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (Z : LatticeLink (ι → ZMod (L * N)) ι → A)
    (z : ι → ZMod N) {μ ν : ι} (hμν : μ < ν) {δ s : ℝ}
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N z) ≤ Fintype.card ι * L + 2 * L →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (hZ : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      torusDist l.site (torusBlockCenter L N z) ≤ (2 * Fintype.card ι + 3) * L →
        (V l : A) = NormedSpace.exp (I • Z l) ∧ ‖Z l‖ ≤ s)
    (hs : Real.pi * ((2 * Fintype.card ι * L + 2 * L) * s) ≤ 1) :
    ‖((plaquetteHolonomy (Pi.single · 1) (torusBlockAverageMap L N V) ⟨z, μ, ν, hμν⟩ :
        unitary A) : A) - 1‖ ≤
      L ^ 2 * (δ + 12 * s ^ 2) +
        (4 * (42 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2) +
          8 * (2 * ((2 * Fintype.card ι * L + 2 * L) * s) +
            42 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2) ^ 2 +
          4 * (2 * ((2 * Fintype.card ι * L + 2 * L) * s) +
            42 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2) ^ 3 +
          (2 * ((2 * Fintype.card ι * L + 2 * L) * s) +
            42 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2) ^ 4) := by
  set y := torusBlockCenter L N z with hy
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hd2 : (2 : ℝ) ≤ Fintype.card ι := by
    have h := Finset.card_le_univ ({μ, ν} : Finset ι)
    rw [Finset.card_pair hμν.ne] at h
    exact_mod_cast h
  have hs0 : 0 ≤ s := by
    obtain ⟨-, h⟩ := hZ ⟨y, μ⟩ (by rw [torusDist_self]; positivity)
    exact (norm_nonneg _).trans h
  have hπ2 : 2 ≤ Real.pi := Real.two_le_pi
  have hs4 : 4 * s ≤ 1 := by
    have h6 : (6 : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by nlinarith
    have : 12 * s ≤ Real.pi * ((2 * Fintype.card ι * L + 2 * L) * s) := by
      have := mul_le_mul h6 le_rfl hs0 (by positivity)
      nlinarith
    linarith
  -- the four coarse links to first order
  have hlink : ∀ c : LatticeLink (ι → ZMod N) ι, torusDist (torusBlockCenter L N c.site) y ≤ L →
      ‖((torusBlockAverageMap L N V c : unitary A) : A) - 1 - I • linearAverageC L N Z c‖ ≤
        42 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2 ∧
      ‖((torusBlockAverageMap L N V c : unitary A) : A) - 1‖ ≤
        2 * ((2 * Fintype.card ι * L + 2 * L) * s) +
          42 * ((2 * Fintype.card ι * L + 2 * L) * s) ^ 2 := by
    intro c hc
    have hnear : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
        torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
        torusDist l.site y ≤ (2 * Fintype.card ι + 3) * L := fun l hl ↦ by
      linarith [torusDist_triangle l.site (torusBlockCenter L N c.site) y]
    have h1 := norm_torusBlockAverageMap_sub_one_sub_le V Z c (s := s)
      (fun l hl ↦ hZ l (hnear l hl)) hs
    have h2 := norm_linearAverageC_le Z c hs0 (fun l hl ↦ (hZ l (hnear l hl)).2)
    refine ⟨h1, ?_⟩
    have e : ((torusBlockAverageMap L N V c : unitary A) : A) - 1 =
        (((torusBlockAverageMap L N V c : unitary A) : A) - 1 - I • linearAverageC L N Z c) +
          I • linearAverageC L N Z c := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    linarith
  have hc₁ : torusDist (torusBlockCenter L N z) y ≤ L := by
    rw [← hy, torusDist_self]; positivity
  have hc₂ (κ : ι) : torusDist (torusBlockCenter L N (z + Pi.single κ 1)) y ≤ L := by
    rw [torusBlockCenter_add_single]
    exact Abelian.torusDist_add_nsmul_single_le y L κ
  refine norm_plaquetteHolonomy_sub_one_le_of_linearAverageC _ V Z z hμν hs4
    (fun n hn i hi j hj p hp' ↦ ?_) (fun c hc ↦ ?_)
  · have hsite := torusDist_blockOffset_add_le y hn i j μ ν
    have hiL : (i : ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hi)
    have hjL : (j : ℝ) + 1 ≤ L := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    have hpsite : torusDist p.site y ≤ Fintype.card ι * L + 2 * L - 2 := by
      rw [hp']
      linarith
    refine ⟨hp p (by linarith), fun l hl ↦ hZ l ?_⟩
    have h4 := torusDist_le_of_mem_pathLinks hl
    have hl4 : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
    rw [hl4] at h4
    have : (Fintype.card ι : ℝ) * L + 2 * L + 2 ≤ (2 * Fintype.card ι + 3) * L := by nlinarith
    linarith [torusDist_triangle l.site p.site y]
  · rcases LatticePlaquette.mem_links.1 hc with rfl | rfl | rfl | rfl
    · exact hlink _ hc₁
    · exact hlink _ (hc₂ μ)
    · exact hlink _ (hc₂ ν)
    · exact hlink _ hc₁

end LatticeGauge
