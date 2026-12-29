/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowEnergyCompare

/-!
# The averaging energies of the print's line sums and of the covariant ones, over the levels

AGAINST THE PRINT'S SETTING, FIRST: the print's operator `Δ_a = Δ + D R D* + Q* a Q`
(T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is taken with Dirichlet conditions on
`Ω₀ᶜ`; here the first domain is the whole torus. NO PRINTED COUNTERPART for the comparison: the
print's line sums are the carrier's block-sum averages `Q^B_i(U)` (a READING of `Q_j(U)` of
(3.15)), the covariant line sums `levelLineSum` at `R ∘ U` are ANOTHER OBJECT. The averaging
energy of (3.16) carries the weight `a (L^j)^{-d-4}` (`levelBondWeight`) on the bonds of the level
`j`; its print form is written here as the sum over the bonds of the levels of the weighted squared
print rows (an expression, no definition).

* `exists_sum_norm_sq_levelLineSum_le_of_rows_of_scale`: the comparison of the energies at one
  level for EVERY set of rows, under the plaquette bound at the scale `L^j` of the level near the
  corner of each row (the rows whose corner lies in a block of the layer `j - 1` included);
* `layer_le_of_isLevelBond_towerCorner_of_mem_pair`: the fine sites of the two blocks of a bond of
  the level `j` have layer at most `j`;
* `sum_ite_isLevelBond_eq_sum_filter_towerCorner`: the bonds of the level `j` are the coarse links
  of the level `K - j` of the tower whose fine corner is a bond;
* `exists_lineAverageEnergy_adjointColour_le_of_levelBond`: summed over the levels with the weights
  of (3.16), `E_cov ≤ 2 E_print + 8 d a B ∑_l ℓ(l)⁻² ‖Y l‖²` (the geometric sum over the levels
  needs
  no separation);
* `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond`: under a separation of the layers, the bound
  `ε₁ ℓ(p)⁻²` on every plaquette gives the plaquette bound `L² ε₁ L^{-2j}` near every bond of the
  level `j`, the hypothesis of the comparison.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; this comparison is on the torus, with NO PRINTED COUNTERPART: the carrier's
block-sum averages (a READING of `Q_j(U)` of (3.15)) against the covariant model of the line sums
(ANOTHER OBJECT); one level `j`, without the weight of (3.16); `L ≥ 3`; the hypothesis is the fine
plaquette bound `ε₀ L^{-2j}` within `(d + 1) (3 s + 5 L + 2) L^j` of the corner of every row, in
the place of CMP 99 (3.35).

**The energies of the two line sums at one level, for every set of rows**: there are `χ > 0` and
`r > 0`, bound after `L`, `b`, `τ` and before `N`, `K`, the field and the rows, such that for every
set `R` of coarse links of the level `K - j` with that plaquette bound near the corner of each row,
`∑_{c ∈ R} ‖(Q_j(R ∘ U) v)(y_c, μ_c)‖² ≤ 2 ∑_{c ∈ R} ‖L^{dj} Q^B_{K-j}(U) Y (c)‖² +
2 B (L^j)^{d+2} 2 d ∑_l ‖Y l‖²`, the last sum over the fine links joining the two blocks of some
row of `R`, `B` of order `Θ + ε₀²` as in `exists_sum_norm_sq_levelLineSum_le_of_rows`. The rows
whose corner lies in a block of a coarser layer are covered: that statement is applied at the
geometry with every domain the torus and depth `j`, where every corner has layer `j`. -/
theorem exists_sum_norm_sq_levelLineSum_le_of_rows_of_scale {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    ∀ {j : ℕ}, j ≤ K → ∀ R : Finset (LatticeLink (ι → ZMod (towerSize L N (K - j))) ι),
    (∀ c ∈ R, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K (K - j) c.site) ≤
        (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / ((L : ℝ) ^ j) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      ∑ c ∈ R, ‖levelLineSum o L j (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K (K - j) c.site)
          c.dir‖ ^ 2 ≤
        2 * ∑ c ∈ R, ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun α ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y c) α : ℂ))‖ ^ 2 +
        2 * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) * ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) *
          (2 * Fintype.card ι * ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K))
              ι ↦
            ∃ c ∈ R, towerIndex L N K (K - j) l.site ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j)))) ∧
              towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j))))),
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2) := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_sum_norm_sq_levelLineSum_le_of_rows (ι := ι) (A := A) (κ := κ) hL b hτ hb
  refine ⟨χ, hχ, r, hr,
    fun N K _ hN U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE j hjK R hR o ho ho' Y ↦ ?_⟩
  have hls : ∀ x : ι → ZMod (towerSize L N K),
      layerScale L j (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) x = (L : ℝ) ^ j :=
    fun x ↦ by rw [layerScale, layer_const_univ]
  have h := H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U hε₀ hC hρ hεr
    hs hsN hE hdE (Nat.sub_le K j) R
    (fun c _ ↦ by simp only [layer_const_univ, le_refl])
    (fun c hc p hp ↦ by rw [hls] at hp ⊢; exact hR c hc p hp) ho ho' Y
  rw [Nat.sub_sub_self hjK] at h
  refine h.trans (le_of_eq ?_)
  rw [show (L : ℝ) ^ ((Fintype.card ι + 2) * j) = ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) by
    rw [← pow_mul, Nat.mul_comm]]
  ring

omit [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; this counting on the tower has no printed counterpart (the blocks of a bond
of `Λ_j`, CMP 99 (3.16), have layers at most `j`).

**The fine sites of the two blocks of a bond of the level `j` have layer at most `j`**: if the fine
corner of the coarse link `c` of the level `K - j` is a bond of the level `j` and the site `x` lies
in the block of `c.site` or of `c.site + e_{c.dir}`, then `j(x) ≤ j`. -/
theorem layer_le_of_isLevelBond_towerCorner_of_mem_pair {L N K : ℕ} [NeZero L] [NeZero N]
    {S : Finset (ι → ZMod (towerSize L N K))} {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {j : ℕ} (hj : j ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι}
    (hc : IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir)
    {x : ι → ZMod (towerSize L N K)}
    (hx : towerIndex L N K (K - j) x ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N (K - j))))) :
    layer k Ω x ≤ j := by
  have hi : K - j ≤ K := Nat.sub_le K j
  have hKj : K - (K - j) = j := Nat.sub_sub_self hj
  have hbc : blockCorner L j x = towerCorner L N K (K - j) (towerIndex L N K (K - j) x) := by
    rw [← blockCorner_eq_towerCorner_towerIndex hi, hKj]
  rcases mem_insert.1 hx with h | h
  · exact hc.2.1 x (by rw [hbc, h])
  · rw [mem_singleton] at h
    refine hc.2.2.1 x ?_
    rw [hbc, h]
    have e := towerCorner_add_nsmul_single hi c.site c.dir 1
    rw [one_nsmul, one_mul, hKj] at e
    exact e

omit [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; this counting on the tower has no printed counterpart.

**The bonds of the level `j` as coarse links of the tower**: a sum over the bonds `(y, μ)` of the
level `j` (CMP 99 (3.16), `b ∈ Λ_j`) is the sum over the coarse links `c` of the level `K - j`
whose fine corner is such a bond, of the summand at `(corner c, c.dir)`. -/
theorem sum_ite_isLevelBond_eq_sum_filter_towerCorner {L N K : ℕ} [NeZero L] [NeZero N]
    {S : Finset (ι → ZMod (towerSize L N K))} {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {j : ℕ} (hj : j ≤ K)
    (G : (ι → ZMod (towerSize L N K)) → ι → ℝ) :
    ∑ y, ∑ μ, (if IsLevelBond S L k Ω j y μ then G y μ else 0) =
      ∑ c ∈ univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
        IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir),
        G (towerCorner L N K (K - j) c.site) c.dir := by
  have hi : K - j ≤ K := Nat.sub_le K j
  rw [sum_filter]
  have h1 : ∑ c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι,
      (if IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir then
        G (towerCorner L N K (K - j) c.site) c.dir else 0) =
      ∑ s, ∑ μ, (if IsLevelBond S L k Ω j (towerCorner L N K (K - j) s) μ then
        G (towerCorner L N K (K - j) s) μ else 0) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv LatticeLink.equivProd _ _ fun c ↦ rfl
  rw [h1, ← sum_image (s := univ) (g := towerCorner L N K (K - j))
    (f := fun y ↦ ∑ μ, (if IsLevelBond S L k Ω j y μ then G y μ else 0))
    fun s _ s' _ h ↦ towerCorner_injective hi h]
  symm
  refine sum_subset (subset_univ _) fun y _ hy ↦ ?_
  refine sum_eq_zero fun μ _ ↦ ite_eq_right_iff.2 fun hb ↦ absurd ?_ hy
  refine mem_image.2 ⟨towerIndex L N K (K - j) y, mem_univ _, ?_⟩
  refine towerCorner_towerIndex_of_blockCorner hi ?_
  rw [Nat.sub_sub_self hj]
  exact hb.1

/-- `exists_lineAverageEnergy_adjointColour_le_of_levelBond` from the plaquettes near the bonds of
the positive levels only: on the bonds of level `0` both line sums are the coordinate. -/
theorem exists_lineAverageEnergy_adjointColour_le_of_levelBond_of_pos {L : ℕ} [NeZero L]
    (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    (∀ j ≤ k, 1 ≤ j → ∀ y μ, IsLevelBond univ L k Ω j y μ →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site y ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₀ / ((L : ℝ) ^ j) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) → ∀ {a : ℝ}, 0 ≤ a →
    ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      lineAverageEnergy univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) a
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) ≤
        2 * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond univ L k Ω j y μ then
          levelBondWeight (Fintype.card ι) L j a *
          ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun α ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y
              ⟨towerIndex L N K (K - j) y, μ⟩) α : ℂ))‖ ^ 2 else 0) +
        8 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
          ∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ *
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_sum_norm_sq_levelLineSum_le_of_rows_of_scale (ι := ι) (A := A) (κ := κ) hL b hτ hb
  refine ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE hU o ho ho'
    a ha Y ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hΘ : 0 ≤ blockSumCompareConst ι A L ε₀
      ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) := by
    unfold blockSumCompareConst
    have hL' : (0 : ℝ) ≤ (L : ℝ) * ((L : ℝ) - 1) := mul_nonneg hL0.le (by linarith)
    exact div_nonneg (mul_nonneg (stepBlockSumConst_nonneg (ι := ι) (A := A) L)
      (add_nonneg (add_nonneg (by linarith) (mul_nonneg (by positivity) hε₀))
        (div_nonneg (mul_nonneg (by positivity) hε₀) hL'))) hL'
  have hBB : 0 ≤ (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) := by
    have hb0 : 0 ≤ ∑ a', ‖b a'‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
    have h3 : 0 ≤ 1 + 3 * E := by linarith
    refine add_nonneg ?_ (mul_nonneg (by norm_num) (sq_nonneg _))
    exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hχ.le (mul_nonneg hΘ (Real.exp_pos _).le))) hb0))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hχ.le) h3) hb0)
  have hL2 : 2 ≤ L := by omega
  -- one level
  have hlev : ∀ j ∈ range (k + 1),
      (∑ y, ∑ μ, if IsLevelBond univ L k Ω j y μ then levelBondWeight (Fintype.card ι) L j a *
        ‖levelLineSum o L j (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ‖ ^ 2 else 0) ≤
      2 * (∑ y, ∑ μ, if IsLevelBond univ L k Ω j y μ then
        levelBondWeight (Fintype.card ι) L j a *
          ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun α ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y
              ⟨towerIndex L N K (K - j) y, μ⟩) α : ℂ))‖ ^ 2 else 0) +
      4 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
        ((((L : ℝ) ^ j) ^ 2)⁻¹ * ∑ l, (if layer k Ω l.site ≤ j then
          ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 else 0)) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
    have hjK : j ≤ K := hjk.trans hkK
    have hw0 : 0 ≤ levelBondWeight (Fintype.card ι) L j a := by
      unfold levelBondWeight
      exact div_nonneg ha (by positivity)
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      have hbc : ∀ z : ι → ZMod (towerSize L N K), blockCorner L 0 z = z := fun z ↦
        funext fun ν ↦ by simp [blockCorner]
      have hbt : ∀ (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼))
          (z : ι → ZMod (towerSize L N K)), blockTransport o L 0 V z = 1 := fun V z ↦ by
        have h0 : axialWord o (fun μ ↦ (((z μ - blockCorner L 0 z μ).val : ℕ) : ℤ)) = [] :=
          List.flatMap_eq_nil_iff.2 fun μ _ ↦ by simp [hbc]
        rw [blockTransport, h0, pathHolonomy_nil]
      have hline : ∀ y μ, levelLineSum o L 0 (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ =
          WithLp.toLp 2 (fun α ↦ (b.repr (Y ⟨y, μ⟩) α : ℂ)) := fun y μ ↦ by
        simp [levelLineSum, hbc, hbt, lineTransport_zero, sum_filter, euclideanField]
      have hprint : ∀ y μ, ((L : ℝ) ^ (Fintype.card ι * 0)) • WithLp.toLp 2 (fun α ↦ (b.repr
          (towerBlockSumAverage contourFamily U (K - 0) Y ⟨towerIndex L N K (K - 0) y, μ⟩) α : ℂ)) =
          WithLp.toLp 2 (fun α ↦ (b.repr (Y ⟨y, μ⟩) α : ℂ)) := fun y μ ↦ by
        change ((L : ℝ) ^ (Fintype.card ι * 0)) • WithLp.toLp 2 (fun α ↦ (b.repr
          (towerBlockSumAverage contourFamily U K Y ⟨towerIndex L N K K y, μ⟩) α : ℂ)) = _
        rw [towerBlockSumAverage_self, towerIndex_self, mul_zero, pow_zero, one_smul,
          LinearMap.id_apply]
      simp only [hline, hprint]
      have hS0 : 0 ≤ ∑ y, ∑ μ, (if IsLevelBond univ L k Ω 0 y μ then
          levelBondWeight (Fintype.card ι) L 0 a *
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y ⟨y, μ⟩) α : ℂ)) : 𝔼)‖ ^ 2 else 0) :=
        sum_nonneg fun y _ ↦ sum_nonneg fun μ _ ↦ by
          split_ifs
          · exact mul_nonneg hw0 (sq_nonneg _)
          · exact le_rfl
      have hT0 := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * Fintype.card ι * a) hBB)
        (by positivity : (0 : ℝ) ≤ (((L : ℝ) ^ 0) ^ 2)⁻¹ * ∑ l, (if layer k Ω l.site ≤ 0 then
          ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 else 0))
      linarith
    have hidx : ∀ c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι,
        (⟨towerIndex L N K (K - j) (towerCorner L N K (K - j) c.site), c.dir⟩ :
          LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) = c := fun c ↦ by
      rw [towerIndex_towerCorner (Nat.sub_le K j)]
    rw [sum_ite_isLevelBond_eq_sum_filter_towerCorner hjK,
      sum_ite_isLevelBond_eq_sum_filter_towerCorner hjK, ← mul_sum, ← mul_sum]
    simp only [hidx]
    have h1 := H N K hN U hε₀ hC hρ hεr hs hsN hE hdE hjK
      (univ.filter fun c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
          IsLevelBond univ L k Ω j (towerCorner L N K (K - j) c.site) c.dir)
      (fun c hc p hp ↦ hU j hjk hj1 _ _ (mem_filter.1 hc).2 p hp) ho ho' Y
    have hpair : ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            ∃ c ∈ (univ.filter fun c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
          IsLevelBond univ L k Ω j (towerCorner L N K (K - j) c.site) c.dir), towerIndex L N K (K -
              j) l.site ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j)))) ∧
              towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j))))),
          ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 ≤
        ∑ l, (if layer k Ω l.site ≤ j then ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2
            else 0) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun l _ _ ↦ sq_nonneg _
      obtain ⟨c, hc, hc1, -⟩ := (mem_filter.1 hl).2
      exact mem_filter.2 ⟨mem_univ _,
        layer_le_of_isLevelBond_towerCorner_of_mem_pair hjK (mem_filter.1 hc).2 hc1⟩
    have hX0 : ((L : ℝ) ^ j) ≠ 0 := (pow_pos hL0 j).ne'
    have hwX : levelBondWeight (Fintype.card ι) L j a * ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) =
        a * (((L : ℝ) ^ j) ^ 2)⁻¹ := by
      have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
      unfold levelBondWeight
      field_simp
      ring
    have hS0 : 0 ≤ (((L : ℝ) ^ j) ^ 2)⁻¹ := by positivity
    have h4 : 0 ≤ 4 * (Fintype.card ι : ℝ) * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) :=
      mul_nonneg (by positivity) hBB
    have herr : levelBondWeight (Fintype.card ι) L j a * (2 * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
        ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) * (2 * Fintype.card ι *
          ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            ∃ c ∈ (univ.filter fun c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
          IsLevelBond univ L k Ω j (towerCorner L N K (K - j) c.site) c.dir), towerIndex L N K (K -
              j) l.site ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j)))) ∧
              towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j))))),
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2)) ≤
        4 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
          ((((L : ℝ) ^ j) ^ 2)⁻¹ * ∑ l, (if layer k Ω l.site ≤ j then
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 else 0)) := by
      calc _ = 4 * (Fintype.card ι : ℝ) * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
            (∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            ∃ c ∈ (univ.filter fun c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
          IsLevelBond univ L k Ω j (towerCorner L N K (K - j) c.site) c.dir), towerIndex L N K (K -
              j) l.site ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j)))) ∧
              towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j))))),
              ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2) *
            (levelBondWeight (Fintype.card ι) L j a * ((L : ℝ) ^ j) ^ (Fintype.card ι + 2)) := by
            ring
        _ = 4 * (Fintype.card ι : ℝ) * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
            (∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            ∃ c ∈ (univ.filter fun c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
          IsLevelBond univ L k Ω j (towerCorner L N K (K - j) c.site) c.dir), towerIndex L N K (K -
              j) l.site ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j)))) ∧
              towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j))))),
              ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2) * (a * (((L : ℝ) ^ j) ^
                  2)⁻¹) := by rw [hwX]
        _ = a * (4 * (Fintype.card ι : ℝ) * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2)) * ((((L : ℝ) ^ j) ^ 2)⁻¹ *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            ∃ c ∈ (univ.filter fun c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι ↦
          IsLevelBond univ L k Ω j (towerCorner L N K (K - j) c.site) c.dir), towerIndex L N K (K -
              j) l.site ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j)))) ∧
              towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
                ({c.site, c.site + Pi.single c.dir 1} :
                  Finset (ι → ZMod (towerSize L N (K - j))))),
              ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2) := by ring
        _ ≤ a * (4 * (Fintype.card ι : ℝ) * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2)) * ((((L : ℝ) ^ j) ^ 2)⁻¹ *
            ∑ l, (if layer k Ω l.site ≤ j then ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖
                ^ 2 else 0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair hS0) (mul_nonneg ha h4)
        _ = _ := by ring
    linarith [mul_le_mul_of_nonneg_left h1 hw0, herr]
  -- the geometric sum over the levels
  have hgeo : ∑ j ∈ range (k + 1), (((L : ℝ) ^ j) ^ 2)⁻¹ * ∑ l, (if layer k Ω l.site ≤ j then
        ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 else 0) ≤
      2 * ∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ * ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) :
          𝔼)‖ ^ 2 := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_le_sum fun l _ ↦ ?_
    have h := sum_range_ite_inv_pow_two_le hL2 (layer k Ω l.site) k
    calc ∑ j ∈ range (k + 1), (((L : ℝ) ^ j) ^ 2)⁻¹ * (if layer k Ω l.site ≤ j then
          ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 else 0)
        = (∑ j ∈ range (k + 1), (if layer k Ω l.site ≤ j then (((L : ℝ) ^ j) ^ 2)⁻¹ else 0)) *
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 := by
          rw [sum_mul]
          refine sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
      _ ≤ 2 * (((L : ℝ) ^ layer k Ω l.site) ^ 2)⁻¹ *
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 := mul_le_mul_of_nonneg_right h
                (sq_nonneg _)
      _ = 2 * ((layerScale L k Ω l.site ^ 2)⁻¹ *
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2) := by rw [layerScale]; ring
  have hBB4 : 0 ≤ 4 * (Fintype.card ι : ℝ) * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) ha) hBB
  rw [lineAverageEnergy]
  refine (sum_le_sum hlev).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left hgeo hBB4]

/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; here the first domain is the whole torus. NO PRINTED COUNTERPART: the
carrier's block-sum averages (a READING of `Q_j(U)` of (3.15)) against the covariant model of the
line sums (ANOTHER OBJECT); `L ≥ 3`; the hypothesis is the fine plaquette bound `ε₀ L^{-2j}` near
every bond of the level `j` (`norm_plaquetteHolonomy_sub_one_le_of_isLevelBond` derives it from
`ε₁ ℓ(p)⁻²` under a separation), in the place of CMP 99 (3.35); the constants depend on `b` and
the colour algebra.

**The averaging energy of the covariant line sums against the print's, over the levels**: there
are `χ > 0` and `r > 0`, bound after `L`, `b`, `τ` and before `N`, `K`, the depth, the domains, the
field and `a`, such that, with `B = B_a + 2 X²` of order `Θ + ε₀²`
(`exists_sum_norm_sq_levelLineSum_le_of_rows_of_scale`), for every `a ≥ 0`,
`lineAverageEnergy (R ∘ U) a v ≤ 2 ∑_{j ≤ k} ∑_{(y, μ) ∈ Λ_j} a (L^j)^{-d-4}
‖L^{dj} Q^B_{K-j}(U) Y (y, μ)‖² + 8 d a B ∑_l ℓ(l)⁻² ‖Y l‖²` (CMP 99 (3.16) for both line sums;
the links of the two blocks of a bond of the level `j` have layer at most `j`, and
`∑_{j ≥ m} L^{-2j} ≤ 2 L^{-2m}`). -/
theorem exists_lineAverageEnergy_adjointColour_le_of_levelBond {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 →
    (∀ j ≤ k, ∀ y μ, IsLevelBond univ L k Ω j y μ →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site y ≤ (Fintype.card ι + 1) * (3 * s + 5 * L + 2) * (L : ℝ) ^ j →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₀ / ((L : ℝ) ^ j) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) → ∀ {a : ℝ}, 0 ≤ a →
    ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      lineAverageEnergy univ o L k Ω (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) a
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) ≤
        2 * ∑ j ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond univ L k Ω j y μ then
          levelBondWeight (Fintype.card ι) L j a *
          ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun α ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y
              ⟨towerIndex L N K (K - j) y, μ⟩) α : ℂ))‖ ^ 2 else 0) +
        8 * Fintype.card ι * a * (2 * (Fintype.card κ *
          (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀)))) *
          ∑ a', ‖b a'‖) * (2 * χ * (1 + 3 * E) * ∑ a', ‖b a'‖) +
        2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1)
              ^ 2)) * ε₀))) ^ 2) *
          ∑ l, (layerScale L k Ω l.site ^ 2)⁻¹ *
            ‖(WithLp.toLp 2 (fun α ↦ (b.repr (Y l) α : ℂ)) : 𝔼)‖ ^ 2 := by
  obtain ⟨χ, hχ, r, hr, H⟩ := exists_lineAverageEnergy_adjointColour_le_of_levelBond_of_pos (ι := ι)
    (A := A) (κ := κ) hL b hτ hb
  exact ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE hU o ho ho' a ha
    Y ↦ H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hdE (fun j hj _ ↦ hU j hj) ho ho' ha Y⟩

omit [Fintype κ] [DecidableEq κ] in
/-- `norm_plaquetteHolonomy_sub_one_le_of_isLevelBond` at a positive level, from the plaquettes
within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ R + 1`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_of_near {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) (hϱ : (R + 1) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    {rP : ℝ} (hrP : R + 1 ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    {j : ℕ} (hj1 : 1 ≤ j) {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ)
    (p : LatticePlaquette (ι → ZMod n) ι) (hp : torusDist p.site y ≤ R * (L : ℝ) ^ j) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      (L : ℝ) ^ 2 * ε₁ / ((L : ℝ) ^ j) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨z, hz, hzy⟩ : ∃ z, layer k Ω z = j ∧ torusDist z y ≤ (L : ℝ) ^ j := by
    rcases hb.2.2.2.1 with h | h
    · exact ⟨y, h, by rw [torusDist_self]; positivity⟩
    · refine ⟨_, h, ?_⟩
      have h2 := Abelian.torusDist_add_nsmul_single_le y (L ^ j) μ
      rw [Nat.cast_pow] at h2
      exact h2
  have h1 : torusDist z p.site ≤ (R + 1) * (L : ℝ) ^ j := by
    have h3 := torusDist_triangle z y p.site
    rw [torusDist_comm y p.site] at h3
    linarith
  have h2 : (L : ℝ) ^ j ≤ L * (L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have hzp : torusDist z p.site ≤ ϱ * (L : ℝ) ^ (layer k Ω z - 1) := by
    rw [hz]
    calc torusDist z p.site ≤ (R + 1) * (L : ℝ) ^ j := h1
      _ ≤ (R + 1) * (L * (L : ℝ) ^ (j - 1)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (R + 1) * L * (L : ℝ) ^ (j - 1) := by ring
      _ ≤ ϱ * (L : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_right hϱ (by positivity)
  have hlay := sub_one_le_layer_of_torusDist_le hΩ hsep hzp
  rw [hz] at hlay
  have hℓ : (L : ℝ) ^ j ≤ L * layerScale L k Ω p.site := by
    rw [layerScale, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have hℓ0 : 0 < layerScale L k Ω p.site := layerScale_pos (by omega) p.site
  have h3 : ((L : ℝ) ^ j) ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hℓ 2
  refine (hU p ⟨z, by omega, ?_⟩).trans ?_
  · rw [torusDist_comm, layerScale, hz]
    exact h1.trans (mul_le_mul_of_nonneg_right hrP (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ε₁ * ((L : ℝ) ^ j) ^ 2 ≤ ε₁ * ((L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hε₁
    _ = (L : ℝ) ^ 2 * ε₁ * layerScale L k Ω p.site ^ 2 := by ring

omit [Fintype κ] [DecidableEq κ] in
/-- Said first: the print's operator (CMP 99 (1985), 389, (3.26)–(3.27), p. 395) is on `Ω₀` with
Dirichlet conditions; this is on the torus and has no printed counterpart: it turns the bound
`ε₁ ℓ(p)⁻²` on every plaquette (the plaquette form of CMP 99 (3.35) used in this route) into the
hypothesis of `exists_lineAverageEnergy_adjointColour_le_of_levelBond`, with `ε₀ = L² ε₁`.

**The plaquettes near a bond of the level `j` are small at the scale `L^j`**: if the layers are
nested and separated by `ϱ ≥ (R + 1) L`, every plaquette `p` within `ℓ¹` distance `R L^j` of the
corner of a bond of the level `j` has layer at least `j - 1`, so `‖U(∂p) - 1‖ ≤ ε₁ ℓ(p)⁻²` gives
`‖U(∂p) - 1‖ ≤ L² ε₁ L^{-2j}`. -/
theorem norm_plaquetteHolonomy_sub_one_le_of_isLevelBond {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hL : 1 ≤ L) {R : ℝ} (hR : 0 ≤ R) (hϱ : (R + 1) * L ≤ ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2)
    {j : ℕ} {y : ι → ZMod n} {μ : ι} (hb : IsLevelBond S L k Ω j y μ)
    (p : LatticePlaquette (ι → ZMod n) ι) (hp : torusDist p.site y ≤ R * (L : ℝ) ^ j) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      (L : ℝ) ^ 2 * ε₁ / ((L : ℝ) ^ j) ^ 2 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  obtain ⟨z, hz, hzy⟩ : ∃ z, layer k Ω z = j ∧ torusDist z y ≤ (L : ℝ) ^ j := by
    rcases hb.2.2.2.1 with h | h
    · exact ⟨y, h, by rw [torusDist_self]; positivity⟩
    · refine ⟨_, h, ?_⟩
      have h2 := Abelian.torusDist_add_nsmul_single_le y (L ^ j) μ
      rw [Nat.cast_pow] at h2
      exact h2
  have h1 : torusDist z p.site ≤ (R + 1) * (L : ℝ) ^ j := by
    have h3 := torusDist_triangle z y p.site
    rw [torusDist_comm y p.site] at h3
    linarith
  have h2 : (L : ℝ) ^ j ≤ L * (L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have hzp : torusDist z p.site ≤ ϱ * (L : ℝ) ^ (layer k Ω z - 1) := by
    rw [hz]
    calc torusDist z p.site ≤ (R + 1) * (L : ℝ) ^ j := h1
      _ ≤ (R + 1) * (L * (L : ℝ) ^ (j - 1)) := mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (R + 1) * L * (L : ℝ) ^ (j - 1) := by ring
      _ ≤ ϱ * (L : ℝ) ^ (j - 1) := mul_le_mul_of_nonneg_right hϱ (by positivity)
  have hlay := sub_one_le_layer_of_torusDist_le hΩ hsep hzp
  rw [hz] at hlay
  have hℓ : (L : ℝ) ^ j ≤ L * layerScale L k Ω p.site := by
    rw [layerScale, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (by omega)
  have hℓ0 : 0 < layerScale L k Ω p.site := layerScale_pos (by omega) p.site
  have h3 : ((L : ℝ) ^ j) ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hℓ 2
  refine (hU p).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc ε₁ * ((L : ℝ) ^ j) ^ 2 ≤ ε₁ * ((L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hε₁
    _ = (L : ℝ) ^ 2 * ε₁ * layerScale L k Ω p.site ^ 2 := by ring

end LatticeGauge.Multiscale
