/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumConeInduction
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepDomination
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnCompare

/-!
# Bałaban's bound (143) at a column of rows of a layer, in the gauge of the column

Said first: the objects are the carrier's normalised block-sum averages
`towerBlockSumAverageNormalized contourFamily` over the block average (0.4) of T. Bałaban, CMP 109
(1987), with the contour family (a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42)), on
HERMITIAN fields (no complex form is stated). The statement is about the field `u · U` in ONE gauge
`u` of the column (that of `exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer`),
not about `U`. The one-step input is `norm_stepBlockSumAverage_sub_one_le_sum_of_pair_of_loop`,
whose remainder is measured against the FLAT `Q^B(1)` and so carries the LINK bound of the gauge,
linear in the scale (`C ε₀ L^{K-t} / ℓ`), where the print's (139) (extract D.md:263) carries the
plaquette bound, quadratic in the scale. Hence the factor per step of the induction is `2 / L` (the
count `Q Q_j'' ≤ 2 Q_{j+1}''` over a ratio `L` of the scales) where the print's (145) (D.md:297) has
`2 L⁻² + L⁻²`: the statement needs `3 ≤ L`, a hypothesis the print does not have. The constants
depend on the colour algebra (`stepBlockSumConst`) and on `s`; the hypothesis is the fine plaquette
bound on ONE ball around the corner of one row, in the place of (52) and of CMP 99 (3.35) (by hand,
not compiled); the volume hypotheses stay; one scale `ℓ(z₀)` serves the whole column.

* `norm_inv_smul_stepBlockSumAverage_le_of_pair_of_loop`: one step in the form of (139), with the
  flat main term and the remainder near the flat field;
* `Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_column`: (143) at every row of a
  column of a layer, in the gauge of the column, with the coefficient `3 E L^{K-i} / ℓ(z₀)`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V₀)`
of CMP 98 (124) over (42)), on Hermitian fields; the remainder is against the flat average `Q^B(1)`
in a frame where the links of the two blocks are within `ε` of `1` (weaker than (139), whose
remainder is against the transported main term (125) under the plaquette bound alone);
`stepBlockSumConst` depends on the colour algebra.

**One step in the form of CMP 98 (139), near the flat field** (extract D.md:263, with `Q''` of
(140), D.md:269): under the hypotheses of `norm_stepBlockSumAverage_sub_one_le_sum_of_pair_of_loop`,
`‖L⁻¹ Q^B(W) B (c)‖ ≤ L⁻¹ torusLineAverage ‖B‖ (c) + C_B (δ + ε) L^{d} L⁻¹ · (Q'' ‖B‖)(c)`,
`(Q'' ‖B‖)(c) = L^{-d} blockPairSum ‖B‖ (c)`. -/
theorem norm_inv_smul_stepBlockSumAverage_le_of_pair_of_loop
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L) (c : LatticeLink (ι → ZMod M) ι)
    (hloop : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
      (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    ‖(L : ℝ)⁻¹ • (stepBlockSumAverage contourFamily W B c : A)‖ ≤
      (L : ℝ)⁻¹ * Abelian.torusLineAverage L M (fun l ↦ ‖B l‖) c +
        stepBlockSumConst ι A L * (δ + ε) * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) *
          (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLi : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have hLd : (L : ℝ) ^ Fintype.card ι * ((L : ℝ) ^ Fintype.card ι)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_pos hL0 _).ne'
  have h1 := norm_stepBlockSumAverage_sub_one_le_sum_of_pair_of_loop hδ hδρ c hloop hε B
  have h0 := norm_stepBlockSumAverage_one_le B c
  have htri := norm_le_insert' (stepBlockSumAverage contourFamily W B c : A)
    (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) B c : A)
  have hS : blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c =
      ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖B l‖ := rfl
  rw [norm_smul, Real.norm_of_nonneg hLi, hS]
  refine (mul_le_mul_of_nonneg_left (htri.trans (add_le_add h0 h1)) hLi).trans (le_of_eq ?_)
  linear_combination (-(stepBlockSumConst ι A L * (δ + ε) * (L : ℝ)⁻¹ *
    ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖B l‖)) * hLd

end Step

/-! ### (143) at a column of rows of a layer -/

/-- Said first: real arithmetic (no printed counterpart); the coefficient step of CMP 98 (145)
(extract D.md:297) at the LINEAR scale of a gauge, `R_t = 3 E L X`, `R_{t+1} = 3 E X`, `e_t = E X`.

**The coefficient step at the linear scale**: if `3 ≤ L`, `0 ≤ E`, `0 ≤ X`, `L X ≤ 1` and
`d E ≤ 1`, then `2 (3 E X) + E X + 2 d (E X) (3 E X) ≤ 3 E (L X)`. -/
theorem two_mul_add_add_mul_mul_le_of_three_le {L d E X : ℝ} (hL : 3 ≤ L) (hE : 0 ≤ E)
    (hX : 0 ≤ X) (hLX : L * X ≤ 1) (hdE : d * E ≤ 1) :
    2 * (3 * E * X) + E * X + 2 * d * (E * X) * (3 * E * X) ≤ 3 * E * (L * X) := by
  have h1 : d * E * X ≤ X := by linarith only [mul_le_mul_of_nonneg_right hdE hX]
  have h2 : 3 * X ≤ 1 := by linarith only [hLX, mul_le_mul_of_nonneg_right hL hX]
  have key : 0 ≤ 3 * L - 7 - 6 * (d * E * X) := by linarith only [h1, h2, hL]
  nlinarith [mul_nonneg (mul_nonneg hE hX) key]

section Column

variable {L : ℕ} [NeZero L]

namespace Multiscale

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) of
CMP 109 (a READING of `Q_j(U₀)` of CMP 98 (1985), 17, over (42)), on Hermitian fields, of the field
`u · U` in ONE gauge `u` of the column (not of `U`); WEAKER than (143) (extract D.md:287): the
coefficient `3 E L^{K-i} / ℓ(z₀)` is LINEAR in the scale (the print's `2 C₁' α₀ (L^j η)²` is
quadratic), the hypothesis `3 ≤ L` is not the print's (the factor per step is `2 / L` from the count
`Q Q_j'' ≤ 2 Q_{j+1}''` against the link bound of the gauge), `E` bounds `C_B (2 + C_s) ε₀ L^{d-1}`
with `C_B = stepBlockSumConst` of the colour algebra and `C_s = 2 d (s + 1) + 8 π (d + 1)²`; the
hypothesis is the fine plaquette bound `ε₀ ℓ(z₀)⁻²` on the ball of radius
`(d + 1) (3 s + 5 L + 2) ℓ(z₀)` around the corner `z₀` of ONE row `c`, in the place of (52) and of
CMP 99 (1985), 389, (3.35) (by hand, not compiled); one scale `ℓ(z₀)` for the whole column; the
volume hypotheses stay. AS STATED: no constant is chosen (the coefficient is the closed formula);
`u` is bound after `c` and before the rows `c'` and the fields. The hypothesis `3 ≤ L` belongs to
this proof: with the count `Q Q_j'' ≤ (2 − L⁻¹) Q_{j+1}''` that the print uses in (154) (extract
D.md:361) the recursion at the linear scale closes at `L = 2` (by hand, not compiled).

**Bałaban's bound (143) at a column of rows of a layer** (T. Bałaban, CMP 98 (1985), 17,
(143)–(145), extract D.md:287–299, with the one-step input in the form of (139) near the flat
field): let `L ≥ 3`, `2 ((2 d + 3) L + 1) ≤ L N`, `k ≤ K`, `0 ≤ ε₀`, `432 κ² ε₀ ≤ 1/3`,
`2 ε₀ < stepCompareRadius`, `σ + 2 d + 3 ≤ s`, `2 (s + 1) ≤ N`, `C_B (2 + C_s) ε₀ L^d L⁻¹ ≤ E`,
`d E ≤ 1`, and let `c` be a link of level `i ≤ K` whose corner `z₀` has `K - j(z₀) ≤ i`. If the fine
plaquettes within `(d + 1) (3 s + 5 L + 2) ℓ(z₀)` of `z₀` are within `ε₀ ℓ(z₀)⁻²` of `1`, there is
ONE gauge `u` such that for every link `c'` of level `i` with `d(c', c) ≤ σ` and every `Y`,
`|Q_{K-i}(u · U) Y (c')| ≤ Q_{K-i} |Y| (c') + 3 E (L^{K-i} / ℓ(z₀)) Q''_{K-i} |Y| (c')`. -/
theorem norm_towerBlockSumAverageNormalized_le_of_layer_column (hL : 3 ≤ L) {N K : ℕ} [NeZero N]
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkK : k ≤ K)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {σ s : ℕ} (hs : σ + 2 * Fintype.card ι + 3 ≤ s)
    (hsN : 2 * (s + 1) ≤ N) {E : ℝ}
    (hE : stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E)
    (hdE : Fintype.card ι * E ≤ 1) {i : ℕ} (hiK : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : K - layer k Ω (towerCorner L N K i c.site) ≤ i)
    (hU : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) :
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι, torusDist c'.site c.site ≤ σ →
      ∀ Y : FineField ι A L N K,
      ‖(towerBlockSumAverageNormalized contourFamily
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) i Y c' : A)‖ ≤
        ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
            Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c'.dir
              (towerCorner L N K i c'.site) +
          3 * E * ((L : ℝ) ^ (K - i) / layerScale L k Ω (towerCorner L N K i c.site)) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c') := by
  set z₀ := towerCorner L N K i c.site with hz₀
  set j := layer k Ω z₀ with hj
  have hjK : j ≤ K := (layer_le k Ω z₀).trans hkK
  have hscale : layerScale L k Ω z₀ = (L : ℝ) ^ j := rfl
  have hL2 : 2 ≤ L := by omega
  have hLR : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hℓ0 : (0 : ℝ) < (L : ℝ) ^ j := pow_pos hL0 j
  have hσ0 : (0 : ℝ) ≤ σ := Nat.cast_nonneg _
  have hs' : (σ : ℝ) + 2 * Fintype.card ι + 3 ≤ s := by exact_mod_cast hs
  set Cs : ℝ := 2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2) with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
    (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀) (by positivity)) hE
  obtain ⟨-, u, hu⟩ := exists_levelFieldN_gaugeTransform_sub_one_le_and_plaquette_of_layer hL2 hN
    hkK Ω U hε₀ hC hsN z₀ hU
  set V := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U with hV
  refine ⟨u, fun c' hc' Y ↦ ?_⟩
  set a : ℝ := ε₀ / ((L : ℝ) ^ j) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hLa : (L : ℝ) ^ (2 * j) * a = ε₀ := by
    rw [ha, mul_comm 2 j, pow_mul]
    field_simp
  -- the fine plaquettes of `u · U` on the ball of `z₀`
  have hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site z₀ ≤ ((s : ℝ) + (5 * Fintype.card ι + 5) * L + 2) * (L : ℝ) ^ j →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ a := fun p hp' ↦ by
    rw [hV, norm_plaquetteHolonomy_gaugeTransform_sub_one]
    refine hU p (hp'.trans ?_)
    rw [hscale]
    have hz : (0 : ℝ) ≤ (3 * Fintype.card ι * s + 2 * s + 2 * Fintype.card ι) * (L : ℝ) ^ j := by
      positivity
    linarith only [hz]
  -- the geometry of the cones of the rows of the column
  have hgeo : ∀ {t' : ℕ}, i ≤ t' → t' ≤ K → ∀ y : ι → ZMod (towerSize L N t'),
      towerIndex L N t' i y ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      torusDist y (towerIndex L N K t' z₀) ≤
        ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t' - i) - Fintype.card ι :=
    fun hi' ht' y hy ↦ torusDist_towerIndex_towerCorner_le_of_mem_of_le hi' ht' c c' hc' hy
  refine norm_towerBlockSumAverageNormalized_le_of_step_of_cone (U := V) c'
    (e := fun t ↦ E * ((L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j))
    (R := fun t ↦ 3 * E * ((L : ℝ) ^ (K - t) / (L : ℝ) ^ j))
    (fun t ↦ mul_nonneg hE0 (div_nonneg (pow_nonneg hL0.le _) hℓ0.le))
    (fun t ↦ mul_nonneg (mul_nonneg (by norm_num) hE0) (div_nonneg (pow_nonneg hL0.le _) hℓ0.le))
    ?_ ?_ Y hiK le_rfl c' (by rw [towerIndex_self]; exact mem_insert_self _ _)
    (by rw [towerIndex_self]; exact mem_insert_of_mem (mem_singleton_self _))
  · -- the one-step bound at the links of the cone
    intro t hit htK c'' h1 h2 B
    have hjt : K - j ≤ t := le_trans hji hit
    set X : ℝ := (L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j with hX
    have hX0 : 0 ≤ X := div_nonneg (pow_nonneg hL0.le _) hℓ0.le
    have hXL : (L : ℝ) * X ≤ 1 := by
      have e : (L : ℝ) * X = (L : ℝ) ^ (K - (t + 1) + 1) / (L : ℝ) ^ j := by
        rw [hX, pow_succ]
        ring
      rw [e]
      exact (div_le_one hℓ0).2 (pow_le_pow_right₀ hL1 (by omega))
    have hX1 : X ≤ 1 := by linarith only [hXL, mul_le_mul_of_nonneg_right hL1 hX0]
    -- the loops of level `t + 1`
    have hc''d : torusDist c''.site (towerIndex L N K t z₀) ≤
        (s : ℝ) * (L : ℝ) ^ (t - (K - j)) - Fintype.card ι := by
      have hd := hgeo hit htK.le c''.site h1
      have e1 : (L : ℝ) ^ (t - i) ≤ (L : ℝ) ^ (t - (K - j)) := pow_le_pow_right₀ hL1 (by omega)
      have e2 : ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t - i) ≤
          s * (L : ℝ) ^ (t - (K - j)) :=
        mul_le_mul (by linarith only [hs']) e1 (by positivity) (by positivity)
      linarith only [hd, e2]
    have hloop := fun τ (hτ : τ ∈ loopIndex L) ↦
      norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near hL2 hN V z₀ hjK ha0 hLa hC
        (s := (s : ℝ)) hp hjt htK c'' hc''d hτ
    -- the links of level `t + 1` in the gauge of the column
    have hε : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
        torusBlockIndex L (towerSize L N t) l.site ∈
          ({c''.site, c''.site + Pi.single c''.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
          ({c''.site, c''.site + Pi.single c''.dir 1} : Finset _) →
        ‖((levelFieldN A L N K V (t + 1) l : unitary A) : A) - 1‖ ≤ Cs * ε₀ * X := by
      intro l hl1 _
      have hm := towerIndex_mem_pair_of_cone hit h1 h2 hl1
      have hd := hgeo (t' := t + 1) (by omega) htK l.site hm
      refine hu (t + 1) (by omega) htK l ?_
      have e1 : (L : ℝ) ^ (t + 1 - i) ≤ (L : ℝ) ^ (t + 1 - (K - j)) :=
        pow_le_pow_right₀ hL1 (by omega)
      have e0 : (1 : ℝ) ≤ (L : ℝ) ^ (t + 1 - (K - j)) := one_le_pow₀ hL1
      have e2 : ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t + 1 - i) ≤
          ((σ : ℝ) + Fintype.card ι + 1) * (L : ℝ) ^ (t + 1 - (K - j)) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
      have e3 : ((σ : ℝ) + 2 * Fintype.card ι + 3) * (L : ℝ) ^ (t + 1 - (K - j)) ≤
          s * (L : ℝ) ^ (t + 1 - (K - j)) := mul_le_mul_of_nonneg_right hs' (by positivity)
      have e4 : ((Fintype.card ι : ℝ) + 2) * 1 ≤
          ((Fintype.card ι : ℝ) + 2) * (L : ℝ) ^ (t + 1 - (K - j)) :=
        mul_le_mul_of_nonneg_left e0 (by positivity)
      linarith only [hd, e2, e3, e4]
    -- one step, and its coefficient
    have hδρ : 2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) < stepCompareRadius ι A L := by
      have e : (L : ℝ) ^ (2 * (K - (t + 1))) * a ≤ ε₀ := by
        rw [← hLa]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) ha0
      linarith only [e, hρ]
    have hstep := norm_inv_smul_stepBlockSumAverage_le_of_pair_of_loop (M := towerSize L N t)
      (W := levelFieldN A L N K V (t + 1))
      (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hL0.le _) ha0)) hδρ c'' hloop hε B
    have hδX : 2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) = 2 * ε₀ * X ^ 2 := by
      rw [ha, hX, mul_comm 2 (K - (t + 1)), pow_mul]
      ring
    have hco : stepBlockSumConst ι A L * (2 * ((L : ℝ) ^ (2 * (K - (t + 1))) * a) + Cs * ε₀ * X) *
        ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E * X := by
      rw [hδX]
      have hX2 : X ^ 2 ≤ X := by
        rw [pow_two]
        linarith only [mul_le_mul_of_nonneg_left hX1 hX0]
      have hq : 2 * ε₀ * X ^ 2 + Cs * ε₀ * X ≤ (2 + Cs) * ε₀ * X := by
        linarith only [mul_le_mul_of_nonneg_left hX2 hε₀]
      have hCB := stepBlockSumConst_nonneg (ι := ι) (A := A) L
      have hLd : 0 ≤ (L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹ := by positivity
      calc _ ≤ stepBlockSumConst ι A L * ((2 + Cs) * ε₀ * X) *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hCB) hLd
        _ = (stepBlockSumConst ι A L * (2 + Cs) * ε₀ *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹)) * X := by ring
        _ ≤ E * X := mul_le_mul_of_nonneg_right hE hX0
    refine hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hco
      (mul_nonneg (by positivity) (blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) c''))))
  · -- the coefficient step at the linear scale of the gauge
    intro t hit htK
    have hjt : K - j ≤ t := le_trans hji hit
    set X : ℝ := (L : ℝ) ^ (K - (t + 1)) / (L : ℝ) ^ j with hX
    have hX0 : 0 ≤ X := div_nonneg (pow_nonneg hL0.le _) hℓ0.le
    have hRt : (L : ℝ) ^ (K - t) / (L : ℝ) ^ j = L * X := by
      rw [hX, show K - t = K - (t + 1) + 1 by omega, pow_succ]
      ring
    have hXL : (L : ℝ) * X ≤ 1 := by
      rw [← hRt]
      exact (div_le_one hℓ0).2 (pow_le_pow_right₀ hL1 (by omega))
    rw [hRt]
    exact two_mul_add_add_mul_mul_le_of_three_le hLR hE0 hX0 hXL hdE

end Multiscale

end Column

end LatticeGauge
