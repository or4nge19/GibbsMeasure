/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingAxialSupply
public import GibbsMeasure.Model.LatticeGauge.TowerReadCone
public import GibbsMeasure.Model.LatticeGauge.BlockSumCompare

/-!
# The bound on `B_n` under the first inequality alone at the scale of the row, and at (52)

Said first: the carrier's averages (`levelFieldN`, the root average (0.4) of T. Bałaban, CMP 109
(1987), with its contour family: a READING of the averages of CMP 98 (1985), 17, and of `Ũ′ⁿ` of CMP
99b (1985), p. 406), Hermitian fields (the print's `A` has values in the complexified algebra, CMP
99b PDF p. 396 and CMP 98 Proposition 6, PDF p. 43: the complex form is owed); the conclusion bounds
`‖Ũ′ⁿ - 1‖`: `B_n` itself (the logarithm) is not taken, and the analyticity of the averages (the
first sentence of p. 406) is not compiled; ONE ROW `c` at a time, the conclusion on the CONE of `c`
(the links of the levels `m ≥ j` both of whose end points have their sites of level `j` at the ends
of `c`), not on `B^j(Λ_j)`.

CMP 99b p. 406 ("By Proposition 6 [5] … Denoting `Ũ′ⁿ = exp iB_n`, we have
`|B_n| < O(1) α₁ Lⁿ ξ`") is CMP 98 Proposition 6 ((164), p. 43) applied at each depth `n` with
`α₁ Lⁿ ξ` in place of `α₁`: what it needs is Proposition 6 with constants independent of the depth,
which the proof (159)–(163) (p. 42) gives. The carrier's form of that proof at a GLOBALLY
link-small background is `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality`. Here it is
applied at a field of the cube of the row, at the scale of the row (the first statement), and,
through the cut-off axial logarithm of the row (`exists_axialCutoffLog_cubeField_of_plaquette_le`),
at the plaquette bound (52) on a ball around the row (the second statement); the background is
carried back by the gauge covariance of the averages and the read-closedness of the cone
(`norm_levelFieldN_twistField_sub_eq_of_cone`). NOT the print's route: the print takes no gauge
(CMP 98 pp. 39–43); the axial gauge here is one per row, on the fine lattice.

* `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_cubeField` — at a field of
  the cube of the row, at the scale of the row, the perturbation asked on the cone only.
* `exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le` — at the
  plaquette bound (52) on a ball around the row.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- Said first: AT A FIELD OF THE CUBE OF THE ROW, AT THE SCALE OF THE ROW: the background `U` is
gauge equivalent ON THE FINE LINKS OF THE CONE of `c` to `exp (i X)`, `X` a Hermitian field of the
WHOLE torus with links at most `L^{-(K-j)} s` and curls at most `L^{-2(K-j)} s` (CMP 99b (3.35), PDF
p. 396, for a cube of index `K - j` at its own scale, read as a field of the torus; the extension of
the field of the cube to the torus is not given here); the cube is the cone of `c`; Hermitian fields
(the print's `A` has values in the complexified algebra, CMP 99b PDF p. 396 and CMP 98 Proposition
6, PDF p. 43: the complex form is owed); the conclusion bounds `‖Ũ′ⁿ - 1‖`: `B_n` itself (the
logarithm) is not taken, and the analyticity of the averages (the first sentence of p. 406) is not
compiled; the contours `contourFamily` of CMP 109 (0.4); the constants depend on `d`, `L` and the
algebra `A`. The perturbation is asked on the fine links of the cone only and only the FIRST
inequality of CMP 99b (3.37) (no curl); `e` stands for `α₁ ξ` and the level `m` for `n = K - m`.

**The bound on `B_n` under the first inequality alone at a field of the cube of the row** (CMP 99b
p. 406 by CMP 98 (159)–(163), p. 42): for `L ≥ 2` and finite-dimensional `A` there are `s₀ > 0`,
`c₀ > 0` and `C ≥ 0` such that for every torus with `2 (R + 1) ≤ L N`, `4 ≤ N`, depth `K`,
background `U`, link `c` of level `j ≤ K`, gauge `u` and Hermitian `X` as above with `0 < s ≤ s₀`,
and every Hermitian field `Y` with `‖Y‖ ≤ e` on the fine links of the cone of `c` and
`e L^{K-j} ≤ c₀`, every link `b` of the cone of `c` at every level `m ∈ [j, K]` has
`‖Ū^m(exp (i Y) U)(b) - Ū^m(U)(b)‖ ≤ C e L^{K-m}`. BINDERS: `s₀`, `c₀`, `C` after the dimension
type, the algebra and `L` only. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_cubeField
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ s₀ > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → 4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ), j ≤ K →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)
        (u : (ι → ZMod (towerSize L N K)) → unitary A) (X : FineField ι A L N K) (s : ℝ),
        0 < s → s ≤ s₀ →
        (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ (K - j))⁻¹ * s) →
        (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ (K - j))⁻¹ ^ 2 * s) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K j l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
          towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l =
            selfAdjoint.expUnitary (X l)) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K j l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
          towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖(Y l : A)‖ ≤ e) →
        e * (L : ℝ) ^ (K - j) ≤ c₀ →
      ∀ m, j ≤ m → m ≤ K → ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        towerIndex L N m j b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N m j (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
            levelFieldN A L N K U m b‖ ≤ C * e * (L : ℝ) ^ (K - m) := by
  obtain ⟨r₀, hr₀, C₁', hC₁', ρ, hρ, c₀, hc₀, C, hC, H⟩ :=
    exists_norm_levelFieldN_twistField_sub_le_of_firstInequality (ι := ι) A hL
  obtain ⟨Cl, hCl, _, _, _, sl, hsl, HL⟩ := exists_levelLogCN_levelHypothesis_of_le (ι := ι) A hL
  obtain ⟨x₀, hx₀, hx₀ρ⟩ := exists_pos_lt_of_continuous
    (f := fun x ↦ Real.exp ((2 * Fintype.card ι * L + 2 * L) * x) - 1) (by fun_prop)
    (by simp) (half_pos hρ)
  have hx₀ρ' : Real.exp ((2 * Fintype.card ι * L + 2 * L) * x₀) - 1 < ρ / 2 := hx₀ρ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hD : (0 : ℝ) ≤ 16 * Fintype.card ι * C₁' := by positivity
  have hD1 : (0 : ℝ) < 16 * Fintype.card ι * C₁' + 1 := by linarith
  obtain ⟨t₁, ht₁0, ht₁⟩ : ∃ t₁ : ℝ, 0 < t₁ ∧ (16 * Fintype.card ι * C₁' + 1) * t₁ = Real.log 2 :=
    ⟨Real.log 2 / (16 * Fintype.card ι * C₁' + 1), div_pos hlog2 hD1, by field_simp⟩
  obtain ⟨t, ht0, htr, htx, ht4, htl⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ r₀ ∧ t ≤ x₀ ∧ 4 * t ≤ 1 ∧
      16 * Fintype.card ι * C₁' * t ≤ Real.log 2 := by
    refine ⟨min (min r₀ x₀) (min (1 / 4) t₁),
      lt_min (lt_min hr₀ hx₀) (lt_min (by norm_num) ht₁0),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      ?_, ?_⟩
    · have h := (min_le_right (min r₀ x₀) _).trans (min_le_left (1 / 4 : ℝ) t₁)
      linarith
    · have h := (min_le_right (min r₀ x₀) _).trans (min_le_right (1 / 4 : ℝ) t₁)
      have h2 := mul_le_mul_of_nonneg_left h hD
      linarith
  have hCl1 : (0 : ℝ) < Cl + 1 := by linarith
  refine ⟨min sl (t / (Cl + 1)), lt_min hsl (div_pos ht0 hCl1), c₀, hc₀, C, hC, ?_⟩
  intro N K _ hN hN4 U j hjK c u X s hs hss hXl hXc hg Y e he hYe hec m hjm hmK b hb1 hb2
  have hssl : s ≤ sl := hss.trans (min_le_left _ _)
  have hCs : Cl * s ≤ t := by
    have h := (le_div_iff₀ hCl1).1 (hss.trans (min_le_right _ _))
    nlinarith
  have hCs0 : 0 ≤ Cl * s := mul_nonneg hCl hs.le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - j) := pow_pos hL0 _
  have hη : (0 : ℝ) < ((L : ℝ) ^ (K - j))⁻¹ := inv_pos.2 hP0
  obtain ⟨hlev, -⟩ := HL N K hN j ((L : ℝ) ^ (K - j))⁻¹ hη
    (le_of_eq (mul_inv_cancel₀ hP0.ne')) X s hs hssl hXl hXc
  -- the level logarithms of `exp (i X)` from the level of the row on
  have hsc : ∀ n, j ≤ n → n ≤ K → (L : ℝ) ^ (K - n) * ((L : ℝ) ^ (K - j))⁻¹ ≤ 1 := by
    intro n hjn hnK
    calc (L : ℝ) ^ (K - n) * ((L : ℝ) ^ (K - j))⁻¹
        ≤ (L : ℝ) ^ (K - j) * ((L : ℝ) ^ (K - j))⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) hη.le
      _ = 1 := mul_inv_cancel₀ hP0.ne'
  have hbd : ∀ n, j ≤ n → n ≤ K →
      ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) n l‖ ≤ Cl * s := by
    intro n hjn hnK l
    calc ‖levelLogCN A L N K (fun l ↦ (X l : A)) n l‖
        ≤ (L : ℝ) ^ (K - n) * ((L : ℝ) ^ (K - j))⁻¹ * (Cl * s) := (hlev n hjn hnK).2.2 l
      _ ≤ 1 * (Cl * s) := mul_le_mul_of_nonneg_right (hsc n hjn hnK) hCs0
      _ = Cl * s := one_mul _
  -- the loops
  have hk : (0 : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by positivity
  have hloopρ : Real.exp ((2 * Fintype.card ι * L + 2 * L) * (Cl * s)) - 1 < ρ / 2 := by
    have h := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hCs.trans htx) hk)
    linarith
  have hloops := norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq
    (fun l ↦ selfAdjoint.expUnitary (X l)) (levelLogCN A L N K (fun l ↦ (X l : A))) hCs0
    (fun n hjn hnK ↦ (hlev n hjn hnK).1) hbd hloopρ
  -- the plaquettes of the levels, a bound per level of the cone
  obtain ⟨α, hαdef⟩ : ∃ α : ℕ → ℝ,
      α = fun n ↦ if j < n then 8 * ((L : ℝ)⁻¹ ^ (n - j) * (Cl * s)) else 0 := ⟨_, rfl⟩
  have hα0 : ∀ n, 0 ≤ α n := by
    intro n
    rw [hαdef]
    dsimp only
    split_ifs
    · exact mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg (inv_nonneg.2 hL0.le) _) hCs0)
    · exact le_rfl
  have hp : ∀ n, j < n → n ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
        (expField (levelLogCN A L N K (fun l ↦ (X l : A)) n)) p : Aˣ) : A) - 1‖ ≤ α n := by
    intro n hjn hnK p
    have hδ : ∀ l, ‖levelLogCN A L N K (fun l ↦ (X l : A)) n l‖ ≤
        (L : ℝ)⁻¹ ^ (n - j) * (Cl * s) := by
      intro l
      have h := (hlev n hjn.le hnK).2.2 l
      rwa [pow_sub_mul_inv_pow_sub_eq_inv_pow hL0.ne' hjn.le hnK] at h
    have hδ0 : 0 ≤ (L : ℝ)⁻¹ ^ (n - j) * (Cl * s) :=
      mul_nonneg (pow_nonneg (inv_nonneg.2 hL0.le) _) hCs0
    have hδ1 : 4 * ((L : ℝ)⁻¹ ^ (n - j) * (Cl * s)) ≤ 1 := by
      have h1 : (L : ℝ)⁻¹ ^ (n - j) ≤ 1 :=
        pow_le_one₀ (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ hL1)
      have h2 := mul_le_mul_of_nonneg_right h1 hCs0
      linarith
    have h := norm_plaquetteHolonomy_expField_sub_one_le_eight_mul _ hδ0 hδ1 hδ p
    rw [hαdef]
    dsimp only
    rw [ite_eq_left hjn]
    exact h
  -- the growth of the level factors
  have hΛ : ∀ n, j ≤ n → n ≤ K →
      ∏ l ∈ Ico n K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1))) ≤
        2 * (L : ℝ) ^ (K - n) := by
    intro n _ _
    have hnn : ∀ l ∈ Ico n K, 0 ≤ 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1)) :=
      fun l _ ↦ mul_nonneg (by positivity) (mul_nonneg hC₁' (hα0 (l + 1)))
    have h1 := prod_add_le_pow_card_mul_exp (Ico n K) hL0 hnn
    rw [Nat.card_Ico] at h1
    have hsum : ∑ l ∈ Ico n K, α (l + 1) ≤ 8 * (Cl * s) := by
      rw [hαdef]
      exact sum_Ico_ite_inv_pow_le hL2 hCs0 j n K
    have hS0 : 0 ≤ ∑ l ∈ Ico n K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1)) := sum_nonneg hnn
    have hS : ∑ l ∈ Ico n K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1)) ≤
        2 * Fintype.card ι * (C₁' * (8 * (Cl * s))) := by
      rw [← mul_sum, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hC₁') (by positivity)
    have hlog : (∑ l ∈ Ico n K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1))) / L ≤
        Real.log 2 := by
      have hdiv := div_le_self hS0 hL1
      have h16 := mul_le_mul_of_nonneg_left hCs hD
      linarith
    have hexp : Real.exp ((∑ l ∈ Ico n K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1))) / L) ≤
        2 := (Real.exp_le_exp.2 hlog).trans_eq (Real.exp_log (by norm_num))
    calc ∏ l ∈ Ico n K, ((L : ℝ) + 2 * Fintype.card ι * (C₁' * α (l + 1)))
        ≤ (L : ℝ) ^ (K - n) *
            Real.exp ((∑ l ∈ Ico n K, 2 * (Fintype.card ι : ℝ) * (C₁' * α (l + 1))) / L) := h1
      _ ≤ (L : ℝ) ^ (K - n) * 2 := mul_le_mul_of_nonneg_left hexp (pow_nonneg hL0.le _)
      _ = 2 * (L : ℝ) ^ (K - n) := mul_comm _ _
  -- the perturbation, cut off outside the cone and read in the gauge of the cone
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : FineField ι A L N K, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K j l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) → Y₀ l = Y l) ∧
      ‖(Y₀ l : A)‖ ≤ e := by
    refine ⟨fun l ↦ if towerIndex L N K j l.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Y l else 0,
      fun l ↦ ⟨fun h1 h2 ↦ ite_eq_left ⟨h1, h2⟩, ?_⟩⟩
    dsimp only
    split_ifs with h
    · exact hYe l h.1 h.2
    · rw [ZeroMemClass.coe_zero, norm_zero]
      exact he
  have hY'' : ∀ l, ‖((frameConjInv (fun x ↦ (u x)⁻¹) Y₀ l : selfAdjoint A) : A)‖ ≤ e :=
    norm_coe_frameConjInv_inv_le u Y₀ (fun l ↦ (hY₀ l).2)
  have key := H N hN hN4 N K le_rfl (fun l ↦ selfAdjoint.expUnitary (X l)) j hloops
    (levelLogCN A L N K (fun l ↦ (X l : A))) α
    (fun n hjn hnK l ↦ ⟨congrFun (hlev n hjn.le hnK).1 l,
      (fieldStar_apply _ l).symm.trans (congrFun (hlev n hjn.le hnK).2.1 l),
      (hbd n hjn.le hnK l).trans (hCs.trans htr)⟩)
    (fun n _ _ ↦ hα0 n) hp hΛ (frameConjInv (fun x ↦ (u x)⁻¹) Y₀) e he hY'' hec m hjm hmK b
  rw [norm_levelFieldN_twistField_sub_eq_of_cone c u hg Y (frameConjInv (fun x ↦ (u x)⁻¹) Y₀)
    (fun l h1 h2 ↦ ((hY₀ l).1 h1 h2).symm.trans
      (congrFun (frameConjInv_frameConjInv_inv u Y₀) l).symm) hjm hmK b hb1 hb2]
  exact key

variable (A) in
/-- Said first: AT THE PLAQUETTE BOUND (52) ON A BALL AROUND THE ROW; what still separates it from
CMP 99b p. 406: one row `c` at a time, the conclusion on the cone of `c` (the print: on `B^j(Λ_j)`);
(52) at `ε L^{-2(K-j)}` on the `ℓ¹` ball of radius `R₁ + 1` about a fine site `y` of the block of
`c₋`, `R₁ = 3 d R + 1`, `R = 2 d L^{K-j}` (the print: (52) 'on some set of plaquettes', CMP 98 PDF
p. 26, the hypothesis of Proposition 6, p. 43; the ball here is larger than the two blocks of `c`,
which are all the average reads, PDF p. 34); the volume `N ≥ 12 d² + 2 d + 4` (the ball must not
wrap around the torus) besides `2 (R + 1) ≤ L N`; `e` for `α₁ ξ` and the level `m` for `n = K - m`
(the rescaling `η → ξ = L^{-j}` is this reading); Hermitian fields (the print's `A` has values in
the complexified algebra, CMP 99b PDF p. 396 and CMP 98 Proposition 6, PDF p. 43: the complex form
is owed); the contours `contourFamily` of CMP 109 (0.4); `ε`, `c₀`, `C` chosen after the dimension
type, the algebra and `L` (the print: `O(1)` of `d` and `L`); the analyticity of the averages (the
first sentence of p. 406) is not compiled, and `B_n` itself (the logarithm) is not taken. Not the
print's route: an axial gauge per row on the fine lattice
(`exists_axialCutoffLog_cubeField_of_plaquette_le`).

**The bound on `B_n` under the first inequality alone at the plaquette bound (52)** (CMP 99b
p. 406, by CMP 98 (159)–(163), p. 42, at the cut-off axial logarithm of the row): for `L ≥ 2` and
finite-dimensional `A` there are `ε > 0`, `c₀ > 0` and `C ≥ 0` such that for every torus with
`2 (R + 1) ≤ L N` and `N ≥ 12 d² + 2 d + 4`, depth `K`, background `U`, link `c` of level `j ≤ K`
and fine site `y` of the block of `c₋` whose plaquettes within `R₁ + 1` are within
`ε L^{-2(K-j)}` of `1`, and every Hermitian field `Y` with `‖Y‖ ≤ e` on the fine links of the cone
of `c` and `e L^{K-j} ≤ c₀`, every link `b` of the cone of `c` at every level `m ∈ [j, K]` has
`‖Ū^m(exp (i Y) U)(b) - Ū^m(U)(b)‖ ≤ C e L^{K-m}`. BINDERS: `ε`, `c₀`, `C` after the dimension
type, the algebra and `L` only; then `N`, `K`, `U`, `j`, `c`, `y`, the plaquette bound, `Y`, `e`,
`m`, `b`. -/
theorem exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_plaquette_le
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ), j ≤ K →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) (y : ι → ZMod (towerSize L N K)),
        towerIndex L N K j y = c.site →
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site y ≤
            ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - j))) + 1 : ℕ) : ℝ) + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (K - j))⁻¹ ^ 2) →
      ∀ (Y : FineField ι A L N K) (e : ℝ), 0 ≤ e →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K j l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
          towerIndex L N K j (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖(Y l : A)‖ ≤ e) →
        e * (L : ℝ) ^ (K - j) ≤ c₀ →
      ∀ m, j ≤ m → m ≤ K → ∀ b : LatticeLink (ι → ZMod (towerSize L N m)) ι,
        towerIndex L N m j b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N m j (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖((levelFieldN A L N K (twistField U Y) m b : unitary A) : A) -
            levelFieldN A L N K U m b‖ ≤ C * e * (L : ℝ) ^ (K - m) := by
  obtain ⟨s₀, hs₀, c₀, hc₀, C, hC, H⟩ :=
    exists_norm_levelFieldN_twistField_sub_le_of_firstInequality_of_cubeField (ι := ι) A hL
  obtain ⟨ε, hε, Hax⟩ := exists_axialCutoffLog_cubeField_of_plaquette_le (ι := ι) A L hs₀
  refine ⟨ε, hε, c₀, hc₀, C, hC, fun N K _ hN hN₀ U j hjK c y hy hU ↦ ?_⟩
  obtain ⟨hXl, hXc, hg⟩ := Hax N K hN₀ U j hjK c y hy hU
  exact H N K hN ((Nat.le_add_left 4 _).trans hN₀) U j hjK c (baseFrame U y)
    (fun l ↦ ⟨axialCutoffLog U y (2 * Fintype.card ι * L ^ (K - j)) l,
      congrFun (fieldStar_axialCutoffLog U y _) l⟩) s₀ hs₀ le_rfl hXl hXc
    (fun l h1 _ ↦ hg l ((Finset.mem_insert.1 h1).imp_right Finset.mem_singleton.1))

end LatticeGauge
