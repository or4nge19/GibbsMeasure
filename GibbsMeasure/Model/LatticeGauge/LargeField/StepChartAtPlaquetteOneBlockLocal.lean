/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteOneBlockSupport

/-!
# The one-block bounds with the field on the two blocks of the coarse link only

T. Bałaban, CMP 98 (1985) 17, Proposition 4 (PDF p. 38: the average is "an analytic function of
the variables `A_b`, `b ⊂ Bᵏ(c₋) ∪ Bᵏ(c₊)`") and the members of (156), (157) (PDF p. 42) in the
form of `exists_norm_fderiv_towerNewCoordC_le_blockPairSum_of_fine_plaquette`, with the norm of
the field on the fine links of the two blocks of `c₋`, `c₊` in the place of the norm of the field
on the whole torus. The field off the two blocks is arbitrary. The plaquette bound (52) is still
asked on EVERY plaquette of the torus.

* `exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- Said first, WEAKER THAN THE PRINT: the plaquette bound (52) is asked on EVERY plaquette of the
torus (the print's local sentence needs it near the two blocks only; not done here); the
members are those of `exists_norm_fderiv_towerNewCoordC_le_blockPairSum_of_fine_plaquette`
(`Γ`, `C₃` for `1 + 2C₁′α₀`, `6 C₁″`; constants of `d`, `L` and the algebra), at the same
constants, which are bound existentially again here.

**The entry of the chart at a coarse link with the field on the two blocks of the link only**
(CMP 98 Proposition 4, PDF p. 38: "an analytic function of the variables `A_b`,
`b ⊂ Bᵏ(c₋) ∪ Bᵏ(c₊)`"; the members of (156), (157), PDF p. 42, with the domination by `Q_k″` of
(141), PDF p. 39). For a level `m ∈ [j, K]`, a coarse link `c` of level `m` and EVERY field `Z`,
with `Z_c` the field equal to `Z` on the fine links whose two ends lie in the blocks of `c₋`,
`c₊` and `0` elsewhere, if `‖Z_c‖ < e`: the entry `x ↦ z_m(x)(c)` of the chart is
ℂ-differentiable at `Z`, and for every direction `δ`,
`‖z_m(·)(c)′(Z) δ‖ ≤ (L^{d(K-m)})⁻¹ (L^{K-m} Γ) (1 + C₃ (L^{K-m} Γ ‖Z_c‖)) ∑ ‖δ b‖` and
`‖(z_m(·)(c)′(Z) − z_m(·)(c)′(0)) δ‖ ≤ C₃ (L^{K-m} Γ ‖Z_c‖) ((L^{d(K-m)})⁻¹ (L^{K-m} Γ) ∑ ‖δ b‖)`,
the sums over the fine links of the two blocks (`blockPairSum`). Proof: the entry at `c` reads
the field on the two blocks only (`towerNewCoordC_apply_congr_of_towerIndex`), so it is the
entry at `Z_c` composed with the restriction; the bounds at `Z_c` and at `0` are those of
`exists_norm_fderiv_towerNewCoordC_le_blockPairSum_of_fine_plaquette`, and the restriction does
not change the sum over the two blocks. -/
theorem exists_norm_fderiv_towerNewCoordC_apply_le_blockPairSum_of_fine_plaquette_of_doubleBlock
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ B ≥ 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∃ ρ₁ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₀ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (j : ℕ) (e : ℝ), 0 < e → e ≤ ρ₁ →
      8 * (8 * B / r ^ 2) * ((L : ℝ) ^ (K - j) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ (L : ℝ) ^ 2 →
      2 * ((L : ℝ) ^ (K - (j + 1)) *
        Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) * e ≤ r / 4 →
      16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
          ((L : ℝ) ^ (K - (j + 1)) *
            Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * e) ≤ 1 →
      ∀ m, j ≤ m → m ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
        (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      let Zc : LatticeLink (ι → ZMod (towerSize L N K)) ι → A := fun l ↦
        if towerIndex L N K m l.site ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) ∧
            towerIndex L N K m (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m)))
        then Z l else 0
      ‖Zc‖ < e →
      DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily U m x c) Z ∧
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U m x c) Z δ‖ ≤
            (((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
              Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
            (1 + 16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι /
              (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * ‖Zc‖)) *
            blockPairSum (towerIndex L N K m) (fun b ↦ ‖δ b‖) c ∧
          ‖(fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U m x c) Z -
              fderiv ℂ (fun x ↦ towerNewCoordC contourFamily U m x c) 0) δ‖ ≤
            16 * Fintype.card ι * (8 * B / r ^ 2) * (L : ℝ) ^ Fintype.card ι / (L : ℝ) ^ 2 *
              ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1))) * ‖Zc‖) *
              ((((L : ℝ) ^ Fintype.card ι) ^ (K - m))⁻¹ * ((L : ℝ) ^ (K - m) *
                Real.exp (4 * Fintype.card ι * C₁' * a / (L * ((L : ℝ) ^ 2 - 1)))) *
                blockPairSum (towerIndex L N K m) (fun b ↦ ‖δ b‖) c) := by
  obtain ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_le_blockPairSum_of_fine_plaquette (ι := ι) A hL
  refine ⟨r, hr, B, hB, C₁', hC₁', a₀, ha₀, ρ₁, hρ₁,
    fun M₀ hM₀ hM₀4 N K _ hN hN' U a ha haa₀ hU j e he0 he h1 h2 h3 m hjm hmK c Z ↦ ?_⟩
  intro Zc hZc
  -- the restriction to the two blocks of `c`
  let P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
    ContinuousLinearMap.pi fun l ↦
      if towerIndex L N K m l.site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) ∧
          towerIndex L N K m (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m)))
      then ContinuousLinearMap.proj l else 0
  have hP : ∀ (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), P x l =
        if towerIndex L N K m l.site ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) ∧
            towerIndex L N K m (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m)))
        then x l else 0 := by
    intro x l
    simp only [P, ContinuousLinearMap.pi_apply]
    split_ifs <;> simp
  have hPZ : P Z = Zc := funext fun l ↦ hP Z l
  have hP0 : P 0 = 0 := map_zero P
  have hloc : ∀ x, towerNewCoordC contourFamily U m x c =
      towerNewCoordC contourFamily U m (P x) c := fun x ↦
    towerNewCoordC_apply_congr_of_towerIndex contourFamily isContourChoice_contourFamily hmK c
      fun l hl1 hl2 ↦ ⟨rfl, by
        have hm1 : towerIndex L N K m l.site ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) := by
          rcases hl1 with h | h
          · simp [h]
          · simp [h, LatticeLink.target]
        have hm2 : towerIndex L N K m (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N m))) := by
          rcases hl2 with h | h
          · simp only [LatticeLink.target] at h
            simp [h]
          · simp only [LatticeLink.target] at h
            simp [h]
        rw [hP]
        simp [hm1, hm2]⟩
  set f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) → A :=
    fun x ↦ towerNewCoordC contourFamily U m x c
  -- the bounds at `Z_c` and at `0`
  obtain ⟨-, -, -, -, G5, G6⟩ := H M₀ hM₀ hM₀4 N K hN hN' U a ha haa₀ hU j e he0 he h1 h2 Zc hZc
    m hjm hmK
  obtain ⟨-, G7⟩ := G6 h3
  obtain ⟨-, -, -, -, G50, -⟩ := H M₀ hM₀ hM₀4 N K hN hN' U a ha haa₀ hU j e he0 he h1 h2 0
    (by rw [norm_zero]; exact he0) m hjm hmK
  have hdc : DifferentiableAt ℂ f (P Z) := by
    rw [hPZ]
    exact differentiableAt_pi.1 G5 c
  have hd0 : DifferentiableAt ℂ f (P 0) := by
    rw [hP0]
    exact differentiableAt_pi.1 G50 c
  have hfZ : HasFDerivAt f ((fderiv ℂ f (P Z)).comp P) Z :=
    (hdc.hasFDerivAt.comp Z P.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ hloc x)
  have hf0 : HasFDerivAt f ((fderiv ℂ f (P 0)).comp P) 0 :=
    (hd0.hasFDerivAt.comp 0 P.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ hloc x)
  have hT : fderiv ℂ f Zc = (ContinuousLinearMap.proj c).comp
      (fderiv ℂ (towerNewCoordC contourFamily U m) Zc) :=
    (hasFDerivAt_pi'.1 G5.hasFDerivAt c).fderiv
  have hT0 : fderiv ℂ f 0 = (ContinuousLinearMap.proj c).comp
      (fderiv ℂ (towerNewCoordC contourFamily U m) 0) :=
    (hasFDerivAt_pi'.1 G50.hasFDerivAt c).fderiv
  refine ⟨hfZ.differentiableAt, fun δ ↦ ?_⟩
  have he1 : fderiv ℂ f Z δ = fderiv ℂ (towerNewCoordC contourFamily U m) Zc (P δ) c := by
    rw [hfZ.fderiv, ContinuousLinearMap.comp_apply, hPZ, hT]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  have he2 : (fderiv ℂ f Z - fderiv ℂ f 0) δ =
      (fderiv ℂ (towerNewCoordC contourFamily U m) Zc -
        fderiv ℂ (towerNewCoordC contourFamily U m) 0) (P δ) c := by
    rw [_root_.sub_apply, he1, hf0.fderiv, ContinuousLinearMap.comp_apply, hP0, hT0]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      _root_.sub_apply, Pi.sub_apply]
  have hbps : blockPairSum (towerIndex L N K m) (fun b ↦ ‖P δ b‖) c =
      blockPairSum (towerIndex L N K m) (fun b ↦ ‖δ b‖) c := by
    rw [blockPairSum_apply, blockPairSum_apply]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_filter] at hb
    rw [hP]
    simp [hb.2]
  obtain ⟨k1, k2⟩ := G7 (P δ) c
  rw [hbps] at k1 k2
  rw [he1, he2]
  exact ⟨k1, k2⟩

end LatticeGauge
