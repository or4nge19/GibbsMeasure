/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveraging
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtCompositeWitnessCurved
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredLinkKernel
public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexLocality
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage

/-!
# The assembly applied: the kernel input of CMP 102b (73) at a background and at curved towers

AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's
backgrounds are all `V₀` with the plaquette bound (109); the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, §C, (68)–(73) (extract C l.169–201): the kernel bound of the
derivative of the linearising map comes from the equation (68) once (72) holds, the averaging
weight of one fine link of the derivative of the nonlinear part of the averages. The statement
that takes (72) as its input on the path to (73), `norm_fderiv_sub_structureNewCoordC_apply_le`,
is compiled at the flat background; its one step that reads the flat chart is the locality of the
rows (`fderiv_structureNewCoordC_single_apply_eq_zero`). Here:

* `fderiv_structureNewCoordC_single_apply_eq_zero_at` — the rows at any background `U` do not
  read the links off their cone (the read region of the composite).
* `norm_fderiv_sub_structureNewCoordC_apply_le_at` — the kernel input at a background: a
  REDUCTION to (72) at that background, the premise named first.
* `sum_range_mul_sq_pow_sub_mul_inv_pow_le` — the level plaquette bounds of the curved towers
  have a sum bounded in the depth.
* `exists_isLayeredLinkAveraging_structureNewCoordC_of_levelLogCN` — (72) at the backgrounds of
  the curved towers: the assembly `exists_isLayeredLinkAveraging_structureNewCoordC_of_linkSmall`
  with its premises supplied by `exists_levelLogCN_levelHypothesis`.
* `exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_levelLogCN` — the kernel input at those
  backgrounds: the reduction with its premise discharged.

NOT HERE: the statement (73) itself at a background (`norm_fderiv_towerFlatLinearizingMap_single_le`
reads the flat `H`, the flat linearising map and the chart property at `U = 1`; its form at a
background needs `H(U₀)`); a background that is link-small only near the rows.
-/

@[expose] public section

open Complex Metric Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **A row of the composite at a background does not read the links off its cone** (CMP 98 §D,
extract D l.3: the average of a link "involves only the gauge fields … at bonds
`b ⊂ B^k(c₋) ∪ B^k(c₊)`", read along the composite; AT LINK-SMALL BACKGROUNDS ONLY:
`V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the
plaquette bound (109); the regular-background form is owed — this locality itself uses no
smallness of the background). For a contour choice `F`, every unitary background `U`, bonds `R`
and every field `z` of the layered space, the derivative at `z` of the rows
`structureNewCoordC F U R` in the direction of a fine link `l` that does not have both end points
in the blocks of level `j` of `c₋`, `c₊` vanishes at the row `(j, c)` (the read region
`towerNewCoordC_apply_congr_of_towerIndex`). -/
theorem fderiv_structureNewCoordC_single_apply_eq_zero_at
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L N K : ℕ} [NeZero L]
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (z : ScaledSup (layerCurlScaling A L K N Ω)) (j : Fin (K + 1)) (c : R j)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A)
    (hl : ¬ ((towerIndex L N K j l.site = c.1.site ∨
        towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1))) :
    fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U R (ScaledSup.toFun Z)) z
        (ScaledSup.ofFun _ (Pi.single l u)) j c = 0 := by
  refine fderiv_apply_apply_eq_zero_of_forall_add_smul_eq fun t ↦ ?_
  change towerNewCoordC F U j
      (ScaledSup.toFun (z + t • ScaledSup.ofFun _ (Pi.single l u))) c.1 =
    towerNewCoordC F U j (ScaledSup.toFun z) c.1
  refine towerNewCoordC_apply_congr_of_towerIndex F hF (Nat.le_of_lt_succ j.2) c.1
    fun l' h1 h2 ↦ ⟨rfl, ?_⟩
  have hne : l' ≠ l := fun h ↦ hl (by subst h; exact ⟨h1, h2⟩)
  simp only [ScaledSup.toFun_add, ScaledSup.toFun_smul, ScaledSup.toFun_ofFun, Pi.add_apply,
    Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero]

/-- **The kernel input of CMP 102b (73) at a background, from (72)** (REDUCTION to CMP 102b (72)
at the background `U`, extract C l.195–197: the premise `hT`, named first, is
`IsLayeredLinkAveraging` of the retained rows `structureNewCoordC F U (retainedBonds …)`, the
conclusion of `exists_isLayeredLinkAveraging_structureNewCoordC_of_linkSmall`; discharged at the
curved towers in `exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_levelLogCN`; AT
LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds
are all `V₀` with the plaquette bound (109); the regular-background form is owed). WEAKER THAN THE
PRINT as `norm_fderiv_sub_structureNewCoordC_apply_le`, which it restates at a background `U` in
place of `1` (`‖z‖` is the norm of CMP 102b (43) with links and curls; the kernel bound in layered
units, the input of (68)–(73), not (73)); `hT` is read without the differentiability of the rows
(the derivative is total); the premise is supplied only at link-small backgrounds. For a contour
choice `F`, a domain sequence with separation `ϱ ≥ (d (d + 3) + 2) L` and `C ≥ 0`: at every `z`
of the layered ball of radius `ρ`, for every field `w` and row `(j, c)`,
`‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`, `q(l) = (2 d L^{(K-j) d})⁻¹` on
the cone of `c` (both end points of `l` in the blocks of level `j` of `c₋`, `c₊`), `0` off it. -/
theorem norm_fderiv_sub_structureNewCoordC_apply_le_at [Nonempty ι] {L : ℕ} [NeZero L]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {ρ C : ℝ}
    (hT : IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
      structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C)
    (hF : IsContourChoice F) (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ) (hC : 0 ≤ C)
    {z : ScaledSup (layerCurlScaling A L K N Ω)} (hz : z ∈ ball 0 ρ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
              fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
                structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
        (ScaledSup.ofFun _ fun l ↦
          (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
      2 * Fintype.card ι * L * C * ‖z‖ *
        ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                  (towerIndex L N K j l.site = c.1.site ∨
                    towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                  (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                    towerIndex L N K j (l.site + Pi.single l.dir 1) =
                      c.1.site + Pi.single c.1.dir 1)) then
          (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
          ‖w l‖ := by
  obtain ⟨cone, hcone⟩ : ∃ cone : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι), ∀ j c, cone j c =
        univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          (towerIndex L N K j l.site = c.1.site ∨
            towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
          (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hloc : ∀ (z' : ScaledSup (layerCurlScaling A L K N Ω)) (j' : Fin (K + 1))
      (c' : retainedBonds L N K Ω j') (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      l ∉ cone j' c' → fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC F U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z'
        (ScaledSup.ofFun _ (Pi.single l u)) j' c' = 0 := by
    intro z' j' c' l u hl
    refine fderiv_structureNewCoordC_single_apply_eq_zero_at hF U (retainedBonds L N K Ω) z' j'
      c' l u fun h ↦ hl ?_
    rw [hcone, mem_filter]
    exact ⟨mem_univ _, h⟩
  have hscale : ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j')
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), l ∈ cone j' c' →
      (Multiscale.layerScale L K Ω l.site)⁻¹ ≤ L * levelSpacing L (K - j') := by
    intro j' c' l hl
    rw [hcone, mem_filter] at hl
    exact layerScale_inv_le_of_mem_cone hΩ hϱ j'.is_le (mem_retainedBonds.1 c'.2).1 hl.2.1
  have key := IsLayeredLinkAveraging.norm_fderiv_sub_apply_le hT hC cone hloc hscale hz w j c
  rw [hcone] at key
  exact key

/-- **The level plaquette bounds of a curved tower have a sum bounded in the depth**: for `L ≥ 2`
and `a ≥ 0`, `∑_{l < K} a (L^{K-(l+1)} L^{-K})² ≤ a` (each term is `a L^{-2(l+1)} ≤ a 2^{-(l+1)}`;
the bound of CMP 98 Proposition 2, (52), `α_m = 2 α₀ (L^j η)²`, summed over the levels). -/
theorem sum_range_mul_sq_pow_sub_mul_inv_pow_le {L : ℝ} (hL : 2 ≤ L) {a : ℝ} (ha : 0 ≤ a)
    (K : ℕ) : ∑ l ∈ range K, a * (L ^ (K - (l + 1)) * (L ^ K)⁻¹) ^ 2 ≤ a := by
  have hL0 : 0 < L := by linarith
  have key : ∀ l ∈ range K,
      a * (L ^ (K - (l + 1)) * (L ^ K)⁻¹) ^ 2 ≤ a * (1 / 2) ^ (l + 1) := by
    intro l hl
    have hlK : l + 1 ≤ K := mem_range.1 hl
    have hpow : L ^ K = L ^ (K - (l + 1)) * L ^ (l + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hlK]
    have hx : L ^ (K - (l + 1)) * (L ^ K)⁻¹ = (L ^ (l + 1))⁻¹ := by
      rw [hpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_pos hL0 _).ne', one_mul]
    have h2 : (L ^ (l + 1))⁻¹ ≤ (1 / 2) ^ (l + 1) := by
      rw [one_div, inv_pow]
      exact inv_anti₀ (pow_pos two_pos _) (pow_le_pow_left₀ zero_le_two hL _)
    have h1 : (L ^ (l + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    have h0 : 0 ≤ (L ^ (l + 1))⁻¹ := inv_nonneg.2 (pow_pos hL0 _).le
    rw [hx]
    refine mul_le_mul_of_nonneg_left ?_ ha
    calc ((L ^ (l + 1))⁻¹) ^ 2 ≤ (L ^ (l + 1))⁻¹ := by nlinarith
      _ ≤ (1 / 2) ^ (l + 1) := h2
  calc ∑ l ∈ range K, a * (L ^ (K - (l + 1)) * (L ^ K)⁻¹) ^ 2
      ≤ ∑ l ∈ range K, a * (1 / 2) ^ (l + 1) := sum_le_sum key
    _ = a * (1 / 2) * ∑ l ∈ range K, (1 / 2 : ℝ) ^ l := by
        rw [mul_sum]
        exact sum_congr rfl fun l _ ↦ by ring
    _ ≤ a * (1 / 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (by positivity)
    _ = a := by ring

variable (A) in
/-- **CMP 102b (72) at the backgrounds of the curved towers: the assembly supplied** (extract C
l.195–197, from CMP 98 Proposition 5, extract D l.329–379, on the print's contours
`contourFamily`, CMP 109 (0.4); AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y` Hermitian,
`‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — here the fine field is `exp (i X)`, `X` Hermitian with links at
most `η s` and curls at most `η² s`, `η = L^{-K}`). WEAKER THAN THE PRINT: as
`exists_isLayeredLinkAveraging_structureNewCoordC_of_linkSmall`, which it applies at `A₀ = 1`
(the norm of CMP 102b (43); the constant `C₃ L P²`; the column form), at the backgrounds of
`exists_levelLogCN_levelHypothesis` (the fine field is the exponential of a small Hermitian
field: link-small at every level, not only the plaquette bound (52)); the constants depend on
`d`, `L` and `A` (a READING of "depend on d and L only"). The premises of the assembly are met with
the print's level plaquette bounds `α_m = 2 (s + 16 s²) (L^{K-m} η)² > 0`, whose sum over the
levels is at most `1` (`sum_range_mul_sq_pow_sub_mul_inv_pow_le`). BINDERS: `ρ`, `C`, `ϱ₀`, `s₀`
first, then the separation, the torus `N`, the depth `K`, the domain sequence `Ω`, the size `s`
and the field `X`: nothing depends on `N`, `K`, `Ω` or `X`. The first conjunct gives, for every
pair of directions `μ < ν`, such an `X` whose plaquette `⟨0, μ, ν⟩` of the finest level is not
`1`. Conclusion: the retained rows of the composite at `U = exp (i X)` satisfy
`IsLayeredLinkAveraging … ρ C` and are differentiable on the layered ball of radius `ρ`. DOES NOT
SHOW: that `C₁′ > 0` is needed; a non-zero remainder; a background that is link-small only near
the rows. -/
theorem exists_isLayeredLinkAveraging_structureNewCoordC_of_levelLogCN [FiniteDimensional ℂ A]
    [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∃ s₀ > 0, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → 4 ≤ N →
      ∀ s : ℝ, 0 < s → s ≤ s₀ →
      (∀ μ ν : ι, ∀ hμν : μ < ν,
        ∃ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
          (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s) ∧
          (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s) ∧
          plaquetteHolonomy (Pi.single · 1) (expField (fun l ↦ (X l : A))) ⟨0, μ, ν, hμν⟩ ≠
            1) ∧
      ∀ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s) →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l))
              (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C ∧
          ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
            DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l))
                (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z := by
  obtain ⟨r₀, hr₀, Hav⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_linkSmall (ι := ι) A hL
  obtain ⟨ρ, hρ, C, hC, ϱ₀, Hav1⟩ := Hav 1 zero_le_one
  obtain ⟨C', hC', ρ', hρ', harg, s₀, hs₀, Hlev⟩ :=
    exists_levelLogCN_levelHypothesis (ι := ι) A hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL0 : (0 : ℝ) < L := by linarith
  have hC1 : 0 < C' + 1 := by linarith
  refine ⟨ρ, hρ, C, hC, ϱ₀, min s₀ (min (r₀ / (C' + 1)) (1 / 16)),
    lt_min hs₀ (lt_min (by positivity) (by norm_num)),
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 s hs hss ↦ ⟨fun μ ν hμν ↦ ?_, fun X hXl hXc ↦ ?_⟩⟩
  · have hs1 : s ≤ 1 :=
      (hss.trans ((min_le_right _ _).trans (min_le_right _ _))).trans (by norm_num)
    have hη0 : 0 < ((L : ℝ) ^ K)⁻¹ := inv_pos.2 (pow_pos hL0 K)
    have hη1 : ((L : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    have hη2 : ((L : ℝ) ^ K)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hη0.le hη1
    have hηη : ((L : ℝ) ^ K)⁻¹ * ((L : ℝ) ^ K)⁻¹ ≤ ((L : ℝ) ^ K)⁻¹ :=
      mul_le_of_le_one_left hη0.le hη1
    have hM2 : 2 ≤ towerSize L N K := by
      have h := Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) K)
      rw [towerSize_eq]
      exact le_trans (by omega : 2 ≤ N) h
    have hone : (1 : selfAdjoint A) ≠ 0 := fun h ↦ by
      simpa using congrArg (fun x : selfAdjoint A ↦ (x : A)) h
    obtain ⟨X, hXa, hXc', hne⟩ := exists_single_link_plaquetteHolonomy_ne_one (A := A) hM2 hμν
      hone (a := ((L : ℝ) ^ K)⁻¹ ^ 2 * s / 4) (by positivity)
      (by nlinarith [mul_le_mul hη2 hs1 hs.le zero_le_one])
    refine ⟨X, fun l ↦ (hXa l).trans ?_, fun p ↦ (hXc' p).trans (le_of_eq (by ring)), hne⟩
    nlinarith [mul_le_mul_of_nonneg_right hηη hs.le]
  have hs0 : s ≤ s₀ := hss.trans (min_le_left _ _)
  have hsr : s ≤ r₀ / (C' + 1) := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs16 : s ≤ 1 / 16 := hss.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCs : C' * s ≤ r₀ := by
    have h := (le_div_iff₀ hC1).1 hsr
    nlinarith
  obtain ⟨hlevX, hloops⟩ := Hlev N K hN X s hs hs0 hXl hXc
  have hYr : ∀ m, m ≤ K → ‖levelLogCN A L N K (fun l ↦ (X l : A)) m‖ ≤ r₀ := fun m hm ↦
    (pi_norm_le_iff_of_nonneg hr₀.le).2 fun l ↦ ((hlevX m hm).2.2.1 l).trans
      ((mul_le_of_le_one_left (mul_nonneg hC' hs.le)
        (pow_sub_mul_inv_pow_le_one hL1 K m)).trans hCs)
  have hsum : ∑ l ∈ range K, 2 * (s + 16 * s ^ 2) *
      ((L : ℝ) ^ (K - (l + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 :=
    (sum_range_mul_sq_pow_sub_mul_inv_pow_le (by exact_mod_cast hL) (by positivity) K).trans
      (by nlinarith)
  exact Hav1 ϱ hϱ N K Mc Ω hΩ hN hN4 (fun l ↦ selfAdjoint.expUnitary (X l)) ρ' hρ' harg
    hloops (levelLogCN A L N K (fun l ↦ (X l : A)))
    (fun m ↦ 2 * (s + 16 * s ^ 2) * ((L : ℝ) ^ (K - m) * ((L : ℝ) ^ K)⁻¹) ^ 2)
    (fun m _ hm ↦ ⟨(hlevX m hm).1, (hlevX m hm).2.1, hYr m hm, by positivity⟩)
    (fun m _ hm ↦ (hlevX m hm).2.2.2) hsum

variable (A) in
/-- **The kernel input of CMP 102b (73) at the backgrounds of the curved towers** (extract C
l.169–201, with (72) at l.195 supplied; AT LINK-SMALL BACKGROUNDS ONLY: `V₀ = exp (i Y)`, `Y`
Hermitian, `‖Y‖ ≤ r₀`; the print's backgrounds are all `V₀` with the plaquette bound (109); the
regular-background form is owed — here the fine field is `exp (i X)`, `X` Hermitian with links at
most `η s` and curls at most `η² s`, `η = L^{-K}`). WEAKER THAN THE PRINT: as
`norm_fderiv_sub_structureNewCoordC_apply_le_at` and
`exists_isLayeredLinkAveraging_structureNewCoordC_of_levelLogCN`; the kernel bound in layered
units (the input of (68)–(73)), not (73). It is the REDUCTION
`norm_fderiv_sub_structureNewCoordC_apply_le_at` with its premise (72) discharged by
`exists_isLayeredLinkAveraging_structureNewCoordC_of_levelLogCN` (so Lean checks that the
assembly is the premise the reduction takes). BINDERS: `ρ`, `C`, `ϱ₀`, `s₀` first (`d`, `L`,
`A` only), then the separation, `N`, `K`, `Ω`, `s`, `X`, the field `z` of the ball, `w` and the
row. At every `z` of the layered ball of radius `ρ`, for every field `w` and
row `(j, c)`: `‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`,
`q(l) = (2 d L^{(K-j) d})⁻¹` on the cone of `c`, `0` off it, for the rows `Φ` of the composite at
`U = exp (i X)`; the differentiability of the rows on the ball is in
`exists_isLayeredLinkAveraging_structureNewCoordC_of_levelLogCN`, not restated here. DOES NOT SHOW:
(73) at a background (`H(U₀)` is not stated); that `C₁′ > 0` is needed; a non-zero remainder. -/
theorem exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_levelLogCN [FiniteDimensional ℂ A]
    [Nontrivial A] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∃ s₀ > 0, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → 4 ≤ N →
      ∀ s : ℝ, 0 < s → s ≤ s₀ →
      ∀ X : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
      (∀ l, ‖(X l : A)‖ ≤ ((L : ℝ) ^ K)⁻¹ * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (X l : A)) p‖ ≤ ((L : ℝ) ^ K)⁻¹ ^ 2 * s) →
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
      ∀ (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l))
                (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily (fun l ↦ selfAdjoint.expUnitary (X l))
                (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
            (ScaledSup.ofFun _ fun l ↦
              (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
          2 * Fintype.card ι * L * C * ‖z‖ *
            ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                (towerIndex L N K j l.site = c.1.site ∨
                  towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                  towerIndex L N K j (l.site + Pi.single l.dir 1) =
                    c.1.site + Pi.single c.1.dir 1)) then
              (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
              ‖w l‖ := by
  obtain ⟨ρ, hρ, C, hC, ϱ₁, s₀, hs₀, H⟩ :=
    exists_isLayeredLinkAveraging_structureNewCoordC_of_levelLogCN (ι := ι) A hL
  refine ⟨ρ, hρ, C, hC, max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L), s₀, hs₀,
    fun ϱ hϱ N K Mc _ Ω hΩ hN hN4 s hs hss X hXl hXc z hz w j c ↦ ?_⟩
  exact norm_fderiv_sub_structureNewCoordC_apply_le_at
    ((H ϱ (le_of_max_le_left hϱ) N K Mc Ω hΩ hN hN4 s hs hss).2 X hXl hXc).1
    isContourChoice_contourFamily hΩ (le_of_max_le_right hϱ) hC hz w j c

end LatticeGauge
