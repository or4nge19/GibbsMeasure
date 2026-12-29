/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtLinkAveragingPlaquetteConsumer
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Model.LatticeGauge.TowerLevelField

/-!
# The class form and (72) at the plaquette bound (52), applied at pure gauges far from `1`

AT THE PLAQUETTE BOUND (52) ON A BALL AROUND EACH RETAINED ROW: NOT CMP 98 Proposition 5 and not
its route (T. Bałaban, CMP 98 (1985) 17, PDF pp. 39–42). WHAT THIS FILE DOES NOT SHOW, said first:
the backgrounds here are PURE GAUGES `U = 1^g`, gauge equivalent to the link-small background `1`
(every plaquette is `1`); a background with non-zero curvature that is not link-small is not
reached. What it shows: the two statements at (52) of
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball` and
`exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_plaquette_le_ball` APPLY, at their own
constants (taken as given, with the body of each statement as a hypothesis), at a background one
of whose links is `-1` (`‖U(b) - 1‖ = 2`, the largest distance of a unitary from `1`): the
premises of each — a domain sequence with a genuine separation (two levels, two nested boxes,
`isDomainSequence_torusBox`), the volume conditions and the plaquette premise (52) — hold jointly
at an explicit datum, and the conclusions follow there.

* `isDomainSequence_torusBox_two_levels` — the datum: two nested boxes of radii `L (⌈ϱ⌉₊ + 2)`
  and `L` on the tower of depth `1`, a domain sequence at the separation `ϱ`.
* `forall_exists_plaquette_gaugeTransform_one_le` — the plaquette premise (52) at every pure gauge.
* `exists_norm_gaugeTransform_one_sub_one_eq_two` — a pure gauge with a link equal to `-1`.
* `isLayeredLinkAveraging_structureNewCoordC_gaugeTransform_one_of_plaquette_le_ball` and
  `norm_fderiv_sub_structureNewCoordC_apply_le_gaugeTransform_one_of_plaquette_le_ball` — the two
  witnesses.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The datum of the witnesses: two nested boxes on the tower of depth `1`** (a domain sequence
in the sense of `IsDomainSequence`: `Ω₀` the box of radius `r₀ = L (⌈ϱ⌉₊ + 2)` and `Ω₁` the box
of radius `r₁ = L` about the site `0`, cubes of side `1` and `L`). If `2 (⌈ϱ⌉₊ + 2) ≤ N`, this is
a domain sequence at the separation `ϱ`: the gap `r₀ - r₁ = L (⌈ϱ⌉₊ + 1)` is at least `ϱ`
(`isDomainSequence_torusBox`). -/
theorem isDomainSequence_torusBox_two_levels {L N : ℕ} [NeZero L] [NeZero N] (ϱ : ℝ)
    (hN : 2 * (⌈ϱ⌉₊ + 2) ≤ N) (r : ℕ → ℕ) (hr : r = fun j ↦ if j = 0 then L * (⌈ϱ⌉₊ + 2) else L) :
    IsDomainSequence L N 1 1 ϱ fun j ↦
      torusBox ((0 : ι → ZMod (towerSize L N 1)) - fun _ ↦ ((r j : ℕ) : ZMod (towerSize L N 1)))
        (2 * r j) := by
  have hr0 : r 0 = L * (⌈ϱ⌉₊ + 2) := by
    subst hr
    simp
  have hr1 : r 1 = L := by
    subst hr
    simp
  have hL1 : 1 ≤ L := NeZero.one_le
  refine isDomainSequence_torusBox (c := 0) (r := r) (fun j hj ↦ ?_) (fun j _ _ ν ↦ ?_)
    (fun j hj ↦ ?_) (fun j hj ↦ ?_) ?_ (fun j hj _ ↦ ?_)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · exact ⟨towerSize L N 1, by rw [pow_zero, one_mul, one_mul]⟩
    · exact ⟨N, by rw [pow_one, one_mul]; rfl⟩
  · rw [Pi.zero_apply, ZMod.val_zero]
    exact dvd_zero _
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · rw [pow_zero, one_mul]
      exact one_dvd _
    · rw [pow_one, one_mul, hr1]
  · obtain rfl : j = 0 := by omega
    rw [hr1, hr0]
    exact Nat.le_mul_of_pos_right L (by omega)
  · rw [hr0]
    change 2 * (L * (⌈ϱ⌉₊ + 2)) ≤ L * N
    calc 2 * (L * (⌈ϱ⌉₊ + 2)) = L * (2 * (⌈ϱ⌉₊ + 2)) := by ring
      _ ≤ L * N := Nat.mul_le_mul_left L hN
  · obtain rfl : j = 0 := by omega
    rw [hr1, hr0, pow_zero, mul_one]
    have hsub : L * (⌈ϱ⌉₊ + 2) - L = L * (⌈ϱ⌉₊ + 1) :=
      Nat.sub_eq_of_eq_add (by ring)
    have hle : ⌈ϱ⌉₊ ≤ L * (⌈ϱ⌉₊ + 2) - L := by
      rw [hsub]
      exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))
    exact (Nat.le_ceil ϱ).trans (by exact_mod_cast hle)

/-- **The plaquette premise (52) at every pure gauge** (CMP 98 (52), PDF p. 26, at `α₀ = ε ≥ 0`,
in the local form of `exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball`):
for every domain family `Ω`, every gauge `g` and every radius `R j`, each retained row `(j, c)`
has a fine site `y` of the block of `c₋` (`exists_towerIndex_eq`) all of whose plaquettes are
within `ε L^{-2(K-j)}` of `1` at `U = 1^g` (they are `1`,
`plaquetteHolonomy_gaugeTransform_one`). -/
theorem forall_exists_plaquette_gaugeTransform_one_le {L N K : ℕ} [NeZero L] [NeZero N]
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (g : (ι → ZMod (towerSize L N K)) → unitary A)
    {ε : ℝ} (hε : 0 ≤ ε) (R : Fin (K + 1) → ℝ) :
    ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), ∃ y : ι → ZMod (towerSize L N K),
      towerIndex L N K j y = c.1.site ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, torusDist p.site y ≤ R j →
        ‖((plaquetteHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) g 1) p : unitary A) : A) - 1‖ ≤
          ε * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2 := by
  intro j c
  obtain ⟨y, hy⟩ := exists_towerIndex_eq (L := L) (N := N) (Nat.le_of_lt_succ j.2) c.1.site
  refine ⟨y, hy, fun p _ ↦ ?_⟩
  have h1 : plaquetteHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1) p = 1 :=
    plaquetteHolonomy_gaugeTransform_one g p
  rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
  positivity

omit [Fintype ι] in
/-- **A pure gauge with a link at `-1`**: on a torus of side `n ≥ 2`, the gauge `g` equal to `-1` at
the site `0` and to `1` elsewhere gives `1^g ⟨0, μ⟩ = -1`, so `‖1^g ⟨0, μ⟩ - 1‖ = 2` (in a
nontrivial C⋆-algebra): the background `1^g` is not link-small. -/
theorem exists_norm_gaugeTransform_one_sub_one_eq_two [Nontrivial A] [Nonempty ι] {n : ℕ}
    [NeZero n] (hn : 2 ≤ n) :
    ∃ (g : (ι → ZMod n) → unitary A) (l : LatticeLink (ι → ZMod n) ι),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1 l :
        unitary A) : A) - 1‖ = 2 := by
  classical
  obtain ⟨μ⟩ := ‹Nonempty ι›
  have h1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have hne : (0 : ι → ZMod n) + Pi.single μ 1 ≠ 0 := by
    rw [zero_add]
    intro h
    exact h1 (by simpa using congrFun h μ)
  refine ⟨fun x ↦ if x = 0 then -1 else 1, ⟨0, μ⟩, ?_⟩
  have hval : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (fun x : ι → ZMod n ↦ if x = 0 then (-1 : unitary A) else 1) 1 ⟨0, μ⟩ = -1 := by
    simp only [gaugeTransform_apply, LatticeLink.target_mk, hne, ↓reduceIte, Pi.one_apply,
      mul_one, inv_one]
  rw [hval, Unitary.coe_neg, OneMemClass.coe_one]
  have h2 : (-1 : A) - 1 = -((2 : ℝ) • (1 : A)) := by
    rw [two_smul]
    abel
  rw [h2, norm_neg, norm_smul, norm_one, mul_one, Real.norm_of_nonneg zero_le_two]

variable (A) in
/-- **Witness: the class form at (52) applies at a pure gauge with a link at `-1`** (AT THE
PLAQUETTE BOUND (52) ON A BALL AROUND EACH RETAINED ROW: NOT CMP 98 Proposition 5 and not its
route). WHAT IT DOES NOT SHOW, said first: the background `1^g` is a pure gauge, gauge equivalent
to the link-small background `1` (zero curvature); a background with non-zero curvature that is
not link-small is not reached; that a site lies outside `Ω₀` is not shown (by hand,
`2 r₀ ≤ L N / 2`). WHAT IT SHOWS: for EVERY constants `ε > 0`, `ρ`, `C`, `ϱ₀` at which the body of
`exists_isLayeredLinkAveraging_structureNewCoordC_of_plaquette_le_ball` holds (the hypothesis
`H`; in particular at the constants that statement gives), at the datum — depth `1`, `Mc = 1`, a
separation `ϱ ≥ ϱ₀`, `N ≥ 12 d² + 2 d + 4 + 2 (R + 1) + 4 (⌈ϱ⌉₊ + 2)`, the two boxes `Ω_j` of radii
`r₀ = L (⌈ϱ⌉₊ + 2)` and `r₁ = L` (`isDomainSequence_torusBox_two_levels`) — (a) some pure gauge
`1^g` has a link `b` with `‖1^g(b) - 1‖ = 2`; (b) the domain sequence at the separation `ϱ` and
the volume conditions of the statement hold jointly; (c) at EVERY pure gauge `U = 1^g` the
plaquette premise (52) of the statement holds (CMP 98 (52), PDF p. 26) and so do its two
conclusions: the class `IsLayeredLinkAveraging` of the rows at `U` (the input of CMP 102b (72),
PDF p. 289) and their differentiability on the ball of radius `ρ`. -/
theorem isLayeredLinkAveraging_structureNewCoordC_gaugeTransform_one_of_plaquette_le_ball
    [FiniteDimensional ℂ A] [Nontrivial A] [Nonempty ι] {L : ℕ} [NeZero L] {ε ρ C ϱ₀ : ℝ}
    (hε : 0 < ε)
    (H : ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N → 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), ∃ y : ι → ZMod (towerSize L N K),
          towerIndex L N K j y = c.1.site ∧
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            torusDist p.site y ≤
              ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - (j : ℕ)))) + 1 : ℕ) : ℝ) +
                1 →
            ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
              ε * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2) →
        IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
            structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ρ C ∧
          ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
            DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω)
                (ScaledSup.toFun Z)) z)
    (ϱ : ℝ) (hϱ : ϱ₀ ≤ ϱ) (N : ℕ) [NeZero N]
    (hN : 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 + 2 * (coarsePlaquetteRadius ι L + 1) +
      4 * (⌈ϱ⌉₊ + 2) ≤ N)
    (r : ℕ → ℕ) (hr : r = fun j ↦ if j = 0 then L * (⌈ϱ⌉₊ + 2) else L)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
    (hΩ : Ω = fun j ↦ torusBox ((0 : ι → ZMod (towerSize L N 1)) -
      fun _ ↦ ((r j : ℕ) : ZMod (towerSize L N 1))) (2 * r j)) :
    (∃ (g : (ι → ZMod (towerSize L N 1)) → unitary A)
        (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1 b :
        unitary A) : A) - 1‖ = 2) ∧
    IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧ 4 ≤ N ∧
      12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N ∧
    ∀ g : (ι → ZMod (towerSize L N 1)) → unitary A,
      (∀ (j : Fin (1 + 1)) (c : retainedBonds L N 1 Ω j), ∃ y : ι → ZMod (towerSize L N 1),
        towerIndex L N 1 j y = c.1.site ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
          torusDist p.site y ≤
            ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (1 - (j : ℕ)))) + 1 : ℕ) : ℝ) + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g 1) p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (1 - (j : ℕ)))⁻¹ ^ 2) ∧
      IsLayeredLinkAveraging (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
          structureNewCoordC contourFamily (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g 1) (retainedBonds L N 1 Ω)
            (ScaledSup.toFun Z)) ρ C ∧
        ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L 1 N Ω)) ρ,
          DifferentiableAt ℂ (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            structureNewCoordC contourFamily (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) g 1) (retainedBonds L N 1 Ω)
              (ScaledSup.toFun Z)) z := by
  have hNL : N ≤ L * N := Nat.le_mul_of_pos_left N (NeZero.pos L)
  have hRN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N := by omega
  have h4 : 4 ≤ N := by omega
  have hd : 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N := by omega
  have hn2 : 2 ≤ towerSize L N 1 := by
    change 2 ≤ L * N
    omega
  have hDS : IsDomainSequence L N 1 1 ϱ Ω := by
    rw [hΩ]
    exact isDomainSequence_torusBox_two_levels ϱ (by omega) r hr
  refine ⟨exists_norm_gaugeTransform_one_sub_one_eq_two hn2, hDS, hRN, h4, hd, fun g ↦ ?_⟩
  have hplaq := forall_exists_plaquette_gaugeTransform_one_le (A := A) Ω g hε.le
    (fun j : Fin (1 + 1) ↦
      ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (1 - (j : ℕ)))) + 1 : ℕ) : ℝ) + 1)
  exact ⟨hplaq, H ϱ hϱ N 1 1 Ω hDS hRN h4 hd _ hplaq⟩

variable (A) in
/-- **Witness: CMP 102b (72) in kernel form at (52) applies at a pure gauge with a link at `-1`**
(AT THE PLAQUETTE BOUND (52) ON A BALL AROUND EACH RETAINED ROW: NOT CMP 98 Proposition 5 and not
its route). WHAT IT DOES NOT SHOW, said first: the background `1^g` is a pure gauge, gauge
equivalent to the link-small background `1` (zero curvature); a background with non-zero
curvature that is not link-small is not reached; that a site lies outside `Ω₀` is not shown.
WHAT IT SHOWS: for EVERY constants `ε > 0`, `ρ`, `C`, `ϱ₀` at which the body of
`exists_norm_fderiv_sub_structureNewCoordC_apply_le_of_plaquette_le_ball` holds (the hypothesis
`H`; in particular at the constants that statement gives), at the datum of
`isLayeredLinkAveraging_structureNewCoordC_gaugeTransform_one_of_plaquette_le_ball` (depth `1`,
`Mc = 1`, `ϱ ≥ ϱ₀`, the two boxes of radii `L (⌈ϱ⌉₊ + 2)` and `L`, `N` large): (a) some pure gauge
has a link `b` with `‖1^g(b) - 1‖ = 2`; (b) the domain sequence and the volume conditions hold
jointly; (c) at EVERY pure gauge `U = 1^g` the plaquette premise (52) holds (CMP 98 (52), PDF
p. 26) and so does the kernel bound of CMP 102b (72) (PDF p. 289): at every `z` of the layered
ball of radius `ρ`, every `w` and every retained row `(j, c)`,
`‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`. -/
theorem norm_fderiv_sub_structureNewCoordC_apply_le_gaugeTransform_one_of_plaquette_le_ball
    [FiniteDimensional ℂ A] [Nontrivial A] [Nonempty ι] {L : ℕ} [NeZero L] {ε ρ C ϱ₀ : ℝ}
    (hε : 0 < ε)
    (H : ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        4 ≤ N → 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), ∃ y : ι → ZMod (towerSize L N K),
          towerIndex L N K j y = c.1.site ∧
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            torusDist p.site y ≤
              ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (K - (j : ℕ)))) + 1 : ℕ) : ℝ) +
                1 →
            ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
              ε * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹ ^ 2) →
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ,
      ∀ (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
              structureNewCoordC contourFamily U (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0)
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
              ‖w l‖)
    (ϱ : ℝ) (hϱ : ϱ₀ ≤ ϱ) (N : ℕ) [NeZero N]
    (hN : 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 + 2 * (coarsePlaquetteRadius ι L + 1) +
      4 * (⌈ϱ⌉₊ + 2) ≤ N)
    (r : ℕ → ℕ) (hr : r = fun j ↦ if j = 0 then L * (⌈ϱ⌉₊ + 2) else L)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)))
    (hΩ : Ω = fun j ↦ torusBox ((0 : ι → ZMod (towerSize L N 1)) -
      fun _ ↦ ((r j : ℕ) : ZMod (towerSize L N 1))) (2 * r j)) :
    (∃ (g : (ι → ZMod (towerSize L N 1)) → unitary A)
        (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g 1 b :
        unitary A) : A) - 1‖ = 2) ∧
    IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧ 4 ≤ N ∧
      12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N ∧
    ∀ g : (ι → ZMod (towerSize L N 1)) → unitary A,
      (∀ (j : Fin (1 + 1)) (c : retainedBonds L N 1 Ω j), ∃ y : ι → ZMod (towerSize L N 1),
        towerIndex L N 1 j y = c.1.site ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
          torusDist p.site y ≤
            ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (1 - (j : ℕ)))) + 1 : ℕ) : ℝ) + 1 →
          ‖((plaquetteHolonomy (Pi.single · 1) (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g 1) p : unitary A) : A) - 1‖ ≤
            ε * ((L : ℝ) ^ (1 - (j : ℕ)))⁻¹ ^ 2) ∧
      ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L 1 N Ω)) ρ,
      ∀ (w : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A) (j : Fin (1 + 1))
        (c : retainedBonds L N 1 Ω j),
        ‖(fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
              structureNewCoordC contourFamily (gaugeTransform LatticeLink.site
                (LatticeLink.target (Pi.single · 1)) g 1) (retainedBonds L N 1 Ω)
                (ScaledSup.toFun Z)) z -
            fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
              structureNewCoordC contourFamily (gaugeTransform LatticeLink.site
                (LatticeLink.target (Pi.single · 1)) g 1) (retainedBonds L N 1 Ω)
                (ScaledSup.toFun Z)) 0)
            (ScaledSup.ofFun _ fun l ↦
              (((Multiscale.layerScale L 1 Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
          2 * Fintype.card ι * L * C * ‖z‖ *
            ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
                (towerIndex L N 1 j l.site = c.1.site ∨
                  towerIndex L N 1 j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                (towerIndex L N 1 j (l.site + Pi.single l.dir 1) = c.1.site ∨
                  towerIndex L N 1 j (l.site + Pi.single l.dir 1) =
                    c.1.site + Pi.single c.1.dir 1)) then
              (2 * Fintype.card ι * (L : ℝ) ^ ((1 - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
              ‖w l‖ := by
  have hNL : N ≤ L * N := Nat.le_mul_of_pos_left N (NeZero.pos L)
  have hRN : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N := by omega
  have h4 : 4 ≤ N := by omega
  have hd : 12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N := by omega
  have hn2 : 2 ≤ towerSize L N 1 := by
    change 2 ≤ L * N
    omega
  have hDS : IsDomainSequence L N 1 1 ϱ Ω := by
    rw [hΩ]
    exact isDomainSequence_torusBox_two_levels ϱ (by omega) r hr
  refine ⟨exists_norm_gaugeTransform_one_sub_one_eq_two hn2, hDS, hRN, h4, hd, fun g ↦ ?_⟩
  have hplaq := forall_exists_plaquette_gaugeTransform_one_le (A := A) Ω g hε.le
    (fun j : Fin (1 + 1) ↦
      ((Fintype.card ι * (3 * (2 * Fintype.card ι * L ^ (1 - (j : ℕ)))) + 1 : ℕ) : ℝ) + 1)
  exact ⟨hplaq, H ϱ hϱ N 1 1 Ω hDS hRN h4 hd _ hplaq⟩

end LatticeGauge
