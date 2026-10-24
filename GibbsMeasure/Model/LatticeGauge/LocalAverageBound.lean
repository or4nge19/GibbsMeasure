/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CoarsePlaquette
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local

/-!
# Local bounds for one step of the block average

The double-contour average (0.4) of CMP 109 on a coarse link reads the field only near the centre
of its initial block. This file bounds one averaging step from the plaquettes near that centre
and the links of the straight transport, with no global hypothesis:

* `norm_blockAverageGenerator_le_of_loop`: the generator `Y` of the average is at most
  `π / 2 η` if every loop of the average is within `η` of `1`;
* `norm_pathHolonomy_blockLoopWord_sub_one_le_of_near`: on a torus, every loop is within
  `(2 (d + 1) L)² δ` of `1` if the plaquettes within `2 (d + 1) L + 1` of the centre are within
  `δ` of `1` (the axial gauge from the centre, `baseAxial`, with its links near `1`,
  `norm_baseAxial_sub_one_le_of_le`, and gauge invariance of the norm of a loop);
* `norm_torusBlockAverageMap_sub_one_le_of_near`: the coarse link is within
  `π / 2 (2 (d + 1) L)² δ + L a` of `1` if moreover the `L` links of the straight transport are
  within `a` of `1` (the coarse link is `exp (i Y)` times the straight transport).
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-- **The generator of the double-contour average is small on small loops**: at most `π / 2 η` if
every loop of the average is within `η` of `1`. -/
theorem norm_blockAverageGenerator_le_of_loop {X : Type*} [AddCommGroup X] {e : ι → X}
    {U : LatticeLink X ι → unitary A} {L : ℕ} (hL : 0 < L) (y : X) (μ : ι) {η : ℝ}
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy e U y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ η) :
    ‖blockAverageGenerator e L U y μ‖ ≤ π / 2 * η := by
  rw [blockAverageGenerator_eq_sum]
  calc ‖∑ t ∈ loopIndex L, loopWeight L t •
        (Unitary.argSelfAdjoint (pathHolonomy e U y (blockLoopWord L μ t.2.1 t.2.2)) : A)‖
      ≤ ∑ t ∈ loopIndex L, loopWeight L t * (π / 2 * η) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (loopWeight_pos hL t)]
        refine mul_le_mul_of_nonneg_left ?_ (loopWeight_pos hL t).le
        exact (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
          (mul_le_mul_of_nonneg_left (hloop t ht) (by positivity))
    _ = π / 2 * η := by rw [← Finset.sum_mul, sum_loopWeight hL, one_mul]

variable {M : ℕ} [NeZero M]

/-- **The loops of the average near the centre**: on the torus `(ℤ/M)^ι`, if the plaquettes within
`2 (d + 1) L + 1` of `y` are within `δ` of `1` and `M ≥ 2 (2 (d + 1) L + 1)`, every loop of the
double-contour average from `y` is within `(2 (d + 1) L)² δ` of `1`. -/
theorem norm_pathHolonomy_blockLoopWord_sub_one_le_of_near
    {V : LatticeLink (ι → ZMod M) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ) (y : ι → ZMod M) {L : ℕ}
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ M)
    (hp : ∀ p : LatticePlaquette (ι → ZMod M) ι,
      torusDist p.site y ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (μ : ι) {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    ‖((pathHolonomy (Pi.single · 1) V y (blockLoopWord L μ t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  set R : ℕ := 2 * (Fintype.card ι + 1) * L
  set w := blockLoopWord L μ t.2.1 t.2.2
  have hlen : (w.length : ℝ) ≤ R := by
    have h1 := length_le_of_mem_contourFamily hn hΓ
    have h2 := length_le_of_mem_contourFamily hn hΓ'
    have : w.length ≤ R := by
      simp only [w, R, length_blockLoopWord]
      nlinarith
    exact_mod_cast this
  -- the loop in the axial gauge from `y`
  have hgauge : pathHolonomy (Pi.single · 1) (baseAxial V y) y w =
      baseFrame V y y * pathHolonomy (Pi.single · 1) V y w * (baseFrame V y y)⁻¹ := by
    rw [baseAxial, pathHolonomy_gaugeTransform, pathEnd_blockLoopWord hΓ hΓ']
  have hnorm : ‖((pathHolonomy (Pi.single · 1) V y w : unitary A) : A) - 1‖ =
      ‖((pathHolonomy (Pi.single · 1) (baseAxial V y) y w : unitary A) : A) - 1‖ := by
    rw [hgauge]
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one (baseFrame V y y)⁻¹
      (pathHolonomy (Pi.single · 1) V y w)
    rw [inv_inv] at h
    exact h.symm
  rw [hnorm]
  have hlink : ∀ l ∈ pathLinks (Pi.single · 1) y w,
      ‖((baseAxial V y l : unitary A) : A) - 1‖ ≤ R * δ := fun l hl ↦
    norm_baseAxial_sub_one_le_of_le hδ y hRM (fun p hp' ↦ hp p (by exact_mod_cast hp')) l
      ((torusDist_le_of_mem_pathLinks hl).trans hlen)
  refine (norm_pathHolonomy_sub_one_le hlink).trans ?_
  calc (w.length : ℝ) * (R * δ) ≤ R * (R * δ) := by gcongr
    _ = ((R : ℕ) : ℝ) ^ 2 * δ := by ring

/-- **One averaging step near the centre**: on the torus `(ℤ/LN)^ι`, if the plaquettes within
`2 (d + 1) L + 1` of the centre of the initial block of the coarse link `c` are within `δ` of `1`
and the `L` links of the straight transport along `c` are within `a` of `1`, the coarse link is
within `π / 2 (2 (d + 1) L)² δ + L a` of `1`. -/
theorem norm_torusBlockAverageMap_sub_one_le_of_near {L N : ℕ} [NeZero L] [NeZero N]
    {V : LatticeLink (ι → ZMod (L * N)) ι → unitary A} (c : LatticeLink (ι → ZMod N) ι)
    {δ a : ℝ} (hδ : 0 ≤ δ) (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      torusDist p.site (torusBlockCenter L N c.site) ≤ 2 * (Fintype.card ι + 1) * L + 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (hlink : ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)), ‖((V l : unitary A) : A) - 1‖ ≤ a) :
    ‖((torusBlockAverageMap L N V c : unitary A) : A) - 1‖ ≤
      π / 2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) + L * a := by
  have hL : 0 < L := NeZero.pos L
  have hY := norm_blockAverageGenerator_le_of_loop (e := fun μ ↦ Pi.single μ (1 : ZMod (L * N)))
    (U := V) hL (torusBlockCenter L N c.site) c.dir
    (fun t ht ↦ norm_pathHolonomy_blockLoopWord_sub_one_le_of_near hδ _ hRM hp c.dir ht)
  have hS := norm_pathHolonomy_sub_one_le hlink
  rw [List.length_replicate] at hS
  rw [torusBlockAverageMap, blockAverage]
  have h3 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le
    (selfAdjoint.expUnitary ⟨_, blockAverageGenerator_mem_selfAdjoint (Pi.single · 1) L V
      (torusBlockCenter L N c.site) c.dir⟩)
    (pathHolonomy (Pi.single · 1) V (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)))
    1
  rw [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h3
  refine h3.trans (add_le_add ?_ hS)
  exact (Unitary.norm_expUnitary_sub_one_le _).trans hY

end LatticeGauge
