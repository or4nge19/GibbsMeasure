/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowFrame
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.DiagonalExp
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.Frobenius
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# A background whose links do not commute, at the hypotheses of the frame statements

Said first: this file is a WITNESS, not a statement of the print. It shows that the hypotheses of
`norm_stepBlockSumAverage_sub_baseFrame_le_of_near` (CMP 98 (139) in the frame of one coarse link,
extract D.md:263) and of `Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_frame`
(CMP 98 (143) at a row of a layer, extract D.md:287–299) hold at a background whose two link
variables `g`, `h` do not commute, so that every plaquette carries the curvature
`g h g⁻¹ h⁻¹ ≠ 1`, at the colour algebra of the complex `2 × 2` matrices with the `L²` operator norm
(`Matrix.instCStarAlgebra`), and it applies both statements there. It does NOT show: a nonzero
remainder of the one-step average (the average is not computed at this background); a depth above
one (the tower has one step); a background that violates the loop hypothesis `TowerLoopsNear` or
the global plaquette hypothesis (every plaquette of this background is small); a layered
background (one scale, `ℓ = L`).

* `exists_unitary_fin_two_mul_ne`: for every `r > 0` there are `g`, `h` in `U(2)` within `r` of `1`
  with `g h ≠ h g` (`g = diag (e^{it}, e^{-it})`, `h = R g R⁻¹` with `R` the rotation of entries
  `3/5`, `4/5`; the entry `(0, 1)` of `g h - h g` is `(12/25) (2 i sin t)²`);
* `plaquetteHolonomy_dir_eq_one_iff`, `norm_plaquetteHolonomy_dir_sub_one_le`: a field constant
  in each direction, `V(x, μ) = f μ`, has the plaquette `f μ f ν (f μ)⁻¹ (f ν)⁻¹`, which is `1`
  exactly when `f μ` and `f ν` commute, and which is within `2 ‖f μ - 1‖ ‖f ν - 1‖` of `1`;
* `exists_noncommuting_stepBlockSumAverage_frame`: the frame statement of (139) applied at such a
  background on `(ℤ/26)²`, `L = 2`;
* `exists_noncommuting_towerBlockSumAverageNormalized_layer_frame`: the statement (143) at a row
  of a layer applied at such a background on `(ℤ/30)²`, `L = 2`, one step.
-/

@[expose] public section

open Complex Finset Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Said first: a fact about `U(2)` for the witnesses below, not a statement of the print.

**Two unitaries near `1` that do not commute**: for every `r > 0` there are `g`, `h` in the
unitary group of the complex `2 × 2` matrices (the `L²` operator norm) with `‖g - 1‖ ≤ r`,
`‖h - 1‖ ≤ r` and `g h ≠ h g`. -/
theorem exists_unitary_fin_two_mul_ne {r : ℝ} (hr : 0 < r) :
    ∃ g h : unitary (Matrix (Fin 2) (Fin 2) ℂ), ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r ∧
      ‖(h : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r ∧ g * h ≠ h * g := by
  set t : ℝ := min 1 (r / 2) with ht
  have ht0 : 0 < t := lt_min one_pos (half_pos hr)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htr : 2 * t ≤ r := by
    have := min_le_right 1 (r / 2)
    linarith
  set w : Fin 2 → ℝ := ![t, -t] with hw
  set D : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun k ↦ (w k : ℂ) with hD
  have hDsa : D ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose, hD, diagonal_conjTranspose]
    congr 1
    funext k
    simp
  set X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := ⟨D, hDsa⟩ with hX
  -- the generator has norm at most `2 t`
  have hXn : ‖X‖ ≤ 2 * t := by
    have h1 := sq_l2_opNorm_le_re_trace_star_mul_self D
    rw [re_trace_star_mul_self_eq_sum] at h1
    have h2 : ∑ j, ∑ i, ‖D i j‖ ^ 2 = 2 * t ^ 2 := by
      simp [hD, hw, Fin.sum_univ_two, diagonal_apply]
      ring
    rw [h2] at h1
    have h3 : ‖X‖ = ‖D‖ := rfl
    rw [h3]
    nlinarith [norm_nonneg D, sq_nonneg t]
  set g : unitary (Matrix (Fin 2) (Fin 2) ℂ) := selfAdjoint.expUnitary X with hg
  set d : Fin 2 → ℂ := fun k ↦ Complex.exp (I * (w k : ℂ)) with hd
  have hgd : (g : Matrix (Fin 2) (Fin 2) ℂ) = diagonal d := by
    rw [hg, selfAdjoint.expUnitary_coe]
    exact exp_I_smul_diagonal_ofReal w
  have hg1 : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r :=
    (Unitary.norm_expUnitary_sub_one_le X).trans (hXn.trans htr)
  -- the rotation with entries `3/5`, `4/5`
  set R : Matrix (Fin 2) (Fin 2) ℂ := !![3 / 5, -(4 / 5); 4 / 5, 3 / 5] with hRdef
  have hRu : R ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine (Matrix.mem_unitaryGroup_iff).2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hRdef, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat, map_div₀, map_neg] <;> norm_num
  set ρR : unitary (Matrix (Fin 2) (Fin 2) ℂ) := ⟨R, hRu⟩ with hρR
  set h : unitary (Matrix (Fin 2) (Fin 2) ℂ) := ρR * g * star ρR with hh
  have hhc : (h : Matrix (Fin 2) (Fin 2) ℂ) = R * (g : Matrix (Fin 2) (Fin 2) ℂ) * star R := rfl
  have hh1 : ‖(h : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r := by
    have e1 : (h : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        R * ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) * star R := by
      rw [hhc, mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem hRu]
    have e2 : ‖R * ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) * star R‖ =
        ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ :=
      (CStarRing.norm_mul_coe_unitary (R * ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1)) (star ρR)).trans
        (CStarRing.norm_coe_unitary_mul ρR _)
    rw [e1, e2]
    exact hg1
  refine ⟨g, h, hg1, hh1, fun hc ↦ ?_⟩
  -- the entry `(0, 1)` of `g h - h g`
  have h01 := congrArg (fun u : unitary (Matrix (Fin 2) (Fin 2) ℂ) ↦
    (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1) hc
  simp only [Submonoid.coe_mul] at h01
  rw [hhc, hgd, diagonal_mul, mul_diagonal] at h01
  have hH : (R * diagonal d * star R) 0 1 = 12 / 25 * (d 0 - d 1) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, mul_diagonal, mul_diagonal]
    simp [hRdef, Matrix.star_apply]
    ring
  rw [hH] at h01
  have hsq : (d 0 - d 1) ^ 2 = 0 := by linear_combination (25 / 12 : ℂ) * h01
  have hd01 : d 0 = d 1 := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
  have e0 : (d 0).im = Real.sin t := by
    change (Complex.exp (I * ((t : ℝ) : ℂ))).im = Real.sin t
    rw [mul_comm]
    exact exp_ofReal_mul_I_im t
  have e1 : (d 1).im = Real.sin (-t) := by
    change (Complex.exp (I * ((-t : ℝ) : ℂ))).im = Real.sin (-t)
    rw [mul_comm]
    exact exp_ofReal_mul_I_im (-t)
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])
  have him := congrArg Complex.im hd01
  rw [e0, e1, Real.sin_neg] at him
  linarith

/-- Said first: a fact of the square lattice with two directions, for the witnesses below. A
plaquette of `(X, Fin 2)` spans the directions `0` then `1`. -/
theorem LatticePlaquette.dir1_eq_zero_and_dir2_eq_one {X : Type*}
    (p : LatticePlaquette X (Fin 2)) : p.dir1 = 0 ∧ p.dir2 = 1 := by
  have h := p.dir1_lt_dir2
  have h2 := p.dir2.isLt
  rw [Fin.lt_def] at h
  refine ⟨Fin.ext ?_, Fin.ext ?_⟩
  · change (p.dir1 : ℕ) = 0
    omega
  · change (p.dir2 : ℕ) = 1
    omega

section Field

variable {ι X : Type*} [LinearOrder ι] [Add X]

/-- Said first: a fact of the backgrounds constant in each direction, for the witnesses below.

**The plaquette of a field constant in each direction is a group commutator**: for `V(x, μ) = f μ`
the plaquette spanned by `μ < ν` is `f μ f ν (f μ)⁻¹ (f ν)⁻¹`, which is `1` exactly when `f μ` and
`f ν` commute. -/
theorem plaquetteHolonomy_dir_eq_one_iff {G : Type*} [Group G] (e : ι → X) (f : ι → G)
    (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (fun l : LatticeLink X ι ↦ f l.dir) p = 1 ↔
      f p.dir1 * f p.dir2 = f p.dir2 * f p.dir1 := by
  change f p.dir1 * f p.dir2 * (f p.dir1)⁻¹ * (f p.dir2)⁻¹ = 1 ↔ _
  rw [← commutatorElement_def, commutatorElement_eq_one_iff_mul_comm]

variable {A : Type*} [CStarAlgebra A]

/-- Said first: a fact of the backgrounds constant in each direction, for the witnesses below.

**The curvature of a field constant in each direction is quadratic in its links**: for
`V(x, μ) = f μ` with unitary values, `‖f μ f ν (f μ)⁻¹ (f ν)⁻¹ - 1‖ = ‖f μ f ν - f ν f μ‖ ≤
2 ‖f μ - 1‖ ‖f ν - 1‖` at the plaquette spanned by `μ < ν`. -/
theorem norm_plaquetteHolonomy_dir_sub_one_le (e : ι → X) (f : ι → unitary A)
    (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (fun l : LatticeLink X ι ↦ f l.dir) p : unitary A) : A) - 1‖ ≤
      2 * ‖((f p.dir1 : unitary A) : A) - 1‖ * ‖((f p.dir2 : unitary A) : A) - 1‖ := by
  set u := f p.dir1 with hu
  set v := f p.dir2 with hv
  have hhol : ((plaquetteHolonomy e (fun l : LatticeLink X ι ↦ f l.dir) p : unitary A) : A) =
      ((u * v * (star u * star v) : unitary A) : A) := by
    change ((u * v * u⁻¹ * v⁻¹ : unitary A) : A) = _
    rw [← Unitary.star_eq_inv, ← Unitary.star_eq_inv, mul_assoc (u * v)]
  have huu : (u : A) * star (u : A) = 1 := Unitary.mul_star_self_of_mem u.2
  have key : ((u * v * (star u * star v) : unitary A) : A) - 1 =
      ((u : A) * v - v * u) * ((star u * star v : unitary A) : A) := by
    change (u : A) * v * (star (u : A) * star (v : A)) - 1 =
      ((u : A) * v - v * u) * (star (u : A) * star (v : A))
    have hvv : (v : A) * star (v : A) = 1 := Unitary.mul_star_self_of_mem v.2
    calc (u : A) * v * (star (u : A) * star (v : A)) - 1
        = (u : A) * v * (star (u : A) * star (v : A)) -
            v * ((u : A) * star (u : A)) * star (v : A) := by rw [huu, mul_one, hvv]
      _ = ((u : A) * v - v * u) * (star (u : A) * star (v : A)) := by noncomm_ring
  rw [hhol, key, CStarRing.norm_mul_coe_unitary]
  have hc : (u : A) * v - v * u =
      ((u : A) - 1) * ((v : A) - 1) - ((v : A) - 1) * ((u : A) - 1) := by noncomm_ring
  rw [hc]
  calc ‖((u : A) - 1) * ((v : A) - 1) - ((v : A) - 1) * ((u : A) - 1)‖
      ≤ ‖((u : A) - 1) * ((v : A) - 1)‖ + ‖((v : A) - 1) * ((u : A) - 1)‖ := norm_sub_le _ _
    _ ≤ ‖(u : A) - 1‖ * ‖(v : A) - 1‖ + ‖(v : A) - 1‖ * ‖(u : A) - 1‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖(u : A) - 1‖ * ‖(v : A) - 1‖ := by ring

end Field

/-- Said first: a WITNESS for the hypotheses of `norm_stepBlockSumAverage_sub_baseFrame_le_of_near`
(CMP 98 (139) in the frame of one coarse link, extract D.md:263), applied there; it does NOT show
a nonzero remainder (the average at this background is not computed).

**The frame statement of (139) at a background whose links do not commute**: at the colour algebra
of the complex `2 × 2` matrices, on `(ℤ/26)²` with `L = 2`, there are `g h ≠ h g` such that the
field `V(x, μ) = (g, h)_μ` has every plaquette `≠ 1`, satisfies the hypotheses of the frame
statement at `δ = stepCompareRadius / 2`, and so obeys its conclusion at every coarse link `c` and
every Hermitian field `B`. -/
theorem exists_noncommuting_stepBlockSumAverage_frame :
    ∃ g h : unitary (Matrix (Fin 2) (Fin 2) ℂ), g * h ≠ h * g ∧
      (∀ p : LatticePlaquette (Fin 2 → ZMod (2 * 13)) (Fin 2),
        plaquetteHolonomy (Pi.single · 1)
          (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir) p ≠ 1) ∧
      ∀ (c : LatticeLink (Fin 2 → ZMod 13) (Fin 2))
        (B : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
        ‖(stepBlockSumAverage contourFamily
              (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir) B c :
                Matrix (Fin 2) (Fin 2) ℂ) -
            unitaryConj (baseFrame
              (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir)
              (torusBlockCenter 2 13 c.site) (torusBlockCenter 2 13 c.site))⁻¹
              (stepBlockSumAverage contourFamily
                (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
                  unitary (Matrix (Fin 2) (Fin 2) ℂ))
                (frameConjInv (fun x ↦ (baseFrame
                  (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦ ![g, h] l.dir)
                  (torusBlockCenter 2 13 c.site) x)⁻¹) B) c)‖ ≤
          stepBlockSumConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 *
              (1 + ((2 * (Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ)) *
            (stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 / 2) *
          blockPairSum (torusBlockIndex 2 13) (fun l ↦ ‖B l‖) c := by
  set ρ := stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hρ
  have hρ0 : 0 < ρ := stepCompareRadius_pos (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  set r : ℝ := min 1 (ρ / 4) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrρ : r ≤ ρ / 4 := min_le_right _ _
  obtain ⟨g, h, hg, hh, hgh⟩ := exists_unitary_fin_two_mul_ne hr0
  have hf : ∀ k : Fin 2,
      ‖((![g, h] k : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r := by
    intro k
    fin_cases k
    · exact hg
    · exact hh
  refine ⟨g, h, hgh, fun p hp ↦ ?_, fun c B ↦ ?_⟩
  · have hc := (plaquetteHolonomy_dir_eq_one_iff _ ![g, h] p).1 hp
    obtain ⟨h1, h2⟩ := LatticePlaquette.dir1_eq_zero_and_dir2_eq_one p
    rw [h1, h2] at hc
    exact hgh hc
  · refine norm_stepBlockSumAverage_sub_baseFrame_le_of_near (by norm_num [Fintype.card_fin])
      (by positivity) (by linarith) c (fun p _ ↦ ?_) B
    refine (norm_plaquetteHolonomy_dir_sub_one_le _ ![g, h] p).trans ?_
    have e1 := hf p.dir1
    have e2 := hf p.dir2
    have e3 : 2 * ‖((![g, h] p.dir1 : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ *
        ‖((![g, h] p.dir2 : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          2 * r * r :=
      mul_le_mul (mul_le_mul_of_nonneg_left e1 zero_le_two) e2 (norm_nonneg _)
        (mul_nonneg zero_le_two hr0.le)
    refine e3.trans ?_
    nlinarith

/-- Said first: a WITNESS for the hypotheses of
`Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_frame` (CMP 98 (143) at a row of a
layer, extract D.md:287–299), applied there; it does NOT show a nonzero remainder, a depth above
one (one step, `K = 1`), a layered background (one scale `ℓ = L`), or a violation of
`TowerLoopsNear`.

**The statement (143) at a row of a layer, at a background whose links do not commute**: at the
colour algebra of the complex `2 × 2` matrices, on `(ℤ/30)²` with `L = 2`, `N = 15`, `K = k = 1`,
`Ω = univ` (layer `1`, scale `2`), there are `ε₀ > 0` and `E` with the smallness conditions of the
statement and `g h ≠ h g` such that the field `U(x, μ) = (g, h)_μ` has every plaquette `≠ 1`,
satisfies the plaquette hypothesis on the ball, and so obeys the conclusion at every link `c` of
level `0` (with `c' = c`, `σ = 0`, `s = 3`) and every Hermitian field `Y`. -/
theorem exists_noncommuting_towerBlockSumAverageNormalized_layer_frame :
    ∃ ε₀ E : ℝ, 0 < ε₀ ∧
      432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2 * ε₀ ≤ 1 / 3 ∧
      2 * ε₀ < stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 ∧
      2 * stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 * ε₀ ≤ E ∧
      8 * Fintype.card (Fin 2) * E ≤ ((2 : ℕ) : ℝ) ^ 4 ∧
      ∃ g h : unitary (Matrix (Fin 2) (Fin 2) ℂ), g * h ≠ h * g ∧
        (∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2),
          plaquetteHolonomy (Pi.single · 1)
            (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) ↦ ![g, h] l.dir) p ≠
              1) ∧
        ∀ (c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2))
          (Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 1),
          ‖(towerBlockSumAverageNormalized contourFamily
              (fun l : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) ↦ ![g, h] l.dir) 0 Y
                c : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
            (((2 : ℕ) : ℝ) ^ ((Fintype.card (Fin 2) + 1) * (1 - 0)))⁻¹ *
                Multiscale.blockLineSum 2 (1 - 0) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
                  (towerCorner 2 15 1 0 c.site) +
              E * (((2 : ℕ) : ℝ) ^ (1 - 0) /
                  Multiscale.layerScale 2 1 (fun _ ↦ Finset.univ)
                    (towerCorner 2 15 1 0 c.site)) ^ 2 *
                ((((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (1 - 0)))⁻¹ *
                  blockPairSum (towerIndex 2 15 1 0) (fun l ↦ ‖Y l‖) c) := by
  set κ : ℝ := 432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2
    with hκ
  have hκ0 : 0 < κ := by positivity
  set ρ := stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hρ
  have hρ0 : 0 < ρ := stepCompareRadius_pos (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  set C := stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hCdef
  have hC0 : 0 ≤ C := stepMajorantConst_nonneg (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  set ε₀ : ℝ := min (min (1 / (3 * κ)) (ρ / 4)) (1 / (2 * C + 1)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hε₁ : ε₀ ≤ 1 / (3 * κ) := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ ρ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₃ : ε₀ * (2 * C + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1 : κ * ε₀ ≤ 1 / 3 := by
    calc κ * ε₀ ≤ κ * (1 / (3 * κ)) := mul_le_mul_of_nonneg_left hε₁ hκ0.le
      _ = 1 / 3 := by field_simp
  have h2 : 2 * ε₀ < ρ := by linarith
  have h4 : 8 * (Fintype.card (Fin 2) : ℝ) * (2 * C * ε₀) ≤ ((2 : ℕ) : ℝ) ^ 4 := by
    rw [Fintype.card_fin]
    push_cast
    nlinarith
  set r : ℝ := min 1 (ε₀ / 8) with hr
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrε : r ≤ ε₀ / 8 := min_le_right _ _
  obtain ⟨g, h, hg, hh, hgh⟩ := exists_unitary_fin_two_mul_ne hr0
  have hf : ∀ k : Fin 2,
      ‖((![g, h] k : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ r := by
    intro k
    fin_cases k
    · exact hg
    · exact hh
  set Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 15 1)) := fun _ ↦ Finset.univ with hΩ
  have hlayer : ∀ z : Fin 2 → ZMod (towerSize 2 15 1), Multiscale.layer 1 Ω z = 1 :=
    fun z ↦ Nat.findGreatest_eq (Finset.mem_univ z)
  refine ⟨ε₀, 2 * C * ε₀, hε₀0, h1, h2, le_rfl, h4, g, h, hgh, fun p hp ↦ ?_, fun c Y ↦ ?_⟩
  · have hc := (plaquetteHolonomy_dir_eq_one_iff _ ![g, h] p).1 hp
    obtain ⟨e1, e2⟩ := LatticePlaquette.dir1_eq_zero_and_dir2_eq_one p
    rw [e1, e2] at hc
    exact hgh hc
  · have hji : 1 - Multiscale.layer 1 Ω (towerCorner 2 15 1 0 c.site) ≤ 0 := by
      rw [hlayer]
    have hscale : Multiscale.layerScale 2 1 Ω (towerCorner 2 15 1 0 c.site) = 2 := by
      rw [Multiscale.layerScale, hlayer, pow_one]
      norm_num
    refine Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_frame (L := 2) le_rfl
      (N := 15) (K := 1) (by norm_num [Fintype.card_fin]) (k := 1) le_rfl
      Ω _ hε₀0.le h1 h2 (σ := 0) (s := 3) (by norm_num [Fintype.card_fin])
      le_rfl h4 (i := 0) (Nat.zero_le 1) c hji (fun p _ ↦ ?_) c
      (by rw [torusDist_self]; norm_num) Y
    rw [hscale]
    refine (norm_plaquetteHolonomy_dir_sub_one_le _ ![g, h] p).trans ?_
    have e1 := hf p.dir1
    have e2 := hf p.dir2
    have e3 : 2 * ‖((![g, h] p.dir1 : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ *
        ‖((![g, h] p.dir2 : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          2 * r * r :=
      mul_le_mul (mul_le_mul_of_nonneg_left e1 zero_le_two) e2 (norm_nonneg _)
        (mul_nonneg zero_le_two hr0.le)
    refine e3.trans ?_
    have : r * r ≤ r := by nlinarith
    norm_num
    nlinarith

end LatticeGauge
