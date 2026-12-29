/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLogBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartOfChart
public import GibbsMeasure.Model.LatticeGauge.BackgroundField
public import GibbsMeasure.Model.LatticeGauge.AxialGauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A non-abelian witness of the `SU(n)` membership of the levels of the formula CMP 98 (106)

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

**What the datum makes non-trivial and what not, said first.** The background is `W₀ = 1`, so
the transports by the background are `1` and the conjugations of CMP 98 (107) are TRIVIAL at this
datum; the mean (105) is not shown to be non-zero; the field is site-independent (on every level
the rotation `R(t)` on the links of the direction `0` and the phase `D(t)` on those of the
direction `1`); the transport is the axial transport on `SU(2)`-valued fields, NOT the averaged
contour variable CMP 109 (0.11). Shown: every hypothesis of
`mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le` at the displayed datum, its
conclusion, that two relative contour variables of every block (at the offsets `−e₀`, `−e₁`, the
values `R(t)⁻¹`, `D(t)⁻¹`) do NOT commute, and that the level `1` is not `1` at some site.

The datum: `n = 2`, two directions, blocks of side `L = 2` (offsets `{−1, 0}²`), the axial word
`[0, 1]`, `R(t) = [[cos t, −sin t], [sin t, cos t]]`,
`D(t) = diag(cos t + i sin t, cos t − i sin t)`,
`0 < t < 1/2` below the carrier's radii of the local logarithm, `λₘ = 4t`.

* Lemmas: `pathHolonomy_dir_eq_prod`, `norm_coe_list_prod_sub_one_le`,
  `norm_sub_one_le_of_add_star_eq`, `rotation_mem_specialUnitaryGroup`,
  `phase_mem_specialUnitaryGroup`, `norm_rotation_sub_one_le`, `norm_phase_sub_one_le`,
  `rotation_mul_phase_ne`, `pathHolonomy_axialWord_torusBlockOffset_torusBlockCenter`,
  `length_axialWord_torusBlockOffset_two_le`, `norm_coe_pathHolonomy_dir_sub_one_le`,
  `pathHolonomy_dir_axialWord_neg_single`.
* The witness: `mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le_witness`.
-/

@[expose] public section

open NormedSpace
open Complex (I)
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-! ### Lemmas -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the transports (home: `Path`). **The transport of a site-independent field along a
word is the ordered product of its step values**: for `U = E ∘ dir`, the transport along `w` is
`∏ₛ (E s.1)^{±1}`, the sign that of the step. -/
theorem pathHolonomy_dir_eq_prod {X G ι : Type*} [AddGroup X] [Group G] (e : ι → X) (E : ι → G)
    (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (fun l ↦ E l.dir) x w =
      (w.map fun s ↦ if s.2 then E s.1 else (E s.1)⁻¹).prod := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomy_cons, ih, List.map_cons, List.prod_cons]
    obtain ⟨μ, _ | _⟩ := s <;> rfl

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the matrix algebra (`L²` operator norm). **An ordered product in `SU(n)` of factors
within `ε` of `1` is within `length · ε` of `1`**. -/
theorem norm_coe_list_prod_sub_one_le (l : List (Matrix.specialUnitaryGroup n ℂ)) {ε : ℝ}
    (h : ∀ g ∈ l, ‖(g : Matrix n n ℂ) - 1‖ ≤ ε) :
    ‖((l.prod : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ l.length * ε := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, Submonoid.coe_mul, List.length_cons, Nat.cast_succ]
    have hg : (g : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ) :=
      Matrix.specialUnitaryGroup_le_unitaryGroup g.2
    have e : (g : Matrix n n ℂ) * (l.prod : Matrix n n ℂ) - 1 =
        (g : Matrix n n ℂ) * ((l.prod : Matrix n n ℂ) - 1) + ((g : Matrix n n ℂ) - 1) := by
      noncomm_ring
    rw [e]
    calc _ ≤ ‖(g : Matrix n n ℂ) * ((l.prod : Matrix n n ℂ) - 1)‖ + ‖(g : Matrix n n ℂ) - 1‖ :=
          norm_add_le _ _
      _ = ‖(l.prod : Matrix n n ℂ) - 1‖ + ‖(g : Matrix n n ℂ) - 1‖ := by
          rw [CStarRing.norm_mem_unitary_mul _ hg]
      _ ≤ l.length * ε + ε :=
          add_le_add (ih fun g' hg' ↦ h g' (by simp [hg'])) (h g (by simp))
      _ = (l.length + 1) * ε := by ring

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the matrix algebra (`L²` operator norm). **A unitary with `u + u⋆ = 2 cos t` is within
`t` of `1`**: `(u − 1)⋆(u − 1) = 2 − 2 cos t ≤ t²` and the C⋆ identity. -/
theorem norm_sub_one_le_of_add_star_eq [Nonempty n] {u : Matrix n n ℂ}
    (hu : u ∈ unitary (Matrix n n ℂ)) {t : ℝ} (ht : 0 ≤ t)
    (h : u + star u = ((2 * Real.cos t : ℝ) : ℂ) • (1 : Matrix n n ℂ)) : ‖u - 1‖ ≤ t := by
  have hsu : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  have he : star (u - 1) * (u - 1) = ((2 - 2 * Real.cos t : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [star_sub, star_one]
    have e1 : (star u - 1) * (u - 1) = 2 - (u + star u) := by
      calc (star u - 1) * (u - 1) = star u * u - star u - u + 1 := by noncomm_ring
        _ = 2 - (u + star u) := by rw [hsu, ← one_add_one_eq_two]; abel
    rw [e1, h, Complex.ofReal_sub, Complex.ofReal_ofNat, sub_smul, two_smul, one_add_one_eq_two]
  have hc : (0 : ℝ) ≤ 2 - 2 * Real.cos t := by linarith [Real.cos_le_one t]
  have hn : ‖u - 1‖ * ‖u - 1‖ = 2 - 2 * Real.cos t := by
    rw [← CStarRing.norm_star_mul_self, he, norm_smul, CStarRing.norm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := t)
  by_contra hlt
  have h2 := mul_self_lt_mul_self ht (lt_of_not_ge hlt)
  nlinarith

/-! ### The two matrices of the datum -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum. **The rotation `[[cos t, −sin t], [sin t, cos t]]` lies in `SU(2)`**. -/
theorem rotation_mem_specialUnitaryGroup (t : ℝ) :
    !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_fin_two_of]
  refine ⟨?_, by linear_combination h⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    first | ring1 | linear_combination h

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum. **The phase `diag(cos t + i sin t, cos t − i sin t)` lies in `SU(2)`**. -/
theorem phase_mem_specialUnitaryGroup (t : ℝ) :
    !![(Real.cos t : ℂ) + (Real.sin t : ℂ) * I, 0; 0, (Real.cos t : ℂ) - (Real.sin t : ℂ) * I] ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h : (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq t
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, Matrix.det_fin_two_of]
  refine ⟨?_, by linear_combination h - (Real.sin t : ℂ) ^ 2 * Complex.I_sq⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
    first | ring1 | linear_combination h - (Real.sin t : ℂ) ^ 2 * Complex.I_sq

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum. **The rotation is within `t` of `1`** (`R + R⋆ = 2 cos t`). -/
theorem norm_rotation_sub_one_le {t : ℝ} (ht : 0 ≤ t) :
    ‖!![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)] - 1‖ ≤ t := by
  refine norm_sub_one_le_of_add_star_eq
    (Matrix.specialUnitaryGroup_le_unitaryGroup (rotation_mem_specialUnitaryGroup t)) ht ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring1

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum. **The phase is within `t` of `1`** (`D + D⋆ = 2 cos t`). -/
theorem norm_phase_sub_one_le {t : ℝ} (ht : 0 ≤ t) :
    ‖!![(Real.cos t : ℂ) + (Real.sin t : ℂ) * I, 0; 0, (Real.cos t : ℂ) - (Real.sin t : ℂ) * I] -
      1‖ ≤ t := by
  refine norm_sub_one_le_of_add_star_eq
    (Matrix.specialUnitaryGroup_le_unitaryGroup (phase_mem_specialUnitaryGroup t)) ht ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring1

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum. **The rotation and the phase do not commute** for `0 < t < π`: the entries
`(0, 1)` of the two products are `−sin t cos t ± i sin² t`. -/
theorem rotation_mul_phase_ne {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)] *
        !![(Real.cos t : ℂ) + (Real.sin t : ℂ) * I, 0; 0, (Real.cos t : ℂ) - (Real.sin t : ℂ) * I] ≠
      !![(Real.cos t : ℂ) + (Real.sin t : ℂ) * I, 0; 0, (Real.cos t : ℂ) - (Real.sin t : ℂ) * I] *
        !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)] := by
  intro h
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have h01 := congrArg Complex.im (congrFun (congrFun h 0) 1)
  simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin] at h01
  nlinarith [hs]

/-! ### The axial transport on `SU(2)` fields at blocks of side `2` -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the transports. **The axial transport from the centre of a block to that centre is
`1`** (the offset of a centre is `0`). -/
theorem pathHolonomy_axialWord_torusBlockOffset_torusBlockCenter {ι G : Type*} [Fintype ι]
    [DecidableEq ι] [Group G] {L M : ℕ} [NeZero L] [NeZero M] (o : List ι)
    (V : LatticeLink (ι → ZMod (L * M)) ι → G) (z : ι → ZMod M) :
    pathHolonomy (Pi.single · 1) V
        (torusBlockCenter L M (torusBlockIndex L M (torusBlockCenter L M z)))
        (axialWord o (torusBlockOffset L M (torusBlockCenter L M z))) = 1 := by
  rw [torusBlockOffset_torusBlockCenter, axialWord_zero, pathHolonomy_nil]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the transports. **At blocks of side `2` in two directions the axial word of an offset
has at most two steps** (the offsets lie in `{−1, 0}²`). -/
theorem length_axialWord_torusBlockOffset_two_le {M : ℕ} [NeZero M] (x : Fin 2 → ZMod (2 * M)) :
    (axialWord [0, 1] (torusBlockOffset 2 M x)).length ≤ 2 := by
  have h0 := torusBlockOffset_mem_box (L := 2) (N := M) x 0
  have h1 := torusBlockOffset_mem_box (L := 2) (N := M) x 1
  have a0 : (torusBlockOffset 2 M x 0).natAbs ≤ 1 := by
    rcases (show torusBlockOffset 2 M x 0 = -1 ∨ torusBlockOffset 2 M x 0 = 0 by omega) with
      h | h <;> rw [h] <;> norm_num
  have a1 : (torusBlockOffset 2 M x 1).natAbs ≤ 1 := by
    rcases (show torusBlockOffset 2 M x 1 = -1 ∨ torusBlockOffset 2 M x 1 = 0 by omega) with
      h | h <;> rw [h] <;> norm_num
  rw [length_axialWord]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum. **The axial transport of a site-independent `SU(2)` field with values
within `t` of `1` is within `2t` of `1`** at blocks of side `2`. -/
theorem norm_coe_pathHolonomy_dir_sub_one_le {M : ℕ} [NeZero M]
    (A₀ A₁ : Matrix.specialUnitaryGroup (Fin 2) ℂ) {t : ℝ}
    (h₀ : ‖(A₀ : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ t)
    (h₁ : ‖(A₁ : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ t)
    (ht : 0 ≤ t) (x : Fin 2 → ZMod (2 * M)) :
    ‖((pathHolonomy (Pi.single · 1)
        (fun l : LatticeLink (Fin 2 → ZMod (2 * M)) (Fin 2) ↦ if l.dir = 0 then A₀ else A₁)
        (torusBlockCenter 2 M (torusBlockIndex 2 M x))
        (axialWord [0, 1] (torusBlockOffset 2 M x)) : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * t := by
  have hinv : ∀ A : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ‖((A⁻¹ : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ =
        ‖(A : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := fun A ↦ by
    change ‖star (A : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ = _
    have e : star (A : Matrix (Fin 2) (Fin 2) ℂ) - 1 =
        star ((A : Matrix (Fin 2) (Fin 2) ℂ) - 1) := by
      rw [star_sub, star_one]
    rw [e, norm_star]
  rw [pathHolonomy_dir_eq_prod (X := Fin 2 → ZMod (2 * M)) (Pi.single · 1)
    (fun μ : Fin 2 ↦ if μ = 0 then A₀ else A₁)]
  refine (norm_coe_list_prod_sub_one_le _ (ε := t) ?_).trans ?_
  · intro g hg
    rw [List.mem_map] at hg
    obtain ⟨⟨μ, b⟩, -, rfl⟩ := hg
    fin_cases μ <;> cases b <;> simp [hinv, h₀, h₁]
  · rw [List.length_map]
    have hl : ((axialWord [0, 1] (torusBlockOffset 2 M x)).length : ℝ) ≤ 2 := by
      exact_mod_cast length_axialWord_torusBlockOffset_two_le x
    exact mul_le_mul_of_nonneg_right hl ht

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
A lemma of the datum. **The axial transport to the site `−e_μ` of a block** is `(A_μ)⁻¹`, for the
site-independent field `A₀` on the direction `0` and `A₁` on the direction `1`. -/
theorem pathHolonomy_dir_axialWord_neg_single {G : Type*} [Group G] {M : ℕ} [NeZero M]
    (A₀ A₁ : G) (z : Fin 2 → ZMod M) (μ : Fin 2) :
    pathHolonomy (Pi.single · 1)
        (fun l : LatticeLink (Fin 2 → ZMod (2 * M)) (Fin 2) ↦ if l.dir = 0 then A₀ else A₁)
        (torusBlockCenter 2 M (torusBlockIndex 2 M
          (torusBlockCenter 2 M z + fun ν ↦ ((Pi.single μ (-1) : Fin 2 → ℤ) ν : ZMod (2 * M)))))
        (axialWord [0, 1] (torusBlockOffset 2 M
          (torusBlockCenter 2 M z + fun ν ↦ ((Pi.single μ (-1) : Fin 2 → ℤ) ν : ZMod (2 * M))))) =
      (if μ = 0 then A₀ else A₁)⁻¹ := by
  obtain ⟨hidx, hoff⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := 2) (N := M) z
    (m := Pi.single μ (-1)) (fun ν ↦ by by_cases h : ν = μ <;> simp [h])
  rw [hidx, hoff, pathHolonomy_dir_eq_prod (X := Fin 2 → ZMod (2 * M)) (Pi.single · 1)
    (fun ν : Fin 2 ↦ if ν = 0 then A₀ else A₁)]
  fin_cases μ <;> simp [axialWord, Pi.single_apply]

/-! ### The witness -/

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
What the datum makes non-trivial and what not, said first: `W₀ = 1`, so the transports by the
background are `1` and the conjugations of CMP 98 (107) are TRIVIAL here; the mean (105) is not
shown to be non-zero; the field is site-independent; the transport is the axial transport on
`SU(2)`-valued fields, NOT the averaged contour variable CMP 109 (0.11). A WITNESS (form (i)) of
`mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le`, which has no existential
constant: the radius `δ` of the local logarithm (`exists_localLog_exp_eq_of_norm_lt`) and the
radius `δ₁` of `exists_exp_localLog_eq_of_norm_sub_one_lt` are the carrier's, named by choice. For
every `0 < t < 1/2` with `2t < δ₁` and `4t < δ`, every `N ≠ 0` and every depth `K ≥ 1`, at the
NON-ABELIAN datum `n = 2`, `G = SU(2)`, `φ = Unitary.toUnits ∘ toUnitary`, blocks of side `2`,
the axial transport along `[0, 1]`, `W₀ = 1`, `W` = the rotation `R(t)` on the links of the
direction `0` and the phase `D(t)` on those of the direction `1`, `λₘ = 4t`: every hypothesis of
the theorem holds, as a conjunct and in the theorem's order (`0 < δ` and the radius property of
`δ` first); the conclusion holds; the relative contour variables at the sites `−e₀`, `−e₁` of
every block, `R(t)⁻¹` and `D(t)⁻¹`, do NOT commute; the level `1` is NOT `1` at some site. -/
theorem mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le_witness :
    let δ : ℝ :=
      Classical.choose (exists_localLog_exp_eq_of_norm_lt (A := Matrix (Fin 2) (Fin 2) ℂ))
    let δ₁ : ℝ :=
      Classical.choose (exists_exp_localLog_eq_of_norm_sub_one_lt (Matrix (Fin 2) (Fin 2) ℂ))
    0 < δ ∧ (∀ y : Matrix (Fin 2) (Fin 2) ℂ, ‖y‖ < δ →
        localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ) (NormedSpace.exp y) = y) ∧ 0 < δ₁ ∧
    ∀ t : ℝ, 0 < t → t < 1 / 2 → 2 * t < δ₁ → 4 * t < δ → ∀ (N : ℕ) [NeZero N] (K : ℕ), 1 ≤ K →
      let R : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        ⟨!![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)],
          rotation_mem_specialUnitaryGroup t⟩
      let D : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        ⟨!![(Real.cos t : ℂ) + (Real.sin t : ℂ) * I, 0;
            0, (Real.cos t : ℂ) - (Real.sin t : ℂ) * I], phase_mem_specialUnitaryGroup t⟩
      let φ : Matrix.specialUnitaryGroup (Fin 2) ℂ →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
        Unitary.toUnits.comp Matrix.specialUnitaryGroup.toUnitary
      let T : (M : ℕ) →
          (LatticeLink (Fin 2 → ZMod (2 * M)) (Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ) →
          (Fin 2 → ZMod (2 * M)) → Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        fun M V x ↦ pathHolonomy (Pi.single · 1) V (torusBlockCenter 2 M (torusBlockIndex 2 M x))
          (axialWord [0, 1] (torusBlockOffset 2 M x))
      let W₀ : (i : ℕ) → LatticeLink (Fin 2 → ZMod (towerSize 2 N i)) (Fin 2) →
          Matrix.specialUnitaryGroup (Fin 2) ℂ := fun _ ↦ 1
      let W : (i : ℕ) → LatticeLink (Fin 2 → ZMod (towerSize 2 N i)) (Fin 2) →
          Matrix.specialUnitaryGroup (Fin 2) ℂ := fun _ l ↦ if l.dir = 0 then R else D
      let lam : ℕ → ℝ := fun _ ↦ 4 * t
      let r : (m : ℕ) → (Fin 2 → ZMod (towerSize 2 N (m + 1))) →
          Matrix.specialUnitaryGroup (Fin 2) ℂ :=
        fun m y ↦ T (towerSize 2 N m) (W (m + 1)) y * (T (towerSize 2 N m) (W₀ (m + 1)) y)⁻¹
      (∀ m < K, (Fintype.card (Fin 2) : ℝ) * lam m < 2 * Real.pi) ∧
      (∀ g, ((φ g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
        Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      (∀ m < K, lam m < δ) ∧
      (∀ m < K, ∀ y : Fin 2 → ZMod (towerSize 2 N (m + 1)),
        NormedSpace.exp (localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
            ((φ (r m y) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)) =
          ((φ (r m y) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ m < K, ∀ y : Fin 2 → ZMod (towerSize 2 N (m + 1)),
        ‖localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
            ((φ (r m y) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ lam m) ∧
      (∀ i ≤ K, ∀ x : Fin 2 → ZMod (towerSize 2 N i),
        ((chartGaugeLevelOf 2 N φ T W₀ W i x : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
            Matrix (Fin 2) (Fin 2) ℂ) ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
          ‖((chartGaugeLevelOf 2 N φ T W₀ W i x : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * ∑ m ∈ Finset.range i, lam m) ∧
      (∀ m < K, ∀ z : Fin 2 → ZMod (towerSize 2 N m),
        r m (torusBlockCenter 2 (towerSize 2 N m) z +
            fun ν ↦ ((Pi.single 0 (-1) : Fin 2 → ℤ) ν : ZMod (2 * towerSize 2 N m))) *
          r m (torusBlockCenter 2 (towerSize 2 N m) z +
            fun ν ↦ ((Pi.single 1 (-1) : Fin 2 → ℤ) ν : ZMod (2 * towerSize 2 N m))) ≠
        r m (torusBlockCenter 2 (towerSize 2 N m) z +
            fun ν ↦ ((Pi.single 1 (-1) : Fin 2 → ℤ) ν : ZMod (2 * towerSize 2 N m))) *
          r m (torusBlockCenter 2 (towerSize 2 N m) z +
            fun ν ↦ ((Pi.single 0 (-1) : Fin 2 → ℤ) ν : ZMod (2 * towerSize 2 N m)))) ∧
      (∃ x : Fin 2 → ZMod (towerSize 2 N 1), chartGaugeLevelOf 2 N φ T W₀ W 1 x ≠ 1) := by
  intro δ δ₁
  obtain ⟨hδ0, hδ⟩ :=
    Classical.choose_spec (exists_localLog_exp_eq_of_norm_lt (A := Matrix (Fin 2) (Fin 2) ℂ))
  obtain ⟨hδ₁0, hδ₁⟩ :=
    Classical.choose_spec (exists_exp_localLog_eq_of_norm_sub_one_lt (Matrix (Fin 2) (Fin 2) ℂ))
  refine ⟨hδ0, hδ, hδ₁0, fun t ht0 ht htδ₁ htδ N _ K hK ↦ ?_⟩
  intro R D φ T W₀ W lam r
  have htπ : t < Real.pi := by linarith [Real.two_le_pi]
  have hRn : ‖(R : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ t := norm_rotation_sub_one_le ht0.le
  have hDn : ‖(D : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ t := norm_phase_sub_one_le ht0.le
  have hW₀ : ∀ (m : ℕ) (y : Fin 2 → ZMod (towerSize 2 N (m + 1))),
      T (towerSize 2 N m) (W₀ (m + 1)) y = 1 := fun m y ↦ pathHolonomy_one _ _ _
  have hr : ∀ (m : ℕ) (y : Fin 2 → ZMod (towerSize 2 N (m + 1))),
      r m y = T (towerSize 2 N m) (W (m + 1)) y := fun m y ↦ by
    change T (towerSize 2 N m) (W (m + 1)) y * (T (towerSize 2 N m) (W₀ (m + 1)) y)⁻¹ = _
    rw [hW₀, inv_one, mul_one]
  have hrn : ∀ (m : ℕ) (y : Fin 2 → ZMod (towerSize 2 N (m + 1))),
      ‖((r m y : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        2 * t := fun m y ↦ by
    rw [hr]
    exact norm_coe_pathHolonomy_dir_sub_one_le (M := towerSize 2 N m) R D hRn hDn ht0.le y
  have hlog : ∀ (m : ℕ) (y : Fin 2 → ZMod (towerSize 2 N (m + 1))),
      NormedSpace.exp (localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
          ((r m y : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((r m y : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ‖localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
          ((r m y : Matrix.specialUnitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤
        4 * t := fun m y ↦ by
    obtain ⟨h1, h2⟩ := hδ₁ (Matrix.specialUnitaryGroup.toUnitary (r m y))
      ((hrn m y).trans_lt htδ₁)
    refine ⟨h1, h2.trans ?_⟩
    rw [Matrix.specialUnitaryGroup.coe_toUnitary]
    linarith [hrn m y]
  have hsK : ∀ m < K, (Fintype.card (Fin 2) : ℝ) * lam m < 2 * Real.pi := fun m _ ↦ by
    change (Fintype.card (Fin 2) : ℝ) * (4 * t) < 2 * Real.pi
    rw [Fintype.card_fin]
    push_cast
    linarith [Real.two_le_pi]
  have hφ : ∀ g, ((φ g : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ := fun g ↦ g.2
  have hlamδ : ∀ m < K, lam m < δ := fun m _ ↦ htδ
  have hexp : ∀ m < K, ∀ y : Fin 2 → ZMod (towerSize 2 N (m + 1)),
      NormedSpace.exp (localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
          ((φ (r m y) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((φ (r m y) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) :=
    fun m _ y ↦ (hlog m y).1
  have hlam : ∀ m < K, ∀ y : Fin 2 → ZMod (towerSize 2 N (m + 1)),
      ‖localLog ℂ (Matrix (Fin 2) (Fin 2) ℂ)
          ((φ (r m y) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ lam m :=
    fun m _ y ↦ (hlog m y).2
  have hRD : R⁻¹ * D⁻¹ ≠ D⁻¹ * R⁻¹ := by
    intro h
    apply rotation_mul_phase_ne ht0 htπ
    have h' : R * D = D * R := by
      rw [← inv_inj, mul_inv_rev, mul_inv_rev]
      exact h.symm
    exact congrArg Subtype.val h'
  refine ⟨hsK, hφ, hlamδ, hexp, hlam,
    mem_specialUnitaryGroup_and_norm_chartGaugeLevelOf_sub_one_le φ T K lam hsK hφ hδ hlamδ hexp
      hlam, fun m _ z ↦ ?_, ?_⟩
  · have h0 : r m (torusBlockCenter 2 (towerSize 2 N m) z +
        fun ν ↦ ((Pi.single 0 (-1) : Fin 2 → ℤ) ν : ZMod (2 * towerSize 2 N m))) = R⁻¹ := by
      exact (hr m _).trans
        ((pathHolonomy_dir_axialWord_neg_single (M := towerSize 2 N m) R D z 0).trans
          (congrArg (fun g ↦ g⁻¹) (ite_eq_left rfl)))
    have h1 : r m (torusBlockCenter 2 (towerSize 2 N m) z +
        fun ν ↦ ((Pi.single 1 (-1) : Fin 2 → ℤ) ν : ZMod (2 * towerSize 2 N m))) = D⁻¹ := by
      exact (hr m _).trans
        ((pathHolonomy_dir_axialWord_neg_single (M := towerSize 2 N m) R D z 1).trans
          (congrArg (fun g ↦ g⁻¹) (ite_eq_right (by decide))))
    rw [h0, h1]
    exact hRD
  · by_contra hall
    push Not at hall
    have hT1 : ∀ (i : ℕ)
        (V : LatticeLink (Fin 2 → ZMod (towerSize 2 N (i + 1))) (Fin 2) →
          Matrix.specialUnitaryGroup (Fin 2) ℂ) (z : Fin 2 → ZMod (towerSize 2 N i)),
        T (towerSize 2 N i) V (torusBlockCenter 2 _ z) = 1 := fun i V z ↦
      pathHolonomy_axialWord_torusBlockOffset_torusBlockCenter [0, 1] V z
    let y₀ : Fin 2 → ZMod (towerSize 2 N 1) := torusBlockCenter 2 N (0 : Fin 2 → ZMod N) +
      fun ν ↦ ((Pi.single 0 (-1) : Fin 2 → ℤ) ν : ZMod (2 * N))
    have h := chartGaugeLevelOf_relative (W₀ := W₀) (W := W) φ T hT1 0 y₀
    have hc1 : chartGaugeLevelOf 2 N φ T W₀ W (0 + 1)
        (torusBlockCenter 2 (towerSize 2 N 0) (torusBlockIndex 2 (towerSize 2 N 0) y₀)) = 1 :=
      hall _
    have hy1 : chartGaugeLevelOf 2 N φ T W₀ W (0 + 1) y₀ = 1 := hall _
    have hR' : T (towerSize 2 N 0) (W (0 + 1)) y₀ = R⁻¹ :=
      (pathHolonomy_dir_axialWord_neg_single (M := N) R D 0 0).trans
        (congrArg (fun g ↦ g⁻¹) (ite_eq_left rfl))
    rw [hc1, hy1, hW₀ 0 y₀, hR'] at h
    simp only [inv_one, map_one, mul_one] at h
    have h4 : (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        star !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)] :=
      congrArg Units.val h
    have h6 := congrArg Complex.re (congrFun (congrFun h4 0) 1)
    have hsin := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
    simp [Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin] at h6
    linarith

end LatticeGauge
