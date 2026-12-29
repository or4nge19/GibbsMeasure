/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteOneBlockWitness
public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTwistBound
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepBackgroundLocality
public import GibbsMeasure.Model.LatticeGauge.StepAverageCompare

/-!
# The one-block statement at `M₂(ℂ)` with the curvature on the exercised link

Said first, what this does NOT show (the kernel test): that the curvature of the background
changes the exercised entry. The background is `exp (i θ σ_z)` on the exercised fine link
`b = ⟨(10, 10), 0⟩`, which lies in the block of `c₋` of the coarse link `c = ⟨(5, 5), 0⟩` (the
entry READS it), and `1` elsewhere; the direction is `σ_x`, which does not commute with the
curved link (in the direction `σ_z`, or over `ℂ`, the root part of the linearised average at this
background is the flat one exactly, `stepAverageDeriv_eq_one_of_commute`). The difference of the
entry at the field `0` from its flat value `σ_x / 4` is only BOUNDED, by `C₇₉ (2 θ)` (CMP 99b
(3.79) at the backgrounds `1` and `U`, `exists_norm_stepBlockSumAverage_sub_le_sum`), not shown
non-zero; no conjugation is computed. Nor is the non-commutativity shown read (the field `σ_z`,
the direction `σ_x` and the curved link do not commute; no displayed conclusion is shown to
depend on it). An application: NOT A WITNESS of (131), (156) or (157) at a curved background or
at a non-commutative datum. One datum:
`d = 2` (`Fin 2`), `L = 2`, `N = M₀ = 15`, depth `K = 1`, level `0`, the complex `2 × 2`
matrices with the `L²` operator norm.

What it shows, for `exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette`
at its constants (named by their defining equations): every hypothesis of the theorem at a
datum whose background is not `1` on the read region of the exercised entry (its plaquette at
`(10, 10)` is `exp (i θ σ_z) ≠ 1`, not central), its conclusions at `(b, σ_x, c)`, and the left
side of (156) at the field `Z` POSITIVE.

* `curved_read_theta_numbers`, `norm_pos_of_norm_sub_le_of_norm_sub_le`,
  `sum_norm_pi_single_le`, `pauliX_mem_selfAdjoint_and_mem_unitary_and_norm_eq_one`,
  `plaquetteHolonomy_single_link_eq_at`: facts used below;
* `exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette_curved_read`
-/

@[expose] public section

open Complex Finset Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Said first: arithmetic of the datum below; no printed counterpart.

**The size of the curvature of the datum**: for `0 < a ≤ 1`, `0 < r₇₉`, `0 < r′`, `0 ≤ C₇₉` and
`θ = min (a / 32) (min (r₇₉ / 4) (min (r′ / 600) (1 / (64 C₇₉ + 64))))`: `0 < θ ≤ 1`,
`4 (2 θ) ≤ a / 4`, `2 θ ≤ r₇₉`, `8 θ < r′ / 37` and `C₇₉ (2 θ) ≤ 1 / 32`. -/
theorem curved_read_theta_numbers {a r₇₉ r' C₇₉ θ : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1)
    (hr₇₉ : 0 < r₇₉) (hr' : 0 < r') (hC₇₉ : 0 ≤ C₇₉)
    (hθ : θ = min (a / 32) (min (r₇₉ / 4) (min (r' / 600) (1 / (64 * C₇₉ + 64))))) :
    0 < θ ∧ θ ≤ 1 ∧ 4 * (2 * θ) ≤ a / 4 ∧ 2 * θ ≤ r₇₉ ∧ 8 * θ < r' / 37 ∧
      C₇₉ * (2 * θ) ≤ 1 / 32 := by
  have hD : (0 : ℝ) < 64 * C₇₉ + 64 := by linarith
  have h1 : θ ≤ a / 32 := hθ ▸ min_le_left _ _
  have h2 : θ ≤ r₇₉ / 4 := hθ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have h3 : θ ≤ r' / 600 :=
    hθ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : θ ≤ 1 / (64 * C₇₉ + 64) :=
    hθ ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h0 : 0 < θ := by
    rw [hθ]
    exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have h4' : θ * (64 * C₇₉ + 64) ≤ 1 := (le_div_iff₀ hD).1 h4
  refine ⟨h0, by linarith, by linarith, by linarith, by linarith, ?_⟩
  linarith [h4', h0]

/-- Said first: a fact of normed groups for the chain below; no printed counterpart.

**A positive norm from two comparisons**: if `‖z‖ = 1/4`, `‖y - z‖ ≤ s ≤ 1/32` and
`‖x - y‖ ≤ t ≤ 1/8`, then `0 < ‖x‖`. -/
theorem norm_pos_of_norm_sub_le_of_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {x y z : E} {s t : ℝ} (hz : ‖z‖ = 1 / 4) (hyz : ‖y - z‖ ≤ s) (hs : s ≤ 1 / 32)
    (hxy : ‖x - y‖ ≤ t) (ht : t ≤ 1 / 8) : 0 < ‖x‖ := by
  have h1 := norm_sub_norm_le z y
  have h2 := norm_sub_norm_le y x
  rw [norm_sub_rev] at h1 h2
  linarith only [h1, h2, hz, hyz, hs, hxy, ht]

/-- Said first: a fact of finite sums; no printed counterpart.

**A field carried by one point has total norm at most the norm of its value**, on every finite
set of points. -/
theorem sum_norm_pi_single_le {X E : Type*} [DecidableEq X] [SeminormedAddCommGroup E]
    (S : Finset X) (b : X) (w : E) : ∑ l ∈ S, ‖(Pi.single b w : X → E) l‖ ≤ ‖w‖ := by
  by_cases hb : b ∈ S
  · rw [Finset.sum_eq_single_of_mem b hb fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, norm_zero],
      Pi.single_eq_same]
  · rw [Finset.sum_eq_zero fun l hl ↦ by
      rw [Pi.single_eq_of_ne (fun h : l = b ↦ hb (h ▸ hl)), norm_zero]]
    exact norm_nonneg w

/-- Said first: facts of `M₂(ℂ)` for the statement below; no printed counterpart.

**`σ_x`**: `σ_x = !![0, 1; 1, 0]` is self-adjoint and unitary, so its `L²` operator norm is `1`. -/
theorem pauliX_mem_selfAdjoint_and_mem_unitary_and_norm_eq_one :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
    ‖(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ = 1 := by
  have hsa : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [selfAdjoint.mem_iff, star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hu : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine (Matrix.mem_unitaryGroup_iff).2 ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  exact ⟨hsa, hu, CStarRing.norm_of_mem_unitary hu⟩

/-- Said first: a fact of lattice gauge fields on `(ℤ/m)²`; no printed counterpart.

**A field equal to `w` on one link and to `1` elsewhere has a plaquette equal to `w`**: if
`1 ≠ 0` in `ℤ/m`, the plaquette at `x` spanned by the directions `0 < 1` of the field equal to
`w` on the link at `x` in the direction `0` and to `1` on every other link is `w`. -/
theorem plaquetteHolonomy_single_link_eq_at {G : Type*} [Group G] {m : ℕ}
    (h1 : (1 : ZMod m) ≠ 0) (x : Fin 2 → ZMod m) (w : G) :
    plaquetteHolonomy (Pi.single · 1)
      (fun l : LatticeLink (Fin 2 → ZMod m) (Fin 2) ↦ if l = ⟨x, 0⟩ then w else 1)
      ⟨x, 0, 1, by decide⟩ = w := by
  have e1 : (⟨x + Pi.single 0 1, 1⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) ≠ ⟨x, 0⟩ :=
    fun h ↦ Fin.zero_ne_one (congrArg LatticeLink.dir h).symm
  have e2 : (⟨x + Pi.single 1 1, 0⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) ≠ ⟨x, 0⟩ := by
    intro h
    have hs : x + Pi.single 1 1 = x := congrArg LatticeLink.site h
    have h11 : (x + Pi.single 1 1 : Fin 2 → ZMod m) 1 = x 1 := congrFun hs 1
    rw [Pi.add_apply, Pi.single_eq_same] at h11
    exact h1 (by linear_combination h11)
  have e3 : (⟨x, 1⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) ≠ ⟨x, 0⟩ :=
    fun h ↦ Fin.zero_ne_one (congrArg LatticeLink.dir h).symm
  change (if (⟨x, 0⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) = ⟨x, 0⟩ then w else 1) *
      (if (⟨x + Pi.single 0 1, 1⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) = ⟨x, 0⟩ then w
        else 1) *
      (if (⟨x + Pi.single 1 1, 0⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) = ⟨x, 0⟩ then w
        else 1)⁻¹ *
      (if (⟨x, 1⟩ : LatticeLink (Fin 2 → ZMod m) (Fin 2)) = ⟨x, 0⟩ then w else 1)⁻¹ = w
  rw [ite_eq_left rfl, ite_eq_right e1, ite_eq_right e2, ite_eq_right e3, inv_one, mul_one,
    mul_one, mul_one]

/-- Said first, what it does NOT show (the kernel test): that the curvature changes the exercised
entry. The background `U` is `V = exp (i θ σ_z)` on the exercised fine link `b = ⟨(10, 10), 0⟩`,
whose two ends lie in the block of `c₋` of `c = ⟨(5, 5), 0⟩` (the entry reads it), and `1`
elsewhere; the direction `σ_x` does not commute with `V`. The difference of the entry at the
field `0` from the flat value `σ_x / 4` is only BOUNDED, by `C₇₉ (2 θ)` (CMP 99b (3.79) at the
backgrounds `1` and `U`), NOT shown non-zero; nor is the non-commutativity shown read. An
application: NOT A WITNESS of (131), (156) or (157) at a curved background or at a
non-commutative datum. The
left sides of (157) and (131) are not shown non-zero. One datum (`d = 2`, `L = 2`,
`N = M₀ = 15`, `K = 1`, level `0`, `M₂(ℂ)` with the `L²` operator norm).

**The one-block statement at a background curved on the exercised link, with a POSITIVE entry**:
with `r, B, C₁′, a₀, ρ₁` the constants of
`exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette`, `r′` that of
`exists_fderiv_towerNewCoordC` and `r₇₉`, `C₇₉` those of
`exists_norm_stepBlockSumAverage_sub_le_sum` (all by choice), at `ι = Fin 2`, `L = 2`, `A = M₂(ℂ)`,
`N = M₀ = 15`, `K = 1`, and the datum displayed by the `let`s and the equations `hX`, `hV`, `hU`: `a
= min a₀ 1`, `θ` the minimum of `a / 32`, `r₇₉ / 4`, `r′ / 600` and `1 / (64 C₇₉ + 64)`, `Γ`, `C₃`,
`e` as in the theorem's smallness conditions, the field `Z` equal to `(e/2) σ_z` on `b` and to `0`
elsewhere, `X = diag (θ, -θ)`, `V = exp (i X)`, the background `U` equal to `V` on `b` and to `1`
elsewhere. The conjuncts: the datum exists (the unconditional fact is
`pauliZ_mem_selfAdjoint_and_mem_unitary_and_diagonal`; the conjunct under `∀ X` does not show that
`X` exists); `V σ_x ≠ σ_x V`; the plaquette of `U` at `(10, 10)` is `V`, `V ≠ 1`, `U b = V`; both
ends of `b` lie in the block of `c₋`; the hypotheses of the theorem (`2 ≤ 2`, the threshold, `4 ≤
15`, `15 ≤ 15`, the volume, `0 ≤ a ≤ a₀`, (52), `0 < e ≤ ρ₁`, the three smallness conditions, `‖Z‖ <
e`, `0 ≤ 0 ≤ 1`); its conclusions of differentiability and of (156), (157) at `(b, σ_x, c)`; `Z ≠
0`; the bound `C₇₉ (2 θ)` of the difference of the entries at the field `0` at `U` and at `1`; the
flat entry has norm `1/4`; and the entry at `U` and `Z` is positive. -/
theorem exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette_curved_read :
    let H := exists_norm_towerNewCoordC_le_and_norm_fderiv_single_le_of_fine_plaquette
      (ι := Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl
    let r := H.choose
    let H₁ := H.choose_spec.2
    let B := H₁.choose
    let H₂ := H₁.choose_spec.2
    let C₁' := H₂.choose
    let H₃ := H₂.choose_spec.2
    let a₀ := H₃.choose
    let H₄ := H₃.choose_spec.2
    let ρ₁ := H₄.choose
    let G := exists_fderiv_towerNewCoordC (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2)
    let r' := G.choose
    let Q := exists_norm_stepBlockSumAverage_sub_le_sum (ι := Fin 2)
      (A := Matrix (Fin 2) (Fin 2) ℂ) 2
    let r₇₉ := Q.choose
    let Q₁ := Q.choose_spec
    let C₇₉ := Q₁.choose
    let a := min a₀ 1
    let θ := min (a / 32) (min (r₇₉ / 4) (min (r' / 600) (1 / (64 * C₇₉ + 64))))
    let Γ := Real.exp (4 * Fintype.card (Fin 2) * C₁' * a /
      (((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2 - 1)))
    let C₃ := 16 * Fintype.card (Fin 2) * (8 * B / r ^ 2) *
      ((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) / ((2 : ℕ) : ℝ) ^ 2
    let e := min (ρ₁ / 2) (min (4 / (16 * (8 * B / r ^ 2) * Γ + 1))
      (min (r / 4 / (2 * Γ + 1)) (1 / (8 * C₃ * Γ ^ 2 + 8))))
    let Z : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ :=
      Pi.single ⟨![10, 10], 0⟩ (((e / 2 : ℝ) : ℂ) • !![1, 0; 0, -1])
    ∀ X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (X : Matrix (Fin 2) (Fin 2) ℂ) = diagonal (fun k ↦ ((![θ, -θ] k : ℝ) : ℂ)) →
    ∀ V : unitary (Matrix (Fin 2) (Fin 2) ℂ), V = selfAdjoint.expUnitary X →
    ∀ U : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ), U = (fun l ↦ if l = ⟨![10, 10], 0⟩ then V else 1) →
    (diagonal fun k ↦ ((![θ, -θ] k : ℝ) : ℂ)) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (V : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] ≠
      (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * (V : Matrix (Fin 2) (Fin 2) ℂ) ∧
    plaquetteHolonomy (Pi.single · 1) U ⟨![10, 10], 0, 1, by decide⟩ = V ∧ V ≠ 1 ∧
    U ⟨![10, 10], 0⟩ = V ∧
    towerIndex 2 15 1 0 (![10, 10] : Fin 2 → ZMod (towerSize 2 15 1)) = ![5, 5] ∧
    towerIndex 2 15 1 0 ((![10, 10] : Fin 2 → ZMod (towerSize 2 15 1)) + Pi.single 0 1) =
      ![5, 5] ∧
    (2 : ℕ) ≤ 2 ∧ 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 15 ∧ 4 ≤ 15 ∧ 15 ≤ 15 ∧
    2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 15 ∧ 0 ≤ a ∧ a ≤ a₀ ∧
    (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2) ∧
    0 < e ∧ e ≤ ρ₁ ∧
    8 * (8 * B / r ^ 2) * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) * e ≤ ((2 : ℕ) : ℝ) ^ 2 ∧
    2 * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ) * e ≤ r / 4 ∧
    ‖Z‖ < e ∧ (0 : ℕ) ≤ 0 ∧ (0 : ℕ) ≤ 1 ∧
    C₃ * (((2 : ℕ) : ℝ) ^ (1 - (0 + 1)) * Γ * e) ≤ 1 ∧
    DifferentiableAt ℂ (towerNewCoordC contourFamily U 0) Z ∧
    ‖fderiv ℂ (towerNewCoordC contourFamily U 0) Z (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0])
        ⟨![5, 5], 0⟩‖ ≤
      ((((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0))⁻¹ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) *
        (1 + C₃ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ * e)) *
          ‖(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖ ∧
    ‖(fderiv ℂ (towerNewCoordC contourFamily U 0) Z -
        fderiv ℂ (towerNewCoordC contourFamily U 0) 0)
          (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩‖ ≤
      C₃ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ * e) *
        (((((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0))⁻¹ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) *
          ‖(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖) ∧
    Z ≠ 0 ∧
    ‖fderiv ℂ (towerNewCoordC contourFamily U 0) 0 (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0])
        ⟨![5, 5], 0⟩ -
      fderiv ℂ (towerNewCoordC contourFamily
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0) 0
        (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩‖ ≤ C₇₉ * (2 * θ) ∧
    ‖fderiv ℂ (towerNewCoordC contourFamily
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0) 0
        (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩‖ = 1 / 4 ∧
    0 < ‖fderiv ℂ (towerNewCoordC contourFamily U 0) Z
        (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩‖ := by
  intro H r H₁ B H₂ C₁' H₃ a₀ H₄ ρ₁ G r' Q r₇₉ Q₁ C₇₉ a θ Γ C₃ e Z X hX V hV U hU
  -- the constants
  have hr0 : 0 < r := H.choose_spec.1
  have hB0 : 0 ≤ B := H₁.choose_spec.1
  have hC0 : 0 ≤ C₁' := H₂.choose_spec.1
  have ha₀0 : 0 < a₀ := H₃.choose_spec.1
  have hρ0 : 0 < ρ₁ := H₄.choose_spec.1
  have Hm := H₄.choose_spec.2
  have hr'0 : 0 < r' := G.choose_spec.1
  have HG := G.choose_spec.2
  have hr₇₉0 : 0 < r₇₉ := Q₁.choose_spec.1
  have hC₇₉0 : 0 ≤ C₇₉ := Q₁.choose_spec.2.1
  have HQ := Q₁.choose_spec.2.2
  -- the numbers
  obtain ⟨ha0, haa₀, -, -, hΓ0, hC₃0, he0, heρ, h1, h2, h3, hsmall⟩ :=
    fine_plaquette_witness_numbers (a := a) (θ := a / 32) (Γ := Γ) (C₃ := C₃) (e := e) hr0 hB0
      hC0 ha₀0 hρ0 rfl rfl rfl rfl rfl
  have ha1 : a ≤ 1 := min_le_right _ _
  obtain ⟨hθ0, hθ1, hθa, hθr, hθr', hθC⟩ :=
    curved_read_theta_numbers (θ := θ) ha0 ha1 hr₇₉0 hr'0 hC₇₉0 rfl
  have p1 : ((2 : ℕ) : ℝ) ^ (1 - 0) = 2 := by norm_num
  have p2 : (((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0) = 4 := by
    norm_num [Fintype.card_fin]
  have hthr : 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) ≤ 2 * 15 := by
    norm_num [coarsePlaquetteRadius, Fintype.card_fin]
  have hvol : 2 * ((2 * Fintype.card (Fin 2) + 3) * 2 + 1) ≤ 2 * 15 := by
    norm_num [Fintype.card_fin]
  -- the generator, the curvature, `σ_z` and `σ_x`
  obtain ⟨-, -, hσn, hdiag⟩ := pauliZ_mem_selfAdjoint_and_mem_unitary_and_diagonal ![θ, -θ]
  obtain ⟨hxsa, hxu, hxn⟩ := pauliX_mem_selfAdjoint_and_mem_unitary_and_norm_eq_one
  obtain ⟨hV1, hVσx⟩ := norm_expUnitary_diagonal_sub_one_le_and_mul_ne hθ0 hθ1 X hX
  rw [← hV] at hV1 hVσx
  have hVne : V ≠ 1 := fun h ↦ hVσx (by rw [h]; simp)
  have hplaq : plaquetteHolonomy (Pi.single · 1) U ⟨![10, 10], 0, 1, by decide⟩ = V := by
    rw [hU]
    exact plaquetteHolonomy_single_link_eq_at (by decide +kernel) ![10, 10] V
  have hUb : U ⟨![10, 10], 0⟩ = V := by
    rw [hU]
    simp
  have hUl : ∀ l, ‖((U l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
      2 * θ := by
    intro l
    rw [hU]
    dsimp only
    split_ifs
    · exact hV1
    · simp only [OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  have hq : a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2 = a / 4 := by
    push_cast
    ring
  have h52U : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        a * ((((2 : ℕ) : ℝ) ^ 1)⁻¹) ^ 2 := by
    intro p
    rw [hq]
    exact (norm_plaquetteHolonomy_sub_one_le_four_mul _ U hUl p).trans hθa
  -- the field
  have hZb : ‖Z ⟨![10, 10], 0⟩‖ = e / 2 := by
    change ‖(Pi.single ⟨![10, 10], 0⟩ (((e / 2 : ℝ) : ℂ) • !![1, 0; 0, -1]) :
      LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
        ⟨![10, 10], 0⟩‖ = e / 2
    rw [Pi.single_eq_same, norm_smul, hσn, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ e / 2)]
  have hZn : ‖Z‖ < e := by
    have hle : ‖Z‖ ≤ e / 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
      by_cases hl : l = ⟨![10, 10], 0⟩
      · rw [hl]
        exact hZb.le
      · change ‖(Pi.single ⟨![10, 10], 0⟩ (((e / 2 : ℝ) : ℂ) • !![1, 0; 0, -1]) :
          LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ)
            l‖ ≤ e / 2
        rw [Pi.single_eq_of_ne hl, norm_zero]
        positivity
    exact lt_of_le_of_lt hle (half_lt_self he0)
  have hZ0 : Z ≠ 0 := by
    intro h
    rw [h, Pi.zero_apply, norm_zero] at hZb
    linarith only [hZb, he0]
  -- the theorem at `U` and `Z`
  obtain ⟨-, -, -, -, hdU, H6⟩ := Hm 15 hthr (by decide) 15 1 le_rfl hvol U a ha0.le haa₀ h52U 0
    e he0 heρ h1 h2 Z hZn 0 le_rfl (Nat.zero_le 1)
  obtain ⟨E1, E2⟩ := H6 h3 ⟨![10, 10], 0⟩ !![0, 1; 1, 0] ⟨![5, 5], 0⟩
  -- the flat entry: `σ_x / 4`
  have hflat := nsmul_fderiv_towerNewCoordC_one_single_corner (A := Matrix (Fin 2) (Fin 2) ℂ)
    ⟨!![0, 1; 1, 0], hxsa⟩
  have hval : ‖fderiv ℂ (towerNewCoordC contourFamily
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0) 0
      (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩‖ = 1 / 4 := by
    have hf : (4 : ℕ) • fderiv ℂ (towerNewCoordC contourFamily
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0) 0 (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0])
            ⟨![5, 5], 0⟩ = !![0, 1; 1, 0] := hflat
    have hn := congrArg (fun x : Matrix (Fin 2) (Fin 2) ℂ ↦ ‖x‖) hf
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, hxn] at hn
    have h4 : ‖((4 : ℕ) : ℝ)‖ = 4 := by norm_num
    rw [h4] at hn
    linarith only [hn]
  -- the entries at the field `0` are the block-sum averages, one step at depth one
  obtain ⟨Y, hY⟩ : ∃ Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 1,
      Y = Pi.single ⟨![10, 10], 0⟩ ⟨!![0, 1; 1, 0], hxsa⟩ := ⟨_, rfl⟩
  have hYc : (fun l ↦ (Y l : Matrix (Fin 2) (Fin 2) ℂ)) =
      Pi.single ⟨![10, 10], 0⟩ (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext l
    rw [hY]
    by_cases hl : l = ⟨![10, 10], 0⟩
    · rw [hl, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hl]
      rfl
  have hW8 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 8 * θ := fun p ↦
    (norm_plaquetteHolonomy_sub_one_le_four_mul _ U hUl p).trans_eq (by ring)
  have h37 : (8 : ℝ) * θ < r' / ((((Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 + 1) := by
    have h : ((((Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 + 1) = 37 := by
      norm_num [Fintype.card_fin]
    rw [h]
    exact hθr'
  have hTL : TowerLoopsNear (Matrix (Fin 2) (Fin 2) ℂ) 2 15 1 r' U := by
    intro i hi c' t ht
    obtain rfl : i = 0 := by omega
    have hlev : levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 2 15 1 U (0 + 1) = U := levelFieldN_self U
    rw [hlev]
    exact norm_pathHolonomy_blockLoopWord_sub_one_lt (L := 2) (M := towerSize 2 15 0) (W := U)
      (by positivity) hW8 h37 _ _ ht
  have hEU := HG 15 1 U hTL contourFamily (i := 0) (Nat.zero_le 1) Y
  rw [hYc] at hEU
  have hE1 := HG 15 1 1 (towerLoopsNear_one (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ)
    (L := 2) (N := 15) (K := 1) hr'0) contourFamily (i := 0) (Nat.zero_le 1) Y
  rw [hYc] at hE1
  have hEU0 : fderiv ℂ (towerNewCoordC contourFamily U 0) 0
      (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩ =
        (stepBlockSumAverage (L := 2) (M := towerSize 2 15 0) contourFamily U Y ⟨![5, 5], 0⟩ :
          Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hEU]
    exact congrArg Subtype.val (towerBlockSumAverage_apply_eq_stepBlockSumAverage_of_succ
      contourFamily (i := 0) U Y ⟨![5, 5], 0⟩)
  have hE10 : fderiv ℂ (towerNewCoordC contourFamily
      (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0) 0
      (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩ =
        (stepBlockSumAverage (L := 2) (M := towerSize 2 15 0) contourFamily
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) Y ⟨![5, 5], 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hE1]
    exact congrArg Subtype.val (towerBlockSumAverage_apply_eq_stepBlockSumAverage_of_succ
      contourFamily (i := 0) 1 Y ⟨![5, 5], 0⟩)
  -- CMP 99b (3.79) at the backgrounds `1` and `U`
  have hW1 : ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2),
      ‖((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) p : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
            Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 0 := by
    intro p
    have hp : plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) p = 1 := by
      simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one]
    simp only [hp, OneMemClass.coe_one, sub_self, norm_zero, le_refl]
  have h0r : (0 : ℝ) < r₇₉ / ((((Fintype.card (Fin 2) + 1) * 2 : ℕ) : ℝ) ^ 2 + 1) := by
    positivity
  have hQ := HQ (towerSize 2 15 0) 1 U ⟨![5, 5], 0⟩ (show (0 : ℝ) ≤ 2 * θ by positivity) hθr
    (fun t ht ↦ (norm_pathHolonomy_blockLoopWord_sub_one_lt (L := 2) (M := towerSize 2 15 0)
      le_rfl hW1 h0r _ _ ht).le)
    (fun l _ _ ↦ by simpa only [Pi.one_apply, OneMemClass.coe_one] using hUl l) Y
  have hwn : ‖(⟨!![0, 1; 1, 0], hxsa⟩ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))‖ = 1 := hxn
  have hsum : ∀ S : Finset (LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2)),
      ∑ l ∈ S, ‖Y l‖ ≤ 1 := by
    intro S
    rw [hY]
    exact (sum_norm_pi_single_le S _ _).trans_eq hwn
  have hdiff : ‖fderiv ℂ (towerNewCoordC contourFamily U 0) 0
      (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩ -
        fderiv ℂ (towerNewCoordC contourFamily
          (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 1)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0) 0
        (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩‖ ≤ C₇₉ * (2 * θ) := by
    rw [hEU0, hE10]
    exact hQ.trans (mul_le_of_le_one_right (mul_nonneg hC₇₉0 (by linarith)) (hsum _))
  -- the entry at `Z` is positive
  have hE2 : C₃ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ * e) *
      (((((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2)) ^ (1 - 0))⁻¹ * (((2 : ℕ) : ℝ) ^ (1 - 0) * Γ) *
        ‖(!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)‖) = C₃ * Γ ^ 2 * e := by
    rw [hxn, p1, p2]
    ring
  have E2' : ‖fderiv ℂ (towerNewCoordC contourFamily U 0) Z
      (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩ -
        fderiv ℂ (towerNewCoordC contourFamily U 0) 0
          (Pi.single ⟨![10, 10], 0⟩ !![0, 1; 1, 0]) ⟨![5, 5], 0⟩‖ ≤ C₃ * Γ ^ 2 * e :=
    E2.trans_eq hE2
  have hpos := norm_pos_of_norm_sub_le_of_norm_sub_le hval hdiff hθC E2' hsmall
  exact ⟨hdiag, hxsa, hxu, hVσx, hplaq, hVne, hUb, by decide +kernel, by decide +kernel, le_rfl,
    hthr, by decide, le_rfl, hvol, ha0.le, haa₀, h52U, he0, heρ, h1, h2, hZn, le_rfl,
    Nat.zero_le 1, h3, hdU, E1, E2, hZ0, hdiff, hval, hpos⟩

end LatticeGauge
