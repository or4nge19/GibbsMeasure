/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TracelessAdjointColour
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# The plaquette divergence of a represented field

T. Bałaban's `D⋆ ∂U` (CMP 99 (1985), 75, (1.1)-(1.2); `plaquetteDivergence`) of the field `ρ ∘ U`,
for a colour representation `ρ` of the unitary group, is controlled by that of `U` and the squares
of the plaquette defects of the plaquettes through each link (two per plane, base sites `x` and
`x - e ν`; `2 (d - 1)` in all):

* `norm_plaquetteDivergence_map_le`: for every monoid homomorphism `ρ : unitary A →* unitary B`
  that preserves linear cancellation up to quadratic increments with a factor `C ≥ 0`, and every
  link `l` whose plaquettes `p ∋ l` have `‖U(∂p) - 1‖ ≤ a`,
  `‖D⋆ ∂(ρ U)(l)‖ ≤ C (2 ‖D⋆ ∂U(l)‖ + 2 d a² / |η|)`, `d` the number of directions;
* `norm_plaquetteDivergence_adjointColour_le`: the case of the adjoint representation on the
  coordinates of a basis of the whole self-adjoint part (`selfAdjoint.adjointColour`);
* `norm_plaquetteDivergence_tracelessAdjointColour_le`: the case of the adjoint representation on
  the traceless self-adjoint matrices (`Matrix.tracelessAdjointColour`), the colour representation
  of `SU(n)`;
* `norm_plaquetteDivergence_map_le_of_layerScale`: under the two scale conditions on the field
  (`‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `‖D⋆ ∂U(l)‖ ≤ α ℓ(l)⁻³`) on a separated multiscale geometry,
  `‖D⋆ ∂(ρ ∘ U)(l)‖ ≤ C (2 + 2 d L⁴ α) α ℓ(l)⁻³` at every link; the instances
  `norm_plaquetteDivergence_adjointColour_le_of_layerScale` and
  `norm_plaquetteDivergence_tracelessAdjointColour_le_of_layerScale`.

The identity behind them: `η D⋆ ∂U(⟨x, μ⟩)` is a sum over the directions `ν ≠ μ` of differences
`u_ν - v_ν` of unitaries (a plaquette holonomy and the transport of the opposite one,
`plaquetteDivergence_apply`), and a homomorphism maps it to `∑ (ρ u_ν - ρ v_ν)`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {X ι A B : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [CStarAlgebra B]

/-- **The plaquette divergence of a represented field** (T. Bałaban, CMP 99 (1985), 75,
(1.1)-(1.2), `D⋆ ∂U` at the link `l`, spacing `η`): if a monoid homomorphism `ρ` of the unitary
groups satisfies `‖∑_ν (ρ u_ν - ρ v_ν)‖ ≤ C (2 ‖∑_ν (u_ν - v_ν)‖ + ∑_ν (‖u_ν - 1‖² + ‖v_ν - 1‖²))`
with `C ≥ 0`, and the two plaquettes of every plane `(ν, μ)` through `l = ⟨x, μ⟩` (base sites `x`
and `x - e ν`; `2 (d - 1)` in all) have `‖U(∂p) - 1‖ ≤ a`, then
`‖D⋆ ∂(ρ ∘ U)(l)‖ ≤ C (2 ‖D⋆ ∂U(l)‖ + 2 d a² / |η|)`, `d = |ι|`. No smallness is assumed. -/
theorem norm_plaquetteDivergence_map_le (e : ι → X) (ρ : unitary A →* unitary B) {C : ℝ}
    (hC : 0 ≤ C)
    (hρ : ∀ u v : ι → unitary A, ‖∑ ν, (((ρ (u ν) : unitary B) : B) - ρ (v ν))‖ ≤
      C * (2 * ‖∑ ν, ((u ν : A) - v ν)‖ + ∑ ν, (‖(u ν : A) - 1‖ ^ 2 + ‖(v ν : A) - 1‖ ^ 2)))
    (η : ℝ) (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) {a : ℝ}
    (hU : ∀ ν, (ν < l.dir →
        ‖((squareHolonomy e U (l.site - e ν) ν l.dir : unitary A) : A) - 1‖ ≤ a ∧
          ‖((squareHolonomy e U l.site ν l.dir : unitary A) : A) - 1‖ ≤ a) ∧
      (l.dir < ν →
        ‖((squareHolonomy e U (l.site - e ν) l.dir ν : unitary A) : A) - 1‖ ≤ a ∧
          ‖((squareHolonomy e U l.site l.dir ν : unitary A) : A) - 1‖ ≤ a)) :
    ‖plaquetteDivergence e η (fun l' ↦ ρ (U l')) l‖ ≤
      C * (2 * ‖plaquetteDivergence e η U l‖ + 2 * Fintype.card ι * a ^ 2 / |η|) := by
  let u : ι → unitary A := fun ν ↦ if ν < l.dir then
      (U ⟨l.site - e ν, ν⟩)⁻¹ * squareHolonomy e U (l.site - e ν) ν l.dir * U ⟨l.site - e ν, ν⟩
    else if l.dir < ν then squareHolonomy e U l.site l.dir ν else 1
  let v : ι → unitary A := fun ν ↦ if ν < l.dir then squareHolonomy e U l.site ν l.dir
    else if l.dir < ν then
      (U ⟨l.site - e ν, ν⟩)⁻¹ * squareHolonomy e U (l.site - e ν) l.dir ν * U ⟨l.site - e ν, ν⟩
    else 1
  have hpU : plaquetteDivergence e η U l = η⁻¹ • ∑ ν, ((u ν : A) - v ν) := by
    rw [plaquetteDivergence_apply]
    congr 1
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [u, v]
    split_ifs <;> simp
  have hpρ : plaquetteDivergence e η (fun l' ↦ ρ (U l')) l =
      η⁻¹ • ∑ ν, (((ρ (u ν) : unitary B) : B) - ρ (v ν)) := by
    rw [plaquetteDivergence_apply]
    congr 1
    refine sum_congr rfl fun ν _ ↦ ?_
    simp only [u, v]
    split_ifs <;> simp [squareHolonomy, map_mul, map_inv]
  have hQ : ∑ ν, (‖(u ν : A) - 1‖ ^ 2 + ‖(v ν : A) - 1‖ ^ 2) ≤
      2 * Fintype.card ι * a ^ 2 := by
    calc
      _ ≤ ∑ _ν : ι, (a ^ 2 + a ^ 2) := sum_le_sum fun ν _ ↦ by
        simp only [u, v]
        split_ifs with h1 h2
        · rw [CStarRing.norm_coe_unitary_inv_mul_mul_sub_one]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((hU ν).1 h1).1 2)
            (pow_le_pow_left₀ (norm_nonneg _) ((hU ν).1 h1).2 2)
        · rw [CStarRing.norm_coe_unitary_inv_mul_mul_sub_one]
          exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((hU ν).2 h2).2 2)
            (pow_le_pow_left₀ (norm_nonneg _) ((hU ν).2 h2).1 2)
        · have h0 : ((1 : unitary A) : A) - 1 = 0 := by simp
          rw [h0, norm_zero]
          nlinarith [sq_nonneg a]
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  have hη : 0 ≤ |η|⁻¹ := inv_nonneg.2 (abs_nonneg η)
  calc
    _ = |η|⁻¹ * ‖∑ ν, (((ρ (u ν) : unitary B) : B) - ρ (v ν))‖ := by
      rw [hpρ, norm_smul, Real.norm_eq_abs, abs_inv]
    _ ≤ |η|⁻¹ * (C * (2 * ‖∑ ν, ((u ν : A) - v ν)‖ + 2 * Fintype.card ι * a ^ 2)) :=
      mul_le_mul_of_nonneg_left ((hρ u v).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl hQ) hC)) hη
    _ = C * (2 * (|η|⁻¹ * ‖∑ ν, ((u ν : A) - v ν)‖) + 2 * Fintype.card ι * a ^ 2 / |η|) := by
      ring
    _ = _ := by rw [hpU, norm_smul, Real.norm_eq_abs, abs_inv]

/-- **The plaquette divergence of the adjoint field** on the coordinates of an orthonormal basis
`b` of the self-adjoint part (`selfAdjoint.adjointColour`): under the plaquette bound `a` at the
link, `‖D⋆ ∂(Ad U)(l)‖ ≤ C_b (2 ‖D⋆ ∂U(l)‖ + 2 d a² / |η|)`,
`C_b = ∑_i ∑_j ‖τ‖ ‖b i‖ ‖b j‖`. -/
theorem norm_plaquetteDivergence_adjointColour_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (e : ι → X) (η : ℝ)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) {a : ℝ}
    (hU : ∀ ν, (ν < l.dir →
        ‖((squareHolonomy e U (l.site - e ν) ν l.dir : unitary A) : A) - 1‖ ≤ a ∧
          ‖((squareHolonomy e U l.site ν l.dir : unitary A) : A) - 1‖ ≤ a) ∧
      (l.dir < ν →
        ‖((squareHolonomy e U (l.site - e ν) l.dir ν : unitary A) : A) - 1‖ ≤ a ∧
          ‖((squareHolonomy e U l.site l.dir ν : unitary A) : A) - 1‖ ≤ a)) :
    ‖plaquetteDivergence (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) e η
      (fun l' : LatticeLink X ι ↦ (selfAdjoint.adjointColour b τ hτ hb (U l') :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) l‖ ≤
      (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        (2 * ‖plaquetteDivergence e η U l‖ + 2 * Fintype.card ι * a ^ 2 / |η|) :=
  norm_plaquetteDivergence_map_le (B := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) e
    (selfAdjoint.adjointColour b τ hτ hb)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    (fun u v ↦ selfAdjoint.norm_sum_adjointColour_sub_le b hτ hb univ u v) η U l hU

open scoped Matrix.Norms.L2Operator in
/-- **The plaquette divergence of the traceless adjoint field** (`Matrix.tracelessAdjointColour`,
the colour representation of `SU(n)` on the coordinates of a basis `β` of the traceless
self-adjoint matrices with `tr (β a β a') = c δ_{a a'}`, `c ≠ 0`): under the plaquette bound `a`
at the link, for the `L²` operator norm,
`‖D⋆ ∂(Ad U)(l)‖ ≤ C_β (2 ‖D⋆ ∂U(l)‖ + 2 d a² / |η|)`,
`C_β = ∑_i ∑_j |c|⁻¹ |n| ‖β i‖ ‖β j‖`. -/
theorem norm_plaquetteDivergence_tracelessAdjointColour_le {n κ : Type*} [Fintype n]
    [DecidableEq n] [Fintype κ] [DecidableEq κ] {c : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    (e : ι → X) (η : ℝ) (U : LatticeLink X ι → unitary (Matrix n n ℂ)) (l : LatticeLink X ι)
    {a : ℝ}
    (hU : ∀ ν, (ν < l.dir →
        ‖((squareHolonomy e U (l.site - e ν) ν l.dir : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ ≤ a ∧
        ‖((squareHolonomy e U l.site ν l.dir : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          a) ∧
      (l.dir < ν →
        ‖((squareHolonomy e U (l.site - e ν) l.dir ν : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) - 1‖ ≤ a ∧
        ‖((squareHolonomy e U l.site l.dir ν : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
          a)) :
    ‖plaquetteDivergence (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) e η
      (fun l' : LatticeLink X ι ↦ (Matrix.tracelessAdjointColour β hβ hc (U l') :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) l‖ ≤
      (∑ i, ∑ j, ‖c‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) *
        (2 * ‖plaquetteDivergence e η U l‖ + 2 * Fintype.card ι * a ^ 2 / |η|) :=
  norm_plaquetteDivergence_map_le (B := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) e
    (Matrix.tracelessAdjointColour β hβ hc)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    (fun u v ↦ Matrix.norm_sum_tracelessAdjointColour_sub_le hβ hc univ u v) η U l hU

open Multiscale in
/-- **The plaquette divergence of a represented field under the two scale conditions on the
field** (the second condition of the regular class: `‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²` for every plaquette
and `‖D⋆ ∂U(l)‖ ≤ α ℓ(l)⁻³` for every link, `ℓ` the layer scale of the base site; spacing `1`), on
a multiscale geometry separated by `ϱ ≥ 2 L`: for every homomorphism `ρ` with the cancellation
bound of `norm_plaquetteDivergence_map_le` (factor `C ≥ 0`),
`‖D⋆ ∂(ρ ∘ U)(l)‖ ≤ C (2 + 2 d L⁴ α) α ℓ(l)⁻³` at every link `l`, `d = |ι|`. The plaquettes that
`norm_plaquetteDivergence_map_le` reads at `l = ⟨x, μ⟩` are two per plane, with base sites `x` and
`x - e ν` (`2 (d - 1)` in all); `x - e ν` is a neighbour of `x`, so its scale is at least
`ℓ(x) / L` (`div_layerScale_sq_le_of_torusDist_le`) and all of them are within `L² α ℓ(x)⁻²`. -/
theorem norm_plaquetteDivergence_map_le_of_layerScale {n : ℕ} [NeZero n] {L k : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) (ρ : unitary A →* unitary B) {C : ℝ} (hC : 0 ≤ C)
    (hρ : ∀ u v : ι → unitary A, ‖∑ ν, (((ρ (u ν) : unitary B) : B) - ρ (v ν))‖ ≤
      C * (2 * ‖∑ ν, ((u ν : A) - v ν)‖ + ∑ ν, (‖(u ν : A) - 1‖ ^ 2 + ‖(v ν : A) - 1‖ ^ 2)))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW₁ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2)
    (hW₂ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ α / layerScale L k Ω l.site ^ 3)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖plaquetteDivergence (Pi.single · 1) 1 (fun l' ↦ ρ (W l')) l‖ ≤
      C * (2 + 2 * Fintype.card ι * (L : ℝ) ^ 4 * α) * α / layerScale L k Ω l.site ^ 3 := by
  have hℓ1 : 1 ≤ layerScale L k Ω l.site := one_le_layerScale hL _
  have hℓ0 : 0 < layerScale L k Ω l.site := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsite : α / layerScale L k Ω l.site ^ 2 ≤
      (L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hα (one_le_pow₀ hL1)) (pow_pos hℓ0 2).le
  have hback : ∀ ν : ι, α / layerScale L k Ω (l.site - Pi.single ν 1) ^ 2 ≤
      (L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2 := fun ν ↦ by
    have hstep := torusDist_add_single_le (M := n) (l.site - Pi.single ν 1) ν
    rw [sub_add_cancel, torusDist_comm] at hstep
    exact div_layerScale_sq_le_of_torusDist_le hL hΩ hsep zero_le_one (by linarith)
      (hstep.trans (by rw [one_mul]; exact hℓ1)) hα
  have hU : ∀ ν, (ν < l.dir →
        ‖((squareHolonomy (Pi.single · 1) W (l.site - Pi.single ν 1) ν l.dir : unitary A) : A) -
          1‖ ≤ (L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2 ∧
        ‖((squareHolonomy (Pi.single · 1) W l.site ν l.dir : unitary A) : A) - 1‖ ≤
          (L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2) ∧
      (l.dir < ν →
        ‖((squareHolonomy (Pi.single · 1) W (l.site - Pi.single ν 1) l.dir ν : unitary A) : A) -
          1‖ ≤ (L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2 ∧
        ‖((squareHolonomy (Pi.single · 1) W l.site l.dir ν : unitary A) : A) - 1‖ ≤
          (L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2) := fun ν ↦
    ⟨fun h ↦ ⟨(hW₁ ⟨l.site - Pi.single ν 1, ν, l.dir, h⟩).trans (hback ν),
        (hW₁ ⟨l.site, ν, l.dir, h⟩).trans hsite⟩,
      fun h ↦ ⟨(hW₁ ⟨l.site - Pi.single ν 1, l.dir, ν, h⟩).trans (hback ν),
        (hW₁ ⟨l.site, l.dir, ν, h⟩).trans hsite⟩⟩
  have h6 := norm_plaquetteDivergence_map_le (Pi.single · 1) ρ hC hρ 1 W l hU
  rw [abs_one, div_one] at h6
  have hsq : ((L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2) ^ 2 ≤
      (L : ℝ) ^ 4 * α ^ 2 / layerScale L k Ω l.site ^ 3 := by
    have h34 : layerScale L k Ω l.site ^ 3 ≤ layerScale L k Ω l.site ^ 4 :=
      pow_le_pow_right₀ hℓ1 (by norm_num)
    calc ((L : ℝ) ^ 2 * α / layerScale L k Ω l.site ^ 2) ^ 2 =
          (L : ℝ) ^ 4 * α ^ 2 / layerScale L k Ω l.site ^ 4 := by ring
      _ ≤ (L : ℝ) ^ 4 * α ^ 2 / layerScale L k Ω l.site ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hℓ0 3) h34
  calc ‖plaquetteDivergence (Pi.single · 1) 1 (fun l' ↦ ρ (W l')) l‖
      ≤ C * (2 * (α / layerScale L k Ω l.site ^ 3) + 2 * Fintype.card ι *
          ((L : ℝ) ^ 4 * α ^ 2 / layerScale L k Ω l.site ^ 3)) :=
        h6.trans (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left (hW₂ l) (by norm_num))
          (mul_le_mul_of_nonneg_left hsq (by positivity))) hC)
    _ = _ := by ring

open Multiscale in
/-- **The plaquette divergence of the adjoint field under the two scale conditions on the field**
(`selfAdjoint.adjointColour` on the coordinates of an orthonormal basis `b` of the self-adjoint
part): `‖D⋆ ∂(Ad W)(l)‖ ≤ C_b (2 + 2 d L⁴ α) α ℓ(l)⁻³` at every link,
`C_b = ∑_i ∑_j ‖τ‖ ‖b i‖ ‖b j‖`, under the hypotheses of
`norm_plaquetteDivergence_map_le_of_layerScale`. -/
theorem norm_plaquetteDivergence_adjointColour_le_of_layerScale {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {n : ℕ} [NeZero n] {L k : ℕ}
    (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) (W : LatticeLink (ι → ZMod n) ι → unitary A) {α : ℝ} (hα : 0 ≤ α)
    (hW₁ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2)
    (hW₂ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ α / layerScale L k Ω l.site ^ 3)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖plaquetteDivergence (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (Pi.single · 1) 1
      (fun l' : LatticeLink (ι → ZMod n) ι ↦ (selfAdjoint.adjointColour b τ hτ hb (W l') :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) l‖ ≤
      (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        (2 + 2 * Fintype.card ι * (L : ℝ) ^ 4 * α) * α / layerScale L k Ω l.site ^ 3 :=
  norm_plaquetteDivergence_map_le_of_layerScale (B := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    hL hΩ hsep hϱ (selfAdjoint.adjointColour b τ hτ hb)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    (fun u v ↦ selfAdjoint.norm_sum_adjointColour_sub_le b hτ hb univ u v) W hα hW₁ hW₂ l

open Multiscale in
open scoped Matrix.Norms.L2Operator in
/-- **The plaquette divergence of the traceless adjoint field under the two scale conditions on
the field** (`Matrix.tracelessAdjointColour`, the colour representation of `SU(n)` on the
coordinates of a basis `β` of the traceless self-adjoint matrices, `tr (β a β a') = c δ_{a a'}`,
`c ≠ 0`; `L²` operator norm): `‖D⋆ ∂(Ad W)(l)‖ ≤ C_β (2 + 2 d L⁴ α) α ℓ(l)⁻³` at every link,
`C_β = ∑_i ∑_j |c|⁻¹ |n| ‖β i‖ ‖β j‖`, under the hypotheses of
`norm_plaquetteDivergence_map_le_of_layerScale`. -/
theorem norm_plaquetteDivergence_tracelessAdjointColour_le_of_layerScale {m κ : Type*}
    [Fintype m] [DecidableEq m] [Fintype κ] [DecidableEq κ] {c : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint m))
    (hβ : ∀ a a', ((β a : Matrix m m ℂ) * β a').trace = if a = a' then c else 0) (hc : c ≠ 0)
    {n : ℕ} [NeZero n] {L k : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) (W : LatticeLink (ι → ZMod n) ι → unitary (Matrix m m ℂ)) {α : ℝ}
    (hα : 0 ≤ α)
    (hW₁ : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary (Matrix m m ℂ)) : Matrix m m ℂ) - 1‖ ≤
        α / layerScale L k Ω p.site ^ 2)
    (hW₂ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖plaquetteDivergence (Pi.single · 1) 1 W l‖ ≤ α / layerScale L k Ω l.site ^ 3)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖plaquetteDivergence (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (Pi.single · 1) 1
      (fun l' : LatticeLink (ι → ZMod n) ι ↦ (Matrix.tracelessAdjointColour β hβ hc (W l') :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) l‖ ≤
      (∑ i, ∑ j, ‖c‖⁻¹ * Fintype.card m * ‖(β i : Matrix m m ℂ)‖ * ‖(β j : Matrix m m ℂ)‖) *
        (2 + 2 * Fintype.card ι * (L : ℝ) ^ 4 * α) * α / layerScale L k Ω l.site ^ 3 :=
  norm_plaquetteDivergence_map_le_of_layerScale (B := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    hL hΩ hsep hϱ (Matrix.tracelessAdjointColour β hβ hc)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
    (fun u v ↦ Matrix.norm_sum_tracelessAdjointColour_sub_le hβ hc univ u v) W hα hW₁ hW₂ l

/-- info:
'LatticeGauge.norm_plaquetteDivergence_map_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_plaquetteDivergence_map_le
/-- info:
'LatticeGauge.norm_plaquetteDivergence_adjointColour_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_plaquetteDivergence_adjointColour_le
/-- info:
'LatticeGauge.norm_plaquetteDivergence_tracelessAdjointColour_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_plaquetteDivergence_tracelessAdjointColour_le
/-- info:
'LatticeGauge.norm_plaquetteDivergence_map_le_of_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteDivergence_map_le_of_layerScale
/-- info:
'LatticeGauge.norm_plaquetteDivergence_adjointColour_le_of_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteDivergence_adjointColour_le_of_layerScale
/-- info:
'LatticeGauge.norm_plaquetteDivergence_tracelessAdjointColour_le_of_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteDivergence_tracelessAdjointColour_le_of_layerScale

end LatticeGauge
