/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PlaquetteDivergenceColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourProjection

/-!
# The plaquette divergence of the adjoint field from the current

T. Bałaban's `D⋆ ∂U` (CMP 99 (1985), 75, (1.1)-(1.2); `plaquetteDivergence`) of the adjoint field
`Ad ∘ W` is controlled by the current `J_π` of `W` (CMP 109 (1987), (1.8); `current`) and the
squares of the plaquette defects through the link, for every projection `π` that commutators do
not see (`τ (⁅x, y⁆ π w) = τ (⁅x, y⁆ w)`): the linear part of `Ad` at `1` reads the increment only
through commutators (`selfAdjoint.norm_sum_adjointColour_sub_le_of_proj`), and the linear part of
`D⋆ ∂W` is `i J` (`norm_plaquetteDivergence_sub_le`) with `J_π = π J`. For `U(n)` backgrounds the
trace part of `J` is not controlled by `J_π`; `Ad` does not see it.

* `norm_plaquetteDivergence_map_le_of_proj`: for every homomorphism `ρ` whose cancellation bound
  reads `π` on the linear term, `‖D⋆ ∂(ρ ∘ U)(l)‖ ≤ C (2 ‖π D⋆ ∂U(l)‖ + 4 d a² / |η|)` under the
  plaquette bound `a` at the link;
* `norm_plaquetteDivergence_adjointColour_le_of_proj`: the case of the adjoint representation;
* `norm_proj_plaquetteDivergence_le_of_current`: `‖π D⋆ ∂U(l)‖ ≤ ‖J_π(l)‖ + ‖π‖ d ε²` at unit
  spacing, for staple transports within `ε` of `1`;
* `norm_plaquetteDivergence_adjointColour_le_of_current`: on a separated multiscale geometry, under
  `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` and `‖J_π(l)‖ ≤ ε_J ℓ(l)⁻³`,
  `‖D⋆ ∂(Ad ∘ W)(l)‖ ≤ C_b (2 ε_J + (2 ‖π‖ + 4) d L⁴ ε²) ℓ(l)⁻³`: the bound of `D⋆ ∂` of the
  represented background read from the plaquettes and the current of the background.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {X ι A B : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [CStarAlgebra B]

/-- **The plaquette divergence of a represented field through a projection** (T. Bałaban,
CMP 99 (1985), 75, (1.1)-(1.2), `D⋆ ∂U` at the link `l`, spacing `η`): if a monoid homomorphism
`ρ` of the unitary groups satisfies
`‖∑_ν (ρ u_ν - ρ v_ν)‖ ≤ C (2 ‖π ∑_ν (u_ν - v_ν)‖ + 2 ∑_ν (‖u_ν - 1‖² + ‖v_ν - 1‖²))` with
`C ≥ 0` and a complex-linear `π`, and the two plaquettes of every plane `(ν, μ)` through
`l = ⟨x, μ⟩` (base sites `x` and `x - e ν`) have `‖U(∂p) - 1‖ ≤ a`, then
`‖D⋆ ∂(ρ ∘ U)(l)‖ ≤ C (2 ‖π D⋆ ∂U(l)‖ + 4 d a² / |η|)`, `d = |ι|`. Proof: as
`norm_plaquetteDivergence_map_le`, with `π` on the linear term. -/
theorem norm_plaquetteDivergence_map_le_of_proj (e : ι → X) (ρ : unitary A →* unitary B)
    {C : ℝ} (hC : 0 ≤ C) (proj : A →L[ℂ] A)
    (hρ : ∀ u v : ι → unitary A, ‖∑ ν, (((ρ (u ν) : unitary B) : B) - ρ (v ν))‖ ≤
      C * (2 * ‖proj (∑ ν, ((u ν : A) - v ν))‖ +
        2 * ∑ ν, (‖(u ν : A) - 1‖ ^ 2 + ‖(v ν : A) - 1‖ ^ 2)))
    (η : ℝ) (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) {a : ℝ}
    (hU : ∀ ν, (ν < l.dir →
        ‖((squareHolonomy e U (l.site - e ν) ν l.dir : unitary A) : A) - 1‖ ≤ a ∧
          ‖((squareHolonomy e U l.site ν l.dir : unitary A) : A) - 1‖ ≤ a) ∧
      (l.dir < ν →
        ‖((squareHolonomy e U (l.site - e ν) l.dir ν : unitary A) : A) - 1‖ ≤ a ∧
          ‖((squareHolonomy e U l.site l.dir ν : unitary A) : A) - 1‖ ≤ a)) :
    ‖plaquetteDivergence e η (fun l' ↦ ρ (U l')) l‖ ≤
      C * (2 * ‖proj (plaquetteDivergence e η U l)‖ + 4 * Fintype.card ι * a ^ 2 / |η|) := by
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
    _ ≤ |η|⁻¹ * (C * (2 * ‖proj (∑ ν, ((u ν : A) - v ν))‖ +
          2 * (2 * Fintype.card ι * a ^ 2))) :=
      mul_le_mul_of_nonneg_left ((hρ u v).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hQ zero_le_two)) hC)) hη
    _ = C * (2 * (|η|⁻¹ * ‖proj (∑ ν, ((u ν : A) - v ν))‖) +
          4 * Fintype.card ι * a ^ 2 / |η|) := by
      ring
    _ = _ := by
      rw [hpU, ContinuousLinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs, abs_inv]

/-- **The plaquette divergence of the adjoint field through a projection that commutators do not
see** (`selfAdjoint.adjointColour` on the coordinates of an orthonormal basis `b` of the
self-adjoint part; `τ (⁅x, y⁆ π w) = τ (⁅x, y⁆ w)`): under the plaquette bound `a` at the link,
`‖D⋆ ∂(Ad U)(l)‖ ≤ C_b (2 ‖π D⋆ ∂U(l)‖ + 4 d a² / |η|)`, `C_b = ∑_i ∑_j ‖τ‖ ‖b i‖ ‖b j‖`. -/
theorem norm_plaquetteDivergence_adjointColour_le_of_proj {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y w : A, τ (⁅x, y⁆ * proj w) = τ (⁅x, y⁆ * w)) (e : ι → X) (η : ℝ)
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
        (2 * ‖proj (plaquetteDivergence e η U l)‖ + 4 * Fintype.card ι * a ^ 2 / |η|) :=
  norm_plaquetteDivergence_map_le_of_proj (B := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) e
    (selfAdjoint.adjointColour b τ hτ hb)
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity) proj
    (fun u v ↦ selfAdjoint.norm_sum_adjointColour_sub_le_of_proj b hτ hb proj hproj univ u v) η U
    l hU

/-- **`π D⋆ ∂U` and the current with `π`** (unit spacing; T. Bałaban, CMP 99 (1985), 75, (1.1),
and CMP 109 (1987), (1.8)): if the staple transports of `l` are within `ε` of `1`, then
`‖π D⋆ ∂U(l)‖ ≤ ‖J_π(l)‖ + ‖π‖ d ε²`. Proof: `norm_plaquetteDivergence_sub_le` at `η = 1`
(`‖D⋆ ∂U - i J‖ ≤ d ε²`, `J` the current with `π = id`) and `J_π = π J` (`current` is a sum of
terms `π (Im S)`). -/
theorem norm_proj_plaquetteDivergence_le_of_current (e : ι → X) (proj : A →L[ℂ] A)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) {ε : ℝ}
    (hS : ∀ ν b, ‖((pathHolonomy e U l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ ε) :
    ‖proj (plaquetteDivergence e 1 U l)‖ ≤
      ‖current e proj 1 U l‖ + ‖proj‖ * (Fintype.card ι * ε ^ 2) := by
  have h := norm_plaquetteDivergence_sub_le e one_pos U l hS
  simp only [one_pow, one_smul, inv_one, one_mul] at h
  have hJ : current e proj 1 U l = proj (current e (ContinuousLinearMap.id ℂ A) 1 U l) := by
    simp only [current, ContinuousLinearMap.map_smul_of_tower, map_sum,
      ContinuousLinearMap.id_apply]
  have hsplit : proj (plaquetteDivergence e 1 U l) =
      proj (plaquetteDivergence e 1 U l -
        Complex.I • current e (ContinuousLinearMap.id ℂ A) 1 U l) +
        Complex.I • current e proj 1 U l := by
    rw [map_sub, map_smul, hJ, sub_add_cancel]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, add_comm]
  exact add_le_add le_rfl ((proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

open Multiscale in
/-- **The plaquette divergence of the adjoint field from the plaquettes and the current of the
background** (the bound `‖D⋆ ∂(Ad ∘ W)(l)‖ ≤ α ℓ(l)⁻³` of the represented background, read from
the background's own plaquettes and current; T. Bałaban, CMP 99 (1985), 75, (1.1)-(1.2), and
CMP 109 (1987), (1.8)): on a multiscale geometry separated by `ϱ ≥ 2 L`, for a trace `τ` with an
orthonormal basis `b` and a complex-linear `π` with `τ (⁅x, y⁆ π w) = τ (⁅x, y⁆ w)`, if
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²` for every plaquette and `‖J_π(l)‖ ≤ ε_J ℓ(l)⁻³` for every link (unit
spacing), then
`‖D⋆ ∂(Ad ∘ W)(l)‖ ≤ C_b (2 ε_J + (2 ‖π‖ + 4) d L⁴ ε²) ℓ(l)⁻³`, `C_b = ∑_i ∑_j ‖τ‖ ‖b i‖ ‖b j‖`.
Proof: the plaquettes and the staples through `l` are within `L² ε ℓ(l)⁻²` of `1`
(`div_layerScale_sq_le_of_torusDist_le`, `norm_pathHolonomy_stapleWord_sub_one_le`),
`norm_plaquetteDivergence_adjointColour_le_of_proj`, `norm_proj_plaquetteDivergence_le_of_current`
and `(L² ε ℓ⁻²)² ≤ L⁴ ε² ℓ⁻³` (`ℓ ≥ 1`). -/
theorem norm_plaquetteDivergence_adjointColour_le_of_current {κ : Type*} [Fintype κ]
    [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y w : A, τ (⁅x, y⁆ * proj w) = τ (⁅x, y⁆ * w)) {n : ℕ} [NeZero n] {L k : ℕ}
    (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) (W : LatticeLink (ι → ZMod n) ι → unitary A) {ε εJ : ℝ}
    (hε : 0 ≤ ε)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L k Ω p.site ^ 2)
    (hJ : ∀ l : LatticeLink (ι → ZMod n) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W l‖ ≤
        εJ / layerScale L k Ω l.site ^ 3)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖plaquetteDivergence (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (Pi.single · 1) 1
      (fun l' : LatticeLink (ι → ZMod n) ι ↦ (selfAdjoint.adjointColour b τ hτ hb (W l') :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) l‖ ≤
      (∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        (2 * εJ + (2 * ‖proj‖ + 4) * Fintype.card ι * (L : ℝ) ^ 4 * ε ^ 2) /
          layerScale L k Ω l.site ^ 3 := by
  have hℓ1 : 1 ≤ layerScale L k Ω l.site := one_le_layerScale hL _
  have hℓ0 : 0 < layerScale L k Ω l.site := by linarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hsite : ε / layerScale L k Ω l.site ^ 2 ≤
      (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left hε (one_le_pow₀ hL1)) (pow_pos hℓ0 2).le
  have hback : ∀ ν : ι, ε / layerScale L k Ω (l.site - Pi.single ν 1) ^ 2 ≤
      (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 := fun ν ↦ by
    have hstep := torusDist_add_single_le (M := n) (l.site - Pi.single ν 1) ν
    rw [sub_add_cancel, torusDist_comm] at hstep
    exact div_layerScale_sq_le_of_torusDist_le hL hΩ hsep zero_le_one (by linarith)
      (hstep.trans (by rw [one_mul]; exact hℓ1)) hε
  have hU : ∀ ν, (ν < l.dir →
        ‖((squareHolonomy (Pi.single · 1) W (l.site - Pi.single ν 1) ν l.dir : unitary A) : A) -
          1‖ ≤ (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 ∧
        ‖((squareHolonomy (Pi.single · 1) W l.site ν l.dir : unitary A) : A) - 1‖ ≤
          (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2) ∧
      (l.dir < ν →
        ‖((squareHolonomy (Pi.single · 1) W (l.site - Pi.single ν 1) l.dir ν : unitary A) : A) -
          1‖ ≤ (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 ∧
        ‖((squareHolonomy (Pi.single · 1) W l.site l.dir ν : unitary A) : A) - 1‖ ≤
          (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2) := fun ν ↦
    ⟨fun h ↦ ⟨(hW ⟨l.site - Pi.single ν 1, ν, l.dir, h⟩).trans (hback ν),
        (hW ⟨l.site, ν, l.dir, h⟩).trans hsite⟩,
      fun h ↦ ⟨(hW ⟨l.site - Pi.single ν 1, l.dir, ν, h⟩).trans (hback ν),
        (hW ⟨l.site, l.dir, ν, h⟩).trans hsite⟩⟩
  have ha : 0 ≤ (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 := by positivity
  have hS : ∀ ν bb, ‖((pathHolonomy (Pi.single · 1) W l.site (stapleWord l.dir ν bb) :
      unitary A) : A) - 1‖ ≤ (L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2 := fun ν bb ↦
    norm_pathHolonomy_stapleWord_sub_one_le (Pi.single · 1) W l.site l.dir ν ha
      (fun p hp ↦ by
        rcases hp with hp | hp
        · exact (hW p).trans (by rw [hp]; exact hsite)
        · exact (hW p).trans (by rw [hp]; exact hback ν)) bb
  have h6 := norm_plaquetteDivergence_adjointColour_le_of_proj b hτ hb proj hproj
    (Pi.single · 1) 1 W l hU
  rw [abs_one, div_one] at h6
  have h7 := norm_proj_plaquetteDivergence_le_of_current (Pi.single · 1) proj W l hS
  have hsq : ((L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2) ^ 2 ≤
      (L : ℝ) ^ 4 * ε ^ 2 / layerScale L k Ω l.site ^ 3 := by
    have h34 : layerScale L k Ω l.site ^ 3 ≤ layerScale L k Ω l.site ^ 4 :=
      pow_le_pow_right₀ hℓ1 (by norm_num)
    calc ((L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2) ^ 2 =
          (L : ℝ) ^ 4 * ε ^ 2 / layerScale L k Ω l.site ^ 4 := by ring
      _ ≤ (L : ℝ) ^ 4 * ε ^ 2 / layerScale L k Ω l.site ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hℓ0 3) h34
  have hCb : 0 ≤ ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have h8 : ‖proj (plaquetteDivergence (Pi.single · 1) 1 W l)‖ ≤
      εJ / layerScale L k Ω l.site ^ 3 +
        ‖proj‖ * (Fintype.card ι * ((L : ℝ) ^ 4 * ε ^ 2 / layerScale L k Ω l.site ^ 3)) :=
    h7.trans (add_le_add (hJ l)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hd) (norm_nonneg _)))
  have h9 : 4 * (Fintype.card ι : ℝ) * ((L : ℝ) ^ 2 * ε / layerScale L k Ω l.site ^ 2) ^ 2 ≤
      4 * Fintype.card ι * ((L : ℝ) ^ 4 * ε ^ 2 / layerScale L k Ω l.site ^ 3) :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  refine h6.trans ((mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left h8 zero_le_two) h9) hCb).trans_eq ?_)
  ring

end LatticeGauge

/-- info:
'LatticeGauge.norm_plaquetteDivergence_map_le_of_proj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteDivergence_map_le_of_proj

/-- info:
'LatticeGauge.norm_plaquetteDivergence_adjointColour_le_of_proj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteDivergence_adjointColour_le_of_proj

/-- info:
'LatticeGauge.norm_proj_plaquetteDivergence_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_proj_plaquetteDivergence_le_of_current

/-- info:
'LatticeGauge.norm_plaquetteDivergence_adjointColour_le_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_plaquetteDivergence_adjointColour_le_of_current
