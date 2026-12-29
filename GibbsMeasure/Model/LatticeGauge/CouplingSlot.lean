/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.KulkarniNomizu

/-!
# The coupling slot of the effective action: plaquette weights

The coupling enters the Wilson action through a weight on the plaquettes: the **weighted action**
`A(w, U) = ∑_p w(p) f(U(∂p))` (`weightedAction`, [CA]'s `A(φ, U)`), `f` the plaquette energy. A
constant weight is the coupling slot of the scalar runs; a constant shift `ζ` of the inverse
coupling is `A(ζ, ·)`. A tensor slot of type `𝖵₃` is the plaquette weight read off the curvature
form `𝖳³(h) = h ⊙ δ` on the plaquette's own pair of directions,
`c_h(p) = (h ⊙ δ)_{αβαβ} = h_{αα} + h_{ββ}` (`typedSlotWeight`, `typedSlotWeight_eq`), `α < β`
the directions of `p`.

The four entries through which, by [CA] Proposition 10.4:prop-typed-step, the inputs of the
one-lattice Lipschitz step read the coupling slot are properties of the weight map `w ↦ A(w, ·)`:

* **weights and expansions**: `A(w, U)` is linear in `w` (`weightedActionₗ`), so the dialled
  weight `x − ζ − λ c` expands as `A(x) − ζ A(1) − λ A(c)` (`weightedAction_sub_smul`), and the
  constant weight is the plaquette action (`weightedAction_const`);
* **the shift of the Wilson weight**: for `f ≥ 0`, `|A(w, U)| ≤ sup |w| · ∑_p f(U(∂p))`
  (`norm_weightedAction_le`), the weight read only through `sup |w|`;
* **equivariance on non-invariant weights**: a cubical bijection `τ` of the lattice carries the
  weight with the plaquettes, `A(w, τ U) = A(w ∘ τ_*, U)` (`weightedAction_cubicalTransformation`),
  for a class function `f` invariant under inversion; the tensor slot is equivariant,
  `c_{r h}(τ_* p) = c_h(p)` for a signed permutation `r` with permutation part `σ`
  (`typedSlotWeight_congrAct_plaquetteMap`).

The proviso of [CA] Proposition 10.4:prop-typed-step is that the proofs of the one-lattice
Lipschitz step read the coupling slot only through these entries. That step is not yet a Lean
object; when it is stated with the coupling slot as a plaquette weight `w`, bounded through
`sup |w|`, the typed step is its instance at `w = x − ζ − λ c_{μ(·)}`, and the proviso holds by
construction.
-/

@[expose] public section

noncomputable section

open Finset

namespace LatticeGauge

variable {X ι G : Type*} [AddCommGroup X] [LinearOrder ι] [Group G]

section Weighted

variable [Fintype (LatticePlaquette X ι)] (e : ι → X) (f : G → ℝ)

/-- **The weighted action** `A(w, U) = ∑_p w(p) f(U(∂p))`: the plaquette action with a
plaquette-dependent coupling slot. -/
def weightedAction (w : LatticePlaquette X ι → ℂ) (U : LatticeLink X ι → G) : ℂ :=
  ∑ p, w p * f (plaquetteHolonomy e U p)

/-- The weighted action is linear in the weight. -/
def weightedActionₗ (U : LatticeLink X ι → G) : (LatticePlaquette X ι → ℂ) →ₗ[ℂ] ℂ where
  toFun w := weightedAction e f w U
  map_add' w w' := by
    simp only [weightedAction, Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' c w := by
    simp only [weightedAction, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply, mul_assoc]

/-- **The weight-linear expansion of a dialled weight**: `A(x − ζ − λ c) = A(x) − ζ A(1) − λ A(c)`
for constants `ζ`, `λ`. -/
theorem weightedAction_sub_smul (x c : LatticePlaquette X ι → ℂ) (ζ t : ℂ)
    (U : LatticeLink X ι → G) :
    weightedAction e f (x - (fun _ ↦ ζ) - t • c) U =
      weightedAction e f x U - ζ * weightedAction e f (fun _ ↦ 1) U -
        t * weightedAction e f c U := by
  simp only [weightedAction, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, sum_sub_distrib,
    mul_sum, one_mul, mul_assoc]

/-- A constant weight is the plaquette action. -/
theorem weightedAction_const (c : ℂ) (U : LatticeLink X ι → G) :
    weightedAction e f (fun _ ↦ c) U = c * ∑ p, (f (plaquetteHolonomy e U p) : ℂ) := by
  simp only [weightedAction, mul_sum]

/-- **The shift of the Wilson weight reads the weight through its supremum**: for a nonnegative
plaquette energy and `|w| ≤ M`, `|A(w, U)| ≤ M ∑_p f(U(∂p))`. -/
theorem norm_weightedAction_le (hf : ∀ g, 0 ≤ f g) {w : LatticePlaquette X ι → ℂ} {M : ℝ}
    (hw : ∀ p, ‖w p‖ ≤ M) (U : LatticeLink X ι → G) :
    ‖weightedAction e f w U‖ ≤ M * ∑ p, f (plaquetteHolonomy e U p) := by
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _)]
  exact mul_le_mul_of_nonneg_right (hw p) (hf _)

/-- **Equivariance on non-invariant weights**: a cubical bijection carries the weight with the
plaquettes, `A(w, τ U) = A(w ∘ τ_*, U)`, for a class function invariant under inversion. -/
theorem weightedAction_cubicalTransformation [MeasurableSpace G] [MeasurableInv G]
    {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
    (hφ : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i))
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (w : LatticePlaquette X ι → ℂ) (U : LatticeLink X ι → G) :
    weightedAction e f w ((cubicalTransformation (G := G) e φ σ s).toFun U) =
      weightedAction e f (w ∘ plaquetteMap e φ σ s) U := by
  rw [weightedAction, ← (plaquetteMap e φ σ s).sum_comp]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [apply_plaquetteHolonomy_plaquetteMap hφ hconj hinv U p]
  rfl

end Weighted

/-! ### The tensor slot of type `𝖵₃` -/

section Typed

variable {R : Type*} [Field R]

/-- **The plaquette weight of a tensor slot**: the curvature form `h ⊙ δ` read on the plaquette's
own pair of directions, `(h ⊙ δ)_{αβαβ}`. -/
def typedSlotWeight (h : Matrix ι ι R) (p : LatticePlaquette X ι) : R :=
  SignedPerm.kulkarniNomizu h p.dir1 p.dir2 p.dir1 p.dir2

omit [AddCommGroup X] in
/-- The tensor-slot weight is `h_{αα} + h_{ββ}`, `α < β` the directions of the plaquette
([CA]'s `𝖳³(h) = ∑_{α<β} (h_α + h_β) E_{αβ}^{⊙2}`). -/
theorem typedSlotWeight_eq (h : Matrix ι ι R) (p : LatticePlaquette X ι) :
    typedSlotWeight h p = h p.dir1 p.dir1 + h p.dir2 p.dir2 := by
  have hne := p.dir1_lt_dir2.ne
  simp [typedSlotWeight, SignedPerm.kulkarniNomizu_apply, hne, Ne.symm hne]

/-- **The tensor slot is equivariant**: for a signed permutation `r` with permutation part `σ`
and any cubical bijection along `σ`, `c_{r h}(τ_* p) = c_h(p)`. -/
theorem typedSlotWeight_congrAct_plaquetteMap [Fintype ι] (e : ι → X) (r : SignedPerm ι)
    (φ : X ≃ X) (s : ι → ℤˣ) (h : Matrix ι ι R) (p : LatticePlaquette X ι) :
    typedSlotWeight (SignedPerm.congrAct r h) (plaquetteMap e φ r.right s p) =
      typedSlotWeight h p := by
  have hsq : ∀ i, ((r.left i : ℤ) : R) * ((r.left i : ℤ) : R) = 1 := fun i ↦
    SignedPerm.left_cast_mul_self r i
  have key : ∀ a b : ι, SignedPerm.kulkarniNomizu (SignedPerm.congrAct r h) (r.right a)
      (r.right b) (r.right a) (r.right b) = SignedPerm.kulkarniNomizu h a b a b := fun a b ↦ by
    rw [SignedPerm.kulkarniNomizu_congrAct]
    simp only [SignedPerm.tensorAct4, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    linear_combination (SignedPerm.kulkarniNomizu h a b a b *
      ((r.left (r.right b) : ℤ) : R) * ((r.left (r.right b) : ℤ) : R)) * hsq (r.right a) +
      SignedPerm.kulkarniNomizu h a b a b * hsq (r.right b)
  rw [typedSlotWeight, plaquetteMap_apply]
  rcases lt_or_gt_of_ne (r.right.injective.ne p.dir1_lt_dir2.ne) with hlt | hgt
  · rw [LatticePlaquette.ofNe_eq_of_lt _ hlt rfl rfl rfl]
    exact key p.dir1 p.dir2
  · rw [LatticePlaquette.ofNe_eq_of_gt _ hgt rfl rfl rfl]
    change SignedPerm.kulkarniNomizu (SignedPerm.congrAct r h) (r.right p.dir2) (r.right p.dir1)
      (r.right p.dir2) (r.right p.dir1) = SignedPerm.kulkarniNomizu h p.dir1 p.dir2 p.dir1 p.dir2
    rw [key p.dir2 p.dir1]
    simp only [SignedPerm.kulkarniNomizu_apply]
    ring

end Typed

end LatticeGauge
