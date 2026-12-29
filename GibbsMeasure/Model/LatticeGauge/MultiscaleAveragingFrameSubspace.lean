/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.InvariantColour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjRepRestrictColour
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariant

/-!
# The averaging frames of the colour of a stable subspace

T. Bałaban, CMP 99 (1985), 389, works with fields in `𝔤 = Lie(G)` for a compact `G ⊂ U(N)`
(Introduction, §3, `L²(Ω₀, 𝔤)`). For a field `W` whose links stabilise a real subspace `𝔤` of
the colour algebra, the colour of `𝔤` at the link `l` is the unitary operator of `x ↦ W(l) x W(l)⋆`
on `𝔤` in the coordinates of a trace-orthonormal basis `b`
(`LinearMap.toEuclideanUnitary (Unitary.conjRep ℝ A (W l)).restrict`). This file reads the
averaging frames of `MultiscaleAveragingFrame` at that colour:

* `norm_plaquetteHolonomy_toEuclideanUnitary_restrict_conjRep_sub_one_le`: the plaquette
  holonomies of the colour field are within `4 ∑_a ∑_a' ‖τ‖ ‖b a‖ ‖b a'‖ ‖W(∂p) - 1‖` of `1`
  (the stabilisers of `𝔤` form a group, on which the colour is a homomorphism);
* `exists_isUniformAveragingFrame_contourFrame_subrepresentation`: for `𝔤` invariant under every
  unitary (`Submodule.IsUnitaryConjInvariant`: the self-adjoint and the traceless self-adjoint
  matrices), the frames of the tower of the field represented by the colour of `𝔤` are uniformly
  averaging, every constant chosen before the torus, the depth, the geometry and the field.
-/

@[expose] public section

open Real Finset

namespace LatticeGauge

open Multiscale Abelian

variable {ι A κ : Type*} [LinearOrder ι] [CStarAlgebra A] {𝔤 : Submodule ℝ A} [Fintype κ]
  [DecidableEq κ] (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

/-- The colour of the stable subspace along the field `W`. -/
local notation "𝒱" W:arg hW:arg => fun l ↦ LinearMap.toEuclideanUnitary
  (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hW l)) b
  (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb (hW l))

/-- **The plaquettes of the colour of a stable subspace**: if every link of `W` stabilises `𝔤`,
the holonomy of the colour field around `p` is within
`4 ∑_a ∑_a' ‖τ‖ ‖b a‖ ‖b a'‖ ‖W(∂p) - 1‖` of `1`. -/
theorem norm_plaquetteHolonomy_toEuclideanUnitary_restrict_conjRep_sub_one_le {X : Type*}
    [AddCommGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l))) (p : LatticePlaquette X ι) :
    ‖((plaquetteHolonomy e (𝒱 W hW) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      (4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
        ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ := by
  have : FiniteDimensional ℝ 𝔤 := Module.Finite.of_basis b
  let S : Subgroup (unitary A) :=
    { carrier := {u | 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u)}
      mul_mem' := by
        intro u v hu hv
        change 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u) at hu
        change 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A v) at hv
        change 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (u * v))
        intro x hx
        rw [Submodule.mem_comap, map_mul]
        exact Submodule.mem_comap.1 (hu (Submodule.mem_comap.1 (hv hx)))
      one_mem' := by
        change 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A 1)
        intro x hx
        rw [Submodule.mem_comap, map_one]
        exact hx
      inv_mem' := by
        intro u hu
        change 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u) at hu
        change 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u⁻¹)
        obtain ⟨T, -, hT⟩ := Unitary.exists_linearIsometryEquiv_restrict_conjRep hu
        rw [Unitary.le_comap_conjRep_iff]
        intro x hx
        simp only [← Unitary.star_eq_inv, Unitary.coe_star, star_star]
        have h := (T.symm ⟨x, hx⟩).2
        rw [hT] at h
        exact h }
  let ρS : Representation ℝ S 𝔤 :=
    Representation.subrepresentation ((Unitary.conjRep ℝ A).comp S.subtype) 𝔤
      fun g ↦ (g.2 : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A g))
  let V := Representation.toEuclideanUnitary ρS b fun g ↦
    Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb
      (g.2 : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A g))
  let W' : LatticeLink X ι → S := fun l ↦ ⟨W l, hW l⟩
  have h1 : plaquetteHolonomy e W p = S.subtype (plaquetteHolonomy e W' p) :=
    (map_plaquetteHolonomy S.subtype W' p).symm
  have h2 : plaquetteHolonomy e (𝒱 W hW) p = V (plaquetteHolonomy e W' p) :=
    (map_plaquetteHolonomy V W' p).symm
  rw [h2, h1]
  exact Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
    ((plaquetteHolonomy e W' p).2 :
      𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A ((plaquetteHolonomy e W' p : S) : unitary A)))

variable [Fintype ι] {L : ℕ} [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b hτ hb

/-- **The averaging frames of the colour of an invariant subspace** (the (0.4) instance of
`exists_isUniformAveragingFrame_contourFrame` at `𝔤`): for `L ≥ 2` and `a > 0` there are
`γ, ε₁ > 0` and `ϱ` such that the frames `contourFrame` of the tower of the field, represented by
the colour `ρ𝔤` of `𝔤` (the kernel `gaugeAverageKernel … ρ𝔤`), are uniformly averaging with error
constant `4 (∑_a ∑_a' ‖τ‖ ‖b a‖ ‖b a'‖) gaugeAverageConst d L²`. At `𝔤 = selfAdjoint.submodule ℝ A`
the colour is `selfAdjoint.adjointColour` (`selfAdjoint.adjointColour_eq_toEuclideanUnitary`). -/
theorem exists_isUniformAveragingFrame_contourFrame_subrepresentation [Nonempty ι] [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ ε₁ ϱ : ℝ, 0 < γ ∧ 0 < ε₁ ∧
      IsUniformAveragingFrame (ι := ι) L 0 (MonoidHom.id (unitary A)) ρ𝔤 a γ ε₁ ϱ
        ((4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
          gaugeAverageConst (Fintype.card ι) * L ^ 2)
        (fun N K F U j x ↦ contourFrame _ L N K F U j x ρ𝔤) :=
  exists_isUniformAveragingFrame_contourFrame ρ𝔤 (by positivity)
    (fun u ↦ Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
      (Submodule.IsUnitaryConjInvariant.le_comap u)) hL ha

end LatticeGauge
