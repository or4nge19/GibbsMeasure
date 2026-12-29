/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisTwistChain
public import GibbsMeasure.Model.AbelianGauge.HalfCellChain
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.SigmaCollarBasis
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.BasisRepr

/-!
# The fold Hölder inequality for the straightening along `x₁`

[LP1] `prop:slab-fold-holder` for a twisted torus `𝕋` cut along `x₁` and its straightening `𝕋⁰`.
The folded partition functions of `𝕋⁰` are nonnegative
(`integral_photonFermionWeight_axisFold_nonneg`), and
`|Z_𝕋[G_1 ⋯ G_{2k+2}]|^{2k+2} ≤ ∏_l Z_{𝕋⁰}[fold G_l]`
(`abs_integral_photonFermionWeight_axisTwist_pow_le`). The chamber functional of `𝕋` is the trace
of the slab operators of its twisted chain (`integral_photonFermionWeight_axisTwist_eq_tsum_inner`);
the cycle Hölder inequality with the closing `U = 1`
(`ContinuousLinearMap.enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one`) sees only
`𝔖_l⋆ 𝔖_l = 𝔖[Y_l]⋆ 𝔖[Y_l]` (`adjoint_mul_axisTwistOp`), whose fold trace is the folded
partition function of `𝕋⁰` (`integral_photonFermionWeight_axisFold_eq`), a nonnegative real
(`ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq`). The traces are taken in a countable
Hilbert basis of the collar space (`exists_countable_hilbertBasis_sigmaCollar`), with the discrete
σ-algebra on the crossing modes; the chamber sites of a key and of a block are finite
(`finite_keySite`, `finite_chainBlockSite`).

The same for Grassmann insertions of any parity: the folded factors are nonnegative reals
(`chamberFunctional_axisFold_nonneg`) and `|Z_𝕋[Φ]|^{2k+2} ≤ ∏_l |Z_{𝕋⁰}[Φ_l]|`
(`norm_chamberFunctional_axisTwist_pow_le`), from `chamberFunctional_axisTwist_eq_tsum_inner` and
`chamberFunctional_axisFold_eq`. In the Pauli frame `γ_μ = diag(σ_μ, -σ_μ)`, with the folds by the
reflection `Θ` of [LP1] `eq:reg-grassmann-reflection` (`chamberFunctional_axisFold_nonneg_pauli`,
`norm_chamberFunctional_axisTwist_pow_le_pauli`), by the Hadamard rotation of the spinor generators
block by block (`ExteriorAlgebra.map_pairMap_one_kronecker_map_extendByZero`,
`injOn_chamberProj_axisTwistChain`, `axisSlabReflIns_map_hadamard`). The straightening
`D(a, 2a, c) → C(a, 4a, c)` along `x₁` at site walls: for photon insertions
(`abs_integral_photonFermionWeight_diagTorus_axis_pow_le`) and for Grassmann insertions in the
Pauli frame (`exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `eq:slab-schatten-holder`, `prop:slab-fold-holder`, `eq:slab-chessboard-coordinate`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra
open Filter Topology
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The Hadamard rotation of the spinor generators on the slabs of a chain along `x₁` -/

section Pauli

open scoped Kronecker

/-- **A diagonal matrix depending only on the sites commutes with a spin matrix at every site**:
`diag(g) (1 ⊗ A) = (1 ⊗ A) diag(g)` on the sites `(y, σ)`, `y ∈ s`, if `g z` depends only on
`z.1.1`. -/
theorem _root_.Matrix.diagonal_mul_submatrix_one_kronecker {α β R : Type*} [DecidableEq α]
    [DecidableEq β] [CommSemiring R] {s : Set α} [Fintype {z : α × β // z.1 ∈ s}]
    {g : {z : α × β // z.1 ∈ s} → R}
    (hg : ∀ z z', z.1.1 = z'.1.1 → g z = g z') (A : Matrix β β R) :
    Matrix.diagonal g * ((1 : Matrix α α R) ⊗ₖ A).submatrix
        (Subtype.val : {z : α × β // z.1 ∈ s} → α × β)
          (Subtype.val : {z : α × β // z.1 ∈ s} → α × β) =
      ((1 : Matrix α α R) ⊗ₖ A).submatrix
        (Subtype.val : {z : α × β // z.1 ∈ s} → α × β)
          (Subtype.val : {z : α × β // z.1 ∈ s} → α × β) * Matrix.diagonal g := by
  ext z z'
  simp only [diagonal_mul, mul_diagonal, submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  split_ifs with h
  · rw [hg z z' h]
    ring
  · simp

/-- **A spin substitution at every site commutes with a gauge of the sites** on the exterior
algebra: `ℓ_{U, W} (g_* x) = g_* (ℓ_{U, W} x)`, `ℓ_{U, W} = pairMap (1 ⊗ U) (1 ⊗ W)` on the sites
`(y, σ)`, `y ∈ s`, and `g_* = pairMap diag(g) diag(g)` for `g` depending only on `y`
(`Matrix.diagonal_mul_submatrix_one_kronecker`). -/
theorem _root_.ExteriorAlgebra.map_pairMap_one_kronecker_map_pairMap_diagonal {α β R : Type*}
    [DecidableEq α] [DecidableEq β] [CommRing R] {s : Set α} [Fintype {z : α × β // z.1 ∈ s}]
    [LinearOrder {z : α × β // z.1 ∈ s}] {g : {z : α × β // z.1 ∈ s} → R}
    (hg : ∀ z z', z.1.1 = z'.1.1 → g z = g z') (U W : Matrix β β R)
    (x : ExteriorAlgebra R ({z : α × β // z.1 ∈ s} ×ₗ Fin 2 → R)) :
    ExteriorAlgebra.map (pairMap (((1 : Matrix α α R) ⊗ₖ U).submatrix Subtype.val Subtype.val)
        (((1 : Matrix α α R) ⊗ₖ W).submatrix Subtype.val Subtype.val))
      (ExteriorAlgebra.map (pairMap (Matrix.diagonal g) (Matrix.diagonal g)) x) =
    ExteriorAlgebra.map (pairMap (Matrix.diagonal g) (Matrix.diagonal g))
      (ExteriorAlgebra.map (pairMap (((1 : Matrix α α R) ⊗ₖ U).submatrix Subtype.val Subtype.val)
        (((1 : Matrix α α R) ⊗ₖ W).submatrix Subtype.val Subtype.val)) x) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, pairMap_comp_pairMap, pairMap_comp_pairMap,
    Matrix.diagonal_mul_submatrix_one_kronecker hg, Matrix.diagonal_mul_submatrix_one_kronecker hg]

/-- **A spin substitution at every site commutes with the extension by zero along a placement
injective on the sites**, on the exterior algebra (`pairMap_one_kronecker_comp_extendByZero`). -/
theorem _root_.ExteriorAlgebra.map_pairMap_one_kronecker_map_extendByZero {R Y Z s : Type*}
    [CommRing R] [DecidableEq Y] [DecidableEq Z] [Fintype Z] [Fintype s] {B : Set Y}
    [Fintype {z : Y × s // z.1 ∈ B}] [LinearOrder {z : Y × s // z.1 ∈ B}] [LinearOrder (Z × s)]
    {f : Y → Z} (hf : Set.InjOn f B) (U W : Matrix s s R)
    (x : ExteriorAlgebra R ({z : Y × s // z.1 ∈ B} ×ₗ Fin 2 → R)) :
    ExteriorAlgebra.map (pairMap ((1 : Matrix Z Z R) ⊗ₖ U) ((1 : Matrix Z Z R) ⊗ₖ W))
        (ExteriorAlgebra.map (Function.ExtendByZero.linearMap R R
          (lexMap fun a : {z : Y × s // z.1 ∈ B} ↦ (f a.1.1, a.1.2))) x) =
      ExteriorAlgebra.map (Function.ExtendByZero.linearMap R R
          (lexMap fun a : {z : Y × s // z.1 ∈ B} ↦ (f a.1.1, a.1.2)))
        (ExteriorAlgebra.map (pairMap (((1 : Matrix Y Y R) ⊗ₖ U).submatrix Subtype.val Subtype.val)
          (((1 : Matrix Y Y R) ⊗ₖ W).submatrix Subtype.val Subtype.val)) x) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, pairMap_one_kronecker_comp_extendByZero hf]

/-- **Weighted coefficient bounds pass through a semilinear map**: some `C ≥ 0` such that
`‖x_S‖ a ≤ b` for every ordered monomial `ψ^S` and `a ≥ 0` give `‖(f x)_K‖ a ≤ C b` for every
`K` (`Module.Basis.exists_norm_repr_semilinearMap_le`). -/
theorem _root_.ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le {I J : Type*} [Finite I]
    [LinearOrder I] [Finite J] [LinearOrder J] {σ : ℂ →+* ℂ} [RingHomIsometric σ]
    (f : ExteriorAlgebra ℂ (I → ℂ) →ₛₗ[σ] ExteriorAlgebra ℂ (J → ℂ)) :
    ∃ C, 0 ≤ C ∧ ∀ (x : ExteriorAlgebra ℂ (I → ℂ)) {a b : ℝ}, 0 ≤ a →
      (∀ S, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ * a ≤ b) →
        ∀ K, ‖(Pi.basisFun ℂ J).ExteriorAlgebra.repr (f x) K‖ * a ≤ C * b := by
  have := Fintype.ofFinite I
  obtain ⟨C, hC0, hC⟩ := Module.Basis.exists_norm_repr_semilinearMap_le
    (Pi.basisFun ℂ I).ExteriorAlgebra (Pi.basisFun ℂ J).ExteriorAlgebra f
  refine ⟨C * Fintype.card (Finset I), by positivity, fun x a b ha hx K ↦ ?_⟩
  calc ‖(Pi.basisFun ℂ J).ExteriorAlgebra.repr (f x) K‖ * a
      ≤ (C * ∑ S, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖) * a :=
        mul_le_mul_of_nonneg_right (hC x K) ha
    _ = C * ∑ S, ‖(Pi.basisFun ℂ I).ExteriorAlgebra.repr x S‖ * a := by
        rw [mul_assoc, Finset.sum_mul]
    _ ≤ C * ∑ _S : Finset I, b :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun S _ ↦ hx S) hC0
    _ = C * Fintype.card (Finset I) * b := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ}

/-- **The Hadamard rotation commutes with a gauge transformation of a slab**: `ℓ_{H ⊕ H}` acts on
the spinor index and the gauge `u` on the sites (the instance of
`ExteriorAlgebra.map_pairMap_one_kronecker_map_pairMap_diagonal`). -/
theorem map_hadamard_map_gauge [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] {o H : ℤ}
    (u : PlaneCylinder S → Circle)
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H ×ₗ
      Fin 2 → ℂ)) :
    ExteriorAlgebra.map (pairMap
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
            Subtype.val Subtype.val))
      (ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H ↦
          (u z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H ↦
          (u z.1.1.1 : ℂ))) x) =
    ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H ↦
          (u z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H ↦
          (u z.1.1.1 : ℂ)))
      (ExteriorAlgebra.map (pairMap
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
            Subtype.val Subtype.val)) x) :=
  ExteriorAlgebra.map_pairMap_one_kronecker_map_pairMap_diagonal (fun z z' h ↦ by rw [h]) _ _ x

/-- **The placements of the standard slab along an axis chain are injective**: on the torus
`ℤ³ / Γ` with the closing vector `g`, `planeCylinderHom S g = (2k + 2) t e₁ + d` (`d` of height
`0`), the projection of the slab `l` (`chamberProj` at `l t e₁`) is injective on the chamber sites
of the standard slab with the offset `δ` (`δ = 0` between site walls, `δ = 1` between link planes;
`AffineSignedPerm.injOn_chamberProj_stdChamberBlock` along `axisTwistChain`). -/
theorem injOn_chamberProj_axisTwistChain {Γ : AddSubgroup (Fin 3 → ℤ)} (hSΓ : S ≤ Γ)
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (ht1 : 1 < t) (k : ℕ) {a : ℕ}
    (ha : (a : ℤ) = (2 * k + 2) * t) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)
    {g : Fin 3 → ℤ} (hgd : planeCylinderHom S g = (2 * k + 2) • axisStep t + d) (hg : g ∈ Γ)
    (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0) (δ : ℤ) (l : Fin (2 * k + 2)) :
    Set.InjOn (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t))
      (stdChamberBlock (planeHeight hS) axisNormal δ
        (planeHeight hS (axisStep (S := S) t) + δ)) := by
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hlast' := axisTwistChain_last_sub_eq k hgd
  have hg0 := closing_apply_zero (hS := hS) k ha hd hgd
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ g ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct, hg0]
    exact hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisTwistChain (S := S) t (2 * k + 2)
      d (Fin.last (2 * k + 2)) - axisTwistChain t (2 * k + 2) d 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast', hn]⟩
  have hπ : planeProj hSΓ (axisTwistChain (S := S) t (2 * k + 2) d (Fin.last (2 * k + 2)) -
      axisTwistChain t (2 * k + 2) d 0) = 0 := by
    rw [hlast']
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hmono : StrictMono fun j ↦ planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d j) +
      (fun _ : Fin (2 * k + 2 + 1) ↦ δ) j :=
    Fin.strictMono_iff_lt_succ.2 fun j ↦ by
      have := axisTwistChain_gap hd ht1 (2 * k) j
      simp only at this ⊢
      omega
  have hP : 0 < planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d (Fin.last (2 * k + 2)) -
      axisTwistChain t (2 * k + 2) d 0) := by
    rw [hlast', planeHeight_axis_mk, hg0, ha]
    exact mul_pos two_pos (mul_pos (by positivity) (by omega))
  have hdl : planeHeight hS (if l = Fin.last (2 * k + 1) then d else 0) = 0 := by
    split_ifs
    · exact hd
    · exact map_zero _
  have key := injOn_chamberProj_stdChamberBlock (planeProj hSΓ) (axisTwistChain t (2 * k + 2) d)
    (fun _ ↦ δ) axisNormal_dvd_two (surjective_planeProj _) hker hπ hP rfl hmono l
  have hH : planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d l.succ -
      axisTwistChain t (2 * k + 2) d l.castSucc) = planeHeight hS (axisStep (S := S) t) := by
    rw [axisTwistChain_succ_sub, map_add, hdl, add_zero]
  rw [axisTwistChain_castSucc] at key
  simpa only [hH] using key

/-- **A map intertwining two reflections carries fold insertions to fold insertions** (the slab
between site walls): `f ∘ fold_Θ G = fold_{Θ'} (f ∘ G)` if `f ∘ Θ = Θ' ∘ f`. -/
theorem comp_axisFoldIns {E E' : Type*} {Θ : E → E} {Θ' : E' → E'} (f : E → E')
    (hf : ∀ x, f (Θ x) = Θ' (f x))
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → E) (l : ℕ) :
    (fun D ↦ f (axisFoldIns hS hfin r Θ G l D)) =
      axisFoldIns hS hfin r Θ' (fun D ↦ f (G D)) l := by
  unfold axisFoldIns
  split_ifs
  · rfl
  · exact funext fun D ↦ hf _

/-- **The reflection of the standard slab between site walls in the Pauli frame**: the Hadamard
rotation `ℓ_{H ⊕ H}` of the spinor generators at every site carries the reflection `Θ` of [LP1]
`eq:reg-grassmann-reflection` with the spin matrix `γ_{e₁} = diag(σ₁, -σ₁)` of the Pauli triple to
the reflection `axisSlabReflIns` with the diagonal spin matrix `γ'_{e₁} = (H ⊕ H)⋆ γ_{e₁} (H ⊕ H)`
of the frame of `e₁`: `Θ' (ℓ_{H ⊕ H} x) = ℓ_{H ⊕ H} (Θ x)` (`slabReflectIns_map_pairMap`). -/
theorem axisSlabReflIns_map_hadamard [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    axisSlabReflIns hS (t := t) (ExteriorAlgebra.map (pairMap
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
            Subtype.val Subtype.val)) x) =
      ExteriorAlgebra.map (pairMap
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
            Subtype.val Subtype.val)
        (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
          star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
            Subtype.val Subtype.val))
        (slabReflectIns axisNormal_dvd_two (signedPerm_axisSlabRefl hS t)
          (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
          (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
          (axisStep_add_eq hS) (axisStep_add_eq hS) x) := by
  have hJ : diagonal frameSign =
      star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal) *
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
    rw [← spinMatrix_pauliFrame_axisNormal, ← spinMatrix_conj]
    simp only [fromBlocks_pauliFrame_eq]
  unfold axisSlabReflIns
  rw [hJ]
  exact slabReflectIns_map_pairMap _ _ _ _ hadamardUnitaryDouble _ _ _ x

end Pauli

/-! ### The folded factors are nonnegative -/

section Fold

variable {Λ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Λ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Λ)] (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΛ : S ≤ Λ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → Circle)
  (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
    readLinkField (planeProj hSΛ) 0 τS b)

include hτt ha ht1 in
/-- **Every folded factor is nonnegative** (the last assertion of [LP1] `prop:slab-fold-holder`,
for slabs along `x₁` between site walls, of width `t > 1`). For an insertion `Y` of
the standard slab dominated by a slab Gaussian and an observable `G` of the straightened torus
`𝕋⁰` reading the fold of `Y`, `Z_{𝕋⁰}[fold Y] = ‖𝔖[Y]‖_{2k+2}^{2k+2} ≥ 0`. -/
theorem integral_photonFermionWeight_axisFold_nonneg (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ℝ} (hYm : Measurable Y) {κ CY : ℝ}
    (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {GC : (CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hGC : Measurable GC)
    (hYGC : ∀ x, GC (torusField r (fun i ↦ (QuotientAddGroup.mk' Λ) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisFoldIns hS hfin r id Y m
        (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          ((m : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) x)) :
    0 ≤ ∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
      (τS * axisCoordSeam 0 hΛa) c * GC (fieldStrength _ r 1 c) := by
  classical
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  -- the auxiliary orders and finite types of the chamber chain
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin o H
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the collar space
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_sigmaCollar
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ))
    (boxReal r 0) (Measure.count : Measure ℤ) (Σ _ : Unit, Finset (chainMode (planeHeight hS)
      axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))
  have hHS := tsum_enorm_axisSlabOp_apply_sq_ne_top hS hfin r w ρ M ht0
    (readLinkField (planeProj hSΛ) 0 τS) hr ht1 (X := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
    (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap (Complex.measurable_ofReal.comp hYm) K)
    hκ hCY (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY D) K) b
  have hZ := integral_photonFermionWeight_axisFold_eq hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt
    hΛS hr hw hρ hgΛ hτθ hYm hκ hCY hY hGC hYGC b
  exact le_of_le_of_eq ENNReal.toReal_nonneg (Complex.ofReal_injective (hZ.trans
    (ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b hHS (Nat.succ_ne_zero k)))).symm

include hτt ha ht1 in
open scoped ComplexOrder in
/-- **Every folded factor of a Grassmann insertion is a nonnegative real** (the last assertion of
[LP1] `prop:slab-fold-holder`, for slabs along `x₁` between site walls, of width `t > 1`, and a
Grassmann insertion `G` of any parity of the standard slab dominated by a slab Gaussian): for an
observable `Φ` of `𝕋⁰` reading the fold of `G` (`chamberFunctional_axisFold_eq`),
`Z_{𝕋⁰}[fold G] = ‖𝔖[G]‖_{2k+2}^{2k+2} ≥ 0`. -/
theorem chamberFunctional_axisFold_nonneg [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΛ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (axisSlabReflIns hS) G l D)
            else axisFoldIns hS hfin r (axisSlabReflIns hS) G l)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
      (-pauliFrame μ)) w ρ M (τS * axisCoordSeam 0 hΛa) r Φ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_sigmaCollar
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ))
    (boxReal r 0) (Measure.count : Measure ℤ) (Σ _ : Unit, Finset (chainMode (planeHeight hS)
      axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))
  have hHS := tsum_enorm_axisSlabOp_apply_sq_ne_top hS hfin r w ρ M ht0
    (readLinkField (planeProj hSΛ) 0 τS) hr ht1 hGm hκ hCG hG b
  rw [chamberFunctional_axisFold_eq hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt hΛS hr hw hρ hgΛ hτθ
    hGm hκ hCG hG hΦ b,
    ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b hHS (Nat.succ_ne_zero k)]
  exact Complex.zero_le_real.2 ENNReal.toReal_nonneg

open ExteriorAlgebra in
open scoped Kronecker ComplexOrder in
include hτt ha ht1 in
/-- **Every folded factor of a Grassmann insertion between site walls is nonnegative in the Pauli
frame** (the last assertion of [LP1] `prop:slab-fold-holder` for a Grassmann integrand `G` of any
parity, with the spin matrices `γ_μ = diag(σ_μ, -σ_μ)` and the fold taken with the reflection `Θ` of
`eq:reg-grassmann-reflection`, for slabs along `x₁` between site walls, of width `t > 1`):
`0 ≤ Z_{𝕋⁰}[fold_Θ G]`. The Hadamard rotation of the spinor generators carries it to
`chamberFunctional_axisFold_nonneg` for `ℓ_{H ⊕ H} G`. -/
theorem chamberFunctional_axisFold_nonneg_pauli (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΛ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisStep_add_eq hS) (axisStep_add_eq hS)) G l D)
            else axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisStep_add_eq hS) (axisStep_add_eq hS)) G l)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦ fromBlocks (pauli μ) 0 0
      (-pauli μ)) w ρ M (τS * axisCoordSeam 0 hΛa) r Φ := by
  have hgd0 : planeCylinderHom S ![(a : ℤ), 0, 0] = (2 * k + 2) • axisStep (S := S) t + 0 := by
    rw [add_zero, nsmul_axisStep, axisStep, ha]
    congr 1
    funext i
    fin_cases i <;> simp
  -- the Hadamard rotation of the spinor generators carries the functional to the frame of `e₁`
  rw [← chamberFunctional_pauliFrame _ w ρ M (τS * axisCoordSeam 0 hΛa) r Φ]
  refine (exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
              (planeHeight hS (axisStep (S := S) t) + 0)) ℂ))
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
              (planeHeight hS (axisStep (S := S) t) + 0)) ℂ)))).toLinearMap).elim
    fun C hC ↦ ?_
  -- the frame statement for the rotated insertion `ℓ_{H ⊕ H} G`
  refine chamberFunctional_axisFold_nonneg hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt hΛS hr hw
    hρ hgΛ hτθ (G := fun D ↦ ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val)) (G D))
    (fun K ↦ measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val))).toLinearMap hGm K)
    hκ (mul_nonneg hC.1 hCG) (fun D K ↦ (hC.2 (G D) (slabWeight_nonneg (r := r) _ D) (hG D)
      K).trans_eq (mul_assoc _ _ _).symm) (fun A z ↦ ?_)
  -- the rotation acts block by block, commutes with the seam gauge and carries `Θ` to
  -- `axisLinkReflIns`
  refine (congrArg _ (hΦ A z)).trans ?_
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
  rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
    map_pairMap_one_kronecker_map_extendByZero
      (injOn_chamberProj_axisTwistChain hS hSΛ hΛS ht1 k ha (map_zero _) hgd0 hgΛ hΛa 0 l)]
  refine congrArg _ ?_
  have h := comp_axisFoldIns hS hfin r _
    (fun x ↦ (axisSlabReflIns_map_hadamard hS x).symm) G l
  split_ifs
  · exact (map_hadamard_map_gauge hS _ _).trans (congrArg _ (congrFun h _))
  · exact congrFun h _

end Fold

/-! ### The fold Hölder inequality for the straightening along `x₁` -/

section Holder

variable {Γ Λ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [Fintype ((Fin 3 → ℤ) ⧸ Λ)] [DecidableEq ((Fin 3 → ℤ) ⧸ Λ)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hSΛ : S ≤ Λ) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ)
  (ρ M : ℝ) {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  {d : PlaneCylinder S} (hd : planeHeight hS d = 0) {g : Fin 3 → ℤ}
  (hgd : planeCylinderHom S g = (2 * k + 2) • axisStep t + d)
  (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → Circle) {G : PlaneCylinder S → Circle}
  (hG : ∀ x, G x = 1 ∨ G x = -1) (hGlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
  (hlt : ∀ j : ℕ, ((j : ℤ) + 1) * t < a → ∀ b ∈ slabWindowCells
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0 (planeHeight hS (axisStep (S := S) t) +
      0) 1,
      readLinkField (planeProj hSΓ) (j • axisStep t) τ b = readLinkField (planeProj hSΛ) 0 τS b)
  (hlast : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
    (planeHeight hS (axisStep (S := S) t) + 0) 1,
      readLinkField (planeProj hSΓ) ((2 * k + 1) • axisStep t) τ b =
        (readLinkField (planeProj hSΛ) 0 τS * gaugeLinkField (planeCylinderHom S) G) b)

include ha hgd hlt hlast hG hGlow ht1 hd in
/-- **The fold Hölder inequality for the straightening of a twisted torus along `x₁`** (the second
line of [LP1] `prop:slab-fold-holder`, for slabs between site walls of width `t > 1`): let
`𝕋 = ℤ³ / Γ` have the cross-section `S = Γ ∩ {x₁ = 0}` and the closing vector `g`,
`[g] = a e₁ + d` on the cylinder (`d` of height `0`, `a = (2k + 2) t`, `t > 1`), and let its
straightening `𝕋⁰ = ℤ³ / Λ` have the same cross-section and the straight closing vector `a e₁`.
Let the background `τ` of `𝕋` read `τ'` (the pullback of the background `τ_S` of `𝕋⁰`, invariant
under the translations along `e₁` and under `x₁ ↦ -x₁`) on the slabs `s_j = j t e₁` below the
last one and `τ' · dG` on the last one (`G = ±1`, `1` below the height `2t`). For insertions `Y_l`
of the standard slab dominated by a slab Gaussian, an observable `G_D` of `𝕋` reading `Y_l` on the
slab `l`, and observables `G_l` of `𝕋⁰` reading the fold of `Y_l`,
`|Z_𝕋[G_D]|^{2k+2} ≤ ∏_l Z_{𝕋⁰}[fold Y_l]`, `𝕋⁰` with the background `τ_S · σ₁` (the character
`χ⁰(a e₁) = -1`); every factor on the right is nonnegative
(`integral_photonFermionWeight_axisFold_nonneg`). -/
theorem abs_integral_photonFermionWeight_axisTwist_pow_le
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΛ) 0 τS b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    {Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ℝ} (hYm : ∀ l, Measurable (Y
        l)) {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hGD : Measurable GD)
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj hSΓ)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0 (planeHeight
          hS (axisStep (S := S) t) + 0) x))
    {GC : Fin (2 * k + 2) → (CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hGC : ∀ l, Measurable (GC l))
    (hYGC : ∀ l x, GC l (torusField r (fun i ↦ (QuotientAddGroup.mk' Λ) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisFoldIns hS hfin r id (Y l) m
        (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          ((m : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) x)) :
    |∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
        GD (fieldStrength _ r 1 c)| ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
        (τS * axisCoordSeam 0 hΛa) c * GC l (fieldStrength _ r 1 c) := by
  classical
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  -- the auxiliary orders and finite types of the chamber chain
  have : Countable (PlaneCylinder S) := Quotient.countable
  let _ : Encodable ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    Encodable.ofCountable _
  let _ : LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' Encodable.encode Encodable.encode_injective
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ (o H : ℤ) : Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H) :=
    have := finite_chainBlockSite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin o H
    Fintype.ofFinite _
  -- the discrete σ-algebra on the modes, and a countable Hilbert basis of the collar space
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_sigmaCollar
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ))
    (boxReal r 0) (Measure.count : Measure ℤ) (Σ _ : Unit, Finset (chainMode (planeHeight hS)
      axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))
  -- the fold factors: `tr ((𝔖_l⋆ 𝔖_l)^{k+1}) = Z_{𝕋⁰}[fold Y_l]`
  have hHS := fun l : Fin (2 * k + 2) ↦ tsum_enorm_axisSlabOp_apply_sq_ne_top hS hfin r w ρ M ht0
      (readLinkField (planeProj hSΛ) 0 τS) hr ht1 (X := fun D ↦ algebraMap ℂ _ (Y l D : ℂ))
      (fun K ↦ ExteriorAlgebra.measurable_repr_algebraMap
        (Complex.measurable_ofReal.comp (hYm l)) K) hκ hCY
      (fun D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
        (slabWeight_nonneg (r := r) _ D) (hY l D) K) b
  have hZ := fun l : Fin (2 * k + 2) ↦ integral_photonFermionWeight_axisFold_eq hS hSΛ hfin r w ρ
    M ht1 k ha hΛa τS hτt hΛS hr hw hρ hgΛ hτθ (hYm l) hκ hCY (hY l) (hGC l) (hYGC l) b
  have hT := fun l : Fin (2 * k + 2) ↦
    ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b (hHS l) (Nat.succ_ne_zero k)
  have hZT := fun l : Fin (2 * k + 2) ↦ (hZ l).trans (hT l)
  have hF := fun l : Fin (2 * k + 2) ↦ congrArg (fun A ↦ ∑' i, ‖⟪b i, (A ^ (k + 1)) (b i)⟫_ℂ‖ₑ)
    (adjoint_mul_axisTwistOp hS hfin r w ρ M ht0 k hd
      (readLinkField (planeProj hSΛ) 0 τS) G hr ht1 (Ψ := fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
      (fun l K ↦ ExteriorAlgebra.measurable_repr_algebraMap
        (Complex.measurable_ofReal.comp (hYm l)) K) hκ hCY
      (fun l D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
        (slabWeight_nonneg (r := r) _ D) (hY l D) K) l)
  have hfold : ∀ l : Fin (2 * k + 2), ∑' i, ‖⟪b i, ((ContinuousLinearMap.adjoint
      (axisTwistOp hS hfin r w ρ M ht0 k hd (readLinkField (planeProj hSΛ) 0 τS) G
        (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l) *
        axisTwistOp hS hfin r w ρ M ht0 k hd (readLinkField (planeProj hSΛ) 0 τS) G
          (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l) ^ (k + 1))
          (b i)⟫_ℂ‖ₑ =
      ENNReal.ofReal (∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
        (τS * axisCoordSeam 0 hΛa) c * GC l (fieldStrength _ r 1 c)) := fun l ↦
    (hF l).trans ((ENNReal.ofReal_toReal
      (ContinuousLinearMap.tsum_enorm_inner_adjoint_mul_pow_apply_ne_top b (hHS l)
        (Nat.succ_ne_zero k))).symm.trans
          (congrArg ENNReal.ofReal (Complex.ofReal_injective (hZT l)).symm))
  have hnn : ∀ l : Fin (2 * k + 2), 0 ≤ ∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w
      ρ M (τS * axisCoordSeam 0 hΛa) c * GC l (fieldStrength _ r 1 c) := fun l ↦
    integral_photonFermionWeight_axisFold_nonneg hS hSΛ hfin r w ρ M ht1 k ha hΛa τS hτt hΛS hr hw
      hρ hgΛ hτθ (hYm l) hκ hCY (hY l) (hGC l) (hYGC l)
  -- the chamber functional of the twisted torus is the trace of the twisted chain
  have hZD := integral_photonFermionWeight_axisTwist_eq_tsum_inner hS hSΓ hfin r w ρ M ht1 k ha hd
    hgd τ (readLinkField (planeProj hSΛ) 0 τS) hG hGlow hlt hlast hΓS hr hw hρ hg hΓa hYm hκ hCY
    hY hGD hYG b
  have hcpt : ∀ l : Fin (2 * k + 2), Tendsto (axisTwistOp hS hfin r w ρ M ht0 k hd
      (readLinkField (planeProj hSΛ) 0 τS) G (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
        l).approximationNumber atTop (𝓝 0) := fun l ↦
    ContinuousLinearMap.tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b
      (tsum_enorm_axisTwistOp_apply_sq_ne_top hS hfin r w ρ M ht0 k hd _ G hr ht1
        (fun l K ↦ ExteriorAlgebra.measurable_repr_algebraMap
        (Complex.measurable_ofReal.comp (hYm l)) K) hκ hCY
        (fun l D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
        (slabWeight_nonneg (r := r) _ D) (hY l D) K) l b)
  -- the cycle Hölder inequality with the closing `U = 1`
  have hH := ContinuousLinearMap.enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one b
    (N := k + 1) (Nat.succ_ne_zero k) (U := 1) ContinuousLinearMap.norm_id_le
    (fun l : Fin (2 * k + 2) ↦ axisTwistOp hS hfin r w ρ M ht0 k hd
      (readLinkField (planeProj hSΛ) 0 τS) G (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l.rev)
    fun l ↦ hcpt _
  refine (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun l _ ↦ hnn l)).1 ?_
  rw [ENNReal.ofReal_prod_of_nonneg fun l _ ↦ hnn l, ENNReal.ofReal_pow (abs_nonneg _),
    ← Real.norm_eq_abs, ← Complex.norm_real, ofReal_norm, hZD]
  have h1 := congrArg (fun T ↦ ‖∑' i, ⟪b i, T (b i)⟫_ℂ‖ₑ ^ (2 * k + 2))
    (one_mul (List.ofFn fun l : Fin (2 * k + 2) ↦ axisTwistOp hS hfin r w ρ M ht0 k hd
      (readLinkField (planeProj hSΛ) 0 τS) G (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
        l.rev).prod).symm
  have h2 := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin (2 * (k + 1))))) rfl
    fun j _ ↦ hfold j.rev
  have h3 := Fintype.prod_equiv (Fin.revPerm (n := 2 * (k + 1)))
    (fun j ↦ ENNReal.ofReal (∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
      (τS * axisCoordSeam 0 hΛa) c * GC j.rev (fieldStrength _ r 1 c)))
    (fun l ↦ ENNReal.ofReal (∫ c, photonFermionWeight (QuotientAddGroup.mk' Λ) pauli w ρ M
      (τS * axisCoordSeam 0 hΛa) c * GC l (fieldStrength _ r 1 c))) fun _ ↦ rfl
  exact h1.trans_le (hH.trans_eq (h2.trans h3))

include ha hgd hlt hlast hG hGlow ht1 hd in
/-- **The fold Hölder inequality for Grassmann insertions** (the second line of [LP1]
`prop:slab-fold-holder`, for slabs along `x₁` between site walls of width `t > 1` and Grassmann
insertions `Ψ_l` of any parity of the standard slab dominated by a slab Gaussian), on the twisted
torus `𝕋` and its straightening `𝕋⁰` of `abs_integral_photonFermionWeight_axisTwist_pow_le`: for
an observable `Φ` of `𝕋` reading `Ψ_l` on the slab `l` (gauged by `G` on the last slab,
`chamberFunctional_axisTwist_eq_tsum_inner`) and observables `Φ_l` of `𝕋⁰` reading the fold of
`Ψ_l` (`chamberFunctional_axisFold_eq`), `|Z_𝕋[Φ]|^{2k+2} ≤ ∏_l |Z_{𝕋⁰}[Φ_l]|`, where every
`Z_{𝕋⁰}[Φ_l]` is a nonnegative real (`chamberFunctional_axisFold_nonneg`). -/
theorem norm_chamberFunctional_axisTwist_pow_le [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΛ) 0 τS b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)}
    (hΨm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (Ψ l D) K)
    {κ CΨ : ℝ} (hκ : 0 < κ) (hCΨ : 0 ≤ CΨ)
    (hΨ : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CΨ * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (Ψ l D)
            else Ψ l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod)
    {ΦC : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦC : ∀ (l : Fin (2 * k + 2)) (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      ΦC l ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΛ) ((m : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (axisSlabReflIns hS) (Ψ l) m D)
            else axisFoldIns hS hfin r (axisSlabReflIns hS) (Ψ l) m)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((m : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M τ r Φ‖ ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk' Λ)
        (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
        (τS * axisCoordSeam 0 hΛa) r (ΦC l)‖ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  let _ (j : ℤ) : Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) j) :=
    have := finite_keySite (Sp := Fin 2 ⊕ Fin 2) axisNormal_dvd_two hfin j
    Fintype.ofFinite _
  let _ : MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  obtain ⟨_, _, ⟨b⟩⟩ := exists_countable_hilbertBasis_sigmaCollar
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ))
    (boxReal r 0) (Measure.count : Measure ℤ) (Σ _ : Unit, Finset (chainMode (planeHeight hS)
      axisNormal (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))
  have hHS := fun l : Fin (2 * k + 2) ↦ tsum_enorm_axisSlabOp_apply_sq_ne_top hS hfin r w ρ M ht0
    (readLinkField (planeProj hSΛ) 0 τS) hr ht1 (hΨm l) hκ hCΨ (hΨ l) b
  have hZ := fun l : Fin (2 * k + 2) ↦ (chamberFunctional_axisFold_eq hS hSΛ hfin r w ρ M ht1 k
    ha hΛa τS hτt hΛS hr hw hρ hgΛ hτθ (hΨm l) hκ hCΨ (hΨ l) (hΦC l) b).trans
      (ContinuousLinearMap.tsum_inner_adjoint_mul_pow_apply_eq b (hHS l) (Nat.succ_ne_zero k))
  have hre : ∀ x : ENNReal, ENNReal.ofReal x.toReal = ‖((x.toReal : ℝ) : ℂ)‖ₑ := fun x ↦ by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have hfold : ∀ l : Fin (2 * k + 2), ∑' i, ‖⟪b i, ((ContinuousLinearMap.adjoint
      (axisTwistOp hS hfin r w ρ M ht0 k hd
        (readLinkField (planeProj hSΛ) 0 τS) G Ψ l) *
        axisTwistOp hS hfin r w ρ M ht0 k hd
        (readLinkField (planeProj hSΛ) 0 τS) G Ψ l) ^ (k + 1)) (b i)⟫_ℂ‖ₑ =
      ‖chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M
        (τS * axisCoordSeam 0 hΛa) r (ΦC l)‖ₑ := fun l ↦
    (congrArg (fun A ↦ ∑' i, ‖⟪b i, (A ^ (k + 1)) (b i)⟫_ℂ‖ₑ)
      (adjoint_mul_axisTwistOp hS hfin r w ρ M ht0 k hd (readLinkField (planeProj hSΛ) 0 τS) G
        hr ht1 hΨm hκ hCΨ hΨ l)).trans ((ENNReal.ofReal_toReal
          (ContinuousLinearMap.tsum_enorm_inner_adjoint_mul_pow_apply_ne_top b (hHS l)
            (Nat.succ_ne_zero k))).symm.trans ((hre _).trans (congrArg (‖·‖ₑ) (hZ l).symm)))
  have hZD := chamberFunctional_axisTwist_eq_tsum_inner hS hSΓ hfin r w ρ M ht1 k ha hd hgd τ
    (readLinkField (planeProj hSΛ) 0 τS) hG hGlow hlt hlast hΓS hr hw hρ hg hΓa hΨm hκ hCΨ hΨ hΦ b
  have hcpt : ∀ l : Fin (2 * k + 2), Tendsto (axisTwistOp hS hfin r w ρ M ht0 k hd
      (readLinkField (planeProj hSΛ) 0 τS) G Ψ l).approximationNumber atTop (𝓝 0) := fun l ↦
    ContinuousLinearMap.tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b
      (tsum_enorm_axisTwistOp_apply_sq_ne_top hS hfin r w ρ M ht0 k hd _ G hr ht1 hΨm hκ hCΨ
        hΨ l b)
  have hH := ContinuousLinearMap.enorm_tsum_inner_mul_prod_ofFn_pow_le_of_norm_le_one b
    (N := k + 1) (Nat.succ_ne_zero k) (U := 1) ContinuousLinearMap.norm_id_le
    (fun l : Fin (2 * k + 2) ↦ axisTwistOp hS hfin r w ρ M ht0 k hd
        (readLinkField (planeProj hSΛ) 0 τS) G Ψ l.rev) fun l ↦ hcpt _
  have h1 := congrArg (fun T ↦ ‖∑' i, ⟪b i, T (b i)⟫_ℂ‖ₑ ^ (2 * k + 2))
    (one_mul (List.ofFn fun l : Fin (2 * k + 2) ↦ axisTwistOp hS hfin r w ρ M ht0 k hd
        (readLinkField (planeProj hSΛ) 0 τS) G Ψ l.rev).prod).symm
  have h2 := Finset.prod_congr (s₁ := (Finset.univ : Finset (Fin (2 * (k + 1))))) rfl
    fun j _ ↦ hfold j.rev
  have h3 := Fintype.prod_equiv (Fin.revPerm (n := 2 * (k + 1)))
    (fun j ↦ ‖chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M
        (τS * axisCoordSeam 0 hΛa) r (ΦC j.rev)‖ₑ)
    (fun l ↦ ‖chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M
        (τS * axisCoordSeam 0 hΛa) r (ΦC l)‖ₑ) fun _ ↦ rfl
  have key : ‖chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M τ r Φ‖ₑ ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk' Λ)
        (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
        (τS * axisCoordSeam 0 hΛa) r (ΦC l)‖ₑ := by
    rw [hZD]
    exact h1.trans_le (hH.trans_eq (h2.trans h3))
  have h := ENNReal.toReal_mono (ENNReal.prod_ne_top fun l _ ↦ enorm_ne_top) key
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_prod, toReal_enorm] using h

open scoped Kronecker in
include ha hgd hlt hlast hG hGlow ht1 hd in
/-- **The fold Hölder inequality for Grassmann insertions in the Pauli frame** (the second line of
[LP1] `prop:slab-fold-holder` for Grassmann integrands `F_l` of any parity, with the spin matrices
`γ_μ = diag(σ_μ, -σ_μ)` of `eq:reg-clifford-reflection` and the reflection `Θ` of
`eq:reg-grassmann-reflection`, for slabs along `x₁` between site walls, of width `t > 1`): with the
data of `norm_chamberFunctional_axisTwist_pow_le` and observables
`Ψ_l` of `𝕋⁰` placing the folds of `F_l` by `Θ` (`slabReflectIns` at `γ_{e₁}`),
`‖Z_𝕋[Φ]‖^{2k+2} ≤ ∏_l ‖Z_{𝕋⁰}[Ψ_l]‖`. The Hadamard rotation `ℓ_{H ⊕ H}` of the spinor
generators (`chamberFunctional_pauliFrame`) carries both sides to the frame of `e₁` block by block
(`ExteriorAlgebra.map_pairMap_one_kronecker_map_extendByZero`,
`injOn_chamberProj_axisTwistChain`) and `Θ` to `axisSlabReflIns`
(`axisSlabReflIns_map_hadamard`). -/
theorem norm_chamberFunctional_axisTwist_pow_le_pauli
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hΛS : ∀ v ∈ Λ, v 0 = 0 → v ∈ S) (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (hΛa : ∀ γ ∈ Λ, (a : ℤ) ∣ γ 0) (hgΛ : ![(a : ℤ), 0, 0] ∈ Λ)
    (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΛ) 0 τS (cellTranslate (axisStep n) b) =
      readLinkField (planeProj hSΛ) 0 τS b)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΛ) 0 τS) = readLinkField (planeProj hSΛ) 0 τS)
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (F l D)
            else F l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod)
    {Ψ : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Λ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΨ : ∀ l (A : CubicalCell ((Fin 3 → ℤ) ⧸ Λ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) (1 + 1)),
      Ψ l ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Λ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΛ) ((m : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisStep_add_eq hS) (axisStep_add_eq hS)) (F l) m D)
            else axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisStep_add_eq hS) (axisStep_add_eq hS)) (F l) m)
            (readSlab (planeProj hSΛ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((m : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauli μ) 0 0
        (-pauli μ)) w ρ M τ r Φ‖ ^ (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk' Λ) (fun μ ↦
        fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M (τS * axisCoordSeam 0 hΛa) r
          (Ψ l)‖ := by
  have hgd0 : planeCylinderHom S ![(a : ℤ), 0, 0] = (2 * k + 2) • axisStep (S := S) t + 0 := by
    rw [add_zero, nsmul_axisStep, axisStep, ha]
    congr 1
    funext i
    fin_cases i <;> simp
  -- the Hadamard rotation of the spinor generators carries both functionals to the frame of `e₁`
  rw [← chamberFunctional_pauliFrame _ w ρ M τ r Φ, Finset.prod_congr rfl fun l _ ↦ congrArg norm
    (chamberFunctional_pauliFrame _ w ρ M (τS * axisCoordSeam 0 hΛa) r (Ψ l)).symm]
  refine (exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
              (planeHeight hS (axisStep (S := S) t) + 0)) ℂ))
    ((((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
      star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
        Subtype.val Subtype.val : Matrix (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)) (chainBlockSite
            (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
              (planeHeight hS (axisStep (S := S) t) + 0)) ℂ)))).toLinearMap).elim
    fun C hC ↦ ?_
  -- the frame theorem for the rotated insertions `ℓ_{H ⊕ H} F_l`
  refine norm_chamberFunctional_axisTwist_pow_le hS hSΓ hSΛ hfin r w ρ M ht1 k ha hd hgd τ τS
    hG hGlow hlt hlast hΓS hΛS hr hw hρ hg hΓa hΛa hgΛ hτt hτθ
    (Ψ := fun l D ↦ ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val)) (F l D))
    (fun l K ↦ measurable_repr_semilinearMap measurable_id (ExteriorAlgebra.map (pairMap
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
          Subtype.val Subtype.val)
      (((1 : Matrix (PlaneCylinder S × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
        star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
          Subtype.val Subtype.val))).toLinearMap (hFm l) K)
    hκ (mul_nonneg hC.1 hCF) (fun l D K ↦ (hC.2 (F l D) (slabWeight_nonneg (r := r) _ D) (hF l D)
      K).trans_eq (mul_assoc _ _ _).symm) (fun A z ↦ ?_) (fun l A z ↦ ?_)
  · -- the rotation acts block by block, and commutes with the closing gauge
    refine (congrArg _ (hΦ A z)).trans ?_
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
    rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero
        (injOn_chamberProj_axisTwistChain hS hSΓ hΓS ht1 k ha hd hgd hg hΓa 0 l)]
    refine congrArg _ ?_
    split_ifs
    · exact map_hadamard_map_gauge hS G _
    · rfl
  · -- and carries the fold by `Θ` to the fold by `axisSlabReflIns`
    refine (congrArg _ (hΨ l A z)).trans ?_
    rw [map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun m ↦ ?_))
    rw [Function.comp_apply, ← kroneckerMap_transpose, transpose_one,
      map_pairMap_one_kronecker_map_extendByZero
        (injOn_chamberProj_axisTwistChain hS hSΛ hΛS ht1 k ha (map_zero _) hgd0 hgΛ hΛa 0 m)]
    refine congrArg _ ?_
    have h := comp_axisFoldIns hS hfin r _
      (fun x ↦ (axisSlabReflIns_map_hadamard hS x).symm) (F l) m
    split_ifs
    · exact (map_hadamard_map_gauge hS _ _).trans (congrArg _ (congrFun h _))
    · exact congrFun h _

end Holder

/-! ### The first straightening of `D(a, 2a, c)`: the elongated torus `C(a, 4a, c)` -/

section Coordinate

variable (a c : ℕ)

/-- The periods of `C(a, 4a, c)` have `a ∣ x₁`. -/
theorem coordTorus_dvd_zero :
    ∀ γ ∈ frameLattice coordFrame ![(a : ℤ), 4 * a, c], ((a : ℕ) : ℤ) ∣ γ 0 :=
  fun _ hγ ↦ (mem_coordTorus_iff.1 hγ).1

/-- The periods of `C(a, 4a, c)` have `4a ∣ x₂`. -/
theorem coordTorus_dvd_one :
    ∀ γ ∈ frameLattice coordFrame ![(a : ℤ), 4 * a, c], ((2 * (2 * a) : ℕ) : ℤ) ∣ γ 1 :=
  fun _ hγ ↦ by
    have h := (mem_coordTorus_iff.1 hγ).2.1
    push_cast
    rwa [← mul_assoc, show (2 : ℤ) * 2 = 4 by norm_num]

/-- The periods of `C(a, 4a, c)` have `c ∣ x₃`. -/
theorem coordTorus_dvd_two :
    ∀ γ ∈ frameLattice coordFrame ![(a : ℤ), 4 * a, c], ((c : ℕ) : ℤ) ∣ γ 2 :=
  fun _ hγ ↦ (mem_coordTorus_iff.1 hγ).2.2

/-- `D(a, 2a, c)` with the period `2a` cast from `ℕ`. -/
theorem diagTorus_natCast_two_mul :
    diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) = diagTorus a (2 * a) c := by
  push_cast
  rfl

variable {a c} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) ∧ axisNormal ⬝ᵥ v = 0)

include hSec in
/-- **The cross-section of `D(a, 2a, c)` along `x₁` is the cross-section of `C(a, 4a, c)`**. -/
theorem isSection_coordTorus_of_isSection_diagTorus (v : Fin 3 → ℤ) :
    v ∈ S ↔ v ∈ frameLattice coordFrame ![(a : ℤ), 4 * a, c] ∧ axisNormal ⬝ᵥ v = 0 := by
  rw [hSec v, ← mem_planeSection, diagTorus_natCast_two_mul]
  exact isSection_diagTorus_axis a c v

variable [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [DecidableEq ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))]
  [Fintype ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  [DecidableEq ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ) {t : ℤ} (ht1 : 1 < t) (k : ℕ)
  (ha : (a : ℤ) = (2 * k + 2) * t)

include hSec ht1 ha in
/-- **The straightening `D(a, 2a, c) → C(a, 4a, c)` in the proof of [LP1]
`eq:slab-chessboard-coordinate`**, at site walls (`a = (2k + 2) t`, `t > 1`; the link-plane case,
odd `a`, is proved for the insertion `1`
(`integral_photonFermionWeight_diagTorus_axis_le_of_odd`); it is not needed by
`eq:slab-chessboard-coordinate`, where `a = (2N₀ + 2) h` is even — every doubled offset for
`h ≥ 2` is `norm_chamberFunctional_diagTorus_source_le_prod_coordFold_of_two_le`,
AxisSiteChessboard, with the fold between link planes with insertions
`exists_norm_chamberFunctional_diagTorus_axisLink_pow_le_pauli`): the
fold Hölder inequality
from `D(a, 2a, c)` (periods `a e₋, 2a e₊, c e₃`, all of character `-1`) to `C(a, 4a, c)` (periods
`a e₁, 4a e₂, c e₃`, all of character `-1`) along `x₁`, `a = (2k + 2) t`, `t > 1`. For insertions
`Y_l` of the standard slab dominated by a slab Gaussian, an observable `G_D` of `D(a, 2a, c)`
reading `Y_l` on the slab at `l t e₁`, and observables `G_l` of `C(a, 4a, c)` reading the fold of
`Y_l`, `|Z_D[G_D]|^{2k+2} ≤ ∏_l Z_C[fold Y_l]`. -/
theorem abs_integral_photonFermionWeight_diagTorus_axis_pow_le (hr : 0 < r) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1)
    {Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (Fin 3)
      (1 + 1) → ℝ) → ℝ} (hGD : Measurable GD)
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj (le_of_isSection hSec))
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0
          (planeHeight hS (axisStep (S := S) t) + 0) x))
    {GC : Fin (2 * k + 2) → (CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame
      ![(a : ℤ), 4 * a, c]) (Fin 3) (1 + 1) → ℝ) → ℝ} (hGC : ∀ l, Measurable (GC l))
    (hYGC : ∀ l x, GC l (torusField r (fun i ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single i 1)) x) =
      ∏ m : Fin (2 * k + 2), axisFoldIns hS hfin r id (Y l) m
        (readSlab (planeProj (le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)))
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((m : ℕ) • axisStep t) 0
            (planeHeight hS (axisStep (S := S) t) + 0) x)) :
    |∫ u, photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
        pauli w ρ M (diagTorusBackground a (2 * a) c 1 1 1) u * GD (fieldStrength _ r 1 u)| ^
        (2 * k + 2) ≤
      ∏ l : Fin (2 * k + 2), ∫ u, photonFermionWeight (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) pauli w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) u * GC l (fieldStrength _ r 1 u) := by
  have hSΓ := le_of_isSection hSec
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hD := diagTorus_natCast_two_mul a c
  have : NeZero a := ⟨fun h0 ↦ by
    have hpos : (0 : ℤ) < (2 * k + 2) * t := mul_pos (by positivity) (by omega)
    rw [← ha, h0, Nat.cast_zero] at hpos
    exact lt_irrefl _ hpos⟩
  -- the seam background of `D(a, 2a, c)` read along the chain (part A)
  obtain ⟨G, hG, hGlow, hlast⟩ := exists_readLinkField_diagTorusAxis_last hS hSΓ hSΛ
    (coordTorus_dvd_one a c) (coordTorus_dvd_two a c) (hfin := hfin) (δ := 1) (o := 0)
    (H := planeHeight hS (axisStep (S := S) t) + 0)
    (nsmul_axisStep (2 * k + 1) t) (by positivity) (by push_cast; linarith) (by norm_num)
    (by rw [planeHeight_axisStep hS]; omega)
  -- the closing vector `a e₋ = a e₁ - a e₂`, read `a e₁ + d` on the cylinder
  have hd : planeHeight hS (planeCylinderHom S ![0, -(a : ℤ), 0]) = 0 := by
    rw [planeHeight_axis_mk]
    simp
  have hgd : planeCylinderHom S ![(a : ℤ), -a, 0] =
      (2 * k + 2) • axisStep t + planeCylinderHom S ![0, -(a : ℤ), 0] := by
    rw [nsmul_axisStep, axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hcl := closing_diagTorus_axis (a : ℤ) (c : ℤ)
  rw [← hD] at hcl
  have h := abs_integral_photonFermionWeight_axisTwist_pow_le hS hSΓ hSΛ hfin r w ρ M ht1 k ha hd
    hgd _ _ hG hGlow
    (fun j hj b hb ↦ readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) (nsmul_axisStep j t)
      (by have := mul_nonneg (Int.natCast_nonneg j) ht0.le; omega)
      (by rw [planeHeight_axisStep hS]; nlinarith) hb) hlast
    (fun v hv h0 ↦ (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    (fun v hv h0 ↦ (isSection_coordTorus_of_isSection_diagTorus hSec v).2
      ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    hr hw hρ hcl.1
    (fun γ hγ ↦ by
      have h := hcl.2 γ hγ
      rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
      simpa using h) (coordTorus_dvd_zero a c)
    (closing_coordTorus_axis (a : ℤ) (c : ℤ)).1
    (readLinkField_axisCoordSeam_mul_cellTranslate hSΛ _ _)
    (reflectLinkField_planeRefl_axisNormal_axisCoordSeam_mul hS hSΛ _ _) hYm hκ hCY hY hGD hYG hGC
    hYGC
  simpa only [photonFermionWeight_mul_gaugeLinkField] using h

include hSec ht1 ha in
/-- **The straightening `D(a, 2a, c) → C(a, 4a, c)` for Grassmann insertions in the Pauli frame**
(the direction `x₁` in the proof of [LP1] `eq:slab-chessboard-coordinate`, at site walls,
`a = (2k + 2) t`, `t > 1`, at the spin matrices `γ_μ = diag(σ_μ, -σ_μ)`; the photon case is
`abs_integral_photonFermionWeight_diagTorus_axis_pow_le`): the fold Hölder inequality from
`D(a, 2a, c)` (periods `a e₋, 2a e₊, c e₃`, all of character `-1`, the background
`diagTorusBackground` in the axis gauge `diagTorusAxisGauge`, gauge equivalent to it by
`chamberFunctional_mul_gaugeLinkField`) to `C(a, 4a, c)` (periods `a e₁, 4a e₂, c e₃`, all of
character `-1`) along `x₁`. There is a seam gauge `G = ±1`, equal to `1` below the height `2t`,
such that for Grassmann insertions `F_l` of the standard slab dominated by a slab Gaussian,
observables `Ψ_l` of `C(a, 4a, c)` placing the folds of `F_l` by the reflection `Θ` of
`eq:reg-grassmann-reflection`, and every observable `Φ` of `D(a, 2a, c)` placing `F_l` on the
slab at `l t e₁` (gauged by `G` on the last slab), `‖Z_D[Φ]‖^{2k+2} ≤ ∏_l ‖Z_C[Ψ_l]‖`; every
`Z_C[Ψ_l]` is a nonnegative real (`chamberFunctional_axisFold_nonneg_pauli`). -/
theorem exists_norm_chamberFunctional_diagTorus_axis_pow_le_pauli [NeZero a]
    [DecidableEq (PlaneCylinder S)]
    [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {Ψ : Fin (2 * k + 2) → Configuration (fun μ ↦ (QuotientAddGroup.mk'
      (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c]) ×
        SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)}
    (hΨ : ∀ l (A : CubicalCell ((Fin 3 → ℤ) ⧸ frameLattice coordFrame ![(a : ℤ), 4 * a, c])
        (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) (1 + 1)),
      Ψ l ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1) =
        (List.ofFn fun m : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj (le_of_isSection
                (isSection_coordTorus_of_isSection_diagTorus hSec))) ((m : ℕ) • axisStep t) a.1.1,
                  a.1.2)))
          ((if m = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisStep_add_eq hS) (axisStep_add_eq hS)) (F l) m D)
            else axisFoldIns hS hfin r (slabReflectIns axisNormal_dvd_two
                (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
                (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal axisNormal))
                (axisStep_add_eq hS) (axisStep_add_eq hS)) (F l) m)
            (readSlab (planeProj (le_of_isSection
              (isSection_coordTorus_of_isSection_diagTorus hSec)))
              (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((m : ℕ) • axisStep t) 0
                (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod) :
    ∃ G : PlaneCylinder S → Circle, (∀ x, G x = 1 ∨ G x = -1) ∧
      (∀ x, planeHeight hS x < 2 * t → G x = 1) ∧
      ∀ Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk'
          (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1 →
          ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) ×
            SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
        (∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))
            (Fin 3) 1 → ℝ)
          (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) (1 + 1)),
          Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1) =
          (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
            (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
              axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
                (chamberProj (planeProj (le_of_isSection hSec)) ((l : ℕ) • axisStep t) a.1.1,
                  a.1.2)))
            ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
                (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                  (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
                (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                  (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (F l D)
              else F l)
              (readSlab (planeProj (le_of_isSection hSec))
                (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0
                  (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod) →
        ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
            (diagTorusBackground a (2 * a) c 1 1 1 * gaugeLinkField (QuotientAddGroup.mk'
              (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (diagTorusAxisGauge a c)) r Φ‖ ^
            (2 * k + 2) ≤
          ∏ l : Fin (2 * k + 2), ‖chamberFunctional (QuotientAddGroup.mk'
            (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (fun μ ↦ fromBlocks (pauli μ) 0 0
              (-pauli μ)) w ρ M (axisCoordSeam 1 (coordTorus_dvd_one a c) *
                axisCoordSeam 2 (coordTorus_dvd_two a c) *
                  axisCoordSeam 0 (coordTorus_dvd_zero a c)) r (Ψ l)‖ := by
  have hSΓ := le_of_isSection hSec
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hD := diagTorus_natCast_two_mul a c
  -- the seam background of `D(a, 2a, c)` read along the chain (part A)
  obtain ⟨G, hG, hGlow, hlast⟩ := exists_readLinkField_diagTorusAxis_last hS hSΓ hSΛ
    (coordTorus_dvd_one a c) (coordTorus_dvd_two a c) (hfin := hfin) (δ := 1) (o := 0)
    (H := planeHeight hS (axisStep (S := S) t) + 0)
    (nsmul_axisStep (2 * k + 1) t) (by positivity) (by push_cast; linarith) (by norm_num)
    (by rw [planeHeight_axisStep hS]; omega)
  refine ⟨G, hG, hGlow, fun Φ hΦ ↦ ?_⟩
  -- the closing vector `a e₋ = a e₁ - a e₂`, read `a e₁ + d` on the cylinder
  have hd : planeHeight hS (planeCylinderHom S ![0, -(a : ℤ), 0]) = 0 := by
    rw [planeHeight_axis_mk]
    simp
  have hgd : planeCylinderHom S ![(a : ℤ), -a, 0] =
      (2 * k + 2) • axisStep t + planeCylinderHom S ![0, -(a : ℤ), 0] := by
    rw [nsmul_axisStep, axisStep, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp [ha]
  have hcl := closing_diagTorus_axis (a : ℤ) (c : ℤ)
  rw [← hD] at hcl
  exact norm_chamberFunctional_axisTwist_pow_le_pauli hS hSΓ hSΛ hfin r w ρ M ht1 k ha hd hgd _ _
    hG hGlow
    (fun j hj b hb ↦ readLinkField_diagTorusAxis_of_lt hS hSΓ hSΛ (coordTorus_dvd_one a c)
      (coordTorus_dvd_two a c) (nsmul_axisStep j t)
      (by have := mul_nonneg (Int.natCast_nonneg j) ht0.le; omega)
      (by rw [planeHeight_axisStep hS]; nlinarith) hb) hlast
    (fun v hv h0 ↦ (hSec v).2 ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    (fun v hv h0 ↦ (isSection_coordTorus_of_isSection_diagTorus hSec v).2
      ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩)
    hr hw hρ hcl.1
    (fun γ hγ ↦ by
      have h := hcl.2 γ hγ
      rw [axisNormal_dotProduct, axisNormal_dotProduct] at h
      simpa using h) (coordTorus_dvd_zero a c)
    (closing_coordTorus_axis (a : ℤ) (c : ℤ)).1
    (readLinkField_axisCoordSeam_mul_cellTranslate hSΛ _ _)
    (reflectLinkField_planeRefl_axisNormal_axisCoordSeam_mul hS hSΛ _ _) hFm hκ hCF hF hΦ hΨ

include hSec ht1 ha in
/-- **`Z_{D(a, 2a, c)}[1] ≤ Z_{C(a, 4a, c)}[1]` at site walls**, all characters `-1`,
`a = (2k + 2) t`, `t > 1`: the even case of the third link of [LP1] `eq:slab-partition-chain`
(`a = n/2`, `c = n`, `n ≡ 0 mod 4`); odd `a` folds at a link plane
(`integral_photonFermionWeight_diagTorus_axis_le_of_odd`), and every `a ≥ 4` is
`integral_photonFermionWeight_diagTorus_axis_le`. -/
theorem integral_photonFermionWeight_diagTorus_axis_le_of_eq_mul (hr : 0 < r)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) :
    ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          pauli w ρ M (diagTorusBackground a (2 * a) c 1 1 1) u ≤
      ∫ u : Configuration (fun μ ↦ (QuotientAddGroup.mk'
        (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) (Pi.single μ 1)) r 1,
        photonFermionWeight (QuotientAddGroup.mk'
          (frameLattice coordFrame ![(a : ℤ), 4 * a, c])) pauli w ρ M
        (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c) *
          axisCoordSeam 0 (coordTorus_dvd_zero a c)) u := by
  have hS := dotProduct_eq_zero_of_isSection hSec
  have hfin := finite_planeHeight_preimage axisNormal_dvd_two hSec
  have hSΛ := le_of_isSection (isSection_coordTorus_of_isSection_diagTorus hSec)
  -- the constant insertion is dominated by the slab Gaussian, and its fold is constant
  have hY1 : ∀ D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0),
      |(1 : ℝ)| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
        (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        1 * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (1 / 4)
          (axisStep t) 0 D := fun D ↦ by
    rw [abs_one, one_mul, one_mul]
    exact slabWeight_le_slabGauss (by norm_num) (fun _ ↦ by norm_num) D
  have hfold1 : ∀ (m : ℕ) (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 0 (planeHeight hS (axisStep (S := S) t) + 0)),
      axisFoldIns hS hfin r id (fun _ ↦ (1 : ℝ)) m D = 1 :=
    fun m D ↦ by
      unfold axisFoldIns
      split_ifs <;> rfl
  have h := abs_integral_photonFermionWeight_diagTorus_axis_pow_le hSec hS hfin r w ρ M ht1 k ha
    hr hw hρ (Y := fun _ _ ↦ 1) (fun _ ↦ measurable_const) (by norm_num : (0 : ℝ) < 1 / 4)
    zero_le_one (fun _ ↦ hY1) (GD := fun _ ↦ 1) measurable_const
    (fun _ ↦ Finset.prod_const_one.symm) (GC := fun _ _ ↦ 1) (fun _ ↦ measurable_const)
    (fun _ _ ↦ (Finset.prod_eq_one fun (m : Fin (2 * k + 2)) _ ↦ hfold1 m _).symm)
  have hnn := integral_photonFermionWeight_axisFold_nonneg hS hSΛ hfin r w ρ M ht1 k ha
    (coordTorus_dvd_zero a c)
    (axisCoordSeam 1 (coordTorus_dvd_one a c) * axisCoordSeam 2 (coordTorus_dvd_two a c))
    (readLinkField_axisCoordSeam_mul_cellTranslate hSΛ _ _)
    (fun v hv h0 ↦ (isSection_coordTorus_of_isSection_diagTorus hSec v).2
      ⟨hv, by rw [axisNormal_dotProduct]; exact h0⟩) hr hw hρ
    (closing_coordTorus_axis (a : ℤ) (c : ℤ)).1
    (reflectLinkField_planeRefl_axisNormal_axisCoordSeam_mul hS hSΛ _ _) (Y := fun _ ↦ 1)
    measurable_const (by norm_num : (0 : ℝ) < 1 / 4) zero_le_one
    hY1 (GC := fun _ ↦ 1) measurable_const
    (fun _ ↦ (Finset.prod_eq_one fun (m : Fin (2 * k + 2)) _ ↦ hfold1 m _).symm)
  simp only [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h hnn
  exact (le_abs_self _).trans ((pow_le_pow_iff_left₀ (abs_nonneg _) hnn (by positivity)).1 h)

end Coordinate

end AbelianGauge
