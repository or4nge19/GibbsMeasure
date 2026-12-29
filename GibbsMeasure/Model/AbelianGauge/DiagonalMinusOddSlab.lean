/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusOddGauge
public import GibbsMeasure.Model.AbelianGauge.DualSlabGauge

/-!
# The slab operators of `C(n)` and `D'(a, n, n)` along `ℓ₋` have equal Schatten norms, any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299 ("the boundary spaces and the slab operator `𝔖[G_j]` depend on the cross-section and
the two endpoints"), for the first fold `C(n) → D'(m/2, n, n)` of `prop:fold-any-side`
(L4496–4503) at every side `n`, odd included: on a cross-section `S` of `C(n)` along `ℓ₋`
contained in `D'(a, n, n)` (`⟨n e₊, n e₃⟩`, `isSection_cubicTorus_diagMinus_anySide`), the two
backgrounds read at a base point differ by the coboundary of the cylinder gauge
`cubicDiagMinusGauge` (GAUGE-ODD, `readLinkField_cubicTorus_eq_diagTorus_mul_gauge`), which flips
across `x₁ ≡ 0`, `x₂ ≡ 0 mod n` inside every slab; by GAUGE-COV (`dualSlabOp_mul_gaugeLinkField`)
the two slab operators are conjugate by the gauge unitaries of both boundary spaces.

* `cubicDiagMinusGauge_eq_one_or`: the gauge is `±1`.
* `dualSlabOp_cubicTorus_eq_diagTorus`: `𝔖_{C(n)}[Y] = W_up 𝔖_{D'(a,n,n)}[Y] W_low` for every slab
  (any class system, step, levels, weights, split, `P` commuting with the diagonal Fock weights)
  and every photon insertion `Y`.
* `schattenNorm_dualSlabOp_cubicTorus_eq_diagTorus`: `‖𝔖_{C(n)}[Y]‖_p = ‖𝔖_{D'(a,n,n)}[Y]‖_p`.
* Witnesses: `fockWeight_mul_fockParity_comm` (the closing parity satisfies the hypothesis on
  `P`), `cubicDiagMinusGauge_seven_three_zero`, `cubicDiagMinusGauge_seven_seven_four` (at the odd
  side `n = 7`, `a = 5`, the gauge takes both values on the level `x₁ - x₂ = 3`: it is not trivial
  at the crossing sites of a level, so the one-sided `dualSlabEntry_mul_gaugeLinkField` does not
  apply).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §10 `prop:unequal-slabs`, `prop:fold-any-side`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra

namespace AbelianGauge

/-- **The closing parity commutes with the diagonal Fock weights** (both are diagonal;
`fockWeight_neg_one`, `fockWeight_mul`). -/
theorem fockWeight_mul_fockParity_comm {κ : Type*} [Fintype κ] [LinearOrder κ]
    (d : κ ×ₗ Fin 2 → ℂ) : fockWeight d * fockParity = fockParity * fockWeight d := by
  rw [← fockWeight_neg_one, fockWeight_mul, fockWeight_mul, mul_comm]

section OddSlab

variable (n a : ℕ) {S : AddSubgroup (Fin 3 → ℤ)} (hSC : S ≤ cubicTorus (n : ℤ))
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- **The diagonal gauge of `C(n)` relative to `D'(a, n, n)` is `±1`**
(`neg_one_zpow_eq_one_or`). -/
theorem cubicDiagMinusGauge_eq_one_or (x : PlaneCylinder S) :
    cubicDiagMinusGauge n a hSC hS x = 1 ∨ cubicDiagMinusGauge n a hSC hS x = -1 := by
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  rw [cubicDiagMinusGauge_planeCylinderHom]
  exact neg_one_zpow_eq_one_or _

variable (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {Sp : Type*} [DecidableEq Sp] (γ : Fin 3 → Matrix Sp Sp ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal Sp k)]
  {O : Type*} [DecidableEq O] [Finite O] (ofs : O → ℤ)
  [MeasurableSpace (Σ c : O, Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c) ×ₗ
    Fin 2))]
  [MeasurableSingletonClass (Σ c : O, Finset (chainMode (planeHeight hS) diagMinusNormal Sp
    (ofs c) ×ₗ Fin 2))]

/-- **The slab operators of `C(n)` and `D'(a, n, n)` along `ℓ₋` are conjugate by the gauge
unitaries of both boundary spaces, at every side `n`** ([LP1] `prop:unequal-slabs` L4297–4299 for
the first fold of `prop:fold-any-side`, L4496–4503): for a cross-section `S` of `C(n)` along `ℓ₋`
contained in `D'(a, n, n)`, a base point `x₀`, every slab (classes `c`, `c'` of any class system,
step `v`, height `H`, weights `β`, `α`, split `θ`, a matrix `P` commuting with the diagonal Fock
weights) and every photon insertion `Y`, the slab operator in the background of `C(n)` read at
`x₀` is `W_up 𝔖 W_low`, `𝔖` the slab operator in the background of `D'(a, n, n)` read at `x₀` and
`W` the signs of `g = cubicDiagMinusGauge (· + x₀)` at the crossing sites
(`readLinkField_cubicTorus_eq_diagTorus_mul_gauge`, `dualSlabOp_mul_gaugeLinkField`). -/
theorem dualSlabOp_cubicTorus_eq_diagTorus [NeZero n] [NeZero a] (x₀ : PlaneCylinder S)
    (c c' : O) {H : ℤ} (v : PlaneCylinder S) (hH : H = planeHeight hS v + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp (ofs c) H)]
    (β : chainMode (planeHeight hS) diagMinusNormal Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (hP : ∀ d, fockWeight d * P = P * fockWeight d)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H → ℝ) :
    dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v hH
        hgap (readLinkField (planeProj hSC) x₀ (axisCoordSeam 0 (cubicTorus_dvd n 0) *
          axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2))) β α P θ
        (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) =
      dualGaugeOp (planeCylinderHom S) hfin r ofs (fun _ q ↦
          (cubicDiagMinusGauge n a hSC hS ((ofLex (ofLex q).1).1.1.1.1 + v + x₀) : ℂ))
          (fun _ _ ↦ Circle.norm_coe _) ∘L
        dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c'
          v hH hgap (readLinkField (planeProj hSD) x₀ (diagTorusBackground a n n 1 0 1)) β α P θ
          (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) ∘L
        dualGaugeOp (planeCylinderHom S) hfin r ofs (fun _ q ↦
          (cubicDiagMinusGauge n a hSC hS ((ofLex (ofLex q).1).2.1.1.1 + x₀) : ℂ))
          (fun _ _ ↦ Circle.norm_coe _) := by
  rw [readLinkField_cubicTorus_eq_diagTorus_mul_gauge n a hSC hS hSD x₀]
  exact dualSlabOp_mul_gaugeLinkField (planeCylinderHom S) hfin r γ w ρ M ofs
    diagMinusNormal_dvd_two c c' v hH hgap _
    (fun x ↦ cubicDiagMinusGauge_eq_one_or n a hSC hS (x + x₀)) β α P hP θ _ _
    fun D ↦ (AlgHom.commutes _ _).symm

/-- **The slab operators of `C(n)` and `D'(a, n, n)` along `ℓ₋` have equal Schatten norms, at
every side `n`** (the Schatten form of `dualSlabOp_cubicTorus_eq_diagTorus`,
`schattenNorm_dualSlabOp_mul_gaugeLinkField`): `‖𝔖_{C(n)}[Y]‖_p = ‖𝔖_{D'(a,n,n)}[Y]‖_p` for
every exponent `p`. -/
theorem schattenNorm_dualSlabOp_cubicTorus_eq_diagTorus [NeZero n] [NeZero a]
    (x₀ : PlaneCylinder S) (c c' : O) {H : ℤ} (v : PlaneCylinder S)
    (hH : H = planeHeight hS v + ofs c') (hgap : ofs c < H)
    [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp (ofs c) H)]
    (β : chainMode (planeHeight hS) diagMinusNormal Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) diagMinusNormal Sp (ofs c') ×ₗ Fin 2)) ℂ)
    (hP : ∀ d, fockWeight d * P = P * fockWeight d)
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H → ℝ)
    (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c' v hH
        hgap (readLinkField (planeProj hSC) x₀ (axisCoordSeam 0 (cubicTorus_dvd n 0) *
          axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2))) β α P θ
        (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M ofs c c'
          v hH hgap (readLinkField (planeProj hSD) x₀ (diagTorusBackground a n n 1 0 1)) β α P θ
          (fun D ↦ algebraMap ℂ _ (Y D : ℂ))).schattenNorm e := by
  rw [readLinkField_cubicTorus_eq_diagTorus_mul_gauge n a hSC hS hSD x₀]
  exact schattenNorm_dualSlabOp_mul_gaugeLinkField (planeCylinderHom S) hfin r γ w ρ M ofs
    diagMinusNormal_dvd_two c c' v hH hgap _
    (fun x ↦ cubicDiagMinusGauge_eq_one_or n a hSC hS (x + x₀)) β α P hP θ _ _
    (fun D ↦ (AlgHom.commutes _ _).symm) e

end OddSlab

/-! ### Witnesses at the odd side `n = 7` -/

section Witness

/-- The cross-section `⟨7 e₊, 7 e₃⟩` of `C(7)` along `ℓ₋` lies in `C(7)`. -/
theorem planeSection_cubicTorus_seven_le :
    planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal ≤ cubicTorus ((7 : ℕ) : ℤ) :=
  fun _ hv ↦ (mem_planeSection.1 hv).1

/-- **The gauge at the odd side `n = 7`, `a = 5`, at the site `(3, 0, 0)`**: `+1`. -/
theorem cubicDiagMinusGauge_seven_three_zero :
    cubicDiagMinusGauge 7 5 planeSection_cubicTorus_seven_le
        (dotProduct_eq_zero_of_isSection (isSection_cubicTorus_diagMinus_anySide ((5 : ℕ) : ℤ)
          ((7 : ℕ) : ℤ)))
        (planeCylinderHom _ ![3, 0, 0]) = 1 := by
  rw [cubicDiagMinusGauge_planeCylinderHom]
  have h : cubicDiagMinusExp 7 5 ![3, 0, 0] = 0 := by decide
  rw [h, zpow_zero]

/-- **The gauge at the odd side `n = 7`, `a = 5`, at the site `(7, 4, 0)`**: `-1`. The sites
`(3, 0, 0)` and `(7, 4, 0)` lie on the same level `x₁ - x₂ = 3` of `ℓ₋` and differ by
`(4, 4, 0) ∉ ⟨7 e₊, 7 e₃⟩`, so the gauge is not constant on a level: GAUGE-COV acts on both
boundary spaces of a slab (`cubicDiagMinusGauge_seven_three_zero`). -/
theorem cubicDiagMinusGauge_seven_seven_four :
    cubicDiagMinusGauge 7 5 planeSection_cubicTorus_seven_le
        (dotProduct_eq_zero_of_isSection (isSection_cubicTorus_diagMinus_anySide ((5 : ℕ) : ℤ)
          ((7 : ℕ) : ℤ)))
        (planeCylinderHom _ ![7, 4, 0]) = -1 := by
  rw [cubicDiagMinusGauge_planeCylinderHom]
  have h : cubicDiagMinusExp 7 5 ![7, 4, 0] = 1 := by decide
  rw [h, zpow_one]

end Witness

end AbelianGauge
