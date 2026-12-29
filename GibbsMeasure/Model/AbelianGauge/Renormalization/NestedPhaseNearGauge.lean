/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionRows
public import GibbsMeasure.Model.ChamberDirac.CoarseTransport
public import GibbsMeasure.Model.ChamberDirac.Gauge
public import GibbsMeasure.Model.LatticeGauge.CubePartition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The averaging phases and the links of a real connection near a pure gauge

QED3.tex 31a47c5 l.17329–17342: the averaging phases are `φ_A(y, c) = e^{iϕ_A(y, c)}`,
`ϕ_A = e_* η_* τ_{k_*} A`, the six-order path averages summed along the nested block centres
(l.7640–7646), and the first phase uses only the bonds inside the block `Δ_y`. On the torus
`(ℤ/L^k N')^(n+1)` they are the carrier's `nestedPhase (torusCast _) q B` at `q = e_*` and the
lattice-unit field `B = η_* A`. For a real field `B` within `δ` of a gradient `d f` on the links
based in a set of cubes of side `sc` with `L^k ∣ sc` (the print's `A = B + dλ` on the cube
enlargements, l.7213–7224), the phases there are within `(n + 1) L^k δ` of `e^{i f}` times the
block constant `e^{-i f(z_y)}`, `z_y` the centre of the block: the phase closeness is a
CONCLUSION of the link closeness. The links `e^{iqB}` are within `δ` of the link field of the gauge
`e^{i f}`.

WEAKER than the print, first: the constant `(n + 1) L^k` for the print's
`(3/2)(L - 1) Σ_{j<k} L^j ≤ (3/2) L^k` (l.17340–17342; the carrier's locality bound
`AffineSignedPerm.norm_nestedPhaseMap_le_of_block`).

* `norm_expLinkC_sub_gaugeLinkField_le`: the links of a field near a gradient.
* `norm_nestedPhase_sub_gauge_le`: the averaging phases of a field near a gradient.

## References

* QED3.tex 31a47c5: l.7213–7224, l.7640–7646, l.17329–17342.
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian CubicalCell ZMod EuclideanSpace

namespace AffineSignedPerm

/-- **The links of a real field near a gradient** (QED3.tex 31a47c5 l.7213–7224, `A = B + dλ`): the
link field `e^{iqB}` of a real connection `B` differs on the link `x → x + e_ν` from the link
field of the gauge transformation `e^{i f}` by at most `|q B(x, ν) - (f(x + e_ν) - f(x))|`. -/
theorem norm_expLinkC_sub_gaugeLinkField_le {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (q : ℝ) (B : CubicalCell X (Fin (n + 1)) 1 → ℝ) (f : X → ℝ)
    (x : X) (ν : Fin (n + 1)) :
    ‖expLinkC q (fun l ↦ (B l : ℂ)) (linkEquiv (x, ν)) -
        (gaugeLinkField p (fun y ↦ Circle.exp (f y)) (linkEquiv (x, ν)) : ℂ)‖ ≤
      |q * B (linkEquiv (x, ν)) - (f (x + p (Pi.single ν 1)) - f x)| := by
  rw [gaugeLinkField_linkEquiv]
  have e1 : expLinkC q (fun l ↦ (B l : ℂ)) (linkEquiv (x, ν)) =
      Complex.exp (Complex.I * ((q * B (linkEquiv (x, ν)) : ℝ) : ℂ)) := by
    simp only [expLinkC]
    congr 1
    push_cast
    ring
  have e2 : (((Circle.exp (f x))⁻¹ * Circle.exp (f (x + p (Pi.single ν 1))) : Circle) : ℂ) =
      Complex.exp (Complex.I * ((f (x + p (Pi.single ν 1)) - f x : ℝ) : ℂ)) := by
    rw [Circle.coe_mul, Circle.coe_inv, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e3 : Complex.exp (Complex.I * ((q * B (linkEquiv (x, ν)) : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((f (x + p (Pi.single ν 1)) - f x : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((f (x + p (Pi.single ν 1)) - f x : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((q * B (linkEquiv (x, ν)) -
          (f (x + p (Pi.single ν 1)) - f x) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e1, e2, e3, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

/-- **The averaging phases of a real field near a gradient** (QED3.tex 31a47c5 l.17329–17342 with
l.7213–7224 and l.7640–7646). WEAKER than the print, first: the constant `(n + 1) L^k` for the
print's `(3/2) L^k` (l.17340–17342). For odd `L` and `L^k ∣ sc`: if a real field `B` on the torus
`(ℤ/L^k N')^(n+1)` is within `δ` of the gradient of `f` on the links based at the sites of a set
`Y` of cubes of side `sc`, then at every site `x` of `Y` the averaging phase
`φ(x) = e^{iq τ_k B (x)}` is within `(n + 1) L^k δ` of `e^{i f(x)} e^{-i f(z)}`, `z` the centre of
the block of side `L^k` of `x`. The phases read only the block of `x`, which lies in the cube of
`x`; `τ_k (d f)(x) = f(x) - f(z)` (`nestedPhaseMap_gradient`). -/
theorem norm_nestedPhase_sub_gauge_le {n L k N' sc K : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (hk : L ^ k ∣ sc) (q : ℝ)
    (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℝ)
    (f : (Fin (n + 1) → ZMod (L ^ k * N')) → ℝ) (Y : Set (Fin (n + 1) → ZMod K)) {δ : ℝ}
    (hB : ∀ x ν, x ∈ cubeSites sc K Y →
      |q * B (linkEquiv (x, ν)) - (f (x + Pi.single ν 1) - f x)| ≤ δ)
    {x : Fin (n + 1) → ZMod (L ^ k * N')} (hx : x ∈ cubeSites sc K Y) :
    ‖(nestedPhase (torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ)) x : ℂ) -
        ((Circle.exp (f x) *
          (Circle.exp (f (torusBlockCenter (L ^ k) N' (torusBlockIndex (L ^ k) N' x))))⁻¹ :
            Circle) : ℂ)‖ ≤ (n + 1) * L ^ k * δ := by
  have hfield : (q : ℂ) • (fun l ↦ (B l : ℂ)) =
      (fun l : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 ↦
        ((f ((linkEquiv.symm l).1 + torusCast (L ^ k * N') (Pi.single (linkEquiv.symm l).2 1)) -
          f (linkEquiv.symm l).1 : ℝ) : ℂ)) +
      (fun l ↦ ((q * B l - (f ((linkEquiv.symm l).1 +
          torusCast (L ^ k * N') (Pi.single (linkEquiv.symm l).2 1)) -
          f (linkEquiv.symm l).1) : ℝ) : ℂ)) := by
    funext l
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    push_cast
    ring
  have hlin := congrArg (fun A ↦ nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift A (x, 1))
    hfield
  simp only [_root_.map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hlin
  have hc : torusCast (L ^ k * N') (blockCenter (L ^ k) (blockIndex (L ^ k) (torusLift x))) =
      torusBlockCenter (L ^ k) N' (torusBlockIndex (L ^ k) N' x) := by
    have htc : torusCoarse (L ^ k) N' x = torusBlockIndex (L ^ k) N' x := rfl
    rw [blockIndex_torusLift_eq_torusLift_torusCoarse, htc]
    funext μ
    simp only [torusCast_apply, blockCenter, torusLift_apply, torusBlockCenter, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_mul]
  have hgr := nestedPhaseMap_gradient (torusCast (L ^ k * N')) L k (torusCast_torusLift _) f (x, 1)
  dsimp only at hgr
  rw [hc] at hgr
  obtain ⟨r, hr⟩ : ∃ r : ℝ, nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift
      (fun l ↦ ((q * B l - (f ((linkEquiv.symm l).1 +
          torusCast (L ^ k * N') (Pi.single (linkEquiv.symm l).2 1)) -
          f (linkEquiv.symm l).1) : ℝ) : ℂ)) (x, 1) = (r : ℂ) :=
    ⟨_, nestedPhaseMap_ofReal _ _ _ _ _ _⟩
  have hR := norm_nestedPhaseMap_le_of_block hL
    (fun l ↦ ((q * B l - (f ((linkEquiv.symm l).1 +
          torusCast (L ^ k * N') (Pi.single (linkEquiv.symm l).2 1)) -
          f (linkEquiv.symm l).1) : ℝ) : ℂ)) (x, 1) δ fun y μ hy ↦ by
    have hcube : cubeIndex sc K y = cubeIndex sc K x :=
      cubeIndex_eq_of_block_eq hk (isTorusBlocks_torusCoarse (L ^ k) N') hy
    have hyY : y ∈ cubeSites sc K Y := by
      change cubeIndex sc K y ∈ Y
      rw [hcube]
      exact hx
    simp only [Equiv.symm_apply_apply, torusCast_single, Complex.norm_real, Real.norm_eq_abs]
    exact hB y μ hyY
  rw [hr, Complex.norm_real] at hR
  have e1 : (nestedPhase (torusCast (L ^ k * N')) q (fun l ↦ (B l : ℂ)) x : ℂ) =
      Complex.exp (Complex.I * ((f x -
        f (torusBlockCenter (L ^ k) N' (torusBlockIndex (L ^ k) N' x)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (r : ℂ)) := by
    rw [nestedPhase, coe_expPhaseC, ← Complex.exp_add, mul_assoc, hlin, hgr, hr]
    congr 1
    ring
  have e2 : ((Circle.exp (f x) *
      (Circle.exp (f (torusBlockCenter (L ^ k) N' (torusBlockIndex (L ^ k) N' x))))⁻¹ :
        Circle) : ℂ) =
      Complex.exp (Complex.I * ((f x -
        f (torusBlockCenter (L ^ k) N' (torusBlockIndex (L ^ k) N' x)) : ℝ) : ℂ)) := by
    rw [Circle.coe_mul, Circle.coe_inv, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2, ← mul_sub_one, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans hR

end AffineSignedPerm
