/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.BlockGauge
public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift
public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Model.ChamberDirac.Gauge
public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage

/-!
# The removal of the real gauge in the chamber block integration

The exact block density identity ([NL1, prop:rg-step-density-identity]) evaluates the incoming
density at the photon field `H_k A_k(ζ) = 𝒜 + 𝒵(ζ) - dω_k`, and its block Gaussian carries the
outgoing phases `e^{± i e ω_k}`. Its proof removes the real gauge `ω_k` by the change of variables
`Ψ ↦ e^{i e ω} Ψ`, `Ψ̄ ↦ e^{-i e ω} Ψ̄`. This file owns that step at chamber level, at complex
connections and on C9's averages with complex phases (`blockAverageUnits`):

* `linkPhaseC q B` (`b ↦ e^{i q B(b)}`): the chamber link field of a complex connection on the
  lattice links (`LatticeGauge.LatticeLink`, through `LatticeLink.equivCubicalCell`);
  `linkPhaseC_sub_gradient`: a real gauge `ω` of the photon sites,
  `e^{iq(B - ∇ω)} = e^{iqB} · d(e^{-iqω})` (`gaugeLinkField`);
* `bondPhaseC_mul_gaugeLinkField`: the bond phases of a gauged complex link field are conjugated
  by the gauge at the two photon sites;
* `chamberDiracC_eq_diagonal_mul_mul_diagonal`: the chamber Dirac matrix of a complex link field
  with conjugated bond phases is conjugate by the site diagonal (`c : X → ℂˣ`);
* `blockAverageUnits_gauge`: the average with phases `φ c / κ(block)` is `κ⁻¹ Q_φ c`;
* `berezinPartial_exp_blockAction_chamberDiracC_gauge`: the chamber block integration at the
  gauged data, with the outgoing phases `κ⁻¹ Φ`, `κ Φ̄`, equals that at the ungauged data with the
  integrand gauged by `pairMap (c⁻¹) (c)` (from `ExteriorAlgebra.map_blockAction_gauge`).

Not done here: the photon box integral and its normalization `μ_I(Box_k)`, the scaling
`⟨ψ̄'_L, ψ'_L⟩ = L ⟨ψ̄', ψ'⟩` with `n_k = L³ n_{k+1}` (the rescaled mass and vacuum), and the gauge
covariance of the activity; these are the remaining photon side of
[NL1, prop:rg-step-density-identity].

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §3,
  prop:rg-step-density-identity and its proof.
-/

@[expose] public section

noncomputable section

open Finset Matrix CubicalCell ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-! ### The link field of a connection on the lattice links -/

/-- **The complex link field of a complex connection** `B` on the lattice links:
`b ↦ e^{i q B(b)}`, read through `LatticeLink.equivCubicalCell`. -/
def linkPhaseC (q : ℝ) (B : LatticeGauge.LatticeLink X (Fin (n + 1)) → ℂ) :
    CubicalCell X (Fin (n + 1)) 1 → ℂ :=
  fun b ↦ Complex.exp (Complex.I * q * B (LatticeGauge.LatticeLink.equivCubicalCell.symm b))

omit [AddCommGroup X] in
theorem linkPhaseC_linkEquiv (q : ℝ) (B : LatticeGauge.LatticeLink X (Fin (n + 1)) → ℂ) (x : X)
    (ν : Fin (n + 1)) :
    linkPhaseC q B (linkEquiv (x, ν)) = Complex.exp (Complex.I * q * B ⟨x, ν⟩) := by
  simp only [linkPhaseC, LatticeGauge.LatticeLink.equivCubicalCell, Equiv.symm_trans_apply,
    Equiv.symm_apply_apply, LatticeGauge.LatticeLink.equivProd_symm_apply]

/-- **A real gauge of a connection on the lattice links**: `e^{iq(B - ∇ω)} = e^{iqB} · d(e^{-iqω})`,
`∇` the lattice gradient (`LatticeGauge.Abelian.gradient`) and `d` the link field of a gauge
(`gaugeLinkField`). -/
theorem linkPhaseC_sub_gradient (q : ℝ) (B : LatticeGauge.LatticeLink X (Fin (n + 1)) → ℂ)
    (ω : X → ℝ) :
    linkPhaseC q (B - fun l ↦
        (LatticeGauge.Abelian.gradient (fun ν ↦ p (Pi.single ν 1)) ω l : ℂ)) =
      linkPhaseC q B * fun b ↦
        (gaugeLinkField p (fun x ↦ Circle.exp (-(q * ω x))) b : ℂ) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [Pi.mul_apply, linkPhaseC_linkEquiv, linkPhaseC_linkEquiv, gaugeLinkField_linkEquiv,
    Circle.coe_mul, Circle.coe_inv, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_neg,
    ← Complex.exp_add, ← Complex.exp_add, Pi.sub_apply,
    LatticeGauge.Abelian.gradient_apply, LatticeGauge.LatticeLink.target]
  congr 1
  push_cast
  ring

/-! ### Gauge covariance at complex connections -/

theorem bondPhase_one (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p (1 : CubicalCell X (Fin (n + 1)) 1 → Circle) x i = 1 := by
  unfold bondPhase
  split_ifs <;> simp

/-- **The bond phases of a gauged complex link field**: multiplying `z` by the link field of the
gauge `g` conjugates every bond phase by `g` at its two photon sites. -/
theorem bondPhaseC_mul_gaugeLinkField (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (g : X → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p (z * fun b ↦ (gaugeLinkField p g b : ℂ)) x i =
      (((Circle.toUnits (g x.1))⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i *
        (Circle.toUnits (g (chamberNeighbor p x i).1) : ℂ) := by
  have h := bondPhase_mul_gaugeLinkField p 1 g x i
  rw [one_mul, bondPhase_one, mul_one] at h
  rw [bondPhaseC_mul, bondPhaseC_coe, h, ← map_inv, coe_toUnits, coe_toUnits, Circle.coe_mul]
  ring

variable [DecidableEq X] {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **Gauge covariance of the complex chamber Dirac matrix**: if the bond phases of `z'` are those
of `z` conjugated by `c : X → ℂˣ` at the photon sites of the two ends, the chamber Dirac matrices
are conjugate by the site diagonal `c ∘ π`. -/
theorem chamberDiracC_eq_diagonal_mul_mul_diagonal [Fintype X] [Fintype s]
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} (c : X → ℂˣ)
    (h : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1) :
    chamberDiracC p γ w ρ M z' = diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) *
      chamberDiracC p γ w ρ M z * diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
  rw [chamberDiracC, chamberDiracC, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, diagonal_mul_diagonal, ← diagonal_one]
    congr 2
    funext a
    exact (Units.inv_mul (c a.1.1)).symm
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [diagonal_mul_hoppingMatrix_mul_diagonal (fun x : X × SignedPerm (Fin (n + 1)) ↦
      (((c x.1)⁻¹ : ℂˣ) : ℂ)) (fun x ↦ (c x.1 : ℂ))]
    congr 1
    funext x
    rw [h, smul_smul]
    congr 1
    ring

variable {B : Type*} [DecidableEq B]

omit [AddCommGroup X] in
/-- **Gauge covariance of the average with complex phases**: the phases `φ c / κ(block)` give
`Q' = diag(κ)⁻¹ Q diag(c)`. -/
theorem blockAverageUnits_gauge [Fintype X] [Fintype s] [Fintype B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ : X × SignedPerm (Fin (n + 1)) → ℂˣ) (c : X → ℂˣ)
    (κ : B → ℂˣ) :
    blockAverageUnits (s := s) β (fun v ↦ φ v * c v.1 * (κ (β v))⁻¹) =
      diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) * blockAverageUnits (s := s) β φ *
        diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
  ext a b
  rw [mul_diagonal, diagonal_mul, blockAverageUnits_apply, blockAverageUnits_apply]
  split_ifs with hb
  · rw [← hb.1]
    simp only [Units.val_mul]
    ring
  · ring

/-- **The removal of the real gauge in the chamber block integration** (the Grassmann step of
[NL1, prop:rg-step-density-identity]): if the bond phases of `z'` are those of `z` conjugated by
`c`, the block integration with the chamber Dirac matrix of `z'`, the averages with the phases
`φ c / κ` and `ψ c⁻¹ κ`, and the outgoing fields `κ⁻¹ Φ`, `κ Φ̄`, equals the block integration
with the data of `z`, `φ`, `ψ`, `Φ`, `Φ̄` and the integrand gauged by `ψ ↦ c⁻¹ ψ`, `ψ̄ ↦ c ψ̄`. -/
theorem berezinPartial_exp_blockAction_chamberDiracC_gauge [Fintype X] [Fintype s] [Fintype B]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] {N : Type*} [AddCommGroup N] [Module ℂ N]
    [Module ℚ (ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) × N))]
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} (c : X → ℂˣ)
    (h : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1)
    (β : X × SignedPerm (Fin (n + 1)) → B) (φ ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ)
    (κ : B → ℂˣ) (b : ℂ) (Φ Φ' : B × s → N)
    (F : ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) × N)) :
    berezinPartial (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction (chamberDiracC p γ w ρ M z')
          (blockAverageUnits β fun v ↦ φ v * c v.1 * (κ (β v))⁻¹)
          (blockAverageUnits β fun v ↦ ψ v * (c v.1)⁻¹ * κ (β v)) b
          (fun a ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ) • Φ a) fun a ↦ (κ a.1 : ℂ) • Φ' a) * F) =
      berezinPartial (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2))
        (IsNilpotent.exp (blockAction (chamberDiracC p γ w ρ M z) (blockAverageUnits β φ)
          (blockAverageUnits β ψ) b Φ Φ') *
          map ((pairMap (diagonal fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ))
            (diagonal fun a ↦ (c a.1.1 : ℂ))).prodMap LinearMap.id) F) := by
  have key := berezinPartial_exp_blockAction_mul_gauge (chamberDiracC p γ w ρ M z')
    (blockAverageUnits β fun v ↦ φ v * c v.1 * (κ (β v))⁻¹)
    (blockAverageUnits β fun v ↦ ψ v * (c v.1)⁻¹ * κ (β v)) b Φ Φ'
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1)⁻¹) (fun a : B × s ↦ (κ a.1)⁻¹) F
  simp only [inv_inv] at key
  have hcc : (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)) *
      diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact Units.mul_inv _
  have hcc' : (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun a ↦ (c a.1.1 : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact Units.inv_mul _
  have hκκ : (diagonal fun a : B × s ↦ (κ a.1 : ℂ)) *
      diagonal (fun a ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact Units.mul_inv _
  have hκκ' : (diagonal fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
      diagonal (fun a ↦ (κ a.1 : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    exact Units.inv_mul _
  have hD : (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)) *
      chamberDiracC p γ w ρ M z' * diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) =
        chamberDiracC p γ w ρ M z := by
    rw [chamberDiracC_eq_diagonal_mul_mul_diagonal p γ w ρ M c h, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hcc, Matrix.one_mul, Matrix.mul_assoc, hcc, Matrix.mul_one]
  have hA : (diagonal fun a : B × s ↦ (κ a.1 : ℂ)) *
      blockAverageUnits β (fun v ↦ φ v * c v.1 * (κ (β v))⁻¹) *
        diagonal (fun a ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) = blockAverageUnits β φ := by
    rw [blockAverageUnits_gauge, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hκκ, Matrix.one_mul,
      Matrix.mul_assoc, hcc, Matrix.mul_one]
  have hA' : (diagonal fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
      blockAverageUnits β (fun v ↦ ψ v * (c v.1)⁻¹ * κ (β v)) *
        diagonal (fun a ↦ (c a.1.1 : ℂ)) = blockAverageUnits β ψ := by
    have := blockAverageUnits_gauge (s := s) β ψ (fun x ↦ (c x)⁻¹) (fun e ↦ (κ e)⁻¹)
    simp only [inv_inv] at this
    rw [this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hκκ', Matrix.one_mul, Matrix.mul_assoc,
      hcc', Matrix.mul_one]
  rw [← hD, ← hA, ← hA']
  convert key

end AffineSignedPerm
