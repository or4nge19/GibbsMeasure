/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional
public import GibbsMeasure.Model.AbelianGauge.LinkUnfolding
public import GibbsMeasure.Model.AbelianGauge.SliceDeterminant
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianAnalytic

/-!
# The contour identity of the chamber functional

Let `S` be a finite set of links each carrying a distinguished plaquette `σ b` on which an integer
cochain `u` supported in `S` has the coboundary `(d u)(σ b) = s_b u_b`, `s_b ≠ 0` (in [LP1, §8.3],
the electric plaquette leaving the plane of `S` in the normal direction). Then the integer shifts
supported in `S` act freely on the fluxes, the compact link intervals of `S` and the flux sums
unfold to `ℝ^S` (`AbelianGauge.integral_eq_integral_fluxRep`), and the chamber functional obeys
the **contour identity** ([LP1, eq:diag-contour-identity], [M] Proposition 12.5,
`chamberFunctional_contour`):

`Z_𝕋[Φ P] = e^{‖du‖²/2} Z_𝕋[Φ(F - i du) φ_{du}(F) V_u P^{(u)}]`

for a real cochain `u` supported in `S`, `Φ` entire in the plaquette variables and bounded on
each tube of bounded imaginary part, `P = ∑ₐ gₐ(A) Ψₐ` with entire coefficients bounded on each
strip, `P^{(u)} = ∑ₐ gₐ(A - iu) Ψₐ`, `φ_{du}(F) = e^{i⟨du, F⟩}` and `V_u = exp(Q_u)` the fermion
shift of `ImaginaryShift`.

The proof lifts the integrand to an entire function of the complex potential
(`contourIntegrand`): the Maxwell weight and `Φ` of the complex field strength, and the Gaussian
Berezin integrals of the chamber Dirac matrix of the complex link field `e^{2πiζ/r}`, which are
polynomial in its entries (`ExteriorAlgebra.differentiable_berezin_exp_gaussianForm_mul`). On a
strip `|Im ζ| ≤ κ` it is bounded by a constant times the Gaussian of the real field strength
(`norm_contourIntegrand_le`); the distinguished plaquettes make this a Gaussian in the
`S`-coordinates ([LP1, eq:diag-contour-strip]), the majorant of
`AbelianGauge.integral_eq_integral_shift`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3: eq:diag-shift-fermion-polynomial, eq:diag-contour-identity, eq:diag-contour-strip.
* [M] the QED₃ manuscript, Proposition 12.5.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

/-! ### Distinguished plaquettes -/

section Distinguished

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {k : ℕ}

omit [Fintype X] in
/-- **The distinguished cells for real cochains**: the integer identity `(d u)(σ b) = s_b u_b`
for `u` supported in `S` extends to real cochains. -/
theorem coboundary_real_apply_of_supported
    {S : Finset (CubicalCell X ι k)} (σ : CubicalCell X ι k → CubicalCell X ι (k + 1))
    (s : CubicalCell X ι k → ℤ)
    (hσ : ∀ u : CubicalCell X ι k → ℤ, (∀ b ∉ S, u b = 0) → ∀ b ∈ S,
      coboundary e k u (σ b) = s b * u b)
    {v : CubicalCell X ι k → ℝ} (hv : ∀ b ∉ S, v b = 0) {b : CubicalCell X ι k} (hb : b ∈ S) :
    coboundary e k v (σ b) = s b * v b := by
  classical
  have hsum : v = ∑ b' ∈ S, v b' • (Pi.single b' (1 : ℝ) : CubicalCell X ι k → ℝ) := by
    funext c
    rw [Finset.sum_apply]
    by_cases hc : c ∈ S
    · rw [Finset.sum_eq_single c (fun b' _ hb' ↦ by simp [Ne.symm hb']) (fun h ↦ absurd hc h)]
      simp
    · rw [hv c hc, Finset.sum_eq_zero fun b' hb' ↦ by
        simp [show c ≠ b' from fun h ↦ hc (h ▸ hb')]]
  have hsingle (b' : CubicalCell X ι k) (hb' : b' ∈ S) :
      coboundary e k (Pi.single b' (1 : ℝ) : CubicalCell X ι k → ℝ) (σ b) =
        s b * (Pi.single b' (1 : ℝ) : CubicalCell X ι k → ℝ) b := by
    have h := congrFun (coboundary_map (e := e) (k := k) (Int.castRingHom ℝ)
      (Pi.single b' (1 : ℤ) : CubicalCell X ι k → ℤ)) (σ b)
    have hc : (fun c ↦ Int.castRingHom ℝ ((Pi.single b' (1 : ℤ) : CubicalCell X ι k → ℤ) c)) =
        (Pi.single b' (1 : ℝ) : CubicalCell X ι k → ℝ) := by
      funext c
      by_cases h' : c = b' <;> simp [h']
    rw [hc] at h
    rw [h, hσ _ (fun c hc' ↦ by simp [show c ≠ b' from fun h ↦ hc' (h ▸ hb')]) b hb]
    by_cases h' : b = b' <;> simp [h']
  conv_lhs => rw [hsum]
  rw [map_sum, Finset.sum_apply,
    Finset.sum_eq_single b (fun b' hb' hne ↦ by
      rw [map_smul, Pi.smul_apply, hsingle b' hb', smul_eq_mul]
      simp [Ne.symm hne]) (fun h ↦ absurd hb h)]
  rw [map_smul, Pi.smul_apply, hsingle b hb, smul_eq_mul]
  simp
  ring

omit [Fintype X] in
/-- The distinguished cells of distinct links of `S` are distinct. -/
theorem injOn_of_coboundary_apply
    {S : Finset (CubicalCell X ι k)} (σ : CubicalCell X ι k → CubicalCell X ι (k + 1))
    (s : CubicalCell X ι k → ℤ) (hs : ∀ b ∈ S, s b ≠ 0)
    (hσ : ∀ u : CubicalCell X ι k → ℤ, (∀ b ∉ S, u b = 0) → ∀ b ∈ S,
      coboundary e k u (σ b) = s b * u b) : Set.InjOn σ S := by
  classical
  intro b hb b' hb' h
  by_contra hne
  have h1 := hσ (Pi.single b 1) (fun c hc ↦ by simp [show c ≠ b from fun h ↦ hc (h ▸ hb)]) b hb
  have h2 := hσ (Pi.single b 1) (fun c hc ↦ by simp [show c ≠ b from fun h ↦ hc (h ▸ hb)]) b' hb'
  rw [← h, h1] at h2
  simp [Ne.symm hne, hs b hb] at h2

end Distinguished

/-! ### The lifted integrand -/

section Lift

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)

/-- **The complex link field** `b ↦ e^{2πiζ_b/r}` of a complex potential `ζ`. -/
noncomputable def expLink (ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    CubicalCell X (Fin (n + 1)) 1 → ℂ :=
  fun b ↦ Complex.exp (((2 * Real.pi / r : ℝ) : ℂ) * ζ b * Complex.I)

/-- **The complex field strength** `dζ + r z` of a complex potential and a flux. -/
noncomputable def complexStrength (ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) : CubicalCell X (Fin (n + 1)) 2 → ℂ :=
  coboundary (fun μ ↦ p (Pi.single μ 1)) 1 ζ +
    fun σ ↦ (r : ℂ) * (((z : CubicalCell X (Fin (n + 1)) (1 + 1) → ℤ) σ : ℤ) : ℂ)

/-- **The contour integrand** ([LP1, §8.3]): the Maxwell weight and `Φ` of the complex field
strength times `∑ₐ gₐ(ζ) ∫ e^{-S(ζ)} Ψₐ`, the chamber Dirac matrix taken in the complex link field
`τ e^{2πiζ/r}`. -/
noncomputable def contourIntegrand (Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ) {T : Type*}
    [Fintype T] (g : T → (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ)
    (Ψ : T → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) : ℂ :=
  Complex.exp (-(∑ σ, complexStrength p r ζ z σ ^ 2) / 2) *
    (Φ (complexStrength p r ζ z) * ∑ a, g a ζ * berezin (Pi.basisFun ℂ _)
      (IsNilpotent.exp (gaussianForm (chamberDiracC p γ w ρ M
        (fun b ↦ (τ b : ℂ) * expLink r ζ b))) * Ψ a))

omit [DecidableEq X] [Fintype X] in
theorem expLink_ofReal (A : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    expLink r (fun b ↦ (A b : ℂ)) =
      fun b ↦ ((linkField ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) b : Circle) :
        ℂ) := by
  funext b
  rw [linkField_mk, Circle.coe_exp, expLink]
  push_cast
  ring_nf

omit [DecidableEq X] [Fintype X] in
theorem expLink_sub_mul_I (A u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    expLink r (fun b ↦ (A b : ℂ) - (u b : ℂ) * Complex.I) =
      (fun b ↦ ((linkField ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) b : Circle) :
        ℂ)) * shiftField (2 * Real.pi / r) u := by
  funext b
  have h1 := congrFun (expLink_ofReal p r A z) b
  rw [Pi.mul_apply, ← h1, expLink, expLink, shiftField, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

omit [DecidableEq X] [Fintype X] in
theorem complexStrength_ofReal (A : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    complexStrength p r (fun b ↦ (A b : ℂ)) z = fun σ ↦
      (fieldStrength _ r 1 ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) σ : ℂ) := by
  have h := coboundary_map (e := fun μ ↦ p (Pi.single μ 1)) (k := 1) Complex.ofRealHom A
  funext σ
  rw [complexStrength, Pi.add_apply, fieldStrength_mk]
  simp only [Complex.ofRealHom_eq_coe] at h
  rw [h]
  simp

omit [DecidableEq X] [Fintype X] in
theorem complexStrength_sub_mul_I (A u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    complexStrength p r (fun b ↦ (A b : ℂ) - (u b : ℂ) * Complex.I) z = fun σ ↦
      (fieldStrength _ r 1 ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) σ : ℂ) -
        ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ : ℝ) : ℂ) * Complex.I := by
  have hsplit : (fun b ↦ (A b : ℂ) - (u b : ℂ) * Complex.I) =
      (fun b ↦ (A b : ℂ)) - Complex.I • fun b ↦ (u b : ℂ) := by
    funext b
    simp [mul_comm]
  have h := coboundary_map (e := fun μ ↦ p (Pi.single μ 1)) (k := 1) Complex.ofRealHom u
  simp only [Complex.ofRealHom_eq_coe] at h
  funext σ
  have h2 := congrFun (complexStrength_ofReal p r A z) σ
  rw [← h2, complexStrength, complexStrength, hsplit, map_sub, map_smul, h]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq X] [Fintype X] in
theorem differentiable_complexStrength [Finite X]
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    Differentiable ℂ fun ζ ↦ complexStrength p r ζ z := by
  have := Fintype.ofFinite X
  have h := (LinearMap.toContinuousLinearMap
    (coboundary (R := ℂ) (fun μ ↦ p (Pi.single μ 1)) 1)).differentiable
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  exact h.add_const _

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
theorem differentiable_mul_expLink [Finite X] (b : CubicalCell X (Fin (n + 1)) 1) :
    Differentiable ℂ fun ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ ↦ (τ b : ℂ) * expLink r ζ b := by
  have := Fintype.ofFinite X
  unfold expLink
  exact ((((differentiable_apply b).const_mul _).mul_const _).cexp).const_mul _

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
theorem mul_expLink_ne_zero (ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (b : CubicalCell X (Fin (n + 1)) 1) : (τ b : ℂ) * expLink r ζ b ≠ 0 :=
  mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _)

omit [DecidableEq X] [Fintype X] in
theorem differentiable_bondPhaseC [Finite X] (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    Differentiable ℂ fun ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ ↦
      bondPhaseC p (fun b ↦ (τ b : ℂ) * expLink r ζ b) x i := by
  have := Fintype.ofFinite X
  unfold bondPhaseC
  split_ifs
  · exact differentiable_mul_expLink τ r _
  · exact (differentiable_mul_expLink τ r _).inv fun ζ ↦ mul_expLink_ne_zero τ r ζ _
  · exact differentiable_const _

omit [Fintype X] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem differentiable_chamberDiracC_apply [Finite X] (a a' : (X × SignedPerm (Fin (n + 1))) × s) :
    Differentiable ℂ fun ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ ↦
      chamberDiracC p γ w ρ M (fun b ↦ (τ b : ℂ) * expLink r ζ b) a a' := by
  have := Fintype.ofFinite X
  simp only [chamberDiracC, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
    hoppingMatrix_apply]
  refine (differentiable_const _).sub (Differentiable.fun_sum fun i _ ↦ ?_)
  split_ifs
  · simp only [smul_eq_mul]
    exact (differentiable_bondPhaseC p τ r _ _).mul (differentiable_const _)
  · exact differentiable_const _

/-- **The contour integrand is entire** in the complex potential. -/
theorem differentiable_contourIntegrand {Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ}
    (hΦ : Differentiable ℂ Φ) {T : Type*} [Fintype T]
    {g : T → (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ} (hg : ∀ a, Differentiable ℂ (g a))
    (Ψ : T → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    Differentiable ℂ fun ζ ↦ contourIntegrand p γ w ρ M τ r Φ g Ψ ζ z := by
  have hF := differentiable_complexStrength p r z
  have hs : Differentiable ℂ fun ζ ↦ ∑ σ, complexStrength p r ζ z σ ^ 2 :=
    Differentiable.fun_sum (u := Finset.univ) fun σ _ ↦ ((differentiable_apply σ).comp hF).pow 2
  have hexp : Differentiable ℂ fun ζ ↦ -(∑ σ, complexStrength p r ζ z σ ^ 2) / 2 := by
    have h := hs.neg.mul_const ((2 : ℂ)⁻¹)
    simpa only [div_eq_mul_inv, Pi.neg_apply] using h
  refine hexp.cexp.mul ((hΦ.comp hF).mul (Differentiable.fun_sum fun a _ ↦ (hg a).mul ?_))
  exact differentiable_berezin_exp_gaussianForm_mul
    (fun i j ↦ differentiable_chamberDiracC_apply p γ w ρ M τ r i j) _

end Lift

end AbelianGauge
