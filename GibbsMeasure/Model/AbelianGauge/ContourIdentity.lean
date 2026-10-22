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

/-! ### Bounds on strips -/

omit [DecidableEq X] [Fintype X] in
/-- The real and imaginary parts of the complex field strength. -/
theorem complexStrength_eq (ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) (σ : CubicalCell X (Fin (n + 1)) 2) :
    complexStrength p r ζ z σ =
      ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (fun b ↦ (ζ b).re) σ +
          r * (((z : CubicalCell X (Fin (n + 1)) (1 + 1) → ℤ) σ : ℤ) : ℝ) : ℝ) : ℂ) +
        ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (fun b ↦ (ζ b).im) σ : ℝ) : ℂ) *
          Complex.I := by
  have hsplit : ζ = (fun b ↦ ((ζ b).re : ℂ)) + Complex.I • fun b ↦ ((ζ b).im : ℂ) := by
    funext b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact (Complex.re_add_im (ζ b)).symm
  have h1 := coboundary_map (e := fun μ ↦ p (Pi.single μ 1)) (k := 1) Complex.ofRealHom
    (fun b ↦ (ζ b).re)
  have h2 := coboundary_map (e := fun μ ↦ p (Pi.single μ 1)) (k := 1) Complex.ofRealHom
    (fun b ↦ (ζ b).im)
  simp only [Complex.ofRealHom_eq_coe] at h1 h2
  rw [complexStrength, Pi.add_apply]
  conv_lhs => rw [hsplit]
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, h1, h2]
  push_cast
  ring

/-- **The Berezin integrals of the complex chamber Dirac matrix are bounded on strips**: they
depend on the potential through the `r`-periodic link field, and are continuous. -/
theorem exists_norm_berezin_expLink_le (hr : 0 < r)
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) (κ : ℝ) :
    ∃ K, ∀ ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ, (∀ b, |(ζ b).im| ≤ κ) →
      ‖berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDiracC p γ w ρ M
        (fun b ↦ (τ b : ℂ) * expLink r ζ b))) * x)‖ ≤ K := by
  set B : (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ := fun ζ ↦ berezin (Pi.basisFun ℂ _)
    (IsNilpotent.exp (gaussianForm (chamberDiracC p γ w ρ M
      (fun b ↦ (τ b : ℂ) * expLink r ζ b))) * x) with hBdef
  have hB : Continuous B := (differentiable_berezin_exp_gaussianForm_mul
    (fun i j ↦ differentiable_chamberDiracC_apply p γ w ρ M τ r i j) x).continuous
  set box : Set (CubicalCell X (Fin (n + 1)) 1 → ℂ) :=
    Set.pi Set.univ fun _ ↦ Set.Icc 0 r ×ℂ Set.Icc (-κ) κ
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨K, hK⟩ := hbox.exists_bound_of_continuousOn hB.continuousOn
  refine ⟨K, fun ζ hζ ↦ ?_⟩
  set ζ' : CubicalCell X (Fin (n + 1)) 1 → ℂ := fun b ↦
    ((toIcoMod hr 0 (ζ b).re : ℝ) : ℂ) + ((ζ b).im : ℂ) * Complex.I
  have hmem : ζ' ∈ box := by
    intro b _
    have h1 := toIcoMod_mem_Ico' hr (ζ b).re
    have h2 := abs_le.1 (hζ b)
    simp only [ζ', Complex.mem_reProdIm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add, Set.mem_Icc]
    exact ⟨⟨h1.1, h1.2.le⟩, h2⟩
  have hexp : expLink r ζ = expLink r ζ' := by
    funext b
    have hre := toIcoMod_add_toIcoDiv_zsmul hr 0 (ζ b).re
    have hζb : ζ b = ζ' b + ((toIcoDiv hr 0 (ζ b).re : ℤ) : ℂ) * (r : ℂ) := by
      apply Complex.ext
      · simp only [ζ', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, mul_zero, Complex.I_im, mul_one, sub_self, add_zero, Complex.intCast_re,
          Complex.intCast_im]
        rw [zsmul_eq_mul] at hre
        linarith
      · simp [ζ']
    rw [expLink, expLink, hζb]
    have : (((2 * Real.pi / r : ℝ) : ℂ) * (ζ' b + ((toIcoDiv hr 0 (ζ b).re : ℤ) : ℂ) * (r : ℂ)) *
        Complex.I) = ((2 * Real.pi / r : ℝ) : ℂ) * ζ' b * Complex.I +
          (toIcoDiv hr 0 (ζ b).re : ℤ) * (2 * Real.pi * Complex.I) := by
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      push_cast
      field_simp
    rw [this, Complex.exp_periodic.int_mul _]
  calc ‖berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDiracC p γ w ρ M
        (fun b ↦ (τ b : ℂ) * expLink r ζ b))) * x)‖ = ‖B ζ'‖ := by rw [hBdef, hexp]
    _ ≤ K := hK _ hmem

omit [DecidableEq X] [Fintype X] in
/-- The imaginary part of the field strength on a strip is bounded. -/
theorem exists_abs_coboundary_im_le [Finite X] (κ : ℝ) :
    ∃ κ' : ℝ, ∀ ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ, (∀ b, |(ζ b).im| ≤ κ) →
      ∀ σ, |coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (fun b ↦ (ζ b).im) σ| ≤ κ' := by
  have := Fintype.ofFinite X
  set d := LinearMap.toContinuousLinearMap
    (coboundary (R := ℝ) (fun μ ↦ p (Pi.single μ 1)) 1)
  refine ⟨‖d‖ * max κ 0, fun ζ hζ σ ↦ ?_⟩
  have hn : ‖fun b ↦ (ζ b).im‖ ≤ max κ 0 :=
    (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun b ↦ (Real.norm_eq_abs _).trans_le
      ((hζ b).trans (le_max_left _ _))
  have h1 : |d (fun b ↦ (ζ b).im) σ| ≤ ‖d (fun b ↦ (ζ b).im)‖ :=
    (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm _ σ)
  exact h1.trans ((d.le_opNorm _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _)))

/-- **[LP1, eq:diag-contour-strip]**: on a strip `|Im ζ| ≤ κ` the contour integrand is bounded
by a constant times the Gaussian of the real field strength `d(Re ζ) + r z`. -/
theorem exists_norm_contourIntegrand_le (hr : 0 < r)
    {Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ}
    (hΦb : ∀ κ : ℝ, ∃ C, ∀ F : CubicalCell X (Fin (n + 1)) 2 → ℂ, (∀ σ, |(F σ).im| ≤ κ) →
      ‖Φ F‖ ≤ C) {T : Type*} [Fintype T] {g : T → (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ}
    (hgb : ∀ a (κ : ℝ), ∃ C, ∀ ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ, (∀ b, |(ζ b).im| ≤ κ) →
      ‖g a ζ‖ ≤ C)
    (Ψ : T → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) (κ : ℝ) :
    ∃ C, ∀ (ζ : CubicalCell X (Fin (n + 1)) 1 → ℂ)
      (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)), (∀ b, |(ζ b).im| ≤ κ) →
      ‖contourIntegrand p γ w ρ M τ r Φ g Ψ ζ z‖ ≤ C * Real.exp (-(∑ σ,
        (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (fun b ↦ (ζ b).re) σ +
          r * (((z : CubicalCell X (Fin (n + 1)) (1 + 1) → ℤ) σ : ℤ) : ℝ)) ^ 2) / 2) := by
  obtain ⟨κ', hκ'⟩ := exists_abs_coboundary_im_le p κ
  obtain ⟨CΦ, hCΦ⟩ := hΦb κ'
  choose Cg hCg using fun a ↦ hgb a κ
  choose CB hCB using fun a ↦ exists_norm_berezin_expLink_le p γ w ρ M τ r hr (Ψ a) κ
  set N := Fintype.card (CubicalCell X (Fin (n + 1)) 2)
  refine ⟨Real.exp (N * κ' ^ 2 / 2) * (max CΦ 0 * ∑ a, max (Cg a) 0 * max (CB a) 0),
    fun ζ z hζ ↦ ?_⟩
  set A : CubicalCell X (Fin (n + 1)) 2 → ℝ := fun σ ↦
    coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (fun b ↦ (ζ b).re) σ +
      r * (((z : CubicalCell X (Fin (n + 1)) (1 + 1) → ℤ) σ : ℤ) : ℝ)
  set Bi : CubicalCell X (Fin (n + 1)) 2 → ℝ := fun σ ↦
    coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (fun b ↦ (ζ b).im) σ
  have hF (σ) : complexStrength p r ζ z σ = (A σ : ℂ) + (Bi σ : ℂ) * Complex.I :=
    complexStrength_eq p r ζ z σ
  have hBi (σ) : |Bi σ| ≤ κ' := hκ' ζ hζ σ
  -- the Gaussian factor
  have hG : ‖Complex.exp (-(∑ σ, complexStrength p r ζ z σ ^ 2) / 2)‖ ≤
      Real.exp (N * κ' ^ 2 / 2) * Real.exp (-(∑ σ, A σ ^ 2) / 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hre : (-(∑ σ, complexStrength p r ζ z σ ^ 2) / 2).re =
        -(∑ σ, (A σ ^ 2 - Bi σ ^ 2)) / 2 := by
      simp only [hF, Complex.div_ofNat_re, Complex.neg_re, Complex.re_sum, sq, Complex.mul_re,
        Complex.add_re, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.add_im]
      congr 2
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      ring
    rw [hre, Finset.sum_sub_distrib]
    have hb : ∑ σ, Bi σ ^ 2 ≤ N * κ' ^ 2 := by
      calc ∑ σ, Bi σ ^ 2 ≤ ∑ _σ : CubicalCell X (Fin (n + 1)) 2, κ' ^ 2 :=
            Finset.sum_le_sum fun σ _ ↦ by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hBi σ) 2
        _ = N * κ' ^ 2 := by simp [N]
    linarith
  -- the other factors
  have hΦ' : ‖Φ (complexStrength p r ζ z)‖ ≤ max CΦ 0 :=
    (hCΦ _ fun σ ↦ by
      rw [hF σ]
      simpa using hBi σ).trans (le_max_left _ _)
  have hsum : ‖∑ a, g a ζ * berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
      (chamberDiracC p γ w ρ M (fun b ↦ (τ b : ℂ) * expLink r ζ b))) * Ψ a)‖ ≤
        ∑ a, max (Cg a) 0 * max (CB a) 0 := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul ((hCg a ζ hζ).trans (le_max_left _ _))
      ((hCB a ζ hζ).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  rw [contourIntegrand, norm_mul, norm_mul]
  calc ‖Complex.exp (-(∑ σ, complexStrength p r ζ z σ ^ 2) / 2)‖ *
        (‖Φ (complexStrength p r ζ z)‖ * ‖∑ a, g a ζ * berezin (Pi.basisFun ℂ _)
          (IsNilpotent.exp (gaussianForm (chamberDiracC p γ w ρ M
            (fun b ↦ (τ b : ℂ) * expLink r ζ b))) * Ψ a)‖)
      ≤ (Real.exp (N * κ' ^ 2 / 2) * Real.exp (-(∑ σ, A σ ^ 2) / 2)) *
          (max CΦ 0 * ∑ a, max (Cg a) 0 * max (CB a) 0) :=
        mul_le_mul hG (mul_le_mul hΦ' hsum (norm_nonneg _) (le_max_right _ _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = _ := by ring

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
theorem berezin_mul_smul_sum {T : Type*} [Fintype T]
    (E : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) (φ : ℂ)
    (f : T → ℂ) (Ψ : T → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    berezin (Pi.basisFun ℂ _) (E * (φ • ∑ a, f a • Ψ a)) =
      φ * ∑ a, f a * berezin (Pi.basisFun ℂ _) (E * Ψ a) := by
  simp only [Finset.smul_sum, smul_smul, Finset.mul_sum, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul, mul_assoc]

omit [Fintype X] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem chamberDiracC_mul_expLink_ofReal (A : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    chamberDiracC p γ w ρ M (fun b ↦ (τ b : ℂ) * expLink r (fun b ↦ (A b : ℂ)) b) =
      chamberDirac p γ w ρ M
        (τ * linkField ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)) := by
  rw [← chamberDiracC_coe, expLink_ofReal p r A z]
  rfl

/-- **The lifted integrand at real potentials** is the integrand of the chamber functional. -/
theorem contourIntegrand_ofReal {Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ} {T : Type*}
    [Fintype T] (g : T → (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ)
    (Ψ : T → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (A : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    contourIntegrand p γ w ρ M τ r Φ g Ψ (fun b ↦ (A b : ℂ)) z =
      (Real.exp (-(∑ σ, fieldStrength _ r 1
        ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) σ ^ 2) / 2) : ℂ) *
      berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M
        (τ * linkField ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)))) *
        (Φ (fun σ ↦ (fieldStrength _ r 1
          ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) σ : ℂ)) •
          ∑ a, g a (fun b ↦ (A b : ℂ)) • Ψ a)) := by
  have hD := chamberDiracC_mul_expLink_ofReal p γ w ρ M τ r A z
  rw [berezin_mul_smul_sum]
  simp only [contourIntegrand, complexStrength_ofReal, hD, Complex.ofReal_exp]
  push_cast
  ring

/-- **The lifted integrand at the shifted potentials** `A - iu`: the Maxwell weight acquires
`e^{‖du‖²/2} e^{i⟨du, F⟩}`, `Φ` is evaluated at `F - i du`, and the fermion weight acquires the
shift `V_u` (`exp_gaussianForm_chamberDiracC_mul`). -/
theorem contourIntegrand_sub_mul_I {Φ : (CubicalCell X (Fin (n + 1)) 2 → ℂ) → ℂ} {T : Type*}
    [Fintype T] (g : T → (CubicalCell X (Fin (n + 1)) 1 → ℂ) → ℂ)
    (Ψ : T → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (A u : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1)) :
    contourIntegrand p γ w ρ M τ r Φ g Ψ (fun b ↦ (A b : ℂ) - (u b : ℂ) * Complex.I) z =
      (Real.exp ((∑ σ, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ ^ 2) / 2) : ℂ) *
        ((Real.exp (-(∑ σ, fieldStrength _ r 1
          ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) σ ^ 2) / 2) : ℂ) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ M
          (τ * linkField ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)))) *
          ((Φ (fun σ ↦ (fieldStrength _ r 1
              ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) σ : ℂ) -
              ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ : ℝ) : ℂ) * Complex.I) *
            Complex.exp (Complex.I * ∑ σ,
              ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ : ℝ) : ℂ) * (fieldStrength _ r 1
                ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) σ : ℂ))) •
          (IsNilpotent.exp (-gaussianForm (shiftMatrix p γ w ρ
            (fun b ↦ (((τ * linkField ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1))
              b : Circle) : ℂ)) (shiftField (2 * Real.pi / r) u))) *
            ∑ a, g a (fun b ↦ (A b : ℂ) - (u b : ℂ) * Complex.I) • Ψ a)))) := by
  set c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 :=
    ((A, z) : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
  set zc : CubicalCell X (Fin (n + 1)) 1 → ℂ := fun b ↦ ((τ * linkField c) b : Circle)
  have hlink : (fun b ↦ (τ b : ℂ) * expLink r (fun b ↦ (A b : ℂ) - (u b : ℂ) * Complex.I) b) =
      zc * shiftField (2 * Real.pi / r) u := by
    funext b
    have h := congrFun (expLink_sub_mul_I p r A u z) b
    simp only [Pi.mul_apply] at h ⊢
    rw [h, ← mul_assoc]
    simp [zc, c]
  have hE := exp_gaussianForm_chamberDiracC_mul p γ w ρ M zc (2 * Real.pi / r) u
  have hzc : chamberDiracC p γ w ρ M zc = chamberDirac p γ w ρ M (τ * linkField c) :=
    chamberDiracC_coe p γ w ρ M _
  rw [hzc] at hE
  simp only [contourIntegrand, complexStrength_sub_mul_I, hlink, hE]
  rw [mul_smul_comm, map_smul, ← mul_assoc (IsNilpotent.exp (gaussianForm _)),
    ← one_smul ℂ (∑ a, _ • Ψ a), berezin_mul_smul_sum, one_mul, smul_eq_mul]
  have hG : Complex.exp (-(∑ σ, ((fieldStrength _ r 1 c σ : ℂ) -
      ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ : ℝ) : ℂ) * Complex.I) ^ 2) / 2) =
      (Real.exp ((∑ σ, coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ ^ 2) / 2) : ℂ) *
        (Real.exp (-(∑ σ, fieldStrength _ r 1 c σ ^ 2) / 2) : ℂ) *
          Complex.exp (Complex.I * ∑ σ, ((coboundary (fun μ ↦ p (Pi.single μ 1)) 1 u σ : ℝ) :
            ℂ) * (fieldStrength _ r 1 c σ : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    simp only [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hG]
  ring

end Lift

end AbelianGauge
