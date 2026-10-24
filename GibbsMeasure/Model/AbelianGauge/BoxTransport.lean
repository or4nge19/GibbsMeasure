/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberTransport
public import GibbsMeasure.Model.AbelianGauge.LowestPlane
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionNatural
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacementCoeff

/-!
# Box integrands of the infinite lattice on the tori

A polynomial of [LP1, §8] on the infinite lattice reads finitely many links and fields. Fix a box
`B ⊂ ℤ^{n+1}` of photon sites. Its integrands are the elements of the Grassmann algebra of the
fields over `B` (`BoxSpinor B s`) with coefficients in the link polynomials of `ℤ^{n+1}`
(`BoxCoeff`). A torus `p : ℤ^{n+1} →+ X` injective on `B` reads such an integrand: evaluate the
coefficients on the pulled-back configuration and send the fields over `B` to their images
(`boxIntegrand`). Against a bounded measurable bosonic factor `Φ` this gives an additive
functional of the integrands (`boxFunctional`).

* `boxIntegrand_eq_sum`: on the torus the integrand is a finite sum of link characters times
  fixed Grassmann elements; hence `integrable_boxIntegrand` and `boxFunctional`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), proof of thm:diag-polynomial-reduction (the fixed support boxes of the volume transport).
-/

@[expose] public section

noncomputable section

open CubicalCell ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ}

variable (n) in
/-- **The coefficients of the box integrands**: the link polynomials of `ℤ^{n+1}`. -/
abbrev BoxCoeff (r : ℝ) :
    Subalgebra ℚ (Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 →
      ℂ) :=
  linkPolynomials (AddMonoidHom.id (Fin (n + 1) → ℤ)) r

/-- **The chamber spinors over a box** `B` of photon sites of `ℤ^{n+1}`. -/
abbrev BoxSpinor (B : Finset (Fin (n + 1) → ℤ)) (s : Type*) :=
  ({x // x ∈ B} × SignedPerm (Fin (n + 1))) × s

variable {B : Finset (Fin (n + 1) → ℤ)} {s : Type*}

/-- The chamber spinor of `ℤ^{n+1}` of a box spinor. -/
def BoxSpinor.incl (a : BoxSpinor B s) : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s :=
  ((a.1.1.1, a.1.2), a.2)

variable {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- The chamber spinor over `X` of a box spinor. -/
def BoxSpinor.toTorus (a : BoxSpinor B s) : (X × SignedPerm (Fin (n + 1))) × s :=
  ((p a.1.1.1, a.1.2), a.2)

theorem BoxSpinor.toTorus_injective (hp : Set.InjOn p B) :
    Function.Injective (BoxSpinor.toTorus (B := B) (s := s) p) := by
  intro a b h
  simp only [BoxSpinor.toTorus, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Subtype.ext (hp a.1.1.2 b.1.1.2 h.1.1)) h.1.2) h.2

/-- **The fields over the box sent to the torus.** -/
def boxGen (q : BoxSpinor B s ×ₗ Fin 2) : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 :=
  toLex ((ofLex q).1.toTorus p, (ofLex q).2)

theorem boxGen_injective (hp : Set.InjOn p B) :
    Function.Injective (boxGen (B := B) (s := s) p) := by
  intro q q' h
  have h' := congrArg ofLex h
  simp only [boxGen, ofLex_toLex, Prod.mk.injEq] at h'
  exact ofLex.injective (Prod.ext (BoxSpinor.toTorus_injective p hp h'.1) h'.2)

variable {r : ℝ}

/-- **The configuration of `ℤ^{n+1}` read off a configuration of the torus.** -/
abbrev torusComap (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 :=
  comapConfig p (e := fun μ ↦ (AddMonoidHom.id _) (Pi.single μ 1)) (fun _ ↦ rfl) r 1 c

/-- **A box integrand read on the torus**: the coefficients evaluated on the pulled-back
configuration, the fields over `B` sent to their images. -/
def boxIntegrand
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  map (Function.ExtendByZero.linearMap ℂ (boxGen p))
    (mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)) y)

theorem boxIntegrand_add
    (y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (y + y') c = boxIntegrand p y c + boxIntegrand p y' c := by
  simp only [boxIntegrand, map_add]

theorem boxIntegrand_mul
    (y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (y * y') c = boxIntegrand p y c * boxIntegrand p y' c := by
  simp only [boxIntegrand, map_mul]

variable [Fintype X]

/-- **The box integrand on the torus is a finite sum of link characters times fixed Grassmann
elements.** -/
theorem boxIntegrand_eq_sum [Finite s]
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    ∃ (N : ℕ) (k : Fin N → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin N → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)),
      ∀ c, boxIntegrand p y c = ∑ i, linkChar p r (k i) c • Ψ i := by
  classical
  have := Fintype.ofFinite s
  have hK : ∀ f : BoxCoeff n r, (fun c ↦ coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
      (torusComap p c) f) ∈ Submodule.span ℂ (linkChar p r '' ((⊤ :
        AddSubmonoid (CubicalCell X (Fin (n + 1)) 1 → ℤ)) : Set _)) := fun f ↦ by
    rw [AddSubmonoid.coe_top, Set.image_univ]
    exact mem_span_linkChar_of_mem p r (comapCoeff_mem_linkPolynomials p f.2)
  obtain ⟨N, k, Ψ, -, -, h⟩ := exists_mapRingHom_eq_sum_linkChar p r
    (fun c ↦ coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)) ⊤ hK
    (Q := Set.univ) (mem_adjoin_ι_basisFun_of_forall (fun _ ↦ Set.mem_univ _) y)
  refine ⟨N, k, fun i ↦ map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ i), fun c ↦ ?_⟩
  rw [boxIntegrand, h c, map_sum]
  simp only [map_smul]

variable [Fintype s] [DecidableEq X] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **A box integrand times a bounded measurable factor has an integrable Berezin integral.** -/
theorem integrable_boxIntegrand (hr : 0 < r)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C)
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Φ c • boxIntegrand p y c))) (maxwellMeasure p r) := by
  obtain ⟨N, k, Ψ, h⟩ := boxIntegrand_eq_sum p y
  have hsum : (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Φ c • boxIntegrand p y c))) = fun c ↦ ∑ i, berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        ((Φ c * linkChar p r (k i) c) • Ψ i)) := by
    funext c
    rw [h c, Finset.smul_sum, Finset.mul_sum, map_sum]
    simp only [smul_smul]
  rw [hsum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_berezin_smul p γ w ρ M τ hr
    (hΦ.mul (measurable_linkChar p r _)) (C := C * 1) (fun c ↦ ?_) _
  rw [Pi.mul_apply, norm_mul, norm_linkChar]
  exact mul_le_mul_of_nonneg_right (hC c) zero_le_one

/-- **The functional of the box integrands** on a torus, against a bounded measurable bosonic
factor `Φ`: `y ↦ Z[Φ y]`, additive. -/
def boxFunctional (hr : 0 < r)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C) :
    ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) →+ ℂ where
  toFun y := chamberFunctional p γ w ρ M τ r fun c ↦ Φ c • boxIntegrand p y c
  map_zero' := by
    have h : (fun c ↦ Φ c • boxIntegrand p (0 : ExteriorAlgebra (BoxCoeff n r)
        (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) c) = (0 : ℂ) • fun _ ↦ 0 := by
      funext c
      simp [boxIntegrand]
    rw [h, chamberFunctional_smul, zero_mul]
  map_add' y y' := by
    have h : (fun c ↦ Φ c • boxIntegrand p (y + y') c) =
        (fun c ↦ Φ c • boxIntegrand p y c) + fun c ↦ Φ c • boxIntegrand p y' c := by
      funext c
      rw [boxIntegrand_add, smul_add, Pi.add_apply]
    rw [h, chamberFunctional_add p γ w ρ M τ r
      (integrable_boxIntegrand p γ w ρ M τ hr hΦ hC y)
      (integrable_boxIntegrand p γ w ρ M τ hr hΦ hC y')]

theorem boxFunctional_apply (hr : 0 < r)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C)
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    boxFunctional p γ w ρ M τ hr hΦ hC y =
      chamberFunctional p γ w ρ M τ r fun c ↦ Φ c • boxIntegrand p y c :=
  rfl

end AbelianGauge
