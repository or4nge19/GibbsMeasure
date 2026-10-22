/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ZeroFluxConfiguration
public import GibbsMeasure.Model.AbelianGauge.ChamberLaw
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorTorus

/-!
# The chamber determinant as the photon weight of the zero-flux unfolding

[RR1] eq:external-determinant-invariances: the chamber determinant `det (D^ch[q A] + μ)` on the
rectangular torus `∏ᵢ ℤ/Lᵢ`, with a background link field `τ` (the boundary character), is a
function of the link phases `a = A mod r`, `r = 2π/q` (`chamberDetWeight`):

* it is continuous, hence measurable (`continuous_chamberDetWeight`,
  `measurable_chamberDetWeight`);
* it is bounded (`exists_norm_chamberDetWeight_le`): the link fields form a compact torus;
* it is invariant under real gauge transformations `A ↦ A + dχ`
  (`chamberDetWeight_add_coboundary`): `det 𝒟` is conjugation invariant
  (`det_chamberDirac_of_bondPhase_eq`), and the integer shifts `A ↦ A + r m` are absorbed in the
  phases.

With these, the zero-flux unfolding of `Model/AbelianGauge/ZeroFluxConfiguration` applies to
`W = det (D^ch + μ)` in three dimensions (`integral_indicator_fluxSector_det_eq_harmonicAverage`,
[RR1] eq:external-zero-unfolding for the chamber fermion).

## References

* [RR1] *Reference response*, §3.3, eq:external-determinant-invariances and
  eq:external-zero-unfolding.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain AffineSignedPerm Matrix Real

namespace AbelianGauge

variable {n : ℕ} (L : Fin (n + 1) → ℕ) [∀ i, NeZero (L i)] {s : Type*} [DecidableEq s]
  [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → Circle) (r : ℝ)

/-- **The chamber determinant as a function of the link phases** `a = A mod r`:
`det 𝒟[τ · e^{2πi a / r}]`, the chamber Dirac matrix on the rectangular torus with the link
field of the phases times the background `τ`. -/
def chamberDetWeight (a : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → AddCircle r) : ℂ :=
  det (chamberDirac (cubicProjHom L) γ w ρ M (τ * fun b ↦ (a b).toCircle))

theorem continuous_chamberDetWeight : Continuous (chamberDetWeight L γ w ρ M τ r) :=
  ((continuous_chamberDirac (cubicProjHom L) γ w ρ M).comp (continuous_const.mul
    (continuous_pi fun b ↦ AddCircle.continuous_toCircle.comp (continuous_apply b)))).matrix_det

theorem measurable_chamberDetWeight : Measurable (chamberDetWeight L γ w ρ M τ r) :=
  (continuous_chamberDetWeight L γ w ρ M τ r).measurable

/-- **The chamber determinant is bounded** on the compact torus of link fields. -/
theorem exists_norm_chamberDetWeight_le :
    ∃ K, ∀ a, ‖chamberDetWeight L γ w ρ M τ r a‖ ≤ K := by
  obtain ⟨u₀, -, hu₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp
      (continuous_chamberDirac (cubicProjHom L) γ w ρ M).matrix_det).continuousOn
  exact ⟨_, fun a ↦ hu₀ (Set.mem_univ _)⟩

/-- **Real gauge invariance** ([RR1] eq:external-determinant-invariances): the chamber
determinant does not change under `A ↦ A + dχ`. -/
theorem chamberDetWeight_add_coboundary
    (a : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → AddCircle r)
    (χ : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 0 → ℝ) :
    chamberDetWeight L γ w ρ M τ r (a + fun b ↦ ((coboundary (R := ℝ)
        (fun i : Fin (n + 1) ↦ (Pi.single i 1 : ∀ i, ZMod (L i))) 0 χ b : ℝ) : AddCircle r)) =
      chamberDetWeight L γ w ρ M τ r a := by
  rw [chamberDetWeight, chamberDetWeight, cubicProjHom_steps]
  have hlink : (τ * fun b ↦ ((a + fun b ↦ ((coboundary (R := ℝ)
      (fun μ ↦ cubicProjHom L (Pi.single μ 1)) 0 χ b : ℝ) : AddCircle r)) b).toCircle) =
      (τ * fun b ↦ (a b).toCircle) * fun b ↦ Circle.exp (2 * π / r *
        (0 + coboundary (fun μ ↦ cubicProjHom L (Pi.single μ 1)) 0 χ) b) := by
    funext b
    simp only [Pi.mul_apply, Pi.add_apply, Pi.zero_apply, AddCircle.toCircle_add,
      AddCircle.toCircle_apply_mk, zero_add, mul_assoc]
  rw [hlink]
  refine det_chamberDirac_of_bondPhase_eq (cubicProjHom L) γ w ρ M
    (fun k ↦ Circle.exp (2 * π / r * χ (CubicalCell.vertexEquiv k))) fun x i ↦ ?_
  rw [bondPhase_mul, bondPhase_exp_add_coboundary]
  have h1 : bondPhase (cubicProjHom L)
      (fun b ↦ Circle.exp (2 * π / r *
        (0 : CubicalCell (∀ i, ZMod (L i)) (Fin (n + 1)) 1 → ℝ) b))
      x i = 1 := by
    simp [bondPhase]
  rw [h1, mul_one]
  ac_rfl

/-- **[RR1] eq:external-zero-unfolding for the chamber fermion**: on the three-dimensional
rectangular torus with `V` sites, for `Φ` measurable with `‖Φ u‖ ≤ C e^{C ‖u‖}`, the zero-flux
part of `∫ Φ(F) e^{-‖F‖²/2} det (D^ch[τ · e^{2πi A/r}] + μ)` is
`r^{V+2} (det′Δ₀)^{1/2} ∫_{[-π, π]³} dθ/(2π)³ ∫_F Φ(d f y) e^{-‖d f y‖²/2}
det (D^ch[τ · e^{2πi (f y + H_θ)/r}] + μ) dy`, for every linear isometry `f` from a Euclidean space
onto the transverse cochains. -/
theorem integral_indicator_fluxSector_det_eq_harmonicAverage (L : Fin 3 → ℕ) [∀ i, NeZero (L i)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell (∀ i, ZMod (L i)) (Fin 3) 1 → Circle) {r : ℝ} (hr : 0 < r)
    {Φ : (CubicalCell (∀ i, ZMod (L i)) (Fin 3) 2 → ℝ) → ℂ} (hΦm : Measurable Φ) {C : ℝ}
    (hΦ : ∀ u, ‖Φ u‖ ≤ C * Real.exp (C * √(∑ p, u p ^ 2)))
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ (CubicalCell (∀ i, ZMod (L i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (L i))) 1, ∑ c, u c * x.ofLp c = 0) :
    ∫ c, {c | fluxSector L r 1 c = 0}.indicator (fun c ↦
        Φ (fieldStrength _ r 1 c) * (Real.exp (-(∑ p, fieldStrength _ r 1 c p ^ 2) / 2) : ℂ) *
          chamberDetWeight L γ w ρ M τ r (phase _ r 1 c)) c =
      (r ^ (Fintype.card (∀ i, ZMod (L i)) + 2) *
          √(scalarReducedDet (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (L i))))) •
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-π) π, ((2 * π) ^ 3)⁻¹ • ∫ y,
          Φ (coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (L i))) 1 (f y).ofLp) *
            (Real.exp (-(∑ p, coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod (L i))) 1
              (f y).ofLp p ^ 2) / 2) : ℂ) *
            chamberDetWeight L γ w ρ M τ r
              (fun b ↦ (((f y).ofLp + twistConnection L r θ) b : AddCircle r)) := by
  obtain ⟨K, hK⟩ := exists_norm_chamberDetWeight_le L γ w ρ M τ r
  exact integral_indicator_fluxSector_eq_harmonicAverage (Fintype.card_fin 3) hr hΦm hΦ
    (measurable_chamberDetWeight L γ w ρ M τ r) hK
    (chamberDetWeight_add_coboundary L γ w ρ M τ r) f hf

end AbelianGauge
