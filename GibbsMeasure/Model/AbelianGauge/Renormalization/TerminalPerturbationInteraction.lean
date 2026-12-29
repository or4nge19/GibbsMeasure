/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianCovarianceNorm

/-!
# The mass and activity rows of lem:terminal-common-perturbation at the step data

The second and third rows of the table of the proof of lem:terminal-common-perturbation (QED3.tex
31a47c5 l.14937–14946) at the carrier's evaluated interaction `I_k^x[m, 𝓔] = ev_B(-m ⟨ψ̄, ψ⟩ +
∑_X 𝓔(X))` (`AffineSignedPerm.stepInteraction`, at the step data
`AbelianGauge.chamberStepInteraction`): the substitution estimate
eq:interacting-terminal-substitution (l.17861–17864) from the field rows
eq:interacting-global-field-rows (l.17424–17427), the mass form eq:interacting-terminal-mass-form
(l.17866–17875: "the fine measure sums to `ℓ_*³` and there are four spin components"), and the
activity sum "summing each polymer through one of its cubes" with
`c_κ = sup_□ ∑_{X ⊃ □} e^{-κ d(X)}` (l.14824–14828, l.14945–14946).

* `AffineSignedPerm.weightedCoeffNorm_stepInteraction_le`: at constant weights, the substituted
  interaction has coefficient norm at most `|m| Vol (C₀ a)² |s| + ∑_X ‖𝓔(X)‖_{C₀ a}` when the
  rows of both substitutions are at most `C₀`.
* `AbelianGauge.Extraction.sum_weightedCoeffNorm_le_of_activityNorm_le`: an activity of norm at
  most `E₀` sums over non-empty polymers to at most `E₀ c_κ |cubes|` at every smaller weight.
* `AbelianGauge.weightedCoeffNorm_chamberStepInteraction_le`: the two rows at the step data,
  `‖I_k^x‖_a ≤ 4 M₀ N³ (C₀ a)² + E₀ c_κ |cubes|`.

WEAKER than the print, first: REDUCTIONS on the activity bound and the mass bound of the
trajectory (the hypotheses `‖𝓔_k‖_k^x ≤ e_*^{1/4-7ε}`, `|m_k| ≤ e_*^{3/4-8ε}` of the lemma,
l.14901–14902, delivered by prop:rgfl-continuation) and on the field rows of the terminal input
(eq:interacting-global-field-rows, not stated on the carrier at the step data); constant weights
`a` after and `C₀ a` before the substitution (the print: `a_2` and `h_* ≥ C₀ a_2`, l.17861–17863).

## References

* QED3.tex 31a47c5: l.14824–14828, l.14899–14946, l.17424–17427, l.17846–17872.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra
open AbelianGauge.Extraction

namespace AffineSignedPerm

section Substitution

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)] {Q Cb : Type*} [Fintype Q] [Fintype Cb] [DecidableEq Cb]
  [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]

/-- **The substitution estimate for the evaluated interaction** (QED3.tex 31a47c5
eq:interacting-terminal-substitution l.17861–17864 with eq:interacting-terminal-mass-form
l.17866–17875, the mass and activity rows of lem:terminal-common-perturbation before their
bounds, l.14937–14946). REDUCTION, NOT the source statement. PREMISES, named first: the rows of
both substitutions, `∑_k |H^#(B)|(k, j) ≤ C₀` for every fine leg `j`, ordinary and Hölder
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`). Weaker than the print, first: the
premises; constant weights. At the weight `a ≥ 0` after the substitution,
`‖ev_B(-m ⟨ψ̄, ψ⟩ + ∑_X 𝓔(X))‖_a ≤ |m| Vol (C₀ a)² |s| + ∑_X ‖𝓔(X)‖_{C₀ a}` with the fine
volume `Vol = ν |X × SignedPerm|`. -/
theorem weightedCoeffNorm_stepInteraction_le (cube : X × SignedPerm (Fin (n + 1)) → Cb) {ν : ℝ}
    (hν : 0 ≤ ν) (δ δb : Matrix (Q × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
    {a C₀ : ℝ} (ha : 0 ≤ a) (hC₀ : 0 ≤ C₀)
    (hH : ∀ j, ∑ k, ‖evalMatrix (meanFieldC p γ w ρ β η b μ z ψ) δ k j‖ ≤ C₀)
    (hHb : ∀ j, ∑ k, ‖evalMatrix (barMeanFieldC p γ w ρ β η b μ z ψ) δb k j‖ ≤ C₀) :
    weightedCoeffNorm (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)) (fun _ ↦ a)
        (stepInteraction p γ w ρ β η b μ cube ν δ δb z ψ m Pol 𝓔) ≤
      ‖m‖ * (ν * Fintype.card (X × SignedPerm (Fin (n + 1)))) * (C₀ * a) ^ 2 *
          Fintype.card s +
        ∑ Z ∈ Pol, weightedCoeffNorm
          (Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2))
          (fun _ ↦ C₀ * a) (𝓔 Z) := by
  have hw' : (0 : (B × s) ×ₗ Fin 2 → ℝ) ≤ fun _ ↦ a := fun _ ↦ ha
  have hw : (0 : (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℝ) ≤
      fun _ ↦ C₀ * a := fun _ ↦ mul_nonneg hC₀ ha
  have hsub := weightedCoeffNorm_map_pairMap_le
    (evalMatrix (meanFieldC p γ w ρ β η b μ z ψ) δ)
    (evalMatrix (barMeanFieldC p γ w ρ β η b μ z ψ) δb) (w := fun _ ↦ C₀ * a)
    (w' := fun _ ↦ a) hw'
    (fun j ↦ by simpa only [Finset.sum_mul] using mul_le_mul_of_nonneg_right (hH j) ha)
    (fun j ↦ by simpa only [Finset.sum_mul] using mul_le_mul_of_nonneg_right (hHb j) ha)
    (-(m • diagBilin cube (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) ν 1
      univ) + ∑ Z ∈ Pol, 𝓔 Z)
  have hd := weightedCoeffNorm_diagBilin_le
    (G := (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2) (h := C₀ * a)
    (cube := cube) (ψ := fun x ↦ toLex (Sum.inl x, 0)) (ψb := fun x ↦ toLex (Sum.inl x, 1)) hw
    (fun _ ↦ rfl) (fun _ ↦ rfl) hν (1 : Matrix s s ℂ) univ
  have hvol : polymerVolume cube ν (univ : Finset Cb) =
      ν * Fintype.card (X × SignedPerm (Fin (n + 1))) := by
    simp [polymerVolume, sitesOver]
  have hone : ∑ β : s, ∑ β' : s, ‖(1 : Matrix s s ℂ) β β'‖ = Fintype.card s := by
    simp [Matrix.one_apply, apply_ite norm]
  rw [hvol, hone] at hd
  have hF : weightedCoeffNorm
      (Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2))
      (fun _ ↦ C₀ * a)
      (-(m • diagBilin cube (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) ν 1
        univ) + ∑ Z ∈ Pol, 𝓔 Z) ≤
      ‖m‖ * (ν * Fintype.card (X × SignedPerm (Fin (n + 1)))) * (C₀ * a) ^ 2 *
          Fintype.card s +
        ∑ Z ∈ Pol, weightedCoeffNorm
          (Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2))
          (fun _ ↦ C₀ * a) (𝓔 Z) := by
    refine (weightedCoeffNorm_add_le hw _ _).trans
      (add_le_add ?_ (weightedCoeffNorm_sum_le hw _ _))
    rw [weightedCoeffNorm_neg]
    exact (weightedCoeffNorm_smul_le hw _ _).trans
      ((mul_le_mul_of_nonneg_left hd (norm_nonneg m)).trans_eq (by ring))
  rw [stepInteraction]
  exact hsub.trans hF

end Substitution

end AffineSignedPerm

namespace AbelianGauge.Extraction

/-- **The activity row: an activity of bounded norm, summed over non-empty polymers** (QED3.tex
31a47c5 l.14945–14946: "summing each polymer through one of its cubes" and
`∑_X e^{-κ d_M(X)} ≤ c_κ (ℓ_*/M)³`, with `c_κ = sup_□ ∑_{X ⊃ □} e^{-κ d_M(X)}`, l.14824–14828).
REDUCTION, NOT the source statement. PREMISE, named first: the activity norm
`‖E‖ = sup_X e^{κ d(X)} sup_{ζ ∈ dom} ‖E(X; ζ)‖_w ≤ E₀` (`activityNorm`, the norm of
eq:rg-activity-norm at the weight `w`; at the stop `E₀ = e_*^{1/4-7ε}`, l.14902). Weaker than the
print, first: the premise; the cube count `∑_{X ∋ □} e^{-κ d(X)} ≤ c_κ` is a hypothesis on each
cube. At every weight `0 ≤ w' ≤ w` and every `ζ ∈ dom`,
`∑_{X ∈ Pol} ‖E(X; ζ)‖_{w'} ≤ E₀ c_κ |cubes|`. -/
theorem sum_weightedCoeffNorm_le_of_activityNorm_le {C D G : Type*} [Fintype C] [DecidableEq C]
    [Fintype G] [LinearOrder G] {w w' : G → ℝ} {κ : ℝ} {d : Finset C → ℝ} {dom : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} {E₀ : ℝ}
    (hE : activityNorm w κ d dom E ≤ ENNReal.ofReal E₀) (hE₀ : 0 ≤ E₀) (hw' : 0 ≤ w')
    (hww : w' ≤ w) {ζ : D} (hζ : ζ ∈ dom) (Pol : Finset (Finset C))
    (hne : ∀ Z ∈ Pol, Z.Nonempty) {cκ : ℝ}
    (hcκ : ∀ c, ∑ Z ∈ Pol with c ∈ Z, Real.exp (-κ * d Z) ≤ cκ) :
    ∑ Z ∈ Pol, weightedCoeffNorm (Pi.basisFun ℂ G) w' (E Z ζ) ≤ E₀ * (cκ * Fintype.card C) := by
  have hE' := (activityNorm_le_iff hE₀).1 hE
  have hterm : ∀ Z ∈ Pol, weightedCoeffNorm (Pi.basisFun ℂ G) w' (E Z ζ) ≤
      E₀ * Real.exp (-κ * d Z) := fun Z _ ↦
    ((Finset.sum_le_sum fun S _ ↦ mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun i _ ↦ hw' i) fun i _ ↦ hww i) (norm_nonneg _) :
        weightedCoeffNorm (Pi.basisFun ℂ G) w' (E Z ζ) ≤
          weightedCoeffNorm (Pi.basisFun ℂ G) w (E Z ζ))).trans (hE' Z ζ hζ)
  have hsum : ∑ Z ∈ Pol, Real.exp (-κ * d Z) ≤ cκ * Fintype.card C := by
    calc ∑ Z ∈ Pol, Real.exp (-κ * d Z) ≤ ∑ Z ∈ Pol, ∑ c ∈ Z, Real.exp (-κ * d Z) :=
          Finset.sum_le_sum fun Z hZ ↦ by
            obtain ⟨c₀, hc₀⟩ := hne Z hZ
            exact Finset.single_le_sum (f := fun _ ↦ Real.exp (-κ * d Z))
              (fun _ _ ↦ (Real.exp_pos _).le) hc₀
      _ = ∑ c, ∑ Z ∈ Pol with c ∈ Z, Real.exp (-κ * d Z) :=
          Finset.sum_comm' fun Z c ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, and_true]
      _ ≤ ∑ _c : C, cκ := Finset.sum_le_sum fun c _ ↦ hcκ c
      _ = cκ * Fintype.card C := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  calc ∑ Z ∈ Pol, weightedCoeffNorm (Pi.basisFun ℂ G) w' (E Z ζ)
      ≤ ∑ Z ∈ Pol, E₀ * Real.exp (-κ * d Z) := Finset.sum_le_sum hterm
    _ = E₀ * ∑ Z ∈ Pol, Real.exp (-κ * d Z) := by rw [Finset.mul_sum]
    _ ≤ E₀ * (cκ * Fintype.card C) := mul_le_mul_of_nonneg_left hsum hE₀

end AbelianGauge.Extraction

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian ZMod AffineSignedPerm Extraction

/-- **The mass and activity rows of lem:terminal-common-perturbation at the step data**
(QED3.tex 31a47c5, the rows `4 e_*^{1/4-6ε} ℓ_*³` and `c_κ e_*^{1/4-7ε} ℓ_*³` of the table
l.14937–14946 before the exponents are inserted). REDUCTION, NOT the source statement. PREMISES,
named first: the activity bound `‖𝓔‖ ≤ E₀` (`activityNorm` at the weight `h`, the lemma's
`‖𝓔_k‖_k^x ≤ e_*^{1/4-7ε}`, l.14902) with `(𝒜, C)` in its domain, and the mass bound
`|m| ≤ M₀` (the lemma's `|m_k| ≤ e_*^{3/4-8ε}`, l.14901), both of the controlled trajectory
(prop:rgfl-continuation); then the field rows of both substitutions at `B = 𝒜 + C + A_χ`
(eq:interacting-global-field-rows l.17424–17427, `C^F ≤ C₀`). Weaker than the print, first: the
premises; constant weights `a` after and `C₀ a ≤ h` before the substitution (the print: `a_2`,
`C₀ a_2 = h_{*,2} ≤ h_{*,1}`, l.17861–17863); the cube count `∑_{X ∋ □} e^{-κ d(X)} ≤ c_κ` is a
hypothesis. Conclusion: the evaluated interaction `I_k^x[m, 𝓔](𝒜, C)` (`chamberStepInteraction`)
has `‖I_k^x‖_a ≤ 4 M₀ N³ (C₀ a)² + E₀ c_κ |cubes|`: "the fine measure sums to `ℓ_*³`, four spin
components", `η_k³/48 · 48 (L^k N)³ = N³` (l.17866–17870), and the activities summed through one
cube each (l.14945–14946). -/
theorem weightedCoeffNorm_chamberStepInteraction_le (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    {h : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ} {κ : ℝ} {d : Finset Cb → ℝ}
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))} {E₀ M₀ : ℝ}
    (hE : activityNorm h κ d dom 𝓔 ≤ ENNReal.ofReal E₀) (hζ : (𝒜, C) ∈ dom)
    (hm : ‖m‖ ≤ M₀) (hE₀ : 0 ≤ E₀) {a C₀ : ℝ} (ha : 0 ≤ a) (hC₀ : 0 ≤ C₀)
    (hH : ∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ)) i j‖ ≤ C₀)
    (hHb : ∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
      (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
      (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ))) i j‖ ≤ C₀)
    (hh : ∀ g, C₀ * a ≤ h g) (hne : ∀ Z ∈ Pol, Z.Nonempty) {cκ : ℝ}
    (hcκ : ∀ c, ∑ Z ∈ Pol with c ∈ Z, Real.exp (-κ * d Z) ≤ cκ) :
    weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (fun _ ↦ a) (chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C) ≤
      4 * M₀ * (N : ℝ) ^ 3 * (C₀ * a) ^ 2 + E₀ * (cκ * Fintype.card Cb) := by
  have h1 := weightedCoeffNorm_stepInteraction_le (n := 2) (torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk cube (ν := ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (by positivity) (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ))
    (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ)))
    (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
    (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)) m Pol (fun X ↦ 𝓔 X (𝒜, C)) ha
    hC₀ hH hHb
  have h2 := sum_weightedCoeffNorm_le_of_activityNorm_le hE hE₀ (w' := fun _ ↦ C₀ * a)
    (fun _ ↦ mul_nonneg hC₀ ha) hh hζ Pol hne hcκ
  have hvol : ((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 *
      (Fintype.card ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) : ℝ) = (N : ℝ) ^ 3 := by
    subst hT
    rw [Fintype.card_prod, AbelianGauge.card_signedPerm_fin_three, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
    have hLk : (L : ℝ) ^ k ≠ 0 := pow_ne_zero k (by exact_mod_cast NeZero.ne L)
    push_cast
    calc _ = ((L : ℝ) ^ k)⁻¹ ^ 3 * ((L : ℝ) ^ k) ^ 3 * (N : ℝ) ^ 3 * (48 / 48) := by ring
      _ = (N : ℝ) ^ 3 := by rw [← mul_pow, inv_mul_cancel₀ hLk]; norm_num
  have hs4 : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by simp
  have key : ‖m‖ * (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48 *
      (Fintype.card ((Fin 3 → ZMod T) × SignedPerm (Fin 3)) : ℝ)) * (C₀ * a) ^ 2 *
      (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ≤ 4 * M₀ * (N : ℝ) ^ 3 * (C₀ * a) ^ 2 := by
    rw [hvol, hs4]
    have hx : 0 ≤ (N : ℝ) ^ 3 * (C₀ * a) ^ 2 := by positivity
    calc ‖m‖ * (N : ℝ) ^ 3 * (C₀ * a) ^ 2 * 4 = 4 * (‖m‖ * ((N : ℝ) ^ 3 * (C₀ * a) ^ 2)) := by
          ring
      _ ≤ 4 * (M₀ * ((N : ℝ) ^ 3 * (C₀ * a) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hx) (by norm_num)
      _ = 4 * M₀ * (N : ℝ) ^ 3 * (C₀ * a) ^ 2 := by ring
  rw [chamberStepInteraction]
  exact h1.trans (add_le_add key h2)

end AbelianGauge
