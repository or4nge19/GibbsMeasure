/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepContinuous

/-!
# The integrated density at the step data is continuous in its data; the terminal ratio jointly

QED3.tex 31a47c5 prop:interacting-factor (l.18101–18106): the normalized terminal ratio
`R_tm(t; θ, A) = Y_*^x(A + c_θ; 𝒞(t)) / Y_*^x(A + c_θ; 0)` "is nonzero, continuous in `(t, θ, A)`".
The integrand continuity of the photon box (l.10703–10705) gives it, with the scalar
`e^{-ε^v n_k + ∑_X 𝔓_k(X, C)}` of eq:rg-step-input-density (l.10653–10656) factored out.

* `continuousOn_chamberInputDensity_comp`: the input density without the vacuum and external
  terms is continuous along continuous data.
* `continuousOn_chamberTerminalDensity_comp`: `e ↦ y_k^x(A e; C e)` is continuous where the data
  are, the activities are continuous on their domain and `F_∞` is invertible.
* `continuousOn_chamberTerminalDensity_div_twist`: the terminal ratio at the twisted field
  `A + θ/(q N)` and the inserted field `t ĉ` is jointly continuous in `(t, θ, A)`.

## References

* QED3.tex 31a47c5: l.10650–10658, l.10703–10705, l.12715, l.18093–18106.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod

namespace AbelianGauge

open AffineSignedPerm Extraction

section TerminalContinuous

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N)
  (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

/-- **The input density without the vacuum and external terms is continuous along continuous
data** (QED3.tex 31a47c5 l.10703–10705), a THEOREM: under the activity and operator conditions of
`continuousOn_chamberTerminalDensity_comp`, `e ↦ 𝓕_k^x[0, 0](A e; C e)` is continuous on `s` as a
map into `WeightedEven` (`continuousOn_inputDensityAt` with `continuousOn_fieldMaps_apply` and
`continuousOn_repr_chamberStepInteraction`, along the continuous photon field). -/
theorem continuousOn_chamberInputDensity_comp (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hc : ∀ X S, ContinuousOn
      (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) dom)
    {D : Type*} [TopologicalSpace D] {s : Set D}
    {A : D → LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {C : D → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ}
    (hA : ContinuousOn A s) (hC : ContinuousOn C s)
    (hs : ∀ e ∈ s, (chamberPhotonField L k N hT (A e), C e) ∈ dom ∧
      (blockedOperatorC (n := 2) (torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N hT (A e) + C e + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (A e) + C e +
          chamberSeamField T αχ))).det ≠ 0) :
    ContinuousOn (fun e ↦ chamberInputDensity ρ μk L k N sc hT cube q α αχ 0 m Pol 0 𝓔 h𝓔
      (A e) (C e)) s := by
  set U := {y : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) | y ∈ dom ∧
    (blockedOperatorC (n := 2) (torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (y.1 + y.2 + chamberSeamField T αχ))
      (chamberSitePhase L k q (y.1 + y.2 + chamberSeamField T αχ))).det ≠ 0}
  have hpair : ContinuousOn (fun e ↦ (chamberPhotonField L k N hT (A e), C e)) s :=
    ((continuous_chamberPhotonField L k N hT).comp_continuousOn hA).prodMk hC
  have hmaps : Set.MapsTo (fun e ↦ (chamberPhotonField L k N hT (A e), C e)) s U :=
    fun e he ↦ hs e he
  have hE : ∀ X S, ContinuousOn (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (𝓔 X (y.1, y.2)) S) U :=
    fun X S ↦ (hc X S).mono fun _ hy ↦ hy.1
  obtain ⟨-, -, hD⟩ := continuousOn_fieldMaps_apply (torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk sum_smul_bondDirection_standard
    (analyticOnNhd_linkPhaseC_pair q (chamberSeamField T αχ) U)
    (fun _ _ _ ↦ Complex.exp_ne_zero _)
    (analyticOnNhd_chamberSitePhase_pair L k q (chamberSeamField T αχ) U)
    fun _ hy ↦ hy.2
  have hI := continuousOn_repr_chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol
    (𝓔 := 𝓔) hE fun _ hy ↦ hy.2
  have hD2 : ∀ a c, ContinuousOn (fun e ↦ coarseOperatorC (n := 2) (torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberPhotonField L k N hT (A e) + C e + chamberSeamField T αχ))
      (chamberSitePhase L k q (chamberPhotonField L k N hT (A e) + C e +
        chamberSeamField T αχ)) a c) s :=
    fun a c ↦ by simpa only [Function.comp_def] using (hD a c).comp hpair hmaps
  have hI2 : ∀ S, ContinuousOn (fun e ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N hT (A e)) (C e)) S) s :=
    fun S ↦ by simpa only [Function.comp_def] using (hI S).comp hpair hmaps
  simp only [chamberInputDensity, Pi.zero_apply, sum_const_zero]
  refine continuousOn_inputDensityAt (n := 2) (torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk 0 N 0
    (linkPhaseC q (chamberSeamField T αχ)) (chamberSitePhase L k q (chamberSeamField T αχ))
    hD2 (WeightedEven.continuousOn_of_repr _ _ fun S ↦ ?_)
  exact hI2 S

/-- **The integrated density at the step data is continuous along continuous data** (QED3.tex
31a47c5 l.10703–10705: "all coefficients in eq:rg-step-input-density … continuous", and l.12715,
`y_k^x(A; C) = ∫ dΨ 𝓕_k^x`), a THEOREM. For activities `𝓔` whose coefficients are continuous on
a set `dom` of connection pairs and maps `A` (real block fields) and `C` (link fields) continuous
on a set `s` of a topological space: if `e ↦ ∑_X 𝔓_k(X, C e)` is continuous on `s` and at every
point of `s` the pair `(H_k^ph A, C)` lies in `dom` and `F_∞(H_k^ph A + C + A_χ)` is invertible,
then `e ↦ y_k^x(A e; C e)` is continuous on `s`. Proof: the density factors as
`e^{-ε^v N³ + ∑_X 𝔓(X, C)}` times the density without the vacuum and external terms
(`chamberInputDensity_eq_exp_smul`); that density is continuous (`continuousOn_inputDensityAt`
with `continuousOn_fieldMaps_apply` and `continuousOn_repr_chamberStepInteraction`, along the
continuous photon field); the Berezin integral is linear on a finite-dimensional space. -/
theorem continuousOn_chamberTerminalDensity_comp (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hc : ∀ X S, ContinuousOn
      (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) dom)
    {D : Type*} [TopologicalSpace D] {s : Set D}
    {A : D → LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    {C : D → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ}
    (hA : ContinuousOn A s) (hC : ContinuousOn C s)
    (h𝔓 : ContinuousOn (fun e ↦ ∑ X ∈ Pol, 𝔓 X (C e)) s)
    (hs : ∀ e ∈ s, (chamberPhotonField L k N hT (A e), C e) ∈ dom ∧
      (blockedOperatorC (n := 2) (torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N hT (A e) + C e + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT (A e) + C e +
          chamberSeamField T αχ))).det ≠ 0) :
    ContinuousOn (fun e ↦ chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
      (A e) (C e)) s := by
  have hdens := continuousOn_chamberInputDensity_comp ρ μk L k N hT sc cube q α αχ m Pol 𝓔 h𝓔
    hc hA hC hs
  have hlin : Continuous fun x : WeightedEven
      (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) 1 ↦
      berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 x) :=
    ((berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))).comp
      (WeightedEven.val (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        1).toLinearMap).continuous_of_finiteDimensional
  have hcont : ContinuousOn (fun e ↦ Complex.exp (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X (C e)) *
      berezin (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (WeightedEven.val _ 1 (chamberInputDensity ρ μk L k N sc hT cube q α αχ 0 m Pol 0 𝓔 h𝓔
          (A e) (C e)))) s :=
    (Complex.continuous_exp.comp_continuousOn (continuousOn_const.add h𝔓)).mul
      (hlin.comp_continuousOn hdens)
  refine hcont.congr fun e _ ↦ ?_
  rw [chamberTerminalDensity, chamberInputDensity_eq_exp_smul ρ μk L k N sc hT cube q α αχ εv m
    Pol 𝔓 𝓔 h𝓔 (A e) (C e), _root_.map_smul, _root_.map_smul, smul_eq_mul]

/-- **The normalized terminal ratio is jointly continuous in `(t, θ, A)`** (QED3.tex 31a47c5
prop:interacting-factor eq:interacting-terminal-ratio l.18095–18106: "`R_tm` is nonzero,
continuous in `(t, θ, A)` on `𝔻(t_x^+) × ℝ³ × {A : χ_*(A) = 1}`"), a REDUCTION. PREMISES,
named first (the print's, l.10703–10705, l.17414, l.17963–17964, l.18093): the activities `𝓔`
have continuous coefficients on their domain `dom`; at every point `(t, θ, A)` of the set `Ω`,
the pairs `(H_k^ph(A + θ/(q N)), t ĉ)` and `(H_k^ph(A + θ/(q N)), 0)` lie in `dom` with `F_∞`
invertible at `H_k^ph(A + θ/(q N)) + C + A_χ`, and `Y(A + θ/(q N); 0) ≠ 0`; and
`t ↦ ∑_X 𝔓_k(X, t ĉ)` is continuous on `Ω`. WEAKER than the print, said first: the nonvanishing
of `R_tm` is not concluded and `Y(A + θ/(q N); 0) ≠ 0` is a premise; `Ω` is any set on which the
premises hold, not the print's `𝔻(t_x^+) × ℝ³ × {A ∈ V_t(T_*^0) : χ_*(A) = 1}` (that the premises
hold there is not shown here); the twist is the real constant connection `θ/(q N)` of the block
lattice, as in `exists_log_terminalRatio_sub_oneCellFreeLog_of_seam_factor`. Conclusion:
`(t, θ, A) ↦ Y(A + θ/(q N); t ĉ) / Y(A + θ/(q N); 0)` is continuous on `Ω`. -/
theorem continuousOn_chamberTerminalDensity_div_twist (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    {dom : Set ((LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))}
    (hc : ∀ X S, ContinuousOn
      (fun y ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (y.1, y.2)) S) dom)
    (ĉ : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    {Ω : Set (ℂ × (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ))}
    (h𝔓 : ContinuousOn (fun s ↦ ∑ X ∈ Pol, 𝔓 X (fun l ↦ s.1 * (ĉ l : ℂ))) Ω)
    (hΩ : ∀ s ∈ Ω,
      (chamberPhotonField L k N hT (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))),
        fun l ↦ s.1 * (ĉ l : ℂ)) ∈ dom ∧
      (blockedOperatorC (n := 2) (torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N hT
          (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))) + (fun l ↦ s.1 * (ĉ l : ℂ)) +
          chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT
          (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))) + (fun l ↦ s.1 * (ĉ l : ℂ)) +
          chamberSeamField T αχ))).det ≠ 0)
    (hΩ0 : ∀ s ∈ Ω,
      (chamberPhotonField L k N hT (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))), 0) ∈ dom ∧
      (blockedOperatorC (n := 2) (torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N hT
          (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))) + 0 + chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N hT
          (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))) + 0 +
          chamberSeamField T αχ))).det ≠ 0)
    (hy0 : ∀ s ∈ Ω, chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
      (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))) 0 ≠ 0) :
    ContinuousOn (fun s ↦ chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))) (fun l ↦ s.1 * (ĉ l : ℂ)) /
      chamberTerminalDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
        (fun l ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ))) 0) Ω := by
  have hA : Continuous fun s : ℂ × (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ s.2.2 l + s.2.1 l.dir / (q * (N : ℝ)) :=
    continuous_pi fun l ↦ ((continuous_apply l).comp (continuous_snd.comp continuous_snd)).add
      (((continuous_apply l.dir).comp (continuous_fst.comp continuous_snd)).div_const _)
  have hC : Continuous fun s : ℂ × (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ↦
      fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ s.1 * (ĉ l : ℂ) :=
    continuous_pi fun l ↦ continuous_fst.mul continuous_const
  have hnum := continuousOn_chamberTerminalDensity_comp ρ μk L k N hT sc cube q α αχ εv m Pol 𝔓
    𝓔 h𝓔 hc hA.continuousOn hC.continuousOn h𝔓 hΩ
  have hden := continuousOn_chamberTerminalDensity_comp ρ μk L k N hT sc cube q α αχ εv m Pol 𝔓
    𝓔 h𝓔 hc (C := fun _ ↦ 0) hA.continuousOn continuousOn_const
    (continuousOn_const (c := ∑ X ∈ Pol, 𝔓 X 0)) hΩ0
  exact hnum.div hden hy0

end TerminalContinuous

end AbelianGauge
