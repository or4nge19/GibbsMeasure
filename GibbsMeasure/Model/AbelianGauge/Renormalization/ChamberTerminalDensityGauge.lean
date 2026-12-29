/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairExternalClasses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepDomain
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution

/-!
# The stop density at the ungauged field

QED3.tex 31a47c5 thm:term-density: "If `A, A + dλ ∈ Dom_k`, with `λ` real, their terminal
functions agree" (l.14151–14152); prop:interacting-factor evaluates the stop density at the
ungauged field `A + c_θ`, "independently of the gauge representative" (l.18095–18098,
l.18132–18136). Here: the stop density is invariant under a real gauge of its photon argument
(for every family gauge covariant on a connection domain), and the stop statement with one
nonzero factor and the terminal ratio at `A + c_θ`.

In `AbelianGauge`:

* `chamberTerminalDensity_sub_gradient`.
* `chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace`.
* `exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_of_stopTower`.
* `exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower`.
* `exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div`.

## References

* QED3.tex 31a47c5: l.10788–10798, l.14140–14152, l.18095–18107, l.18132–18136.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The stop density is invariant under a real gauge of its photon argument** (QED3.tex
31a47c5 thm:term-density l.14151–14152: "If `A, A + dλ ∈ Dom_k`, with `λ` real, their terminal
functions agree"; the gauge identity of the step, proof of prop:rg-step-density-identity
l.10788–10798, at the stop): for an activity family whose extension by zero is gauge covariant on
a connection domain `R̃ × 𝔛` (any bounds, any `near`), `Y(A - ∇λ; 𝒞) = Y(A; 𝒞)` for every real
block field `A`, every real `λ` and every `𝒞`. GENERALISATION: no domain condition on `A` (the
domain is invariant under real gauges, `sub_gradient_mem_splitGaugeDomain`, and off it both
activities vanish). Proof: `H_k^ph ∇λ = ∇ψ` (`exists_lineLandauMinimizer_gradient_eq`); the
coarse operator and the interaction are carried along `Ψ ↦ uΨ`, `Ψ̄ ↦ u⁻¹Ψ̄`, `u = e^{iqω(c_z)}`
(`coarseOperatorC_chamber_sub_gradient`, `map_pairMap_chamberStepInteraction_sub_gradient`); the
Berezin integral is multiplied by `det u · det u⁻¹ = 1` (`berezin_map_pairMap`). -/
theorem chamberTerminalDensity_sub_gradient (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    (M sc : ℕ) [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * (L * N)) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ)
    (near : Finset Cb → Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3)))
    {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    (𝓔 : Finset Cb → connectionDomain (ι := Fin 3) (L ^ k) (L * N) M R θ θ₁ θ₂ θ₃ t₁ t₂ →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (hG : extendFamily _ 𝓔 ∈ gaugeCovariant (Pi.single · 1) q
      (fun g : ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) near
      (connectionDomain (ι := Fin 3) (L ^ k) (L * N) M R θ θ₁ θ₂ θ₃ t₁ t₂))
    (h𝓔 : ∀ X ζ, extendFamily _ 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ) (lam : (Fin 3 → ZMod (L * N)) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) :
    chamberTerminalDensity ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓 (extendFamily _ 𝓔) h𝓔
        (A - gradient (Pi.single · 1) lam) C =
      chamberTerminalDensity ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓 (extendFamily _ 𝓔)
        h𝓔 A C := by
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  obtain ⟨ψ, hψ⟩ := exists_lineLandauMinimizer_gradient_eq (L := L) (N := L * N) k lam
  obtain ⟨X, hX⟩ : ∃ X, chamberPhotonField L k (L * N) rfl A = X := ⟨_, rfl⟩
  obtain ⟨ω, hω⟩ : ∃ ω : (Fin 3 → ZMod (L ^ k * (L * N))) → ℝ,
      siteTransport ((towerSize_eq (L := L) (N := L * N) k).trans
        (rfl : L ^ k * (L * N) = L ^ k * (L * N)).symm) ψ = ω := ⟨_, rfl⟩
  have hP : chamberPhotonField L k (L * N) rfl (A - gradient (Pi.single · 1) lam) =
      X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ) := by
    rw [← hX, ← hω]
    funext l
    simp only [chamberPhotonField, map_sub, hψ, Pi.sub_apply, gradient_siteTransport,
      Complex.ofReal_sub]
  have hV : ExteriorAlgebra.map (ExteriorAlgebra.pairMap
        (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (chamberUnitGaugePhase L k N q ω a.1 : ℂ))
        (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)))
        (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol (extendFamily _ 𝓔)
          (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) C) =
      chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol (extendFamily _ 𝓔) X C := by
    refine map_pairMap_chamberStepInteraction_sub_gradient ρ μk L k N sc cube q α αχ m Pol _ X C
      ω fun Y _ ↦ ?_
    by_cases hp : (X, C) ∈ connectionDomain (ι := Fin 3) (L ^ k) (L * N) M R θ θ₁ θ₂ θ₃ t₁ t₂
    · have hp₁ : (X - (fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)), C) ∈
          connectionDomain (ι := Fin 3) (L ^ k) (L * N) M R θ θ₁ θ₂ θ₃ t₁ t₂ :=
        Set.mk_mem_prod (sub_gradient_mem_splitGaugeDomain (Set.mem_prod.1 hp).1 ω)
          (Set.mem_prod.1 hp).2
      have hcov := (mem_gaugeCovariant.1 hG) Y ω 0 _ hp _ hp₁ (fun l _ ↦ rfl) (fun l _ ↦ by simp)
      rw [add_zero] at hcov
      exact hcov
    · have hp₁ : (X - (fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)), C) ∉
          connectionDomain (ι := Fin 3) (L ^ k) (L * N) M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
        intro h
        apply hp
        have e : X = (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) -
            fun l ↦ (gradient (Pi.single · 1) (-ω) l : ℂ) := by
          funext l
          simp only [Pi.sub_apply, map_neg, Pi.neg_apply, Complex.ofReal_neg, sub_neg_eq_add,
            sub_add_cancel]
        rw [e]
        exact Set.mk_mem_prod (sub_gradient_mem_splitGaugeDomain (Set.mem_prod.1 h).1 (-ω))
          (Set.mem_prod.1 h).2
      rw [extendFamily_apply_of_notMem _ hp, extendFamily_apply_of_notMem _ hp₁, map_zero]
  have hD := coarseOperatorC_chamber_sub_gradient L k N rfl ρ ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk q hη (X + C + chamberSeamField (L ^ k * (L * N)) αχ) ω
  have hD' : (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
      (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)) *
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (X + C + chamberSeamField (L ^ k * (L * N)) αχ -
          fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (X + C + chamberSeamField (L ^ k * (L * N)) αχ -
          fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) *
      diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
        (chamberUnitGaugePhase L k N q ω a.1 : ℂ)) =
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (X + C + chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q (X + C + chamberSeamField (L ^ k * (L * N)) αχ)) := by
    rw [hD]
    simp only [← Matrix.mul_assoc, diagonal_mul_diagonal, Units.inv_mul, diagonal_one,
      Matrix.one_mul]
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [Units.inv_mul, diagonal_one, Matrix.mul_one]
  have key := ExteriorAlgebra.WeightedEven.map_pairMap_val_gaussianDensity 1
    (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦ chamberUnitGaugePhase L k N q ω a.1)
    (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))) _ _
    (-(εv * ((L * N : ℕ) : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C)
    ⟨chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol (extendFamily _ 𝓔) X C,
      chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 X C⟩
    ⟨chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol (extendFamily _ 𝓔)
      (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) C,
      chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 _ C⟩ hD' hV
  have hB : ∀ x : ExteriorAlgebra ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ),
      berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
        (ExteriorAlgebra.map (ExteriorAlgebra.pairMap
          (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
            (chamberUnitGaugePhase L k N q ω a.1 : ℂ))
          (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
            (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ))) x) =
        berezin (Pi.basisFun ℂ (((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) x := by
    intro x
    have hdiag : ∀ (I₁ I₂ : DecidableEq ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)))
        (d : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) → ℂ),
        @Matrix.det _ I₁ _ _ _ (@diagonal _ ℂ I₂ _ d) = ∏ i, d i := by
      intro I₁ I₂ d
      obtain rfl : I₁ = I₂ := Subsingleton.elim _ _
      exact det_diagonal
    rw [berezin_map_pairMap, hdiag, hdiag, ← Finset.prod_mul_distrib]
    simp only [Units.mul_inv, Finset.prod_const_one, one_mul]
  unfold chamberTerminalDensity
  rw [chamberInputDensity_eq_inputDensityAt_of_eq ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓
      (extendFamily _ 𝓔) h𝓔 (A - gradient (Pi.single · 1) lam) C _ hP,
    chamberInputDensity_eq_inputDensityAt_of_eq ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓
      (extendFamily _ 𝓔) h𝓔 A C _ hX]
  unfold inputDensityAt
  rw [sub_add_eq_add_sub X _ C, sub_add_eq_add_sub (X + C) _ (chamberSeamField _ αχ)]
  exact (hB _).symm.trans (congrArg _ key)

/-- **`Y(A - ∇λ; 𝒞) = Y(A; 𝒞)` for the members of `K_k^{x,ℂ}`** (QED3.tex 31a47c5
l.14151–14152): `chamberTerminalDensity_sub_gradient` with the gauge clause of
`chamberActivitySpace`, in the form of the stop densities of the flow (evenness by
`extendFamily_mem_even_of_mem_chamberActivitySpace`); the data are implicit. -/
theorem chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace {ρ μk : ℝ} {L : ℕ}
    [NeZero L] {k N : ℕ} [NeZero N] {M K : ℕ} [NeZero M] [NeZero K]
    [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {cube : ChamberSite (L ^ k * (L * N)) → Fin 3 → ZMod K} {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * N) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * N) M K e ε α κ R₀) {αd : ℝ}
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ} {εv m : ℂ} {Pol : Finset (Finset (Fin 3 → ZMod K))}
    {𝔓 : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
      ℂ}
    {A : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ} {lam : (Fin 3 → ZMod (L * N)) → ℝ}
    {C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ} :
    chamberTerminalDensity ρ μk L k (L * N) (L ^ k * M) rfl cube e αd αχ εv m Pol 𝔓
        (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE)
        (A - gradient (Pi.single · 1) lam) C =
      chamberTerminalDensity ρ μk L k (L * N) (L ^ k * M) rfl cube e αd αχ εv m Pol 𝔓
        (extendFamily _ 𝓔) (extendFamily_mem_even_of_mem_chamberActivitySpace hE) A C :=
  chamberTerminalDensity_sub_gradient ρ μk L k N M (L ^ k * M) cube e αd αχ εv m Pol 𝔓 _ 𝓔
    (mem_chamberActivitySpace_iff.1 hE).2.1 _ A lam C

/-- REDUCTION on the stop identity at external connections, named first: `S_tower`, for every
external scalar family `𝔓'` with `𝔓'_0 = 0` and every external family `a'`, `a'_F` with the
hypotheses of `exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`, at
every `A ∈ Dom_{k_*}` the terminal density of level `k_*` with the stop activity `E_s`, the terminal
vacuum `v_*` and the terminal mass `m_*` at `(A, a'_{k_*})` is `c` times the tower fine density from
the initial pair `(m_t, ε^v)` at the external field `a'_F + A_χ` (QED3.tex 31a47c5 thm:term-density,
eq:term-iterated-density l.14140–14148 at `𝒞_* = a^{[k]}`). THE STATEMENT THAT FOLLOWS THIS ONE,
with the stop given by its tower identity: `E_s`, `v_*`, `m_*`, `m_t`, `ε^v` are binders in the
place of the pair activity along the tuned masses, the terminal vacuum `0`, the terminal mass `0`
and the tuned initial pair `chamberTunedFlowPair`; the hypotheses that only the tuning of that
statement reads (`c` with `(c + 2) e_*^ε ≤ (1 - L^{-ε/2})/16` and `61 c_X K_pol ≤ c`, `15 ≤ v_K`, `1
≤ p₀`, the window of `κ_d`, `1 - ε < α`, `ρ < 1`, the reflection eigenbasis) are not hypotheses here
(`1 ≤ v_K` is), and the statement is at every `m`. No proof reads the terminal mass or vacuum: it
holds at `m_* ≠ 0`, as at the print's reference stop (eq:rgfl-reference-terminal-input
l.13807–13812). The statement that follows is its instance at the tuned flow. Proof: that of the
statement that follows, with the twin
`exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_mem_stop_of_stopTower` in the place
of the tuned-flow statement it applies. -/
theorem exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_of_stopTower
    {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd ε : ℝ, 0 < ε → ε ≤ 1 / 200 →
      ∀ p0 : ℝ, ∀ m : ℕ, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ (Es : chamberFlowPairSpace L m T K vK ε α κd (j + 1)) (vstop mstop : ℂ) (mt εv : ℝ),
      (∀ 𝔓' : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ X C, 𝔓' 0 X C = 0) →
      ∀ (a' : ∀ i : ℕ, LatticeLink (Fin 3 → ZMod (L ^ i *
          (L * (L ^ m * chamberFlowSide L m T K i)))) (Fin 3) → ℂ)
        (aF' : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      (∀ i, i < j + 1 → ∀ (h : L * L ^ i * (L ^ m * chamberFlowSide L m T K i) =
          L ^ (i + 1) * (L * (L ^ m * chamberFlowSide L m T K (i + 1))))
        (C' : LatticeLink (Fin 3 → ZMod (L * L ^ i *
          (L ^ m * chamberFlowSide L m T K i))) (Fin 3) → ℂ),
        (∀ l, a' (i + 1) (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l) =
          C' l) →
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ i)
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - i))) ^ (-1 + 3 * ε)) ∧
          a' i = (connectionScale L (L ^ i) (L ^ m * chamberFlowSide L m T K i) (C', 0)).1 ∧
          ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (i + 1)),
              𝔓' (i + 1) X (a' (i + 1)) =
            ∑ X ∈ connectedPolymers (chamberFlowSide L m T K i),
              chamberExternalStep ρ L (L ^ m) (chamberFlowSide L m T K i) i (depthMass L mbar K)
                (Real.exp (-depthLogCharge L vK (K - i)))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - i)))
                (connectedPolymers (L * chamberFlowSide L m T K i)) (𝔓' i) X C') →
      (∀ h : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1) =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)),
        aF' = fun l ↦ a' 0 (LatticeLink.congr (siteCast (ι := Fin 3) h) (Equiv.refl (Fin 3)) l)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓' (j + 1))
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A (a' (j + 1)) =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (aF' + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A)) →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      ∀ a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ,
      ((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a ∈
          differenceDomain (ι := Fin 3) (L ^ (j + 1))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) vstop mstop
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ Es.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            a (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
        c₀ *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          εv
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          mt
          (a + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd ε hε hεbar p0 m p
  obtain ⟨ē, hē, H⟩ :=
    exists_chargeCeiling_ne_zero_stopDensity_twist_eq_mul_tower_of_mem_stop_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj Es vstop mstop mt εv
    HS ↦ ?_⟩
  obtain ⟨c₀, hc₀, Hc⟩ := H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop j hj
    Es vstop mstop mt εv HS
  refine ⟨c₀, hc₀, fun a ha P hP0 hPle θ A hA hA0 ↦ ?_⟩
  have h := Hc a ha P hP0 hPle θ A hA hA0
  rw [sub_add_eq_add_sub A (gradient (Pi.single · 1) (basePointPotential A 0))] at h
  exact (chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace
    (chamberRealActivitySpace.val_mem_chamberActivitySpace _)).symm.trans h

/-- WEAKER THAN THE PRINT, said first: as
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_tunedStop_twist_eq_mul_tower_of_mem_stop`
(the data and the frame, the factor bound by an existential, the stop class as the hypothesis on
`a`, the marks' field and the continuity clause not stated). APPLICATION of that statement and of
`chamberTerminalDensity_sub_gradient_of_mem_chamberActivitySpace` at `λ = λ_A`
(`A^g + c_θ = (A + c_θ) - ∇λ_A`).

**One nonzero factor between the stop density at the ungauged field `A + c_θ` and the iterated box
density** (QED3.tex 31a47c5 eq:interacting-terminal-ratio l.18095–18098 evaluates `Y_*^x` at
`A + c_θ`; "independently of the gauge representative" l.18132–18136; thm:term-density
l.14140–14152).
Lean proof: the instance at the tuned flow of the statement above (the same at a stop
given by its tower identity), its premise by
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external`. -/
theorem exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
      ∀ a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ,
      ((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a ∈
          differenceDomain (ι := Fin 3) (L ^ (j + 1))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            a (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) =
        c₀ *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (a + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower_of_external hρ hρ1
    L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hb ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := Hb
  obtain ⟨ē₂, hē₂, H2⟩ :=
    exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_of_stopTower
      hρ L hL hα0 hα1 bE hLfl κd ε hε hεbar p0 m p
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop j hj ↦ ?_⟩
  exact H2 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar (hstop.trans (min_le_right _ _))
    j hj _ 0 0 _ _ fun 𝔓' h𝔓' ↦ H1 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0
      hmbar (hstop.trans (min_le_left _ _)) 𝔓' h𝔓' j hj

/-- info:
'AbelianGauge.exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_of_stopTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_ne_zero_stopDensity_add_twist_eq_mul_tower_of_stopTower

/-- info:
'AbelianGauge.exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower


/-- WEAKER THAN THE PRINT, said first: the second expression of eq:interacting-terminal-ratio
(`e^{∑_X 𝔓_*(X, 𝒞(t))} Z_tm(t)/Z_tm(0)`) and the clauses nonzero, continuous, analytic and the
logarithm (l.18102–18107) are not stated; the stop class is the hypothesis on `a` and the marks'
field is not stated; the data and the frame of
`exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower`.
APPLICATION of `exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower` at
`a` and at the zero field (its stop level `0` lies in `𝔛_{k_*}`); the factor `c₀ ≠ 0` cancels.

**The print's terminal ratio at the ungauged field** (QED3.tex 31a47c5
eq:interacting-terminal-ratio l.18095–18098, its first expression, at `A + c_θ` as printed;
l.18132–18136): `Y_*(A + c_θ; a^{[k_*]}) / Y_*(A + c_θ; 0)` equals the quotient of the tower fine
densities from the tuned initial pair at `a + A_χ` and `A_χ`, both at `(L^{k_*})^{1/2}(A + c_θ)`,
for every fine field `a` whose stop level lies in `𝔛_{k_*}`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_add_twist_div_eq_towerFineDensity_div
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ,
      ((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • a ∈
          differenceDomain (ι := Fin 3) (L ^ (j + 1))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))
          (((((L : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) • fun l : LatticeLink (Fin 3 → ZMod
              (L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) ↦
            a (LatticeLink.congr (siteCast (ι := Fin 3) (towerSize_eq (L := L)
              (N := L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)).symm)
              (Equiv.refl (Fin 3)) l)) /
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0 =
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (a + chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) /
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (chamberSeamField
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A + fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  refine (exists_chargeCeiling_ne_zero_chamberTerminalDensity_add_twist_eq_mul_tower
    hρ hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hm ↦ ?_
  intro p
  obtain ⟨ē, hē, H⟩ := Hm p
  refine ⟨ē, hē, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj a ha
    P hP0 hPle θ A hA hA0 ↦ ?_⟩
  obtain ⟨c₀, hc₀, H'⟩ := H r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar hstop j hj
  have hz : ∀ (n : ℕ) (s : ℂ) (T₀ : ℕ) (e : n = T₀),
      (s • fun l : LatticeLink (Fin 3 → ZMod n) (Fin 3) ↦
        (0 : LatticeLink (Fin 3 → ZMod T₀) (Fin 3) → ℂ)
          (LatticeLink.congr (siteCast (ι := Fin 3) e) (Equiv.refl (Fin 3)) l)) = 0 := by
    intro n s T₀ e
    funext l
    simp only [Pi.smul_apply, Pi.zero_apply, smul_zero]
  have key : ∀ Y₁ Y₀ T₁ T₀ : ℂ, Y₁ = c₀ * T₁ → Y₀ = c₀ * T₀ → Y₁ / Y₀ = T₁ / T₀ := by
    intro Y₁ Y₀ T₁ T₀ h1 h2
    rw [h1, h2, mul_div_mul_left _ _ hc₀]
  refine key _ _ _ _ (H' a ha P hP0 hPle θ A hA hA0) ?_
  have h0 := H' 0 (by
      rw [smul_zero]
      exact ⟨_, half_lt_self (Real.rpow_pos_of_pos (Real.exp_pos _) _), _,
        half_lt_self (Real.rpow_pos_of_pos (Real.exp_pos _) _),
        fun y μ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity,
        fun y α μ ↦ by simp only [Pi.zero_apply, sub_self, mul_zero, norm_zero]; positivity⟩)
    P hP0 hPle θ A hA hA0
  simp only [hz, zero_add] at h0
  exact h0

end AbelianGauge
