/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityAbsorbed
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopActivityLocality

/-!
# The terminal mass absorbed into the single-cube activities of the stop

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18465–18486): "In the fine
algebra absorb the terminal mass into each single-cube activity",
`E^a(X; t) = 𝓔_*(X; 𝒜, 𝒞(t)) - 1_{X an M-cube} m_* ⟨ψ̄, ψ⟩_X`. The carrier object of `E^a` is the
local interaction term `localInteraction` (FiniteActivity.lean) at the ordinary legs, the site
measure `η_k³/48` and the cube map of the `M`-cubes. At the native stop the terminal mass is `0`
and `E^a = 𝓔_*`; on the reference torus run from the top pair the print has
`|m_*| ≤ e_*^{3/4-8ε}/8` (eq:rgfl-reference-terminal-input, l.13807–13812).

* every single cube is a connected polymer: `AbelianGauge.singleton_mem_connectedPolymers`
  (`Renormalization/ChamberBlockPhase`).
* `AbelianGauge.localInteraction_mass_zero`: at zero mass the local interaction term is the
  activity.
* `AbelianGauge.chamberStepInteraction_eq_sum_map_localInteraction`: at every mass `m`, when every
  single cube is a polymer, the evaluated interaction is the sum over the polymers of the local
  interaction terms substituted by the field maps of the total connection (the form
  `∑_X E^a(X)[H Ψ]` of `V_+`, l.18499–18502).
* `AbelianGauge.Extraction.subset_activityLegs_of_repr_localInteraction_ne_zero`: the local
  interaction term of a member of `K_k^x` lives on the generators admissible for `X`.
* `AbelianGauge.referenceTail_hEan_hE_localInteraction_of_mem_connectionDomain`: the coefficients
  of `E^a` are holomorphic and `‖E^a(X)‖_a ≤ (B + 4 M³ a² |m|) e^{-κ d(X)}`.
* `AbelianGauge.four_mul_rpow_add_mass_le_rpow`: with `B = 4 e^{1/4-6ε}`, `|m| ≤ c e^{3/4-8ε}`,
  `a ≤ e^{-1/4+ε}` and `(4 + 4 c M³) e^ε ≤ 1` that bound is `e^{1/4-7ε}`
  (eq:interacting-absorbed-activity, l.18478–18486, at the print's `c = 1/8`); `..._witness` at a
  nonzero mass.

## References

* QED3.tex 31a47c5: l.13807–13812, l.18035–18039, l.18465–18486, l.18499–18502.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge.Extraction

/-- **The local interaction term of a member of `K_k^x` lives on the admissible generators**
(QED3.tex 31a47c5 l.8542–8678 with l.18465–18470): for `𝓔` in the real chamber activity space,
extended by zero off the connection domain and read at any pair `ζ`, and every mass `m` and site
measure `ν`, every generator of a monomial `S` with a nonzero coefficient in
`𝓔(X; ζ) - 1_{X an M-cube} m ⟨ψ̄, ψ⟩_X` (`localInteraction` at the ordinary legs and the cube map
`cubeIndex (n M) K`) is admissible for `X`: the mass form of `X` reads the ordinary legs over `X`
only (`localInteraction_mem_supportAlg_of_mem`). -/
theorem subset_activityLegs_of_repr_localInteraction_ne_zero {n N M K : ℕ} [NeZero n] [NeZero N]
    [NeZero M] [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    {e ε α κ R₀ : ℝ} (𝓔 : chamberRealActivitySpace n N M K e ε α κ R₀) (ν : ℝ) (mt : ℂ)
    (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ))
    (S : Finset (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (hS : (Pi.basisFun ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ
      Fin 2)).ExteriorAlgebra.repr (localInteraction
        (fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
        (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 1) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        ν mt (fun X ↦ extendFamily _ 𝓔.1.1 X ζ) X) S ≠ 0) :
    ∀ g ∈ S, g ∈ activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K X := by
  have hF := ((mem_holomorphicActivitySpace.1 𝓔.1.2).2.1).extendFamily X ζ
  have hI := ExteriorAlgebra.mem_adjoin_gen_of_mem_supportAlg
    (A := {ξ | IsActivityLeg ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K X ξ})
    (localInteraction_mem_supportAlg_of_mem
      (fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
      (ψ := fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (ψb := fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 1) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)) ν mt
      (F := fun X ↦ extendFamily _ 𝓔.1.1 X ζ) (mem_supportAlg_of_mem_adjoin_gen hF)
      (fun _ hb ↦ hb) (fun _ hb ↦ hb))
  have hloc : IsLocal (fun _ : Finset (Fin 3 → ZMod K) ↦
      activityLegs (s := Fin 2 ⊕ Fin 2) ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3))
        (n * M) K X) (fun _ (_ : Unit) ↦ localInteraction
        (fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
        (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 1) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        ν mt (fun X ↦ extendFamily _ 𝓔.1.1 X ζ) X) := fun _ _ ↦ hI
  intro g hg
  by_contra h
  exact hS (hloc.repr_eq_zero X () fun hsub ↦ h (hsub hg))

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction Polymer

/-- **At zero mass the local interaction term is the activity**: `I(X) = 𝓔(X)` when `m = 0` (the
native stop, where the terminal mass vanishes, l.13647–13651). -/
theorem localInteraction_mass_zero {G C V s : Type*} [Finite G] [LinearOrder G] [DecidableEq C]
    [Fintype V] [Fintype s] [DecidableEq s] (cube : V → C) (ψ ψb : V × s → G) (ν : ℝ)
    (F : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (X : Finset C) :
    localInteraction cube ψ ψb ν 0 F X = F X := by
  simp only [localInteraction, zero_smul, ite_self, sub_zero]

/-- **The evaluated interaction is the sum of the substituted local interaction terms**
(QED3.tex 31a47c5 eq:rg-step-interaction-action l.10636–10639 with the absorption of the terminal
mass l.18465–18470, the form `∑_X E^a(X; t)[H_*^#(𝒜 + 𝒞(t)) Ψ]` of
eq:interacting-tree-interaction l.18499–18502): at every mass `m`, every cube map and every family
of polymers containing every single cube, `I_k^x[m, 𝓔](𝒜, C) = ∑_{X ∈ Pol} ev_B I(X)` with
`I(X) = 𝓔(X; 𝒜, C) - 1_{X = □} m ⟨ψ̄, ψ⟩_□` (`localInteraction` at the ordinary legs and the site
measure `η_k³/48`) and `B = 𝒜 + C + A_χ` (`sum_localInteraction`). At `m = 0` the terms are the
activities (`chamberStepInteraction_zero_eq_sum_map`, ChamberInputDensity.lean, which needs no
hypothesis on `Pol`). -/
theorem chamberStepInteraction_eq_sum_map_localInteraction (ρ μk : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) {Pol : Finset (Finset Cb)}
    (hPol : ∀ c, {c} ∈ Pol)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝒜 C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 𝒜 C =
      ∑ X ∈ Pol, ExteriorAlgebra.map (pairMap
        (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μk (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
          (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α (𝒜 + C + chamberSeamField T αχ)))
        (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
          (linkPhaseC q (𝒜 + C + chamberSeamField T αχ))
          (chamberSitePhase L k q (𝒜 + C + chamberSeamField T αχ)))
          (chamberPairQuotient L k sc q α (-(𝒜 + C + chamberSeamField T αχ)))))
        (localInteraction cube
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun b : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
            (toLex (Sum.inl b, 1) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) m (fun X ↦ 𝓔 X (𝒜, C)) X) := by
  rw [← map_sum, sum_localInteraction hPol]
  rfl

/-- **`B_hEan` and `B_hE` at the absorbed activity of a member of `K_k^x`** (QED3.tex 31a47c5
l.18465–18486), a REDUCTION in the text of the premises `B_hEan`, `B_hE` of the reference frame at
`E^a x X u = 𝓔(X; ζ x u) - 1_{X an M-cube} m ⟨ψ̄, ψ⟩_X` (`localInteraction` at the ordinary legs,
the site measure `η³/48` with `η = 1/n` and the cube map `cubeIndex (n M) K` of the `M`-cubes).
PREMISES, named first: those of `referenceTail_hEan_hE_of_mem_connectionDomain` (`0 ≤ α`; `ζ x`
holomorphic, sending `D` into the connection domain; the activity norm of `𝓔` at most `B ≥ 0`;
`0 ≤ a` below both leg weights) and `M K = N` (the cubes tile the fine torus at side `n M`).
CONCLUSION: on `D` every coefficient of `E^a x X` is holomorphic and
`‖E^a x X u‖_a ≤ (B + 4 M³ a² |m|) e^{-κ d(X)}`: the mass form of an `M`-cube has at most
`48 (n M)³` chamber sites of measure `η³/48`, four spins and two generators of weight `a`
(`weightedCoeffNorm_localInteraction_le`, `polymerVolume_cubeIndex_singleton_le`), and
`d({c}) = 0`. -/
theorem referenceTail_hEan_hE_localInteraction_of_mem_connectionDomain {n N M K : ℕ} [NeZero n]
    [NeZero N] [NeZero M] [NeZero K] [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    {e ε α κ R₀ : ℝ} (hα : 0 ≤ α) (𝓔 : chamberRealActivitySpace n N M K e ε α κ R₀)
    {Θ C : Type*} [Finite C] (Ω : Set Θ)
    (ζ : Θ → (C → ℂ) → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ))
    (𝒳 : Θ → Finset (Finset (Fin 3 → ZMod K))) {D : Set (C → ℂ)} {B a : ℝ}
    (hζd : ∀ x ∈ Ω, Differentiable ℂ (ζ x))
    (hζ : ∀ x ∈ Ω, ∀ u ∈ D,
      ζ x u ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
    (hB : 0 ≤ B)
    (hnorm : activityNorm (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K)
        (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔.1.1) ≤ ENNReal.ofReal B)
    (ha0 : 0 ≤ a) (ha1 : a ≤ e ^ (-1 / 4 : ℝ)) (ha2 : a ≤ e ^ (-1 / 4 + ε))
    (hMK : M * K = N) (mt : ℂ) :
    let bM := Pi.basisFun ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    let E : Θ → Finset (Fin 3 → ZMod K) → (C → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) :=
      fun x X u ↦ localInteraction (fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
        (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
          (toLex (Sum.inl b, 1) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        ((n : ℝ)⁻¹ ^ 3 / 48) mt (fun X ↦ extendFamily _ 𝓔.1.1 X (ζ x u)) X
    (∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        D) ∧
      ∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ u ∈ D,
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ a) (E x X u) ≤
          (B + 4 * (M : ℝ) ^ 3 * a ^ 2 * ‖mt‖) * Real.exp (-(κ * size K X)) := by
  intro bM E
  have : Fintype C := Fintype.ofFinite C
  obtain ⟨hAn, hF⟩ := referenceTail_hEan_hE_of_mem_connectionDomain hα 𝓔 Ω ζ 𝒳 hζd hζ hB hnorm
    ha0 ha1 ha2
  have hν : (0 : ℝ) ≤ (n : ℝ)⁻¹ ^ 3 / 48 := by positivity
  refine ⟨fun x hx X hX S ↦ ?_, fun x hx X hX u hu ↦ ?_⟩
  · have hsplit : ∀ u, E x X u = extendFamily _ 𝓔.1.1 X (ζ x u) -
        (extendFamily _ 𝓔.1.1 X (ζ x 0) - E x X 0) := fun u ↦ by
      simp only [E, localInteraction, sub_sub_cancel]
    have hfun : (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S) = fun u ↦
        bM.ExteriorAlgebra.repr (extendFamily _ 𝓔.1.1 X (ζ x u)) S -
          bM.ExteriorAlgebra.repr (extendFamily _ 𝓔.1.1 X (ζ x 0) - E x X 0) S := by
      funext u
      rw [hsplit u, map_sub, Finsupp.sub_apply]
    rw [hfun]
    exact DifferentiableOn.sub_const (E := C → ℂ) (hAn x hx X hX S) _
  · have hle := weightedCoeffNorm_localInteraction_le
      (cube := fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
      (ψ := fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (ψb := fun b : ChamberSite (n * N) × (Fin 2 ⊕ Fin 2) ↦
        (toLex (Sum.inl b, 1) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (w := fun _ ↦ a) (fun _ ↦ ha0) (h := a) (fun _ ↦ rfl) (fun _ ↦ rfl) hν mt
      (fun X ↦ extendFamily _ 𝓔.1.1 X (ζ x u)) X
    have hFX := hF x hx X hX u hu
    have hM0 : 0 ≤ 4 * (M : ℝ) ^ 3 * a ^ 2 * ‖mt‖ := by positivity
    refine hle.trans ?_
    split_ifs with hX1
    · obtain ⟨c, rfl⟩ := Finset.card_eq_one.1 hX1
      have hs0 : size K {c} = 0 := Polymer.size_singleton c
      have hvol : (n : ℝ)⁻¹ ^ 3 / 48 * (48 * ((n * M : ℕ) : ℝ) ^ 3) = (M : ℝ) ^ 3 := by
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
        calc (n : ℝ)⁻¹ ^ 3 / 48 * (48 * ((n * M : ℕ) : ℝ) ^ 3) =
              ((n : ℝ)⁻¹ * n) ^ 3 * (M : ℝ) ^ 3 := by
              push_cast
              ring
          _ = (M : ℝ) ^ 3 := by rw [inv_mul_cancel₀ hn, one_pow, one_mul]
      have hV := polymerVolume_cubeIndex_singleton_le (N := n * N) (sc := n * M) (K := K)
        (by rw [mul_assoc, hMK]) hν hvol c
      have hcard : ((Fintype.card (Fin 2 ⊕ Fin 2) : ℕ) : ℝ) = 4 := by
        rw [Fintype.card_sum, Fintype.card_fin]
        norm_num
      rw [hs0, mul_zero, neg_zero, Real.exp_zero, mul_one] at hFX ⊢
      have hmass : ‖mt‖ * (polymerVolume (fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
          ((n : ℝ)⁻¹ ^ 3 / 48) {c} * a ^ 2 * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℕ) : ℝ)) ≤
          4 * (M : ℝ) ^ 3 * a ^ 2 * ‖mt‖ := by
        rw [hcard]
        calc _ ≤ ‖mt‖ * ((M : ℝ) ^ 3 * a ^ 2 * 4) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hV (sq_nonneg a)) (by norm_num)) (norm_nonneg _)
          _ = 4 * (M : ℝ) ^ 3 * a ^ 2 * ‖mt‖ := by ring
      linarith
    · rw [add_zero]
      exact hFX.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM0)
        (Real.exp_pos _).le)

/-- **The absorbed bound** (QED3.tex 31a47c5 eq:interacting-absorbed-activity l.18478–18486,
from eq:interacting-activity-input l.18035–18039): with `‖𝓔_*‖ ≤ 4 e^{1/4-6ε}`, a terminal mass
`|m| ≤ c e^{3/4-8ε}`, the weight `0 ≤ a ≤ e^{-1/4+ε}` and `(4 + 4 c M³) e^ε ≤ 1`, the bound
`B + 4 M³ a² |m|` of `referenceTail_hEan_hE_localInteraction_of_mem_connectionDomain` is at most
`w^E = e^{1/4-7ε}`. At `c = 1/8` (eq:rgfl-reference-terminal-input l.13807–13812) the condition is
the print's `(4 + M³/2) e^ε ≤ 1`; at `c = 1` (the mass window) it is `(4 + 4 M³) e^ε ≤ 1`. -/
theorem four_mul_rpow_add_mass_le_rpow {e ε a M c : ℝ} {m : ℂ} (he : 0 < e) (ha0 : 0 ≤ a)
    (ha : a ≤ e ^ (-1 / 4 + ε)) (hm : ‖m‖ ≤ c * e ^ (3 / 4 - 8 * ε)) (hM : 0 ≤ M)
    (habs : (4 + 4 * c * M ^ 3) * e ^ ε ≤ 1) :
    4 * e ^ (1 / 4 - 6 * ε) + 4 * M ^ 3 * a ^ 2 * ‖m‖ ≤ e ^ (1 / 4 - 7 * ε) := by
  have hx : 0 < e ^ (1 / 4 - 7 * ε) := Real.rpow_pos_of_pos he _
  have h6 : e ^ (1 / 4 - 6 * ε) = e ^ ε * e ^ (1 / 4 - 7 * ε) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have ha2 : a ^ 2 ≤ e ^ (-1 / 2 + 2 * ε) := by
    calc a ^ 2 ≤ (e ^ (-1 / 4 + ε)) ^ 2 := pow_le_pow_left₀ ha0 ha 2
      _ = e ^ (-1 / 2 + 2 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul he.le]
        congr 1
        push_cast
        ring
  have hmass : a ^ 2 * ‖m‖ ≤ c * e ^ (1 / 4 - 6 * ε) := by
    calc a ^ 2 * ‖m‖ ≤ e ^ (-1 / 2 + 2 * ε) * (c * e ^ (3 / 4 - 8 * ε)) :=
          mul_le_mul ha2 hm (norm_nonneg _) (Real.rpow_nonneg he.le _)
      _ = c * e ^ (1 / 4 - 6 * ε) := by
        rw [mul_left_comm, ← Real.rpow_add he,
          show -1 / 2 + 2 * ε + (3 / 4 - 8 * ε) = 1 / 4 - 6 * ε by ring]
  have hM3 : 0 ≤ 4 * M ^ 3 := by positivity
  calc 4 * e ^ (1 / 4 - 6 * ε) + 4 * M ^ 3 * a ^ 2 * ‖m‖ =
        4 * e ^ (1 / 4 - 6 * ε) + 4 * M ^ 3 * (a ^ 2 * ‖m‖) := by ring
    _ ≤ 4 * e ^ (1 / 4 - 6 * ε) + 4 * M ^ 3 * (c * e ^ (1 / 4 - 6 * ε)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hM3)
    _ = (4 + 4 * c * M ^ 3) * e ^ ε * e ^ (1 / 4 - 7 * ε) := by
        rw [h6]
        ring
    _ ≤ 1 * e ^ (1 / 4 - 7 * ε) := mul_le_mul_of_nonneg_right habs hx.le
    _ = e ^ (1 / 4 - 7 * ε) := one_mul _

/-- **Witness** for `four_mul_rpow_add_mass_le_rpow` at the print's `c = 1/8` and a NONZERO
terminal mass: at `e = 1/81`, `ε = 1/2`, `M = 1`, `a = 0` and `m = e^{3/4-8ε}/8 ≠ 0` every
hypothesis holds (`(4 + 1/2) e^{1/2} = 1/2 ≤ 1`). -/
theorem four_mul_rpow_add_mass_le_rpow_witness :
    ∃ (e ε a M : ℝ) (m : ℂ), m ≠ 0 ∧ 0 < e ∧ 0 ≤ a ∧ a ≤ e ^ (-1 / 4 + ε) ∧
      ‖m‖ ≤ 1 / 8 * e ^ (3 / 4 - 8 * ε) ∧ 0 ≤ M ∧ (4 + 4 * (1 / 8) * M ^ 3) * e ^ ε ≤ 1 := by
  have he : (0 : ℝ) < 1 / 81 := by norm_num
  have hsq : ((1 : ℝ) / 81) ^ ((1 : ℝ) / 2) = 1 / 9 := by
    rw [show ((1 : ℝ) / 81) = (1 / 9) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 9)]
    norm_num
  refine ⟨1 / 81, 1 / 2, 0, 1, ((1 / 8 * ((1 : ℝ) / 81) ^ (3 / 4 - 8 * (1 / 2 : ℝ)) : ℝ) : ℂ), ?_,
    he, le_rfl, (Real.rpow_pos_of_pos he _).le, ?_, zero_le_one, ?_⟩
  · exact Complex.ofReal_ne_zero.2 (mul_ne_zero (by norm_num) (Real.rpow_pos_of_pos he _).ne')
  · rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos he _))]
  · rw [hsq]
    norm_num

end AbelianGauge

/-- info: 'AbelianGauge.Extraction.subset_activityLegs_of_repr_localInteraction_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.subset_activityLegs_of_repr_localInteraction_ne_zero

/-- info: 'AbelianGauge.localInteraction_mass_zero' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.localInteraction_mass_zero

/-- info: 'AbelianGauge.chamberStepInteraction_eq_sum_map_localInteraction' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberStepInteraction_eq_sum_map_localInteraction

/-- info: 'AbelianGauge.referenceTail_hEan_hE_localInteraction_of_mem_connectionDomain' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hEan_hE_localInteraction_of_mem_connectionDomain

/-- info: 'AbelianGauge.four_mul_rpow_add_mass_le_rpow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.four_mul_rpow_add_mass_le_rpow

/-- info: 'AbelianGauge.four_mul_rpow_add_mass_le_rpow_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.four_mul_rpow_add_mass_le_rpow_witness
