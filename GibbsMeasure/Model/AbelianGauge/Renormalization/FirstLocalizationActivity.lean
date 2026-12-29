/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationFamilies
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionHolomorphy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ContourDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ContourRadii
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonDomainPreservation

/-!
# The incoming activity at the vertices of the first localization

NLM1 prop:rgnl-finite-locality (QED3.tex 31a47c5 l.11678–11680): "For `G_2, G_3`, the incoming
activity or mass form has ordinary legs in `X` and admissible pair legs", with the domains of
prop:rgnl-contour-domains (l.11293–11305): "For every `s ∈ Pd_k` and `ζ ∈ Box_k`,
`|Z(s')|_* ≤ ½ e^{-ε/2}` […] If `A ∈ R̃_k^-`, `𝒞 ∈ 𝔛_k`, and `|Z|_* ≤ ½ e^{-ε/2}`, then
`A + tZ ∈ R̃_k` […] (`|t| ≤ r₁`)", the polydisc `Pd_k = {s : |s_pc| ≤ M^{α₀}}` (l.11209)
containing the indicator families at which the locality is checked (l.11435–11441). The second
first family `G₂` reads the incoming activity `𝓔` extended by zero off the connection domain at
the shifted pair `(𝒜 + Z(s'), 𝒞)`. This file proves the two facts its locality needs:

* `Extraction.remainderFamily_eq_of_eq`: the remainder at `(X, ζ)` reads the family only at
  `(X, ζ)` (and at the extraction point);
* `extendFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace`,
  `remainderFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace`: inside the domain, the
  activity of `K_k^{x,ℂ}` and its remainder read the two connections only on the links meeting
  the cubes of the polymer (the locality clause of `chamberActivitySpace`);
* `exists_chargeCeiling_mem_connectionDomain_add_weakenedBasisFluctuation`: at the chain, for
  every photon parameter vector in the closed unit polydisc (which contains the indicator
  families), the shifted pair `(𝒜 + Z(s'), 𝒞)` lies in the connection domain `R̃_k × 𝔛_k`, under a
  charge ceiling fixed by `(L, ε, α, b)`.

## References

* NLM1 (*The nonlinear renormalization step*), §5.1 (eq:rgnl-finite-difference,
  prop:rgnl-contour-domains) and §5.2 (prop:rgnl-finite-locality).
-/

@[expose] public section

noncomputable section

open Finset Function

namespace AbelianGauge.Extraction

/-- **The remainder reads the family only at its own point**: `𝓔^r(X; ζ)` is the remainder of
`𝓔(X; ζ)` with coefficients read at the extraction point `ζ₀`, so it agrees at `ζ` and `ζ'`
whenever `𝓔(X; ζ) = 𝓔(X; ζ')`. -/
theorem remainderFamily_eq_of_eq {G C V s D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C]
    [Fintype V] [Fintype s] (cube : V → C) (ψ ψb : V × s → G) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (ζ₀ : D) {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    {X : Finset C} {ζ ζ' : D} (h : E X ζ = E X ζ') :
    remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E X ζ = remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E X ζ' :=
  congrArg (remainder cube ψ ψb 𝒮 ν σ (fun Y ↦ E Y ζ₀) X) h

end AbelianGauge.Extraction

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian Extraction ExteriorAlgebra

section ActivityLocality

variable {n N M K : ℕ} [NeZero n] [NeZero N] {B₁ : Type*} [Fintype B₁]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁)]

/-- **The incoming activity reads the connections only on the links meeting its polymer**
(the locality clause of `K_k^{x,ℂ}`, [RN1, §2.2], used at QED3.tex 31a47c5 l.11678–11680): for
`𝓔 ∈ K_k^{x,ℂ}` and two pairs `p, p'` of the domain `R̃_k × 𝔛_k` that agree on the links meeting
the cubes of `X`, the extension by zero of `𝓔` takes the same value at `p` and `p'`. -/
theorem extendFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (X : Finset (Fin 3 → ZMod K))
    {p p' : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)}
    (hp : p ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)))
    (hp' : p' ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)))
    (h : AgreeOnMeets (cubeIndex (n * M) K) X p p') :
    extendFamily _ 𝓔 X p = extendFamily _ 𝓔 X p' := by
  rw [extendFamily_apply_of_mem _ hp, extendFamily_apply_of_mem _ hp']
  exact (mem_chamberActivitySpace_iff.1 h𝓔).1.2.2.2.2 X ⟨p, hp⟩ ⟨p', hp'⟩ h

/-- **The remainder of the incoming activity reads the connections only on the links meeting its
polymer** (QED3.tex 31a47c5 l.11678–11680, at the remainder `𝓔^r` of the extraction of the
extension of `𝓔` by zero, read in the first-localization generators as in
`remainderFamily_mem_supportAlg_isActivityLeg_of_mem_chamberActivitySpace`): for `𝓔 ∈ K_k^{x,ℂ}`
and two pairs of `R̃_k × 𝔛_k` that agree on the links meeting the cubes of `X`, `𝓔^r(X; ·)` takes
the same value at both. -/
theorem remainderFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (𝒮 : Finset (Finset (Fin 3 → ZMod K)))
    (ν : ℝ) (σs : Finset (Fin 3 → ZMod K) → ChamberSite (n * N) → ℂ)
    (X : Finset (Fin 3 → ZMod K))
    {p p' : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)}
    (hp : p ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)))
    (hp' : p' ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)))
    (h : AgreeOnMeets (cubeIndex (n * M) K) X p p') :
    remainderFamily (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) X p =
      remainderFamily (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) B₁))) (extendFamily _ 𝓔 X ζ)) X p' :=
  remainderFamily_eq_of_eq _ _ _ _ _ _ _ (congrArg _
    (extendFamily_eq_of_agreeOnMeets_of_mem_chamberActivitySpace h𝓔 X hp hp' h))

end ActivityLocality

section VertexDomain

/-- **The shifted pairs of the chain lie in the connection domain on the unit polydisc** (NLM1
prop:rgnl-contour-domains, QED3.tex 31a47c5 l.11293–11305, at `t = 1`, for photon parameters `s'`
in the closed unit polydisc, which contains the indicator families of eq:rgnl-finite-difference,
l.11435–11441, and lies in `Pd_k`, l.11209). For odd `L ≥ 3`, `0 < ε ≤ 1/200`, `0 ≤ α < 1` and
the block basis `b` there is a charge ceiling `ē₁ > 0` (fixed by `(L, ε, α, b)`) such that for
every charge `0 < q ≤ ē₁`, level `k`, side `M ≥ 9`, `K' ≥ 13`, `A' ∈ Dom_{k+1}` and
`𝒞' ∈ 𝔛_{k+1}` at the charge `L^{1/2} q`, the pair `ζ = (𝒜, 𝒞) = (H_{k+1}^ph A', 𝒞')_L`, every
box point `z` of radius `p₀ ≤ q^{-ε/4}` and every photon parameter vector `σ'` with `‖σ'_a‖ ≤ 1`,
the shifted pair `(𝒜 + Z(σ'; z), 𝒞)` lies in `R̃_k × 𝔛_k`. Proof: `ζ ∈ R̃_k^- × 𝔛_k`
(`connectionScale_mem_splitGaugeDomain_prod`), `|Z(σ'; z)|_* ≤ ½ q^{-ε/2}`
(`exists_isLocallyRegular_weakenedBasisFluctuation` at the radius `1`), `1 ≤ r₁`
(`contourRadii_le`) and `contourDomain_mem`. The ceiling gives `q ≤ 1`, `q^{1/4} + q^ε ≤ 1`,
`q^ε ≤ 1 - L^{-7/8+ε/2}`, `2 C q^{ε/4} ≤ 1` (the charge condition of l.11336–11337) and
`88 q^{1/4-6ε} ≤ 1`. -/
theorem exists_chargeCeiling_mem_connectionDomain_add_weakenedBasisFluctuation {L : ℕ}
    [NeZero L] (hL : Odd L) (hL3 : 3 ≤ L) {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200)
    (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ē₁ : ℝ, 0 < ē₁ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₁ →
      ∀ (M k K' : ℕ) [NeZero M] [NeZero K'], 9 ≤ M → 13 ≤ K' →
      ∀ A' : LatticeLink (Fin 3 → ZMod (M * K')) (Fin 3) → ℝ,
        A' ∈ chamberPhotonDomain L (k + 1) (M * K') (L * L ^ k) (by ring) M
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε α →
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ k)
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) →
      ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ = connectionScale L (L ^ k) (M * K') (chamberPhotonField L (k + 1) (M * K')
          (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') →
      ∀ p₀ : ℝ, p₀ ≤ q ^ (-ε / 4) →
      ∀ z ∈ Set.univ.pi fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕
          NoncentralFace (Fin 3) L (M * K') ↦ Set.Icc (-p₀) p₀,
      ∀ σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ, (∀ i, ‖σ' i‖ ≤ 1) →
        (ζ.1 + weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z σ', ζ.2) ∈
          connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
            (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
            (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) := by
  obtain ⟨C, γ, hC, hγ, hZ⟩ :=
    exists_isLocallyRegular_weakenedBasisFluctuation (ι := Fin 3) L hL hα0 hα1 bE
  have hLc : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < L))
      (by linarith))
  obtain ⟨ē, hē, H⟩ := exists_pos_forall_le_of_eventually_nhdsGT
    (((((eventually_mul_rpow_le 1 hLc hε).and
      (eventually_mul_rpow_le 2 one_pos (by norm_num : (0 : ℝ) < 1 / 4))).and
      (eventually_mul_rpow_le 2 one_pos hε)).and
      (eventually_mul_rpow_le (2 * C) one_pos (by linarith : (0 : ℝ) < ε / 4))).and
      (eventually_mul_rpow_le 88 one_pos (by linarith : (0 : ℝ) < 1 / 4 - 6 * ε)))
  refine ⟨min ē 1, lt_min hē one_pos, fun q hq hqē M k K' _ _ hM hK' A' hA' C' hC' ζ hζ p₀ hp₀
    z hz σ' hσ' ↦ ?_⟩
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := H q hq (hqē.trans (min_le_left _ _))
  have hq1 : q ≤ 1 := hqē.trans (min_le_right _ _)
  rw [one_mul] at h1
  -- `ζ ∈ R̃_k^- × 𝔛_k`
  have hLq : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  have hle : ∀ i : ℕ, connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i / 4 ≤
      connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε i := fun i ↦ by
    have := connectionThreshold_pos (ε := ε) hLq i
    linarith
  have hζ₁ : (chamberPhotonField L (k + 1) (M * K')
      (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) A', C') ∈
      connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3)
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 + 3 * ε)) :=
    ⟨splitGaugeDomain_mono (hle 1) (hle 2) (hle 3) (hle 1) (hle 2) (hle 3) hA', hC'⟩
  have hdom := connectionScale_mem_splitGaugeDomain_prod hL3 hK' hq (by linarith) hα0 h1 hζ₁
  -- `|Z(σ'; z)|_* ≤ ½ q^{-ε/2}` on the unit polydisc
  have hZr := hZ (L ^ k) (M * K') M (L * K') M K' k hL.pow (by ring)
    (le_trans hM (Nat.le_mul_of_pos_left M (pow_pos (NeZero.pos L) k)))
    (le_trans (by omega : 2 ≤ K') (Nat.le_mul_of_pos_left K' (NeZero.pos L))) rfl (by omega) 1
    le_rfl (by rw [Real.log_one, mul_zero]; exact mul_nonneg (by linarith) (Nat.cast_nonneg _))
    (by rw [Real.log_one, mul_zero]; exact mul_nonneg (by linarith) (by positivity))
    (e := q) (ε := ε) (p₀ := q ^ (-ε / 4)) hq (Real.rpow_nonneg hq.le _) le_rfl
    (by rw [one_pow, mul_one]; exact h4) z (fun c ↦ by
      have h := Set.mem_univ_pi.1 hz c
      exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩) σ' hσ'
  -- `1 ≤ r₁`
  obtain ⟨h88, -, h41, -⟩ := contourRadii_le (M := 1) hq hq1 hε.le hε' le_rfl
    (by rw [one_pow, mul_one]; exact h5)
  have hr : ‖(1 : ℂ)‖ ≤ contourRadius₁ q ε := by
    rw [norm_one]
    linarith
  have key := (contourDomain_mem (t := 1) hq hq1 hε.le (by linarith) hdom.1 hdom.2 hZr hr).1
  rw [one_smul] at key
  subst hζ
  exact key

end VertexDomain

end AbelianGauge
