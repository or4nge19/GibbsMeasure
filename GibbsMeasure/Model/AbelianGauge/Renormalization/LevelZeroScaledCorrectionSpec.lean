/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionMembership

/-!
# prop:rgnl-scaled-correction at `k = 0`: the restriction to `𝒞 = 0` and the conjuncts (1)–(5′)

QED3.tex 31a47c5, prop:rgnl-scaled-correction (l.12525–12544, proof l.12575–12585) at `k = 0`,
where the source's level-zero ball is `{(m, 0)}` (l.8688–8690: "At level zero the ball is
instead …"), so the incoming activity is `𝓔 = 0`. Its last assertion (l.12542–12543)
"Restriction to `𝒞 = 0` gives the one-connection correction formed from `(m, 𝓔|₀)`" is an identity;
at `k = 0` it is definitional in the carrier: the level-zero chain has no incoming activity
(`𝓔 = 𝓔|₀ = 0`) and reads the two connections only through the pair `(𝒜_L + A_χ, 𝒞_L)`, and the
one-connection correction formed from `(m, 0)` is the same chain at `𝒞 = 0`,
`𝒜 ↦ E_0^*(Y; 𝒜, 0)` (the carrier has no second level-zero object). What is proved here is the
conjunct (5′): this family lies in the one-connection spaces `K_1^ℂ`, `K_1` of l.8673–8678 with the
bound of the proposition — memberships and a bound, a corollary of (1)–(3) by l.8675–8678; no
identity is proved.

* `Extraction.restrictZeroFamily_restrictFamily`: the restriction to `𝒞 = 0` of the restriction of
  a pair family to a domain containing `dom₁ × {0}` is the restriction of `𝒜 ↦ F(𝒜, 0)` to `dom₁`.
* `restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem`,
  `exists_mem_chamberRealSingleActivitySpace_apply_zero`: `K_k^{x,ℂ} → K_k^ℂ` and `K_k^x → K_k`
  in the form `restrictFamily R̃_k (𝒜 ↦ F(𝒜, 0))`, with the norm bound.
* `exists_chargeCeiling_levelZeroScaledCorrection_zero_mem_chamberSingleActivitySpace`: **the
  restriction of `E_0^*` to `𝒞 = 0` lies in `K_1^ℂ` with `‖·‖_1 ≤ e^{1/4-6ε}`, and in `K_1` for real
  data**, below one charge ceiling.
* `exists_chargeCeiling_levelZeroScaledCorrection_spec`: **prop:rgnl-scaled-correction at `k = 0`**
  for the carrier's chain `levelZeroScaledCorrection` (not yet pinned to the printed `E_0^*`, which
  rests on the step's density identities; nonvanishing open) — (1) membership in `K_1^{x,ℂ}`,
  (2) the bound `e^{1/4-6ε}`, (3) the real subspace `K_1^x` for real `m` at the source's `Γ = γ₅`,
  (4) eq:rgnl-coupling-Lipschitz on `Ball_0^x(1)` and (5′) the `𝒞 = 0` memberships — under ONE
  charge ceiling.
* `levelZeroScaledCorrection_data` (the data at every volume `K'`),
  `odd_and_le_and_rpow_le_seven_pow_thirtySix` (`7^36` satisfies §RGNL's `L`-conditions l.11240
  and l.9485; it fails eq:constants-L, l.20882–20891),
  `exists_levelZeroScaledCorrection_mem_chamberRealActivitySpace_instance`: a compiled
  joint-satisfiability witness of the hypotheses of the real-subspace theorem, OUTSIDE the printed
  regime (volume and eq:constants-L; review RV87 F1, F2).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2 (the activity spaces).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

/-- **The restriction to `𝒞 = 0` of a restricted pair family** (home: `ChamberSingleActivitySpace`,
after `extendFamily_restrictZeroFamily`): if `dom₁ × {0} ⊆ dom`, then
`(F|_dom)|₀ = (𝒜 ↦ F(𝒜, 0))|_{dom₁}`. -/
theorem Extraction.restrictZeroFamily_restrictFamily {C D₁ D₂ G : Type*} [Zero D₂]
    {dom : Set (D₁ × D₂)} {dom₁ : Set D₁} (F : Finset C → D₁ × D₂ → ExteriorAlgebra ℂ (G → ℂ))
    (hdom : ∀ A ∈ dom₁, (A, (0 : D₂)) ∈ dom) :
    restrictZeroFamily dom dom₁ (restrictFamily dom F) =
      restrictFamily dom₁ fun X A ↦ F X (A, 0) :=
  funext fun X ↦ funext fun A ↦ by
    change extendFamily dom (restrictFamily dom F) X (A.1, 0) = F X (A.1, 0)
    exact extendFamily_apply_of_mem _ (hdom A.1 A.2)

section Single

variable {n M K : ℕ} [NeZero n] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **`K_k^{x,ℂ} → K_k^ℂ` for a restricted pair family, with the norm bound** ([RN1, §2.2], QED3.tex
31a47c5 l.8675–8678, in the form `restrictFamily R̃_k (𝒜 ↦ F(𝒜, 0))`): if the restriction of `F`
to `R̃_k × 𝔛_k` lies in `K_k^{x,ℂ}` and `F` has norm at most `c` there, then `𝒜 ↦ F(𝒜, 0)`
restricted to `R̃_k` lies in `K_k^ℂ` and has norm at most `c` (`restrictZeroFamily_mem_
chamberSingleActivitySpace`, `restrictZeroFamily_restrictFamily`; `(𝒜, 0) ∈ R̃_k × 𝔛_k` for
`e > 0`, `zero_mem_differenceDomain_chamber`; `activityNorm_comp_le_of_mapsTo`). -/
theorem restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem {e ε α κ R₀ c : ℝ}
    (he : 0 < e)
    {F : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hF : restrictFamily (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) F ∈
      chamberActivitySpace n (M * K) M K e ε α κ R₀)
    (hfin : activityNorm (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K)
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) F ≤ ENNReal.ofReal c) :
    restrictFamily (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (fun X A ↦ F X (A, 0)) ∈
      chamberSingleActivitySpace n (M * K) M K e ε α κ R₀ ∧
    activityNorm (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K) Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (fun X A ↦ F X (A, 0))) ≤
      ENNReal.ofReal c := by
  have hdom : ∀ A ∈ gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3),
      (A, (0 : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ)) ∈
        connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε)) := fun A hA ↦ ⟨hA, zero_mem_differenceDomain_chamber he⟩
  have h := (restrictZeroFamily_mem_chamberSingleActivitySpace he hF).1
  rw [restrictZeroFamily_restrictFamily F hdom] at h
  exact ⟨h, (activityNorm_restrictFamily _).trans_le
    ((activityNorm_comp_le_of_mapsTo (f := fun A ↦ (A, 0)) hdom F).trans hfin)⟩

/-- **`K_k^x → K_k` for a restricted pair family** ([RN1, §2.2], QED3.tex 31a47c5 l.8675–8678):
if `E ∈ K_k^x` is the restriction of `F` to `R̃_k × 𝔛_k`, then `𝒜 ↦ F(𝒜, 0)` restricted to `R̃_k`
is the family of an element of `K_k` (`restrictZeroFamily_mem_chamberRealSingleActivitySpace`,
`restrictZeroFamily_restrictFamily`). -/
theorem exists_mem_chamberRealSingleActivitySpace_apply_zero {e ε α κ R₀ : ℝ} (he : 0 < e)
    {F : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {E : holomorphicActivitySpace
        (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1)}
    (hE : E ∈ chamberRealActivitySpace n (M * K) M K e ε α κ R₀)
    (hE1 : E.1 = restrictFamily (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
      (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) F) :
    ∃ E' ∈ chamberRealSingleActivitySpace n (M * K) M K e ε α κ R₀,
      E'.1 = restrictFamily (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
        (fun X A ↦ F X (A, 0)) := by
  have hdom : ∀ A ∈ gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3),
      (A, (0 : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ)) ∈
        connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε)) := fun A hA ↦ ⟨hA, zero_mem_differenceDomain_chamber he⟩
  refine ⟨_, restrictZeroFamily_mem_chamberRealSingleActivitySpace he hE, ?_⟩
  change restrictZeroFamily _ _ E.1 = _
  rw [hE1]
  exact restrictZeroFamily_restrictFamily F hdom

end Single

section LevelZeroZero

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **The conjunct (5′) of [NL1, prop:rgnl-scaled-correction] at `k = 0`**: memberships and a
bound, a corollary of (1)–(3) by l.8675–8678; it proves no identity — the printed identity of the
last assertion (QED3.tex 31a47c5 l.12542–12543: "Restriction
to `𝒞 = 0` gives the one-connection correction formed from `(m, 𝓔|₀)`") is definitional in the
carrier at `k = 0` (module docstring). Printed context: the bound of
l.12529–12530 and "for real data its value belongs to `K_{k+1}`", l.12532, in the one-connection
spaces of l.8673–8678 at level `1`; at `k = 0`, `𝓔 = 𝓔|₀ = 0` and the one-connection correction
formed from `(m, 0)` is the level-zero chain at `𝒞 = 0`: proof l.12619–12625, "Fermions use
`A + 𝒞`, while photons and measures do not use `𝒞`. Thus setting `𝒞 = 0` gives exactly the finite
expressions, connected series and scaled correction for the activity `𝓔|₀`"). With the
quantifiers and fixed data of
`exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace`, there is
ONE ceiling `ē > 0` such that for every `0 < e ≤ ē` and all data the family `𝒜 ↦ E_0^*(Y; 𝒜, 0)`
restricted to the level-`1` gauge domain `R̃_1` (radius `L M`, charge `L^{1/2} e`) lies in `K_1^ℂ`
(`chamberSingleActivitySpace (L L^0) (M K') M K' (L^{1/2} e) ε θ κ (L M)`) with norm
`≤ e^{1/4-6ε}`, and at `Γ = γ₅` and real `m'` it is the family of an element of `K_1`
(`chamberRealSingleActivitySpace`). Proof: the membership theorem, clause (c) of
`exists_chargeCeiling_levelZeroFiniteBounds` and
`exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace`, read at `(𝒜, 0)`
(`restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem`,
`exists_mem_chamberRealSingleActivitySpace_apply_zero`). -/
theorem exists_chargeCeiling_levelZeroScaledCorrection_zero_mem_chamberSingleActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i)
    (hw6 : w (Fin.last 3) = 6) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → 13 ≤ K' → Odd K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma w ρ
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (A, 0)) ∈
          chamberSingleActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ
            ((L : ℝ) * M) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma w ρ
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (A, 0))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) ∧
        (Γ = chamberGammaFive → starRingEnd ℂ m' = m' →
          ∃ E ∈ chamberRealSingleActivitySpace (L * L ^ 0) (M * K') M K'
              ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ ((L : ℝ) * M),
            E.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
            (fun Y A ↦ levelZeroScaledCorrection chamberGamma w ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (A, 0))) := by
  filter_upwards [
    exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace w ρ hρ
      hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 hb,
    exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace w ρ hρ hρ1 hw0
      hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 hb,
    exists_chargeCeiling_levelZeroFiniteBounds w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 b]
    with M hK hR hF
  intro _ ε p hε hε'
  obtain ⟨ē₁, hē₁, H₁⟩ := hK ε p hε hε'
  obtain ⟨ē₂, hē₂, H₂⟩ := hR ε p hε hε'
  obtain ⟨ē₃, hē₃, H₃⟩ := hF ε p hε hε'
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃), fun e he he' Γ hΓ hΓΓ hanti K' _ m hm
    hK' hK'o α hα αχ hχ m' hm' _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳c h𝒴c hΛc h𝒳'c _ wl _ _ hwl ↦ ?_⟩
  have he₁ : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
  have h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := (h𝒳c X).1 hX
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨⟨x, Finset.mem_coe.1 hx⟩, hc⟩
  have h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected := fun Y hY ↦ (h𝒴c Y).1 hY
  have h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳'c X).1 hX
  have hmem := H₁ e he (he'.trans (min_le_left _ _)) Γ hΓ hΓΓ hanti K' m hm hK' hK'o α hα αχ hχ
    m' hm' h𝒳c h𝒴c hΛc h𝒳'c wl hwl
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  have hfin := (H₃ e he (he'.trans ((min_le_right _ _).trans (min_le_right _ _)))).2.2.2 Γ hΓ
    hΓΓ hanti K' m hm hK' α hα αχ m' hm' 𝒳 h𝒳 wl hwl h𝒴 hΛc h𝒳' lblk hlblk rfl
  have hsingle := restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem he₁ hmem hfin
  refine ⟨hsingle.1, hsingle.2, fun hΓ5 hreal ↦ ?_⟩
  subst hΓ5
  have key := H₂ e he (he'.trans ((min_le_right _ _).trans (min_le_left _ _))) K' m hm hK' hK'o α
    hα αχ hχ m' hm' hreal h𝒳c h𝒴c hΛc h𝒳'c wl hwl
  exact key.elim fun E hE ↦ exists_mem_chamberRealSingleActivitySpace_apply_zero he₁ hE.1 hE.2.1

/-- **[NL1, prop:rgnl-scaled-correction] at `k = 0`, conjuncts (1)–(4) and (5′) under ONE charge
ceiling, for the carrier's chain `levelZeroScaledCorrection`** (QED3.tex 31a47c5 l.12525–12544,
proof l.12546–12626; at `k = 0` the source's ball is `Ball_0^x(c) = {(m, 0) : |m| ≤ c w_0^m}`,
l.8688–8690, so `(m, 0) ∈ Ball_0^x(r)` is `‖m'‖ ≤ r e^{3/4-8ε}`; the chain is not yet pinned to the
printed `E_0^*`, nonvanishing open; review RV87): with the quantifiers and fixed data of
`exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace`, there is
ONE ceiling `ē > 0` such that for every `0 < e ≤ ē` and all data (`‖m'‖ ≤ 8 e^{3/4-8ε}`):
(1) `E_0^*(m', 0)` restricted to the level-`1` connection domain lies in `K_1^{x,ℂ}`
(l.12526–12528); (2) `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` (l.12529–12530); (3) at the source's `Γ = γ₅`
(`D_A^* = γ₅ D_A γ₅`, l.6477–6480; not a restriction) and real data `m̄' = m'` it is the family of
an element of `K_1^x` (l.12532); (4) for two masses of
`Ball_0^x(1)`, `‖E_0^*(m₁) - E_0^*(m₂)‖_1^x ≤ e^{1/4-6ε} |m₁ - m₂| / w_0^m`, "the second quotient
is absent at `k = 0`" (eq:rgnl-coupling-Lipschitz, l.12533–12541); (5′) `𝒜 ↦ E_0^*(·; 𝒜, 0)`
lies in `K_1^ℂ` with the same bound, and in `K_1` for real data — memberships and a bound, a
corollary of (1)–(3) by l.8675–8678; the printed identity l.12542–12543 is definitional in the
carrier (module docstring). The components:
`exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace`,
clause (c) of `exists_chargeCeiling_levelZeroFiniteBounds`,
`exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace`,
`exists_chargeCeiling_levelZeroScaledCorrection_lipschitz`,
`exists_chargeCeiling_levelZeroScaledCorrection_zero_mem_chamberSingleActivitySpace`; the ceiling
is the least of theirs. Readings and generalisations: Divergences NLM1-8.1-M' (RV84 §3). -/
theorem exists_chargeCeiling_levelZeroScaledCorrection_spec
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i)
    (hw6 : w (Fin.last 3) = 6) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → 13 ≤ K' → Odd K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        -- (1) `E_0^* ∈ K_1^{x,ℂ}` (l.12526–12528)
        restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
            αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ∈
          chamberActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ
            ((L : ℝ) * M) ∧
        -- (2) `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` (l.12529–12530)
        activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
            αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) ∧
        -- (3) for real data, `E_0^* ∈ K_1^x` (l.12532)
        (Γ = chamberGammaFive → starRingEnd ℂ m' = m' →
          ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε
              θ κ ((L : ℝ) * M),
            E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M
                ((L : ℝ) * M) θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
                (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
                (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
              (levelZeroScaledCorrection chamberGamma w ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳')) ∧
        -- (4) eq:rgnl-coupling-Lipschitz on `Ball_0^x(1)` (l.12533–12541)
        (∀ m₂ : ℂ, ‖m'‖ ≤ e ^ (3 / 4 - 8 * ε) → ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' -
              levelZeroScaledCorrection chamberGamma w ρ
                (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
                (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
                (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e
                α αχ m₂ 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ≤
            ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m' - m₂‖ / e ^ (3 / 4 - 8 * ε)))) ∧
        -- (5) the restriction to `𝒞 = 0` (l.12542–12543)
        restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma w ρ
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (A, 0)) ∈
          chamberSingleActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ
            ((L : ℝ) * M) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
          (restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (fun Y A ↦ levelZeroScaledCorrection chamberGamma w ρ
            (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (A, 0))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) ∧
        (Γ = chamberGammaFive → starRingEnd ℂ m' = m' →
          ∃ E ∈ chamberRealSingleActivitySpace (L * L ^ 0) (M * K') M K'
              ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ ((L : ℝ) * M),
            E.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
            (fun Y A ↦ levelZeroScaledCorrection chamberGamma w ρ
              (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳' Y (A, 0))) := by
  filter_upwards [
    exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace w ρ hρ
      hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 hb,
    exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace w ρ hρ hρ1 hw0
      hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 hb,
    exists_chargeCeiling_levelZeroFiniteBounds w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 b,
    exists_chargeCeiling_levelZeroScaledCorrection_lipschitz w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ
      hbL hθ0 hθ1 b,
    exists_chargeCeiling_levelZeroScaledCorrection_zero_mem_chamberSingleActivitySpace w ρ hρ hρ1
      hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 hb]
    with M hK hR hF hLip hZ
  intro _ ε p hε hε'
  obtain ⟨ē₁, hē₁, H₁⟩ := hK ε p hε hε'
  obtain ⟨ē₂, hē₂, H₂⟩ := hR ε p hε hε'
  obtain ⟨ē₃, hē₃, H₃⟩ := hF ε p hε hε'
  obtain ⟨ē₄, hē₄, H₄⟩ := hLip ε p hε hε'
  obtain ⟨ē₅, hē₅, H₅⟩ := hZ ε p hε hε'
  refine ⟨min (min ē₁ ē₂) (min ē₃ (min ē₄ ē₅)), lt_min (lt_min hē₁ hē₂)
    (lt_min hē₃ (lt_min hē₄ hē₅)), fun e he he' Γ hΓ hΓΓ hanti K' _ m hm hK' hK'o α hα αχ hχ m'
    hm' _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳c h𝒴c hΛc h𝒳'c _ wl _ _ hwl ↦ ?_⟩
  have he₁ : e ≤ ē₁ := he'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have he₂ : e ≤ ē₂ := he'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have he₃ : e ≤ ē₃ := he'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have he₄ : e ≤ ē₄ :=
    he'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have he₅ : e ≤ ē₅ :=
    he'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := (h𝒳c X).1 hX
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨⟨x, Finset.mem_coe.1 hx⟩, hc⟩
  have h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected := fun Y hY ↦ (h𝒴c Y).1 hY
  have h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳'c X).1 hX
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  have hZ₀ := H₅ e he he₅ Γ hΓ hΓΓ hanti K' m hm hK' hK'o α hα αχ hχ m' hm' h𝒳c h𝒴c hΛc h𝒳'c wl
    hwl
  refine ⟨H₁ e he he₁ Γ hΓ hΓΓ hanti K' m hm hK' hK'o α hα αχ hχ m' hm' h𝒳c h𝒴c hΛc h𝒳'c wl hwl,
    (H₃ e he he₃).2.2.2 Γ hΓ hΓΓ hanti K' m hm hK' α hα αχ m' hm' 𝒳 h𝒳 wl hwl h𝒴 hΛc h𝒳' lblk
      hlblk rfl,
    fun hΓ5 hreal ↦ ?_, fun m₂ hm₁ hm₂ ↦ ?_, hZ₀.1, hZ₀.2.1, hZ₀.2.2⟩
  · subst hΓ5
    exact (H₂ e he he₂ K' m hm hK' hK'o α hα αχ hχ m' hm' hreal h𝒳c h𝒴c hΛc h𝒳'c wl hwl).elim
      fun E hE ↦ ⟨E, hE.1, hE.2.1⟩
  · exact H₄ e he he₄ Γ hΓ hΓΓ hanti K' m hm hK' α hα αχ m' m₂ hm₁ hm₂ 𝒳 h𝒳 wl hwl h𝒴 hΛc h𝒳'
      lblk hlblk rfl

end LevelZeroZero

section Instance

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **The data of the level-zero step at every volume `K'`** (RV84 F1 (b); the `K'`-generic form of
the order, family and weight clauses of `levelZeroChargeCeiling_data`, whose types fix `K' = 13`):
for every `L`, `M`, `K'` and charge `0 < e < 1`, the three generator types carry linear orders,
the wall-connected polymers of `(ℤ/L K')³` form a finset, the box radius `(-log e)^p` is positive
and the weights `h_0/4` and `(√48, h_0/4)` are positive. These are the instance and family
binders of `exists_chargeCeiling_levelZeroScaledCorrection_spec` and of
`exists_levelZeroScaledCorrection_mem_chamberRealActivitySpace_instance`. -/
theorem levelZeroScaledCorrection_data (L M K' : ℕ) [NeZero L] [NeZero M] [NeZero K'] {e : ℝ}
    (ε p : ℝ) (he : 0 < e) (he1 : e < 1) :
    Nonempty (LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))) ∧
    Nonempty (LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))) ∧
    Nonempty (LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))) ∧
    (∃ 𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))), ∀ X, X ∈ 𝒳 ↔
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L * K')))).Connected)
      ∧
    0 < (-Real.log e) ^ p ∧
    (∀ j : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1) ∧
    (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
      (fun j : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex j).1)
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) := by
  classical
  have hlog : 0 < -Real.log e := neg_pos.2 (Real.log_neg he he1)
  have hw₁ : 0 < e ^ (-1 / 4 : ℝ) / 4 := by have := Real.rpow_pos_of_pos he (-1 / 4 : ℝ); positivity
  have hw₂ : 0 < e ^ (-1 / 4 + ε) / 4 := by have := Real.rpow_pos_of_pos he (-1 / 4 + ε); positivity
  refine ⟨(exists_wellFoundedLT _).nonempty, (exists_wellFoundedLT _).nonempty,
    (exists_wellFoundedLT _).nonempty, ⟨univ.filter fun X : Finset (Fin 3 → ZMod (L * K')) ↦
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L * K')))).Connected,
      fun X ↦ by simp⟩, Real.rpow_pos_of_pos hlog p, fun j ↦ activityLegWeight_pos hw₁ hw₂ _,
    fun g ↦ ?_⟩
  match ofLex g with
  | Sum.inl _ => exact Real.sqrt_pos.2 (by norm_num)
  | Sum.inr j => exact activityLegWeight_pos hw₁ hw₂ _

/-- **`7^36` satisfies §RGNL's `L`-conditions l.11240 and l.9485** (RV84 F1 (a), label of RV87;
QED3.tex 31a47c5 l.11240 "`L ≥ 4^8`", l.9485 "`L^{1/8-3ε̄/2} ≥ 2400`" at `ε̄ = 1/200`): `7^36` is
odd, `4^8 ≤ 7^36` and `(7^36)^{47/400} = 7^{4.23} ≥ 7^4 = 2401`. It does NOT satisfy
eq:constants-L (l.20882–20891: `c_fl L^{-3/8+6ε̄} ≤ 1/16` fails), so it is not a block factor of
the printed regime (RV87 F2). -/
theorem odd_and_le_and_rpow_le_seven_pow_thirtySix :
    Odd (7 ^ 36 : ℕ) ∧ 4 ^ 8 ≤ (7 ^ 36 : ℕ) ∧
      (2400 : ℝ) ≤ ((7 ^ 36 : ℕ) : ℝ) ^ (1 / 8 - 3 / 2 * (1 / 200) : ℝ) := by
  refine ⟨Odd.pow ⟨3, by norm_num⟩, by norm_num, ?_⟩
  have h4 : (2400 : ℝ) ≤ (7 : ℝ) ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  calc (2400 : ℝ) ≤ (7 : ℝ) ^ (4 : ℝ) := h4
    _ ≤ (7 : ℝ) ^ ((36 : ℝ) * (1 / 8 - 3 / 2 * (1 / 200))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = ((7 : ℝ) ^ (36 : ℝ)) ^ (1 / 8 - 3 / 2 * (1 / 200) : ℝ) := Real.rpow_mul (by norm_num) _ _
    _ = ((7 ^ 36 : ℕ) : ℝ) ^ (1 / 8 - 3 / 2 * (1 / 200) : ℝ) := by
        congr 1
        rw [show (36 : ℝ) = ((36 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num

open Classical in
/-- **A compiled joint-satisfiability witness of the hypotheses of the real-subspace theorem,
OUTSIDE the printed regime** (label of review RV87: volume and eq:constants-L; assertions (1)–(3)
at real data only; one unexposed charge): `exists_chargeCeiling_levelZeroScaledCorrection_mem_
chamberRealActivitySpace` with every hypothesis discharged together. It is outside the printed
regime: the standing hypothesis `ℓ ≥ M r_0` (l.11203–11205, `r_k ≥ v_k²`, l.8441–8442) forces
`L K' > 13 L²` (RV87 F1), and `7^36` fails eq:constants-L (RV87 F2); the closed instance of the
spec at a printed block factor is `exists_levelZeroScaledCorrection_spec_instance`. Data: `L = 7^36`
(odd, `L ≥ 4^8`, `L^{1/8-3ε̄/2} ≥ 2400`: `odd_and_le_and_rpow_le_seven_pow_thirtySix`), MBM1's
reflection eigenbasis (`exists_isReflectionEigenbasis`), a power `M = L^j`, `j ≥ 2`, of the
eventual set, `ε = 1/200`, `p₀ = 9` (l.20933), a charge `0 < e < 1` (the statement exposes only
`e < 1`; the proof takes `e = min ē (1/2)`), the volume `K' = 13 L`
(`ℓ/L` admissible, `K' = L K''`, `K'' = 13`, l.9479–9480), `κ = 9κ₀ + 7`, one Hölder exponent
`θ = α = 399/400` in `(1 - ε, 1)` (l.9484), `μ = 1/L`, `b_L = 1/L`, `ρ = 1/2`, the standard
weights `w = (6, 6√2, 6√2, 6)` (eq:reg-standard-weights, l.732–735), `Γ = γ₅`, the
antiperiodic `α_χ = π/e`, the real mass `m' = w_0^m = e^{3/4-8ε}` (`Ball_0^x(1)`), all
wall-connected polymers in the four families, the weights `h_0/4`, and every choice of generator
orders (they exist: `levelZeroScaledCorrection_data`), the restriction of `E_0^*` to the level-`1`
connection domain is the family of an element of `K_1^x` of norm at most `e^{1/4-6ε}`. -/
theorem exists_levelZeroScaledCorrection_mem_chamberRealActivitySpace_instance (L : ℕ) [NeZero L]
    (hL : L = 7 ^ 36) :
    (Odd L ∧ 4 ^ 8 ≤ L ∧ (2400 : ℝ) ≤ (L : ℝ) ^ (1 / 8 - 3 / 2 * (1 / 200) : ℝ)) ∧
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) L))) ℝ
      (blockAxialKernel (Fin 3) L), IsReflectionEigenbasis b ∧
    ∃ M : ℕ, ∃ _ : NeZero M, (∃ j, 2 ≤ j ∧ M = L ^ j) ∧ ∃ e : ℝ, 0 < e ∧ e < 1 ∧
    ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * (13 * L)))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ActivityLeg (L * L ^ 0 * (M * (13 * L))) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
      [LinearOrder (ChamberSite (L ^ 0 * (L * (M * (13 * L)))) × (Fin 2 ⊕ Fin 2))]
      [Fact (0 < (-Real.log e) ^ (9 : ℝ))]
      [Fact (∀ j : ActivityLeg (L ^ 0 * (L * (M * (13 * L)))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2, 0 < activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + 1 / 200 : ℝ) / 4)
          (ofLex j).1)]
      [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48)
        (fun j : ActivityLeg (L ^ 0 * (L * (M * (13 * L)))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2 ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + 1 / 200 : ℝ) / 4)
            (ofLex j).1)
        (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * (13 * L)))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
    ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * (13 * L)) M (13 * L)
        ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200) (399 / 400) (9 * decay₀ + 7) ((L : ℝ) * M),
      E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * (13 * L)) M
          ((L : ℝ) * M) (399 / 400) (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200) 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200) 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) (1 / 200) 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * (1 / 200) : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * (1 / 200) : ℝ)))
        (levelZeroScaledCorrection chamberGamma ![6, 6 * √2, 6 * √2, 6] (1 / 2)
          (ZMod.torusCast (L ^ 0 * (L * (M * (13 * L)))))
          (fun x ↦ torusCoarse L (M * (13 * L)) (torusCoarse (L ^ 0) (L * (M * (13 * L))) x)) L
          (1 / (L : ℝ)) chamberGammaFive (1 / (L : ℝ))
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * (13 * L))))) L 1 ZMod.torusLift) e
          (399 / 400) (fun _ ↦ Real.pi / e) ((e ^ (3 / 4 - 8 * (1 / 200) : ℝ) : ℝ) : ℂ)
          (univ.filter fun X : Finset (Fin 3 → ZMod (L * (13 * L))) ↦
            ((cubeWallGraph (Fin 3) (ZMod (L * (13 * L)))).induce
              (X : Set (Fin 3 → ZMod (L * (13 * L))))).Connected) b ((-Real.log e) ^ (9 : ℝ))
          (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + 1 / 200 : ℝ) / 4)
            (ofLex g).1)
          (univ.filter fun X : Finset (Fin 3 → ZMod (L * (13 * L))) ↦
            ((cubeWallGraph (Fin 3) (ZMod (L * (13 * L)))).induce
              (X : Set (Fin 3 → ZMod (L * (13 * L))))).Connected)
          (univ.filter fun X : Finset (Fin 3 → ZMod (L * (13 * L))) ↦
            ((cubeWallGraph (Fin 3) (ZMod (L * (13 * L)))).induce
              (X : Set (Fin 3 → ZMod (L * (13 * L))))).Connected)
          (univ.filter fun X : Finset (Fin 3 → ZMod (L * (13 * L))) ↦
            ((cubeWallGraph (Fin 3) (ZMod (L * (13 * L)))).induce
              (X : Set (Fin 3 → ZMod (L * (13 * L))))).Connected)) ∧
      activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * (13 * L))) (L * L ^ 0 * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + 1 / 200 : ℝ)) (ofLex g).1) (9 * decay₀ + 7)
          (size (13 * L)) Set.univ E.1 ≤ ENNReal.ofReal (e ^ (1 / 4 - 6 * (1 / 200) : ℝ)) := by
  obtain ⟨h1, h2, h3⟩ := odd_and_le_and_rpow_le_seven_pow_thirtySix
  rw [← hL] at h1 h2 h3
  obtain ⟨b, hb⟩ := exists_isReflectionEigenbasis (ι := Fin 3) h1
  have hL5 : 5 ≤ L := le_trans (by norm_num) h2
  have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast hL5
  have hd₀ : 0 ≤ decay₀ := decay₀_nonneg
  have hLκ : 9 * decay₀ + 7 ≤ L * ((9 * decay₀ + 7) - 6 * decay₀ - 4) - 1 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ L - 5) (by linarith : (0 : ℝ) ≤ 3 * decay₀ + 3)]
  have hw0 : ∀ i, 0 < (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i := by
    intro i
    fin_cases i <;> simp
  have H := exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace
    ![6, 6 * √2, 6 * √2, 6] (1 / 2) (by norm_num) (by norm_num) hw0 rfl
    (by linarith : 7 * decay₀ + 7 ≤ 9 * decay₀ + 7) L h1 hL5 hLκ (bL := 1 / (L : ℝ))
    (by positivity) (θ := 399 / 400) (by norm_num) (by norm_num) hb
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  obtain ⟨M, hPM, j, hj2, hMj⟩ := (H.and hpow).exists
  have hM : NeZero M := ⟨by rw [hMj]; exact pow_ne_zero _ (NeZero.ne L)⟩
  obtain ⟨ē, hē, Hē⟩ := hPM (1 / 200) 9 (by norm_num) (by norm_num)
  have he : 0 < min ē (1 / 2) := lt_min hē (by norm_num)
  have hx : 0 < min ē (1 / 2) ^ (3 / 4 - 8 * (1 / 200) : ℝ) := Real.rpow_pos_of_pos he _
  refine ⟨⟨h1, h2, h3⟩, b, hb, M, hM, ⟨j, hj2, hMj⟩, min ē (1 / 2), he,
    (min_le_right _ _).trans_lt (by norm_num), ?_⟩
  intro _ _ _ _ _ _
  have h13 : Odd 13 := ⟨6, by norm_num⟩
  have hχ : ∀ ν : Fin 3, Complex.exp (Complex.I * (min ē (1 / 2) : ℝ) *
      ((fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / min ē (1 / 2))
        (Set.powersetCard.ofSingleton ν) : ℝ)) = -1 := fun ν ↦ by
    have hq' : ((min ē (1 / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 he.ne'
    have h : Complex.I * ((min ē (1 / 2) : ℝ) : ℂ) * ((Real.pi / min ē (1 / 2) : ℝ) : ℂ) =
        Real.pi * Complex.I := by
      push_cast
      field_simp
    beta_reduce
    rw [h, Complex.exp_pi_mul_I]
  exact Hē (min ē (1 / 2)) he (min_le_left _ _) (13 * L) (1 / (L : ℝ)) (by positivity)
    (Nat.le_mul_of_pos_right 13 (NeZero.pos L)) (h13.mul h1) (399 / 400)
    (by norm_num) (fun _ ↦ Real.pi / min ē (1 / 2)) hχ
    ((min ē (1 / 2) ^ (3 / 4 - 8 * (1 / 200) : ℝ) : ℝ) : ℂ)
    (by rw [Complex.norm_real, Real.norm_of_nonneg hx.le]; linarith) (Complex.conj_ofReal _)
    (fun X ↦ by simp) (fun X ↦ by simp) (fun X ↦ by simp) (fun X ↦ by simp)
    (fun g ↦ activityLegWeight (min ē (1 / 2) ^ (-1 / 4 : ℝ) / 4)
      (min ē (1 / 2) ^ (-1 / 4 + 1 / 200 : ℝ) / 4) (ofLex g).1) fun g ↦ rfl

end Instance

end AbelianGauge
