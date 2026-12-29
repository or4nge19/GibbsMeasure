/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberPairStepMembership

/-!
# The printed step map at a restriction: `Φ_k(m, 𝓔|₀) ∈ K_{k+1}` without the one-connection reading

Weaker than the print: ONE decay rate `κ_d` and the existential frame of
`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace`; the statement is about the
one-connection map at a RESTRICTION `E = 𝓔|₀` of a real pair activity `𝓔 ∈ K_k^x`, not at every
`E ∈ K_k` (for a general `E` the contraction part stays the one-connection reading of the pair
proof of prop:rg-activity-contraction, l.10041–10203).

The proof of thm:rgfl-terminal-zero-pair identifies the fixed point with "the restriction of the
full trajectory: inductively, the identified mass admits the next full step, whose restriction is
the prescribed activity" (QED3.tex 31a47c5 l.13700–13705). Its one-step core is: the restriction
to `𝒞 = 0` of `𝓔⁺` is `Φ_k(m, 𝓔|₀)` (l.12542–12543, l.12691–12692, l.12870–12876), and it lies
in `K_{k+1}` with the norm of `𝓔⁺` (restriction "has norm at most one", l.8673–8678).

* `pairStepSum_apply_zero_eq_chamberSingleStepActivity`: the three-part sum of eq:rgnl-full-step
  (l.12651–12653) at the chamber data, read at `(𝒜', 0)`, is `chamberSingleStepActivity` of
  `𝓔|₀` at `𝒜'`, for every pair family on a product domain (no estimate);
* `exists_chargeCeiling_chamberSingleStepActivity_restrictZero_mem`:
  for real `𝓔 ∈ K_k^x` and real `m` in `Ball_k(4)`, `Φ_k(m, 𝓔|₀)` restricted to `R̃_{k+1}` is the
  family of a member of `K_{k+1}` (real) of norm at most
  `c_fl L^{-1/4+2ε} ‖𝓔‖_k^x + (L^{1/2} q)^{1/4-2ε} + q^{1/4-6ε}`. The contraction part comes
  from the printed PAIR contraction (through the pair statement of `ChamberPairStepMembership`).

## References

* QED3.tex (31a47c5): §RG prop:rg-activity-contraction, the restriction l.8673–8678; §RGNL
  thm:rgnl-current-step; §RGFL thm:rgfl-terminal-zero-pair, eq:rgfl-activity-recursion.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer OddCover SimpleGraph

section Restriction

/-- **The three-part sum of the step at `𝒞 = 0` is the printed one-connection map at the
restriction** (QED3.tex 31a47c5 eq:rgnl-full-step l.12651–12653 read at `𝒞 = 0`, l.12542–12543,
l.12691–12692, l.13533–13535): at the data of `chamberSingleStepActivity`, for every pair family
`𝓔` on a product domain (`(𝒜, 0) ∈ dom → 𝒜 ∈ dom₁`), the contraction of `𝓔`, plus the reblocked
determinant shift, plus `chamberScaledCorrection` of `𝓔`, read at `(𝒜', 0)`, is
`chamberSingleStepActivity` of `𝓔|₀ = restrictZeroFamily dom dom₁ 𝓔` at `𝒜'`. An identity of the
carrier's maps (`stepActivity_apply_zero_eq_chamberSingleStepActivity`,
`stepActivity_eq_chamberContraction`, `chamberScaledCorrection_eq_reblockFamily`). -/
theorem pairStepSum_apply_zero_eq_chamberSingleStepActivity (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ)
    [NeZero M] (k K' : ℕ) [NeZero K'] (m₀ q ε : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (p₀ : ℝ) [Fact (0 < p₀)]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
      (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
      (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
      (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
      (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    [hd : DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false]
    (m : ℝ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    {dom₁ : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    (hdom : ∀ A,
      (A, (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ∈ dom →
        A ∈ dom₁)
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (Y : Finset (Fin 3 → ZMod K'))
    (A : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) :
    chamberContraction (rfl : M * K' = M * K') q α (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
        (polymerLiftSign (L ^ k * M) (L * K')) (connectedPolymers (L * K'))
        (extendFamily dom 𝓔) Y (A, 0) +
      reblockFamily (connectedPolymers (L * K')) (fun X ↦ X.image (torusCoarse L K'))
        (chamberLegScaling (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
          (show L ^ k * M ≤ L * L ^ k * M by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
        (connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ
            (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
          (determinantShift (chamberDeterminantTerm ρ L M K' k m₀ q αχ) X ζ)) Y (A, 0) +
      chamberScaledCorrection ![6, 6 * √2, 6 * √2, 6] ρ L α bE M k K' m₀ q αχ
        (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L * K')) p₀ 1
        (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
        (connectedPolymers (L * K')) (connectedPolymers (L * K'))
        (connectedPolymers (L * K')) (m : ℂ) 𝓔 Y (A, 0) =
    chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m (restrictZeroFamily dom dom₁ 𝓔) Y
      A := by
  rw [← stepActivity_apply_zero_eq_chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m hdom
    𝓔 Y A]
  obtain rfl : hd = fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset :=
    Subsingleton.elim _ _
  rw [stepActivity_eq_chamberContraction, reblockFamily_algebraMap,
    chamberScaledCorrection_eq_reblockFamily]

/-- Weaker than the print: ONE rate `κ_d` and the existential frame of
`exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace`; the map is taken at a
RESTRICTION `𝓔|₀` of a real pair activity `𝓔 ∈ K_k^x`, not at every `E ∈ K_k`.

**`Φ_k(m, 𝓔|₀) ∈ K_{k+1}` with the norm bound of `𝓔⁺`** (QED3.tex 31a47c5 l.13700–13705, one
step: "the identified mass admits the next full step, whose restriction is the prescribed
activity"; l.12870–12876, l.8673–8678, eq:rgnl-activity-step-bound l.12719–12720): with the
quantifiers and data of the pair statement and the generator orders of
`chamberSingleStepActivity`, for every real `𝓔 ∈ K_k^{x,ℂ}` with `‖𝓔‖_k^x ≤ 4 q^{1/4-7ε}` and real
`|m| ≤ 4 q^{3/4-8ε}`, the printed one-connection map at `𝓔|₀` (`restrictZeroFamily` from
`R̃_k × 𝔛_k` to `R̃_k`), restricted to `R̃_{k+1}`, is the family of a member of the real `K_{k+1}`
of norm at most `c_fl L^{-1/4+2ε} ‖𝓔‖_k^x + (L^{1/2} q)^{1/4-2ε} + q^{1/4-6ε}`. Its contraction
part is the printed pair contraction: no statement read at one connection is used. -/
theorem exists_chargeCeiling_chamberSingleStepActivity_restrictZero_mem
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE) :
    ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧ (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M], ∃ ē : ℝ, 0 < ē ∧ ∀ q : ℝ, 0 < q → q ≤ ē →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a' * Real.exp (27 * (κd + 2)) ≤ CF →
      8 * (sizeConst * count₀) * (L : ℝ) ^ 3 * determinantCalibConst CF CPph γw M * (M : ℝ) ^ 3 *
        q ^ (2 * ε) ≤ 1 →
      ∀ {k K' : ℕ} [NeZero K'] (m₀ : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (p₀ : ℝ)
        [Fact (0 < p₀)]
        [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))]
        [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
        [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
        [Fact (∀ j, 0 < legWeight (N := L ^ k * (L * (M * K'))) (sc := L ^ k * M)
          (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4) j)]
        [Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight (N := L ^ k * (L * (M * K')))
          (sc := L ^ k * M) (s := Fin 2 ⊕ Fin 2) (B₁ := Fin 3 → ZMod (L * (M * K')))
          (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * q ^ (-1 / 4 : ℝ) / 4)
          (q ^ (-1 / 4 : ℝ) / 4) (q ^ (-1 / 4 + ε) / 4))
          (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
        [DecidablePred fun S : Finset (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false],
      1 ≤ k → Odd K' → 13 * L ≤ K' → (M : ℝ) * (-Real.log q) ^ 2 ≤ ((L * (M * K') : ℕ) : ℝ) →
      0 ≤ m₀ → m₀ ≤ 1 / (L ^ k : ℕ) → p₀ ≤ q ^ (-ε / 4) →
      (∀ I, Complex.exp (Complex.I * q * αχ I) = -1) →
      ∀ (m : ℝ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) → connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
        (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') q ε α κd ((L : ℝ) * M) →
      IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
          (connectionThreshold q ε 1) (connectionThreshold q ε 2) (connectionThreshold q ε 3)
          (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
      activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε)) (ofLex g).1)
        κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * q ^ (1 / 4 - 7 * ε)) →
      |m| ≤ 4 * q ^ (3 / 4 - 8 * ε) →
      ∃ E ∈ chamberRealSingleActivitySpace (L * L ^ k) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε
          α κd ((L : ℝ) * M),
        E.1 = restrictFamily (gaugeDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) α
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * q) ε 3))
          (fun Y A ↦ chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m
            (restrictZeroFamily (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
              ((L : ℝ) * M) α (connectionThreshold q ε 1) (connectionThreshold q ε 2)
              (connectionThreshold q ε 3) (q ^ (-1 + 2 * ε)) (q ^ (-1 + 3 * ε)))
              (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) α
                (connectionThreshold q ε 1) (connectionThreshold q ε 2)
                (connectionThreshold q ε 3)) 𝓔) Y A) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M)
            (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 : ℝ))
              (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K') Set.univ
          E.1 ≤ ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε)) *
              activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
                (ofLex g).1) κd (size (L * K')) Set.univ 𝓔 +
            ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) +
              q ^ (1 / 4 - 6 * ε)) := by
  obtain ⟨κd, hκd1, hκd2, H⟩ := exists_chargeCeiling_pairStepActivity_mem_chamberRealActivitySpace
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 hαh0 hαh1 bE hbE
  refine ⟨κd, hκd1, hκd2, fun ε hε hεbar hα ↦ ?_⟩
  obtain ⟨γd, hγd, a', ha', hZ, H'⟩ := H ε hε hεbar hα
  refine ⟨γd, hγd, a', ha', hZ, ?_⟩
  filter_upwards [H'] with M HM
  intro _
  obtain ⟨ē, hē, Hē⟩ := HM
  refine ⟨ē, hē, fun q hq hqē CF CPph γw hγw hCF hc k K' _ m₀ αχ p₀ _ _ _ _ _ _ _ _ hk hK'o hK'L
    hvol hm0 hm1 hp₀ hχ m 𝓔 h𝓔 hr hEB hm ↦ ?_⟩
  obtain ⟨E, hE, hEeq, hEn⟩ := Hē q hq hqē CF CPph γw hγw hCF hc m₀ αχ p₀ hk hK'o hK'L hvol hm0
    hm1 hp₀ hχ m 𝓔 h𝓔 hr hEB hm
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * q :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hq
  obtain ⟨E', hE', hE'eq⟩ := exists_mem_chamberRealSingleActivitySpace_apply_zero he' hE hEeq
  refine ⟨E', hE', ?_, ?_⟩
  · rw [hE'eq]
    congr 1
    funext Y A
    exact pairStepSum_apply_zero_eq_chamberSingleStepActivity ρ L α bE M k K' m₀ q ε αχ p₀ m
      (fun A h ↦ mem_gaugeDomain_of_mem_connectionDomain_zero h) 𝓔 Y A
  · have hc0 : 0 ≤ 61 * (sizeConst * count₀) :=
      mul_nonneg (by norm_num) (mul_nonneg (by norm_num [sizeConst])
        (by unfold count₀; positivity))
    have ha0 : 0 ≤ 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε) :=
      mul_nonneg hc0 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hN : activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
        (ofLex g).1) κd (size (L * K')) Set.univ 𝓔 ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEB
    have hB : ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε) *
          (activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
            (ofLex g).1) κd (size (L * K')) Set.univ 𝓔).toReal +
          (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) + q ^ (1 / 4 - 6 * ε))) =
        ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε)) *
            activityNorm (fun g ↦ activityLegWeight (q ^ (-1 / 4 : ℝ)) (q ^ (-1 / 4 + ε))
              (ofLex g).1) κd (size (L * K')) Set.univ 𝓔 +
          ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * q) ^ (1 / 4 - 2 * ε) +
            q ^ (1 / 4 - 6 * ε)) := by
      rw [ENNReal.ofReal_add (mul_nonneg ha0 ENNReal.toReal_nonneg)
        (add_nonneg (Real.rpow_nonneg he'.le _) (Real.rpow_nonneg hq.le _)),
        ENNReal.ofReal_mul ha0, ENNReal.ofReal_toReal hN]
    have hF := (mem_chamberRealActivitySpace.1 hE).2
    rw [hEeq] at hF
    have hfin := hEn
    rw [hEeq, activityNorm_restrictFamily, ← hB] at hfin
    rw [hE'eq, ← hB]
    exact (restrictFamily_apply_zero_mem_chamberSingleActivitySpace_of_mem he' hF hfin).2

end Restriction

end AbelianGauge
