/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstFamilyCopyLiftAgree
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProjectedFluctuationFamilyCommonLift

/-!
# The clause `i = 0` of the ingredient `hV` at the projected photon family, at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13262: the photon composition agrees
on `N(Ũ)` (l.13249–13254), so the connections `B_i(t) = A_i + 𝒞_i + t Z_i(s')` (l.13256) of the
two tori agree at `t = 1` on the links meeting the common lift as soon as they do at `t = 0`,
and the supported-row lemma "identifies every `M_k(X, B_i(t))`, `X ⊆ U_i`" (l.13261–13262). In
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_of_agree`
(`Renormalization/CoverFirstFamilyCopyLiftAgree`) the agreement of the seam-free connections at
`t = 0` and at `t = 1` is a hypothesis on a set of pairs. Here the smaller torus carries the
projection of the top torus's own weakened photon family (l.12953–12967; the reference photon
family of the flow, `chamberFlowProjectedFamily`), the parameters are a localization vertex and
its lift, and the agreement at `t = 1` is PROVED from the agreement at `t = 0`
(`projectedFluctuationFamily_apply_eq_vertex`,
`Renormalization/ProjectedFluctuationFamilyCommonLift`).

* **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_projected`**: the
  clause at the sizes `N₁ = L M K'`, `N₂ = L M K''`, cubes of side `L^k M`, with the photon
  hypotheses of the print (parameters of the vertex with cells in the reduction of an admissible
  `Ỹ`, coordinates agreeing over the copy) and the agreement of `A_i + 𝒞_i` on the links meeting
  the cube lift.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  AffineSignedPerm Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge.Extraction

open OddCover Polymer

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- HYPOTHESES, said first. Sizes: odd `L > 1`, `k ≥ 1`, odd `M`, `K''`, `K' ∣ K''`, `L ∣ M`,
`3 M + L ≤ L M K'`, `4 L < M` (the tori of sides `L^k L M K'` and `L^k L M K''`, cubes of side
`L^k M`, unit blocks of side `L^k`, coarse blocks `π_i` of side `L L^k`). The common lift of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_of_agree`: the reduction
injective on `B_u`, the sites over the cubes of `Ỹ` in `B`, their blocks in `B_u`, the polymer
`X` in the reduction of `Ỹ`; `Ỹ` spans with margin `2L + 1` below the side `L K'`. Photon: the
parameters of `P₀ ∪ Q` have their cells in the reduction of `Ỹ`, and the pulled-back coordinates
`z₁ ∘ ρ` agree with `z₂` over the copy of `Ỹ` (QED3.tex 31a47c5 l.13246–13248: common photon
coordinates, common parameter values, all others zero). `h𝒜`: `A_i + 𝒞_i` agree on the links
meeting the cube lift of `X` (the agreement at `t = 0`, prop:rgcov-supported-rows
l.13121–13124). Nothing else: no analytic premise and no hypothesis at `t = 1`.
**The clause `i = 0` of the ingredient `hV` at the projected photon family, with the agreement at
`t = 1` proved** (NLM1 eq:rgnl-G1; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13245–13262 at `k ≥ 1`): `copyFirstAlgMap` carries the first family `G₁(σ₁, X)` of the smaller
torus with the projected photon family at the vertex `σ₁ = vertex P₀ + ∑_{j ∈ Q} e_j` to
`G₁(σ₂, copyLift '' X)` of the top torus with its own photon family at the vertex `σ₂` of the
lifted parameters. The pair of connections at `t = 1` agrees on the links meeting the cube lift
because the photon fields do (`projectedFluctuationFamily_apply_eq_vertex`); then
`copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_of_agree` at the two-element set
of pairs. -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_projected
    {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] {Bc₁ Bc₂ : Type v}
    [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂] (h : K' ∣ K'')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K''))))]
    (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h4 : 4 * L < M)
    (π₁ : (Fin 3 → ZMod (L * (M * K'))) → Bc₁) (π₂ : (Fin 3 → ZMod (L * (M * K''))) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k)
      (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K'))))
    (hπ₂ : IsTorusBlocks (L * L ^ k)
      (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K''))))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod (L * K'')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)
    {Bu B Yt : Finset (Fin 3 → ℤ)} {X : Finset (Fin 3 → ZMod (L * K'))}
    (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse (L ^ k * M) z ∈ Yt → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (h𝒜 : ∀ x μ, (cubeIndex (L ^ k * M) (L * K'') x ∈
          X.image (copyLift (mul_dvd_mul_left L h) Yt) ∨
        cubeIndex (L ^ k * M) (L * K'')
          (x + ZMod.torusCast (L ^ k * (L * (M * K''))) (Pi.single μ 1)) ∈
            X.image (copyLift (mul_dvd_mul_left L h) Yt)) →
      (𝒜₂ + 𝒞₂) ⟨x, μ⟩ = (𝒜₁ + 𝒞₁) ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k)
        (mul_dvd_mul_left L (mul_dvd_mul_left M h))) x, μ⟩) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
        (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s
        (ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
              (L * (M * K'))))
            q a b' α (L ^ k) V V'
            (projectedFluctuationFamily hL h
              (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁)
            (𝒜₁ + chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q)
            𝒞₁ E₁ y₁ 0 X (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)))) =
      ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K'')))) L
          (torusBlockIndex (L ^ k) (L * (M * K''))) m Γ
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k ZMod.torusLift) π₂
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k
            (L * (M * K''))))
          q a b' α (L ^ k) V V' (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂)
          (𝒜₂ + chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q)
          𝒞₂ E₂ y₂ 0 (X.image (copyLift (mul_dvd_mul_left L h) Yt))
          (vertex (P₀.image (paramCopyLift L h Yt)) +
            ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ))) := by
  obtain ⟨J, hJe⟩ := id h
  have hKJ : Odd (K' * J) := by
    rw [← hJe]
    exact hK''
  have hJ : Odd J := (Nat.odd_mul.1 hKJ).2
  have : NeZero J := ⟨fun h0 ↦ NeZero.ne K'' (by rw [hJe, h0, mul_zero])⟩
  have hN₂ : L * (M * K'') = J * (L * (M * K')) := by
    rw [hJe]
    ring
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact mul_dvd_mul_left _ hLM
  have hodd : Odd (L ^ k * M / (L * L ^ k)) := by
    rw [mul_comm L (L ^ k), Nat.mul_div_mul_left _ _ hLk]
    have h1 : Odd (L * (M / L)) := by
      rw [Nat.mul_div_cancel' hLM]
      exact hM
    exact (Nat.odd_mul.1 h1).2
  have hN3 : 3 * (L ^ k * M) + L * L ^ k ≤ L ^ k * (L * (M * K')) := by
    rw [show 3 * (L ^ k * M) + L * L ^ k = L ^ k * (3 * M + L) by ring]
    exact Nat.mul_le_mul_left _ h3
  have hsc : 4 * (L * L ^ k) < L ^ k * M := by
    rw [show 4 * (L * L ^ k) = L ^ k * (4 * L) by ring]
    exact (Nat.mul_lt_mul_left hLk).2 h4
  have hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ ((L * K' : ℕ) : ℤ) :=
    fun y hy y' hy' μ ↦ by
      have h1 := hadm y hy y' hy' μ
      have h2 := hadm y' hy' y hy μ
      have h5 : (1 : ℤ) ≤ ((2 * L + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 1 (2 * L)
      have h6 : |y μ - y' μ| ≤ ((L * K' : ℕ) : ℤ) - 2 := abs_le.2 ⟨by linarith, by linarith⟩
      linarith
  have hsub : X.image (copyLift (mul_dvd_mul_left L h) Yt) ⊆
      Yt.image (latticeProj (L * K'')) := fun c hc ↦ by
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 hc
    exact (copyLift_spec (mul_dvd_mul_left L h) Yt a').2 (hX ha')
  refine copyFirstAlgMap_map_inr_weakenedFirstFamily_zero_chain_copyLift_of_agree γ w ρ
    (L := L) (k := k) (ℓ := L ^ k) (N₁ := L * (M * K')) (N₂ := L * (M * K'')) (J := J)
    (K₁ := L * K') (K₂ := L * K'') (K₁' := K') (K₂' := K'') (sc := L ^ k * M)
    (mul_dvd_mul_left L (mul_dvd_mul_left M h)) (mul_dvd_mul_left L h) hJ hN₂ (by ring)
    (by ring) hdvd hodd hN3 hsc hL rfl (dvd_mul_right L _) (dvd_mul_right L _) π₁ π₂ hπ₁ hπ₂ Γ
    m q hq a b' α V V'
    (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
      z₁) E₁ y₁ 𝒜₁ 𝒞₁ (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) E₂ y₂ 𝒜₂ 𝒞₂
    hBu hBY hBBu hX hYt (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ))
    (vertex (P₀.image (paramCopyLift L h Yt)) +
      ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ))
    {(𝒜₁ + 𝒞₁, 𝒜₂ + 𝒞₂),
      (𝒜₁ + 𝒞₁ + projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁
          (fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i)),
        𝒜₂ + 𝒞₂ + weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂
          (fun i ↦ (vertex (P₀.image (paramCopyLift L h Yt)) +
            ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inl i)))}
    (Or.inl rfl) (Or.inr rfl) ?_
  rintro F₁ F₂ (hF | hF) x μ hx
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hF
    exact h𝒜 x μ hx
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hF
    have hl : cubeIndex (L ^ k * M) (L * K'') x ∈ Yt.image (latticeProj (L * K'')) ∨
        cubeIndex (L ^ k * M) (L * K'') (x + Pi.single μ 1) ∈
          Yt.image (latticeProj (L * K'')) :=
      hx.imp (fun h' ↦ hsub h') fun h' ↦ hsub (by rwa [ZMod.torusCast_single] at h')
    change (𝒜₂ + 𝒞₂) ⟨x, μ⟩ + _ = (𝒜₁ + 𝒞₁) ⟨_, μ⟩ + _
    rw [h𝒜 x μ hx]
    exact (add_right_inj _).2 (projectedFluctuationFamily_apply_eq_vertex hL hL1 hk hM hK'' h
      hLM bE z₁ z₂ hadm P₀ Q hP hz ⟨x, μ⟩ hl).symm

end AbelianGauge.Extraction
