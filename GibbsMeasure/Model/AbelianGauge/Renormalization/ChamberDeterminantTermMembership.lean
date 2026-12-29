/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTerm

/-!
# The membership clauses of the reblocked determinant term

[NL1, §RGNL step] (QED3.tex 31a47c5 l.12668–12677): "The reblocked determinant term belongs to
`K_{k+1}^x`. Indeed the scaled arguments lie in its inverse domain, and each summand is analytic
and depends on the fine connection only on bonds meeting `X`. These scale to bonds meeting `Y`.
There are no legs. The lattice symmetry permutes the reblocking summands; local gauge shifts of
the two connection arguments become the corresponding real shifts on these fine bonds, where
determinant locality and gauge invariance apply." This file proves the locality clauses of
`𝓛δE_k^det ∈ K_{k+1}^x` at the step data (`chamberDeterminantTerm`, every level `k`).

* `chamberLocalDeterminant_gauge_of_cubeIndex`: FBM1's `Ẽ_k(X, ·)` at the step data takes the same
  value at `B'` and `B` when `B' = B - dλ` for a real `λ` on the links based in the cubes of `X`
  (FBM1 Proposition 6.1, locality with local gauge invariance, l.8288–8289; the `L`-blocks lie in
  the `M`-cubes as `L ∣ M`), at `k = 0` and at every `k ≥ 1`.
* `chamberDeterminantTerm_gauge_of_cubeIndex`, `chamberDeterminantTerm_congr_of_cubeIndex`: the
  same for `E^d_k(X, ·)` (the four arguments `±A + A_χ`, `±Ā + A_χ` move by `±λ`; the seam `A_χ`
  is fixed), and its `λ = 0` case: `E^d_k(X, ·)` reads only the links based in the cubes of `X`.
* **`isGaugeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm`**: the local gauge
  clause of `𝓛δE_k^det ∈ K_{k+1}^x` (l.8656–8664, l.12672–12675) — for every charge, bar sign and
  site map of the outgoing generators, every radius `R` (the source's distance one is
  `R = L^{k+1}`) and every domain: two coarse pairs with `𝒜¹ = 𝒜 - dλ`, `𝒞¹ = 𝒞 - dλ'` on the
  bonds within `R` of `Y` give `G_{λ+λ'} 𝓛δE^det(Y; 𝒜¹, 𝒞¹) = 𝓛δE^det(Y; 𝒜, 𝒞)`.
* **`isReadLocal_reblockFamily_determinantShift_chamberDeterminantTerm`**: the read-locality
  clause (l.8614–8615, l.12669–12671): two coarse pairs agreeing on the bonds meeting `Y` give the
  same `𝓛δE_k^det(Y)`, on ALL pairs (stronger than the premise `hrd` of the generic assembly
  `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`, which adds both pairs in the domain).
* `chamberDeterminantStep_window_sq`: the window hypotheses (`L ∣ M`, `M / L` odd, `4 L < M`,
  `3 M + L ≤ L M K'`) hold at `M = L²` for odd `L ≥ 5` and `K' ≥ 13` (witness).
* `exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`: `E^d_k(X, ·)` at the step data is
  complex differentiable at every connection of `G̃_k`, every level, every real character, with
  one constant `a'` and one charge ceiling (FBM1 Proposition 6.1, analyticity, l.8280–8287).
* **`exists_chargeCeiling_isAnalyticOn_reblockFamily_determinantShift`**: the holomorphy clause
  (l.8612–8613, l.12668–12669): below that charge ceiling and under `-log e ≥ 9`, `e^ε ≤ 1/4`, the
  reblocked scalar family is holomorphic on the open level-`(k+1)` domain `R̃_{k+1} × 𝔛_{k+1}` (the
  premise `han` of the generic assembly). Witness of its domain hypothesis:
  `exists_ne_zero_isLocallyGaugeBounded` (a nonzero constant connection of `G̃_k`).
* `isLatticeCovariant_reblockFamily_determinantShift_of_forall`: the lattice clause (l.8624–8651,
  l.12672–12673), a REDUCTION to the fine covariance `E^d_k(g X, g A) = E^d_k(X, A)` of the
  fine representative of a level-`(k+1)` symmetry (owed at the step data: the seam).
* `isChargeConjugate_reblockFamily_determinantShift_chamberDeterminantTerm`,
  `isRealFamily_reblockFamily_determinantShift_chamberDeterminantTerm`,
  `isLocal_reblockFamily_determinantShift_chamberDeterminantTerm`,
  `repr_reblockFamily_determinantShift_chamberDeterminantTerm_eq_zero_of_card_ne`: the charge,
  reality, leg and balance clauses (l.8611–8614, l.8652–8653, l.8665–8669, l.12672, l.12676–12677)
  of the reblocked scalar family, at level `k + 1`, with no hypothesis.

Hypotheses of the locality clauses: odd `L` and the window conditions of FBM1's walk expansion,
all implied by the printed `M` a power of `L` with `M ≥ L²`, odd `L ≥ 5` and `ℓ / (L M) ≥ 13`
(l.8550, l.13358–13359). No domain and no charge condition: the identities hold at every pair of
connections.

## References

* [NL1] QED3.tex 31a47c5, §RGNL "The step identity and bounds" (l.12637–12693).
* FBM1: QED3.tex 31a47c5 §6, `prop:local-determinant-expansion` (l.8276–8296).
* [RN1] the activity space `K_k^{x,ℂ}`, QED3.tex 31a47c5 l.8611–8671.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod SimpleGraph AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

section Locality

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **FBM1's `Ẽ_k(X, ·)` at the step data is locally gauge invariant on the cubes of `X`**
(QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8288–8289, used at l.12672–12675): if
`B' = B - dλ` for a real `λ` on the links based in the cubes of `X` (cubes of side `L^k M` sites,
`L K'` per side), then `Ẽ_k(X, B') = Ẽ_k(X, B)`, at every level `k`, for odd `L` and the window
conditions `L ∣ M`, `M / L` odd, `4 L < M`, `3 M + L ≤ L M K'`. The `L`-blocks read by the walk
expansion lie in the `M`-cubes (`cubeIndex_eq_of_block_eq`), so the links read are based in cubes of
`X` (`localDeterminantZero_levelZero_gauge_of_near`,
`localDeterminantC_coarseTransportMap_gauge_of_near`). -/
theorem chamberLocalDeterminant_gauge_of_cubeIndex (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ)
    (X : Finset (Fin 3 → ZMod (L * K')))
    (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ)
    {B B' : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ}
    (hB : ∀ x μ, cubeIndex (L ^ k * M) (L * K') x ∈ X →
      B' (linkEquiv (x, μ)) = B (linkEquiv (x, μ)) - ((lam (x + Pi.single μ 1) - lam x : ℝ) : ℂ)) :
    chamberLocalDeterminant ρ L M K' k m q X B' = chamberLocalDeterminant ρ L M K' k m q X B := by
  cases k with
  | zero =>
    have hβt := isTorusBlocks_levelZero (ι := Fin 3) (L := L) (N' := M * K')
    have h0 : L ^ 0 * M = M := by rw [pow_zero, one_mul]
    have hc : ∀ x : Fin 3 → ZMod (L ^ 0 * (L * (M * K'))),
        cubeIndex (L ^ 0 * M) (L * K') x = cubeIndex M (L * K') x := fun x ↦ by rw [h0]
    exact localDeterminantZero_levelZero_gauge_of_near _ _ ρ _ _ _
      (N := L ^ 0 * (L * (M * K'))) (K := L * K') (ℓ := L) (sc := M) (by ring) hLM hoddM
      (by simpa using h3) h4 hβt hL (torusCast_torusLift _)
      (fun x x' h ↦ blockIndex_torusLift_eq_of_levelZero h)
      (fun z x h ↦ levelZero_torusCast_eq_of_blockIndex_eq h) q (fun k ↦ cubeNeighbours k) X
      {l | cubeIndex M (L * K') (linkEquiv.symm l).1 ∈ X}
      (fun j hj x μ ⟨x', hb, hx'⟩ ↦ by
        rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply, ← cubeIndex_eq_of_block_eq hLM hβt hb]
        exact hj hx')
      lam fun l hl ↦ by
        obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
        rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hl
        rw [Equiv.symm_apply_apply, torusCast_single]
        exact hB x μ (by rw [hc]; exact hl)
  | succ k₀ =>
    have hpos : 0 < L ^ (k₀ + 1) := pow_pos (NeZero.pos L) _
    have hdvd : L * L ^ (k₀ + 1) ∣ L ^ (k₀ + 1) * M := by
      rw [mul_comm L]
      exact mul_dvd_mul_left _ hLM
    have hβt := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ (k₀ + 1)) L (M * K')
    exact localDeterminantC_coarseTransportMap_gauge_of_near _ _ ρ (L := L) (N' := M * K')
      (k₀ := k₀ + 1) (sc := L ^ (k₀ + 1) * M) (K := L * K') hL (by ring) hdvd
      (by rw [mul_comm L, Nat.mul_div_mul_left M L hpos]; exact hoddM)
      (by
        rw [show 3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * M + L) by ring]
        exact Nat.mul_le_mul_left _ h3)
      (by
        rw [show 4 * (L * L ^ (k₀ + 1)) = L ^ (k₀ + 1) * (4 * L) by ring]
        exact (Nat.mul_lt_mul_left hpos).2 h4)
      _ _ _ _ q (fun k ↦ cubeNeighbours k) X
      {l | cubeIndex (L ^ (k₀ + 1) * M) (L * K') (linkEquiv.symm l).1 ∈ X}
      (fun j hj x μ ⟨x', hb, hx'⟩ ↦ by
        rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply, ← cubeIndex_eq_of_block_eq hdvd hβt hb]
        exact hj hx')
      lam fun l hl ↦ by
        obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
        rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply] at hl
        rw [Equiv.symm_apply_apply, torusCast_single]
        exact hB x μ hl

/-- `E^d_k(X, ·)` at the step data is the symmetrisation of `A ↦ Ẽ_k(X, A + A_χ)` on the lattice
links (the definition of `chamberDeterminantTerm`, read through `LatticeLink.equivCubicalCell`). -/
theorem chamberDeterminantTerm_eq_symmetrizedTerm (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (X : Finset (Fin 3 → ZMod (L * K')))
    (A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) :
    chamberDeterminantTerm ρ L M K' k m q αχ X A =
      symmetrizedTerm (fun a : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ ↦
        chamberLocalDeterminant ρ L M K' k m q X
          ((fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) +
            fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ))) A :=
  rfl

/-- **`E^d_k(X, ·)` at the step data is locally gauge invariant on the cubes of `X`** (QED3.tex
31a47c5 l.8288–8289 and l.8294–8296, used at l.12672–12675: "local gauge shifts … become the
corresponding real shifts on these fine bonds, where determinant locality and gauge invariance
apply"): if `A' = A - ∇λ` for a real `λ` on the links based in the cubes of `X`, then
`E^d_k(X, A') = E^d_k(X, A)`, at every level and every character `α_χ` (the seam is not moved).
Proof: `symmetrizedTerm_eq_of_gauge` with `chamberLocalDeterminant_gauge_of_cubeIndex`. -/
theorem chamberDeterminantTerm_gauge_of_cubeIndex (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (X : Finset (Fin 3 → ZMod (L * K')))
    (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ)
    {A A' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hA : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      cubeIndex (L ^ k * M) (L * K') l.site ∈ X →
        A' l = A l - (gradient (Pi.single · 1) lam l : ℂ)) :
    chamberDeterminantTerm ρ L M K' k m q αχ X A' =
      chamberDeterminantTerm ρ L M K' k m q αχ X A := by
  rw [chamberDeterminantTerm_eq_symmetrizedTerm, chamberDeterminantTerm_eq_symmetrizedTerm]
  refine symmetrizedTerm_eq_of_gauge (Pi.single · 1)
    {l | cubeIndex (L ^ k * M) (L * K') l.site ∈ X} (fun lam' a a' h ↦ ?_) lam hA
  refine chamberLocalDeterminant_gauge_of_cubeIndex hL hLM hoddM h4 h3 k m q X lam'
    fun x μ hx ↦ ?_
  simp only [Pi.add_apply, LatticeLink.equivCubicalCell_symm_linkEquiv]
  rw [h ⟨x, μ⟩ hx,
    show gradient (Pi.single · 1) lam' ⟨x, μ⟩ = lam' (x + Pi.single μ 1) - lam' x from rfl]
  ring

/-- **`E^d_k(X, ·)` at the step data reads only the links based in the cubes of `X`** (QED3.tex
31a47c5 l.8288–8289, "depending only on bonds meeting `X`", used at l.12669–12670): the `λ = 0`
case of `chamberDeterminantTerm_gauge_of_cubeIndex`. -/
theorem chamberDeterminantTerm_congr_of_cubeIndex (hL : Odd L) (hLM : L ∣ M)
    (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K')) (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (X : Finset (Fin 3 → ZMod (L * K')))
    {A A' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hA : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      cubeIndex (L ^ k * M) (L * K') l.site ∈ X → A' l = A l) :
    chamberDeterminantTerm ρ L M K' k m q αχ X A' =
      chamberDeterminantTerm ρ L M K' k m q αχ X A :=
  chamberDeterminantTerm_gauge_of_cubeIndex hL hLM hoddM h4 h3 k m q αχ X 0 fun l hl ↦ by
    rw [hA l hl, map_zero, Pi.zero_apply, Complex.ofReal_zero, sub_zero]

/-- **The local gauge clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8656–8664 at level
`k + 1`; the source's argument l.12672–12675) at the step data, every level `k` and every
character: for every charge `q'`, bar sign and site map of the outgoing generators, every
generator map `f` (`S_L` fixes scalars), every radius `R` (the source's "distance at most one" is
`R = L^{k+1}` fine steps; `R = 0` already suffices), every domain and every family `𝒳` of fine
polymers, the reblocked scalar family
`𝓛δE_k^det(Y; ζ) = ∑_{X̄^L = LY} δE_k^det(X; ζ_L)` satisfies
`G_{λ+λ'} 𝓛δE_k^det(Y; 𝒜¹, 𝒞¹) = 𝓛δE_k^det(Y; 𝒜, 𝒞)` whenever `𝒜¹ = 𝒜 - dλ`, `𝒞¹ = 𝒞 - dλ'` on
the bonds within `R` of `Y`. Proof: `G` fixes scalars; a fine link based in a cube of `X` scales
to a link based over `Y` (`linkCongr_symm_mem_nearLinks`), where the scaled pairs differ by the
real gauges `L^{1/2} λ ∘ s⁻¹`, `L^{1/2} λ' ∘ s⁻¹` (`connectionScale_gradient`), and
`chamberDeterminantTerm_gauge_of_cubeIndex` at `𝒜 + 𝒞` (gauge `λ + λ'`) and at `𝒞` (gauge `λ'`).
Hypotheses: odd `L` and the window conditions (witness `chamberDeterminantStep_window_sq`). -/
theorem isGaugeCovariant_reblockFamily_determinantShift_chamberDeterminantTerm (hL : Odd L)
    (hLM : L ∣ M) (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K'))
    (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {G J : Type*}
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (q' : ℝ) (sgn : J → ℤˣ)
    (site : J → Fin 3 → ZMod (L * L ^ k * (M * K'))) (R : ℕ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    Extraction.IsGaugeCovariant (Pi.single · 1) q' sgn site
      (Extraction.nearLinks R (cubeIndex (L * L ^ k * M) K')) dom
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) := by
  intro Y lam lam' p _ p₁ _ h₁ h₂
  rw [reblockFamily_determinantShift_chamberDeterminantTerm,
    reblockFamily_determinantShift_chamberDeterminantTerm, AlgHom.commutes]
  refine congrArg _ (Finset.sum_congr rfl fun X hX ↦ ?_)
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hX
  have h : L * L ^ k * (M * K') = L ^ k * (L * (M * K')) := by ring
  have hn : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      cubeIndex (L ^ k * M) (L * K') l.site ∈ X →
        (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3))).symm l ∈
          Extraction.nearLinks R (cubeIndex (L * L ^ k * M) K') (X.image (torusCoarse L K')) :=
    fun l hl ↦ Extraction.linkCongr_symm_mem_nearLinks rfl h
      (Extraction.mem_nearLinks_of_cb_mem R hl)
  have g₁ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      cubeIndex (L ^ k * M) (L * K') l.site ∈ X →
        (Extraction.connectionScale L (L ^ k) (M * K') p₁).1 l =
          (Extraction.connectionScale L (L ^ k) (M * K') p).1 l -
            (gradient (Pi.single · 1) (((L : ℝ) ^ (1 / 2 : ℝ)) • (lam ∘ (siteCast h).symm)) l :
              ℂ) :=
    fun l hl ↦ Extraction.connectionScale_gradient p p₁ lam l (h₁ _ (hn l hl))
  have g₂ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      cubeIndex (L ^ k * M) (L * K') l.site ∈ X →
        (Extraction.connectionScale L (L ^ k) (M * K') p₁).2 l =
          (Extraction.connectionScale L (L ^ k) (M * K') p).2 l -
            (gradient (Pi.single · 1) (((L : ℝ) ^ (1 / 2 : ℝ)) • (lam' ∘ (siteCast h).symm)) l :
              ℂ) :=
    fun l hl ↦ Extraction.connectionScale_gradient (p.2, p.1) (p₁.2, p₁.1) lam' l
      (h₂ _ (hn l hl))
  have e₁ := chamberDeterminantTerm_gauge_of_cubeIndex (ρ := ρ) hL hLM hoddM h4 h3 k m q αχ X
    ((((L : ℝ) ^ (1 / 2 : ℝ)) • (lam ∘ (siteCast h).symm)) +
      (((L : ℝ) ^ (1 / 2 : ℝ)) • (lam' ∘ (siteCast h).symm)))
    (A := (Extraction.connectionScale L (L ^ k) (M * K') p).1 +
      (Extraction.connectionScale L (L ^ k) (M * K') p).2)
    (A' := (Extraction.connectionScale L (L ^ k) (M * K') p₁).1 +
      (Extraction.connectionScale L (L ^ k) (M * K') p₁).2) fun l hl ↦ by
      simp only [Pi.add_apply, g₁ l hl, g₂ l hl, map_add]
      push_cast
      ring
  have e₂ := chamberDeterminantTerm_gauge_of_cubeIndex (ρ := ρ) hL hLM hoddM h4 h3 k m q αχ X
    (((L : ℝ) ^ (1 / 2 : ℝ)) • (lam' ∘ (siteCast h).symm))
    (A := (Extraction.connectionScale L (L ^ k) (M * K') p).2)
    (A' := (Extraction.connectionScale L (L ^ k) (M * K') p₁).2) g₂
  simp only [Extraction.determinantShift, e₁, e₂]

/-- **The read-locality clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8614–8615 at
level `k + 1`; the source's argument l.12669–12671: "each summand … depends on the fine
connection only on bonds meeting `X`. These scale to bonds meeting `Y`") at the step data, every
level `k` and every character: two coarse pairs agreeing on the bonds meeting `Y` (cubes of side
`L^{k+1} M` sites) give the same `𝓛δE_k^det(Y)`, for every generator map `f` and every family `𝒳`,
on ALL pairs (the premise `hrd` of `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` asks
it only on the domain). Proof: `isReadLocal_reblockFamily` with `agreeOnMeets_connectionScale`
and `chamberDeterminantTerm_congr_of_cubeIndex` at `𝒜 + 𝒞` and at `𝒞`. -/
theorem isReadLocal_reblockFamily_determinantShift_chamberDeterminantTerm (hL : Odd L)
    (hLM : L ∣ M) (hoddM : Odd (M / L)) (h4 : 4 * L < M) (h3 : 3 * M + L ≤ L * (M * K'))
    (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {G J : Type*}
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    Extraction.IsReadLocal
      (fun Y ζ ζ' ↦ Extraction.AgreeOnMeets (cubeIndex (L * L ^ k * M) K') Y ζ ζ')
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) := by
  refine Extraction.isReadLocal_reblockFamily (rd := fun X p p' ↦
      Extraction.AgreeOnMeets (cubeIndex (L ^ k * M) (L * K')) X p p') _ _ _
    (fun X _ ζ ζ' h ↦ Extraction.agreeOnMeets_connectionScale rfl h) fun X p p' h ↦ ?_
  have e₁ := chamberDeterminantTerm_congr_of_cubeIndex (ρ := ρ) hL hLM hoddM h4 h3 k m q αχ X
    (A := p'.1 + p'.2) (A' := p.1 + p.2) fun l hl ↦ by
      simp only [Pi.add_apply, (h l (Or.inl hl)).1, (h l (Or.inl hl)).2]
  have e₂ := chamberDeterminantTerm_congr_of_cubeIndex (ρ := ρ) hL hLM hoddM h4 h3 k m q αχ X
    (A := p'.2) (A' := p.2) fun l hl ↦ (h l (Or.inl hl)).2
  simp only [Extraction.determinantShift, e₁, e₂]

/-- **The window hypotheses of the locality clauses are satisfiable** (witness): for odd `L ≥ 5`,
`M = L²` and every `K' ≥ 13`, `L ∣ M`, `M / L = L` is odd, `4 L < M` and `3 M + L ≤ L M K'`. -/
theorem chamberDeterminantStep_window_sq {L : ℕ} (hL : Odd L) (hL5 : 5 ≤ L) {K' : ℕ}
    (hK' : 13 ≤ K') :
    L ∣ L ^ 2 ∧ Odd (L ^ 2 / L) ∧ 4 * L < L ^ 2 ∧ 3 * L ^ 2 + L ≤ L * (L ^ 2 * K') := by
  have hpos : 0 < L := by omega
  refine ⟨dvd_pow_self L two_ne_zero, ?_, ?_,
    three_mul_add_le_mul_mul_of_thirteen_le (by omega) (Nat.one_le_pow _ _ hpos) hK'⟩
  · rw [pow_two, Nat.mul_div_cancel _ hpos]
    exact hL
  · rw [pow_two]
    nlinarith

end Locality

section Holomorphy

/-- **FBM1's `E^d_k(X, ·)` at the step data is complex differentiable on `G̃_k`** (QED3.tex
31a47c5 `prop:local-determinant-expansion` l.8280–8287: `Ẽ_k(X, ·)`, hence `E^d_k(X, ·)`, is
analytic on `G̃_k`; used at l.12668–12669, "each summand is analytic"), at every level `k`: there
are a constant `a' ≥ 0` (FBM1's polymer-propagator constant, in the threshold `M ≥ M_F(a', C_V, 2)`
of eq:constants-M at `κ' = 2`) and a charge ceiling `ē₀ > 0` such that for every block scale `M`
(`L ∣ M`, `M / L` odd, `4 L < M`), every odd `K' ≥ 13`, every mass `0 ≤ m ≤ L^{-k}`, every charge
`0 < e ≤ ē₀`, every connection `A ∈ G̃_k` (`IsLocallyGaugeBounded`, bound `e^{-1+ε}` on the
enlarged cubes of radius `5 M`), every real character and every connected polymer `X`, the
function `E^d_k(X, ·)` is complex differentiable at `A`. A corollary of
`exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level` at `κ = 0`, `κ_w = 2` (the
carrier's cornered convention, Divergences DEF-W111-CHAR (a), DEF-W111-SCALE), through
`chamberDeterminantTerm_eq_add_seam`. -/
theorem exists_chargeCeiling_differentiableAt_chamberDeterminantTerm {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (e ^ (-1 + ε)) A →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      DifferentiableAt ℂ (chamberDeterminantTerm ρ L M K' k m e αχ X) A := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, a', _, _, ha', _, H⟩ :=
    exists_chargeCeiling_localDeterminantExpansion_add_seam_forall_level ρ hρ hρ1 L hL
      (by omega) hε hαh0 hαh1
  obtain ⟨ē₀, hē₀, H⟩ := H 0 le_rfl 2 (by norm_num)
  refine ⟨a', ha', ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ A hA
    αχ hχ X hX ↦ ?_⟩
  obtain ⟨H₀, H₁⟩ := H (32 * a' * Real.exp (27 * 2)) 0 0 le_rfl le_rfl
  have hL1 : 1 ≤ L := by omega
  have hM1 : 1 ≤ M := by omega
  have h3 := three_mul_add_le_mul_mul_of_thirteen_le hL1 hM1 h13
  have hd : L * M ∣ L * (M * K') := mul_dvd_mul_left L (dvd_mul_right M K')
  have hq : L * (M * K') / (L * M) = K' := by
    rw [← mul_assoc, Nat.mul_div_cancel_left K' (Nat.mul_pos (by omega) (by omega))]
  have hΨ : Differentiable ℂ
      fun a : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ ↦
        (fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ) := by
    fun_prop
  rw [show chamberDeterminantTerm ρ L M K' k m e αχ X = fun a ↦
      symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m e X)
        ((fun b ↦ a (LatticeLink.equivCubicalCell.symm b)) +
          fun b ↦ ((seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ)) from
    funext fun a ↦ chamberDeterminantTerm_eq_add_seam hχ k X a]
  refine DifferentiableAt.comp (g := symmetrizedTerm (chamberLocalDeterminant ρ L M K' k m e X))
    A ?_ (hΨ A)
  cases k with
  | zero =>
    have h := ((H₀ (M * K') m hm0 (by simpa using hm1) M (L * K') (by ring) hLM hoddM
      (by simpa using h3) h4 hthr hd (by rw [hq]; exact hoddK) (by rw [hq]; exact h13) e he he₀
      (fun b ↦ A (LatticeLink.equivCubicalCell.symm b))
      (by simpa only [Equiv.symm_apply_apply] using hA) αχ).2.2.2.1 X hX).2.2.2.1
    exact h.differentiableAt
  | succ k₀ =>
    have hpos : 0 < L ^ (k₀ + 1) := pow_pos (by omega) _
    have hdiv : L ^ (k₀ + 1) * M / L ^ (k₀ + 1) = M := Nat.mul_div_cancel_left M hpos
    have H := H₁ (M * K') (k₀ + 1) (by omega) m hm0 hm1 (L ^ (k₀ + 1) * M) (L * K') (by ring)
    rw [hdiv] at H
    have h := ((H (by rw [mul_comm L]; exact mul_dvd_mul_left _ hLM)
      (by rw [mul_comm L, Nat.mul_div_mul_left M L hpos]; exact hoddM)
      (by
        rw [show 3 * (L ^ (k₀ + 1) * M) + L * L ^ (k₀ + 1) = L ^ (k₀ + 1) * (3 * M + L) by ring]
        exact Nat.mul_le_mul_left _ h3)
      (by
        rw [show 4 * (L * L ^ (k₀ + 1)) = L ^ (k₀ + 1) * (4 * L) by ring]
        exact (Nat.mul_lt_mul_left hpos).2 h4)
      hthr hd (by rw [hq]; exact hoddK) (by rw [hq]; exact h13) e he he₀
      (fun b ↦ A (LatticeLink.equivCubicalCell.symm b))
      (by simpa only [Equiv.symm_apply_apply] using hA) αχ).2.2.2.2.1 X hX).2.2.2.1
    exact h.differentiableAt

/-- **The holomorphy clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8612–8613 at level
`k + 1`; the source's argument l.12668–12669: "the scaled arguments lie in its inverse domain, and
each summand is analytic") at the step data, every level `k` and every real character: with the
constant `a'` and the charge ceiling `ē₀` of
`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`, for every block scale `M`
(`L ∣ M`, `M / L` odd, `4 L < M`, `M ≥ M_F(a', C_V, 2)`), every odd `K' ≥ 13`, every mass
`0 ≤ m ≤ L^{-k}`, every charge `0 < e ≤ ē₀` with the first two gain conditions `-log e ≥ 9`,
`e^ε ≤ 1/4` (eq:determinant-gain-conditions l.8437; they give `e^{1/4} + e^ε < 1`, the inclusion
`R̃_k + 𝔛_k ⊆ G̃_k` of l.8426–8433), every Hölder exponent `θ ≥ 0`, every generator map `f` and
every family `𝒳` of connected fine polymers, the reblocked scalar family
`𝓛δE_k^det(Y; ζ) = ∑_{X̄^L = LY} δE_k^det(X; ζ_L)` is holomorphic (`IsAnalyticOn`: every coefficient
complex differentiable) on the open level-`(k+1)` domain `R̃_{k+1} × 𝔛_{k+1}` (charge
`e_{k+1} = L^{1/2} e`, cubes of side `L^{k+1} M` sites, enlargement `L M`). Proof: the scaled pair
lies in `R̃_k × 𝔛_k` (`connectionScale_mem`, l.12667), so `𝒜_L + 𝒞_L` and `𝒞_L` lie in `G̃_k`
(`isLocallyGaugeBounded_add_of_mem_gaugeDomain`, `isLocallyGaugeBounded_of_mem_differenceDomain`),
where `E^d_k(X, ·)` is differentiable; the scaling is linear. Witnesses of the data:
`exists_chamberDeterminantStep_data` (at the threshold `M_F(a', C_V, 2)` and the ceiling `ē₀`),
`exists_ne_zero_mem_connectionDomain`; the periodic character `α_χ = 0` and the antiperiodic one
(`exists_seamAngle_exp_eq_neg_one`) are real. -/
theorem exists_chargeCeiling_isAnalyticOn_reblockFamily_determinantShift {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      ∀ θ : ℝ, 0 ≤ θ → ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ {G J : Type*} [Finite J] [LinearOrder J] (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
        (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))),
      (∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      Extraction.IsAnalyticOn
        (Extraction.connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
          (Extraction.connectionScale L (L ^ k) (M * K'))
          (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
            (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m e αχ) X ζ))) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_differentiableAt_chamberDeterminantTerm hρ hρ1 L hL hL5 hε hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ hv heε
    θ hθ αχ hχ G J _ _ f 𝒳 h𝒳 Y S ↦ ?_⟩
  have hs := chamberScale_conditions (L := L) (M := M) (K' := K') (by omega) (by omega) h13
  have hθ' := rpow_add_rpow_le_rpow_of_le_neg_log he hv heε
  have ht₁ : 0 ≤ e ^ (-1 + 2 * ε) := Real.rpow_nonneg he.le _
  have hR : ((5 * M : ℕ) : ℝ) ≤ (L : ℝ) * M := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hL5) (Nat.cast_nonneg M)
  have hsc := Extraction.differentiable_connectionScale (ι := Fin 3) L (L ^ k) (M * K')
  have hrepr : ∀ c : ℂ, (Pi.basisFun ℂ J).ExteriorAlgebra.repr
      (algebraMap ℂ (ExteriorAlgebra ℂ (J → ℂ)) c) S =
        c * (Pi.basisFun ℂ J).ExteriorAlgebra.repr 1 S := fun c ↦ by
    rw [Algebra.algebraMap_eq_smul_one, _root_.map_smul, Finsupp.smul_apply, smul_eq_mul]
  simp only [reblockFamily_determinantShift_chamberDeterminantTerm, hrepr]
  refine DifferentiableOn.mul_const (DifferentiableOn.fun_sum fun X hX ζ hζ ↦ ?_) _
  rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three] at hζ
  have hζL := (Extraction.connectionScale_mem he hε1 hθ (by omega) (by positivity) hs.1 hs.2
    hζ).2
  have hX' := h𝒳 X (Finset.mem_filter.1 hX).1
  have d₁ := (H M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ _
    (Extraction.isLocallyGaugeBounded_add_of_mem_gaugeDomain hζL.1 hζL.2 hR ht₁ hθ') αχ hχ X
    hX').comp ζ ((hsc ζ).fst.add (hsc ζ).snd)
  have d₀ := (H M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ _
    (Extraction.isLocallyGaugeBounded_of_mem_differenceDomain (N := L * (M * K')) (M := M)
      (R := ((5 * M : ℕ) : ℝ)) hζL.2 ht₁ (by linarith [Real.rpow_nonneg he.le (-3 / 4 + ε)]))
    αχ hχ X hX').comp ζ (hsc ζ).snd
  exact (d₁.sub d₀).differentiableWithinAt

/-- **A nonzero connection of `G̃_k`** (witness of the hypothesis `IsLocallyGaugeBounded` of
`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`): for every bound `t > 0` the
constant connection `t / n` lies in the total-connection domain (the complex ball `𝒢_k ⊆ G̃_k` of
l.8495–8496, `isLocallyGaugeBounded_of_forall_norm_le`), for every cube side and enlargement. -/
theorem exists_ne_zero_isLocallyGaugeBounded (n N M : ℕ) [NeZero n] [NeZero N] (R : ℝ)
    {t : ℝ} (ht : 0 < t) :
    ∃ A : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ,
      IsLocallyGaugeBounded n N M R t A ∧ A ≠ 0 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  refine ⟨fun _ ↦ ((t / n : ℝ) : ℂ), Extraction.isLocallyGaugeBounded_of_forall_norm_le
    fun _ ↦ le_of_eq ?_, fun h ↦ ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_div_cancel₀ _ hn.ne']
  · have h0 := congrFun h ⟨0, 0⟩
    simp only [Pi.zero_apply, Complex.ofReal_eq_zero] at h0
    exact (div_pos ht hn).ne' h0

end Holomorphy

section Lattice

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The lattice clause of `𝓛δE_k^det ∈ K_{k+1}^x`, reduced to the fine covariance of `E^d_k`**
(a REDUCTION; QED3.tex 31a47c5 l.8624–8651 at level `k + 1`; the source's argument l.12672–12673,
"The lattice symmetry permutes the reblocking summands"): let `g = blockSymm (L L^k M) r a'` be a
lattice symmetry of level `k + 1` (odd `L`, any signed permutation `r` and translation `a'`), and
let the family `𝒳` of fine polymers be invariant under its fine representative `blockSymm L r a'`
on the cubes. If `E^d_k(g X, g A) = E^d_k(X, A)` for `X ∈ 𝒳` and every connection `A` (`hEd`,
OWED at the step data: the periodic statement is
`symmetrizedTerm_localDeterminantC_coarseTransportMap_pullback_blockSymm`; the seam `A_χ` under
the reflections and the bridge `connectionAct` ↔ `pullback` are missing), then the reblocked
scalar family is lattice covariant under `g` for every generator substitution `a` (a scalar is
fixed by every substitution), every generator map `f` and every domain. Proof: the classes are
permuted (`image_torusCoarse_finsetCongr`), the scaling commutes with `g`
(`connectionScale_connectionPairAct`), and `g` acts linearly on `𝒜 + 𝒞`. -/
theorem isLatticeCovariant_reblockFamily_determinantShift_of_forall (hL : Odd L) (k : ℕ)
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {G J : Type*}
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (a : (J → ℂ) →ₗ[ℂ] (J → ℂ)) (r : SignedPerm (Fin 3))
    (a' : Fin 3 → ℤ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (blockSymm L r a')).finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)))
    (hEd : ∀ X ∈ 𝒳, ∀ A : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      chamberDeterminantTerm ρ L M K' k m q αχ
          ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X)
          (Extraction.connectionAct (blockSymm (L * L ^ k * M) r a') A) =
        chamberDeterminantTerm ρ L M K' k m q αχ X A) :
    Extraction.IsLatticeCovariant
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a')).finsetCongr
      (Extraction.connectionPairAct (blockSymm (L * L ^ k * M) r a')) a dom
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) := by
  intro Y ζ _
  rw [reblockFamily_determinantShift_chamberDeterminantTerm,
    reblockFamily_determinantShift_chamberDeterminantTerm, AlgHom.commutes,
    Extraction.connectionScale_connectionPairAct]
  refine congrArg _ (Finset.sum_equiv (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
    (blockSymm L r a')).finsetCongr (fun X ↦ ?_) (fun X hX ↦ ?_)).symm
  · simp only [Finset.mem_filter, h𝒳, Extraction.image_torusCoarse_finsetCongr hL,
      Equiv.apply_eq_iff_eq]
  · simp only [Extraction.determinantShift, Extraction.connectionPairAct,
      LinearMap.prodMap_apply, ← map_add, hEd X (Finset.mem_filter.1 hX).1]

end Lattice

section Scalar

variable {ρ : ℝ} {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The charge clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8652–8653 at level
`k + 1`; l.12676, "Evenness of `E_k^d` gives charge conjugation") at the step data, every level
and every character: for every substitution `cg` of the outgoing generators (it fixes scalars),
every generator map, every family `𝒳` and every domain, `Cg 𝓛δE_k^det(Y; -ζ) = 𝓛δE_k^det(Y; ζ)`
(the scaling is odd, `connectionScale_neg`; `chamberDeterminantTerm_neg`). -/
theorem isChargeConjugate_reblockFamily_determinantShift_chamberDeterminantTerm (k : ℕ)
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {G J : Type*} [Finite J] [LinearOrder J]
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (cg : (J → ℂ) →ₗ[ℂ] (J → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    Extraction.IsChargeConjugate cg dom
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) := by
  intro Y ζ _
  rw [reblockFamily_determinantShift_chamberDeterminantTerm,
    reblockFamily_determinantShift_chamberDeterminantTerm, AlgHom.commutes,
    Extraction.connectionScale_neg]
  refine congrArg _ (Finset.sum_congr rfl fun X _ ↦ ?_)
  simp only [Extraction.determinantShift, Prod.fst_neg, Prod.snd_neg, ← neg_add,
    chamberDeterminantTerm_neg]

/-- **The reality clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8665–8669 at level
`k + 1`; l.12677, "its conjugation identity gives reality") at the step data, every level and
every character: for every substitution `kr` of the outgoing generators (`𝐊 = conj ∘ map kr` acts
on scalars by conjugation), every generator map, every family `𝒳` and every domain,
`𝐊 𝓛δE_k^det(Y; -ζ̄) = 𝓛δE_k^det(Y; ζ)` (the scaling commutes with `ζ ↦ -ζ̄`,
`connectionScale_neg_star`; `chamberDeterminantTerm_neg`, `conj_chamberDeterminantTerm_star`). -/
theorem isRealFamily_reblockFamily_determinantShift_chamberDeterminantTerm (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {G J : Type*} [LinearOrder J]
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (kr : (J → ℂ) →ₗ[ℂ] (J → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    Extraction.IsRealFamily kr dom
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) := by
  intro Y ζ _
  rw [reblockFamily_determinantShift_chamberDeterminantTerm,
    reblockFamily_determinantShift_chamberDeterminantTerm, AlgHom.commutes,
    ExteriorAlgebra.mapRingHom_algebraMap, Extraction.connectionScale_neg_star, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun X _ ↦ ?_)
  simp only [Extraction.determinantShift, Prod.fst_neg, Prod.snd_neg, Prod.fst_star,
    Prod.snd_star, map_sub]
  rw [← neg_add, ← star_add, ← star_neg, ← star_neg, conj_chamberDeterminantTerm_star,
    conj_chamberDeterminantTerm_star, chamberDeterminantTerm_neg, chamberDeterminantTerm_neg]

/-- **The leg clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8613–8614; l.12672, "There
are no legs"): the reblocked scalar family is local for every choice of legs (a scalar lies in
every subalgebra). -/
theorem isLocal_reblockFamily_determinantShift_chamberDeterminantTerm (k : ℕ) (m q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {G J : Type*} [Finite J] [LinearOrder J]
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (legs : Finset (Fin 3 → ZMod K') → Set J)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) :
    Extraction.IsLocal legs
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ))) :=
  fun Y ζ ↦ by
    rw [reblockFamily_determinantShift_chamberDeterminantTerm]
    exact Subalgebra.algebraMap_mem _ _

/-- **The balance clause of `𝓛δE_k^det ∈ K_{k+1}^x`** (QED3.tex 31a47c5 l.8611–8612): every
coefficient of the reblocked scalar family off the empty monomial vanishes, in particular at
every monomial whose two counts of legs (`P`, `Q`: barred, unbarred) differ. -/
theorem repr_reblockFamily_determinantShift_chamberDeterminantTerm_eq_zero_of_card_ne (k : ℕ)
    (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {G J : Type*} [Finite J] [LinearOrder J]
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (P Q : J → Prop) [DecidablePred P] [DecidablePred Q] {T : Finset J}
    (hT : (T.filter P).card ≠ (T.filter Q).card) (Y : Finset (Fin 3 → ZMod K'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) :
    (Pi.basisFun ℂ J).ExteriorAlgebra.repr
      (Extraction.reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L K')) f
        (Extraction.connectionScale L (L ^ k) (M * K'))
        (fun X ζ ↦ algebraMap ℂ (ExteriorAlgebra ℂ (G → ℂ))
          (Extraction.determinantShift (chamberDeterminantTerm ρ L M K' k m q αχ) X ζ)) Y ζ) T =
      0 := by
  rw [reblockFamily_determinantShift_chamberDeterminantTerm]
  exact Extraction.repr_algebraMap_eq_zero_of_card_ne _ P Q hT

end Scalar

end AbelianGauge
