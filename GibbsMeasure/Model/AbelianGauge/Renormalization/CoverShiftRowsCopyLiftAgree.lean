/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedMeanFieldSignedRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShiftRowsCopyLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstFamilyCopyLiftProjected
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionSubstitutionLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverChainImage

/-!
# The columns of `J_k^#`, `J̄_k^#` along the common lift, and the clauses `i = 1, 2` of `hV`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13267 at `k ≥ 1`: "The supported-row
lemma identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair
endpoints, which are at distance at most `η_k ≤ 1` from `U_i` ... The finite pair rows give the
same pair fields; `t = 0, 1` give the same `J_k^#` since `r₁ > 1`." The entries of the evaluation
matrices `H^#(s'', B) = evalMatrix (H(s'', B)) δ_{U_B}` of the two tori (ordinary columns and
Hölder columns) correspond along the reduced covering legs, with the signs `copySign` of the
copies, at the seam connections `B_i = F_i + A_χ` of seam-free connections `F_i` whose lifts
agree on the links meeting `B`; hence the shifts by `J^# = H^#(B') - H^#(B)`,
`J̄^# = H̄^#(B') - H̄^#(B)` commute with the signed generator map on the legs admissible for a
polymer (`copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj`).

* `Extraction.evalMatrix_holderQuotient_apply_coverPairProj`: the Hölder column at a reduced
  covering pair.
* `Extraction.copySign_mul_evalMatrix_holderQuotient_coverLegProj`: the entries of an evaluation
  matrix along the reduced covering legs, from the signed pullback of the rows and the transports
  of the covering pairs (any two matrices of rows).
* `Extraction.copySign_latticeProj_eq_neg_one_pow`: `copySign` at a site of the copy of `B` is
  the sign of the cover.
* `Extraction.copySign_mul_copySign_mul_pairTransport_add_chamberSeamField`: the transports of a
  covering pair at the seam connections of the two tori differ by the signs of the copy.
* `Extraction.weakenedMeanField_apply_eq_copySign_mul_of_agree`: `H_k`, `H̄_k` of the top torus
  are the signed pullbacks at every row and column, at the seam connections and the phase maps of
  the chain.
* `Extraction.copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree`: the entries of
  `H^#`, `H̄^#` along the reduced covering legs.
* **`Extraction.copyFirstLegMap_comp_pairMap_shiftRows_weakenedSharpShift_of_agree`**: the shifts
  by `J_k^#`, `J̄_k^#` commute with the signed generator map on the legs admissible for a polymer.
* **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_of_agree`**,
  **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_of_agree`**: the
  clauses `i = 1, 2` of the ingredient `hV` of `map_chamberFiniteActivity_copyLift_seam`, from the
  agreement of the connections at `t = 0, 1`, the correspondence of the incoming activities and
  their legs (hypotheses, the print's own).

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge.Extraction

open OddCover Polymer

/-! ### The entries of an evaluation matrix along the reduced covering legs -/

/-- **The Hölder column of an evaluation matrix at a reduced covering pair** (QED3.tex 31a47c5
l.11389–11393): `(U_B(x, x') H(x', ·) - H(x, ·)) / D` at the reductions `x, x'` of the two
covering sites (`holderQuotient_mul_apply`). -/
theorem evalMatrix_holderQuotient_apply_coverPairProj {N Nu sc : ℕ} [NeZero N] {s : Type*}
    [DecidableEq s] [Fintype s] {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N) (B : Set (Fin 3 → ℤ)))
    (H : Matrix (ChamberSite N × s) ((Fin 3 → ZMod Nu) × s) ℂ) (D : HolderPair N sc → ℝ) (q : ℝ)
    (Bl : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (e : (Fin 3 → ZMod Nu) × s)
    (r : CoverPair B sc) (β' : s) :
    evalMatrix H (Matrix.holderQuotient (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D
        (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1)) e (Sum.inr (coverPairProj hB r, β')) =
      (pairTransport q Bl (latticeProj N (r.1.1.1 : Fin 3 → ℤ))
          (latticeProj N (r.1.2.1 : Fin 3 → ℤ)) *
          H ((latticeProj N (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β') e -
        H ((latticeProj N (r.1.1.1 : Fin 3 → ℤ), r.1.1.2), β') e) /
        (D (coverPairProj hB r) : ℂ) :=
  Matrix.holderQuotient_mul_apply (s := s) (fun x : HolderPair N sc ↦ x.1.1) (fun x ↦ x.1.2) D
    (fun x ↦ pairTransport q Bl x.1.1.1 x.1.2.1) H (coverPairProj hB r, β') e

/-- HYPOTHESES, said first: `hH`, the rows of the top torus are the signed pullback of the rows of
the smaller torus at EVERY row and column, with the signs `copySign` of the copies of `B`
(sites) and of `B_u` (unit labels); `hD`, the Hölder weights of a covering pair agree on the two
tori; `hU`, at a covering pair whose second row on the smaller torus is not zero, the transport
of the top torus times the signs of its two sites is the transport of the smaller torus.
**The entries of the evaluation matrix along the reduced covering legs** (QED3.tex 31a47c5, proof
of thm:rgcov-step-comparison l.13259–13267: the rows at ordinary fields and admissible pair
endpoints, "the finite pair rows give the same pair fields"): for every unit label `u` of the top
torus and every covering leg over `B`, `σ_u(u) H^#₁(pr u, λ₁ g) = σ(λ₂ g) H^#₂(u, λ₂ g)`, the
premises `hP`, `hQ` of `copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj`. An ordinary
column is a row of `H`; a Hölder column is `evalMatrix_holderQuotient_apply_coverPairProj`. -/
theorem copySign_mul_evalMatrix_holderQuotient_coverLegProj {T₁ T₂ Nu₁ Nu₂ sc : ℕ} [NeZero T₁]
    [NeZero T₂] (hT : T₁ ∣ T₂) (hNu : Nu₁ ∣ Nu₂) {Bu B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj T₁) (B : Set (Fin 3 → ℤ))) {s : Type*} [DecidableEq s]
    [Fintype s] (H₁ : Matrix (ChamberSite T₁ × s) ((Fin 3 → ZMod Nu₁) × s) ℂ)
    (H₂ : Matrix (ChamberSite T₂ × s) ((Fin 3 → ZMod Nu₂) × s) ℂ)
    (hH : ∀ r e, H₂ r e = copySign T₁ T₂ B r.1.1 * copySign Nu₁ Nu₂ Bu e.1 *
      H₁ ((torusReduce (Fin 3) hT r.1.1, r.1.2), r.2) (torusReduce (Fin 3) hNu e.1, e.2))
    (q : ℝ) (D₁ : HolderPair T₁ sc → ℝ) (D₂ : HolderPair T₂ sc → ℝ)
    (Bl₁ : LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ)
    (Bl₂ : LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ)
    (hD : ∀ r : CoverPair B sc,
      D₂ (coverPairProj (injOn_latticeProj_of_dvd hT hB) r) = D₁ (coverPairProj hB r))
    (hU : ∀ (r : CoverPair B sc) (β' : s) (e : (Fin 3 → ZMod Nu₁) × s),
      H₁ ((latticeProj T₁ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β') e ≠ 0 →
        copySign T₁ T₂ B (latticeProj T₂ (r.1.1.1 : Fin 3 → ℤ)) *
            copySign T₁ T₂ B (latticeProj T₂ (r.1.2.1 : Fin 3 → ℤ)) *
            pairTransport q Bl₂ (latticeProj T₂ (r.1.1.1 : Fin 3 → ℤ))
              (latticeProj T₂ (r.1.2.1 : Fin 3 → ℤ)) =
          pairTransport q Bl₁ (latticeProj T₁ (r.1.1.1 : Fin 3 → ℤ))
            (latticeProj T₁ (r.1.2.1 : Fin 3 → ℤ)))
    (u : (Fin 3 → ZMod Nu₂) × s) (lg : CoverLeg B sc s) :
    copySign Nu₁ Nu₂ Bu u.1 *
        evalMatrix H₁ (Matrix.holderQuotient (s := s) (fun x : HolderPair T₁ sc ↦ x.1.1)
          (fun x ↦ x.1.2) D₁ (fun x ↦ pairTransport q Bl₁ x.1.1.1 x.1.2.1))
          (torusReduce (Fin 3) hNu u.1, u.2) (coverLegProj hB lg) =
      copySign T₁ T₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hT hB) lg)) *
        evalMatrix H₂ (Matrix.holderQuotient (s := s) (fun x : HolderPair T₂ sc ↦ x.1.1)
          (fun x ↦ x.1.2) D₂ (fun x ↦ pairTransport q Bl₂ x.1.1.1 x.1.2.1)) u
          (coverLegProj (injOn_latticeProj_of_dvd hT hB) lg) := by
  have hB₂ := injOn_latticeProj_of_dvd hT hB
  rcases lg with ⟨v, β'⟩ | ⟨r, β'⟩
  · have hs := copySign_mul_self (N₁ := T₁) (mem_image_of_mem (latticeProj T₂) v.1.2)
    change copySign Nu₁ Nu₂ Bu u.1 *
        H₁ ((latticeProj T₁ (v.1 : Fin 3 → ℤ), v.2), β') (torusReduce (Fin 3) hNu u.1, u.2) =
      copySign T₁ T₂ B (latticeProj T₂ (v.1 : Fin 3 → ℤ)) *
        H₂ ((latticeProj T₂ (v.1 : Fin 3 → ℤ), v.2), β') u
    rw [hH]
    dsimp only
    rw [torusReduce_latticeProj hT]
    linear_combination (-(copySign Nu₁ Nu₂ Bu u.1 *
      H₁ ((latticeProj T₁ (v.1 : Fin 3 → ℤ), v.2), β') (torusReduce (Fin 3) hNu u.1, u.2))) * hs
  · have hs := copySign_mul_self (N₁ := T₁) (mem_image_of_mem (latticeProj T₂) r.1.1.1.2)
    have e2 : copySign T₁ T₂ B (latticeProj T₂ (r.1.1.1 : Fin 3 → ℤ)) *
          copySign T₁ T₂ B (latticeProj T₂ (r.1.2.1 : Fin 3 → ℤ)) *
          pairTransport q Bl₂ (latticeProj T₂ (r.1.1.1 : Fin 3 → ℤ))
            (latticeProj T₂ (r.1.2.1 : Fin 3 → ℤ)) *
          H₁ ((latticeProj T₁ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')
            (torusReduce (Fin 3) hNu u.1, u.2) =
        pairTransport q Bl₁ (latticeProj T₁ (r.1.1.1 : Fin 3 → ℤ))
            (latticeProj T₁ (r.1.2.1 : Fin 3 → ℤ)) *
          H₁ ((latticeProj T₁ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')
            (torusReduce (Fin 3) hNu u.1, u.2) := by
      by_cases h0 : H₁ ((latticeProj T₁ (r.1.2.1 : Fin 3 → ℤ), r.1.2.2), β')
          (torusReduce (Fin 3) hNu u.1, u.2) = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [hU r β' _ h0]
    change copySign Nu₁ Nu₂ Bu u.1 *
        evalMatrix H₁ (Matrix.holderQuotient (s := s) (fun x : HolderPair T₁ sc ↦ x.1.1)
          (fun x ↦ x.1.2) D₁ (fun x ↦ pairTransport q Bl₁ x.1.1.1 x.1.2.1))
          (torusReduce (Fin 3) hNu u.1, u.2) (Sum.inr (coverPairProj hB r, β')) =
      copySign T₁ T₂ B (latticeProj T₂ (r.1.1.1 : Fin 3 → ℤ)) *
        evalMatrix H₂ (Matrix.holderQuotient (s := s) (fun x : HolderPair T₂ sc ↦ x.1.1)
          (fun x ↦ x.1.2) D₂ (fun x ↦ pairTransport q Bl₂ x.1.1.1 x.1.2.1)) u
          (Sum.inr (coverPairProj hB₂ r, β'))
    rw [evalMatrix_holderQuotient_apply_coverPairProj,
      evalMatrix_holderQuotient_apply_coverPairProj, hH, hH, hD r]
    dsimp only
    rw [torusReduce_latticeProj hT, torusReduce_latticeProj hT]
    linear_combination (copySign Nu₁ Nu₂ Bu u.1 *
        H₁ ((latticeProj T₁ (r.1.1.1 : Fin 3 → ℤ), r.1.1.2), β')
          (torusReduce (Fin 3) hNu u.1, u.2) / (D₁ (coverPairProj hB r) : ℂ)) * hs -
      (copySign Nu₁ Nu₂ Bu u.1 / (D₁ (coverPairProj hB r) : ℂ)) * e2

/-! ### The signs of the copy and the transports at the seam connections -/

/-- **`copySign` at a site of the copy of `B` is the sign of the cover** ([CV1, §4.1]; QED3.tex
31a47c5 l.12925–12930): for a top side `T₂ = J T₁`, `J` odd, and a site `z` of `B` (the reduction
to `(ℤ/T₂)³` injective on `B`), `copySign` of the copy at the reduction of `z` is
`(-1)^{∑_μ ⌊(z_μ mod T₂) / T₁⌋}` (`latticeFermionSign_mul_latticeFermionSign_mul_eq_fermionSign`).
-/
theorem copySign_latticeProj_eq_neg_one_pow {T₁ T₂ J : ℕ} [NeZero J] [NeZero T₁] (hJ : Odd J)
    (hT : T₂ = J * T₁) {B : Finset (Fin 3 → ℤ)}
    (hB₂ : Set.InjOn (latticeProj T₂) (B : Set (Fin 3 → ℤ))) {z : Fin 3 → ℤ} (hz : z ∈ B) :
    copySign T₁ T₂ B (latticeProj T₂ z) = (-1 : ℂ) ^ ∑ μ, (latticeProj T₂ z μ).val / T₁ := by
  subst hT
  rw [copySign_latticeProj hB₂ hz, latticeFermionSign_mul_latticeFermionSign_mul_eq_fermionSign hJ,
    fermionSign]

/-- HYPOTHESES, said first: `z, z' ∈ B` with `2 |z'_μ - z_μ| < T₁ ≤ T₂`, the reduction to
`(ℤ/T₂)³` injective on `B`, `q ≠ 0`; `hF`: the seam-free connections have equal lifts on the links
of the six coordinate-order paths from `z` to `z'`.
**The transports of a covering pair at the seam connections of the two tori differ by the signs
of the copy** (QED3.tex 31a47c5 l.13266–13267, "the finite pair rows give the same pair fields";
the characters l.12925–12930): `σ(z) σ(z') U_{F₂ + A_χ}(pr₂ z, pr₂ z') = U_{F₁ + A_χ}(pr₁ z, pr₁
z')` at the antiperiodic seams `A_χ = seam (π / q)`, `σ = copySign`
(`pairTransport_add`, `pairTransport_seam_latticeProj`, `pairTransport_latticeProj_eq`). -/
theorem copySign_mul_copySign_mul_pairTransport_add_chamberSeamField {T₁ T₂ : ℕ} [NeZero T₁]
    [NeZero T₂] {q : ℝ} (hq : q ≠ 0) {B : Finset (Fin 3 → ℤ)}
    (hB₂ : Set.InjOn (latticeProj T₂) (B : Set (Fin 3 → ℤ)))
    (F₁ : LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) {z z' : Fin 3 → ℤ} (hz : z ∈ B)
    (hz' : z' ∈ B) (h₁ : ∀ μ, 2 * |z' μ - z μ| < (T₁ : ℤ)) (h₂ : ∀ μ, 2 * |z' μ - z μ| < (T₂ : ℤ))
    (hF : ∀ w ∈ contourFamily (z' - z),
      ∀ l ∈ pathLinks (fun ν ↦ (Pi.single ν 1 : Fin 3 → ℤ)) z w,
        F₁ (linkLatticeProj T₁ l) = F₂ (linkLatticeProj T₂ l)) :
    copySign T₁ T₂ B (latticeProj T₂ z) * copySign T₁ T₂ B (latticeProj T₂ z') *
        pairTransport q (F₂ + chamberSeamField T₂ fun _ ↦ Real.pi / q) (latticeProj T₂ z)
          (latticeProj T₂ z') =
      pairTransport q (F₁ + chamberSeamField T₁ fun _ ↦ Real.pi / q) (latticeProj T₁ z)
        (latticeProj T₁ z') := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hχ : ∀ ν : Fin 3, Complex.exp (Complex.I * q *
      ((fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q) (Set.powersetCard.ofSingleton ν) : ℝ)) =
        -1 := fun ν ↦ by
    have h : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [h, Complex.exp_pi_mul_I]
  have hs₁ : pairTransport q (chamberSeamField T₁ fun _ ↦ Real.pi / q) (latticeProj T₁ z)
      (latticeProj T₁ z') = latticeFermionSign T₁ z' * latticeFermionSign T₁ z :=
    pairTransport_seam_latticeProj (q := q) (α := fun _ ↦ Real.pi / q) hχ h₁
  have hs₂ : pairTransport q (chamberSeamField T₂ fun _ ↦ Real.pi / q) (latticeProj T₂ z)
      (latticeProj T₂ z') = latticeFermionSign T₂ z' * latticeFermionSign T₂ z :=
    pairTransport_seam_latticeProj (q := q) (α := fun _ ↦ Real.pi / q) hχ h₂
  have hC := latticeFermionSign_mul_self T₂ z
  have hC' := latticeFermionSign_mul_self T₂ z'
  rw [pairTransport_add, pairTransport_add, hs₁, hs₂, copySign_latticeProj hB₂ hz,
    copySign_latticeProj hB₂ hz', pairTransport_latticeProj_eq q h₁ h₂ hF]
  linear_combination (latticeFermionSign T₁ z * latticeFermionSign T₁ z' *
      pairTransport q F₂ (latticeProj T₂ z) (latticeProj T₂ z') * latticeFermionSign T₂ z *
      latticeFermionSign T₂ z) * hC' +
    (latticeFermionSign T₁ z * latticeFermionSign T₁ z' *
      pairTransport q F₂ (latticeProj T₂ z) (latticeProj T₂ z')) * hC

/-! ### The weakened mean fields at the seam connections of the chain, at every row and column -/

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- HYPOTHESES, said first. Sizes: `N₂ = J N₁` with `J` odd, cubes of side `s_c`
(`s_c K_i = L^k N_i`), `L L^k ∣ s_c` with odd quotient, `3 s_c + L L^k ≤ L^k N₁`,
`4 L L^k < s_c`, `L` odd, `L ∣ N_i`; aligned coarse blocks `π_i`. The common lift: the reductions
injective on `B_u` and on `B`, the sites over the cubes of `Ỹ` in `B`, their blocks in `B_u`,
`P̃ ⊆ Ỹ`, `Ỹ` of spread at most `K₁ - 2`. `hF`: the seam-free connections have equal lifts on
the links based at the sites over `P̃` (QED3.tex 31a47c5 prop:rgcov-supported-rows
l.13121–13124). The parameters vanish off the reductions of `P̃` and agree along the lift
(l.13115–13116). Nothing else: no analytic premise.
**The weakened mean fields of the top torus are the signed pullbacks at the seam connections,
at every row and column, at the phase maps of the chain** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13259–13265 at `k ≥ 1`): `H₂(t₂)(r, e) = σ(r) σ_u(e) H₁(t₁)(pr r,
pr e)` and the same for `H̄` (any `V`, `V'`), at `B_i = F_i + A_χ` (`α = π / q`), the fine phases
`e^{i q τ_k B_i}` (`nestedPhaseMap`) and the coarse phases `e^{i q τ B_i(z', z)}`
(`coarseTransportMap`), `σ = copySign` of the copy of `B`, `σ_u = copySign` of the copy of `B_u`.
`weakenedMeanField_apply_eq_signs_mul_of_cover`, `barWeakenedMeanField_apply_eq_signs_mul_of_cover`
at the unit blocks `torusBlockIndex (L^k) N_i`; the seams differ by the sign gauge of the cover
(`expLinkC_add_chamberSeamField_signedPullback_apply_of_eq`), the phases agree
(`expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree`,
`expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree`), the signs are
`copySign_latticeProj_eq_neg_one_pow`, `copySign_torusBlockIndex_eq_of_cubeIndex_mem`, and the
copies are separated (`exists_cubeIndex_mem_of_copySign_ne_zero`, the injectivity on `B`). -/
theorem weakenedMeanField_apply_eq_copySign_mul_of_agree
    {L k N₁ N₂ J K₁ K₂ sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁)
    (hK₂ : sc * K₂ = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (M q : ℝ) (hq : q ≠ 0) (a b' : ℝ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (F₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (hF : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), latticeCoarse sc l.site ∈ Pt → F₁ (linkLatticeProj
        (L ^ k * N₁) l) = F₂ (linkLatticeProj (L ^ k * N₂) l))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ Pt, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) :
    (∀ (r : ChamberSite (L ^ k * N₂) × s) (e : (Fin 3 → ZMod N₂) × s), weakenedMeanField γ w ρ
        (ZMod.torusCast (L ^ k * N₂)) L (L ^ k) (torusBlockIndex (L ^ k) N₂) M sc Γ cubeNeighbours
        π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂) (fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a
        b' (expLinkC q fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k *
        N₂)) L k ZMod.torusLift) fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c)) t₂ r e = copySign (L ^ k * N₁) (L ^ k * N₂) B r.1.1 *
        copySign N₁ N₂ Bu e.1 * weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k)
        (torusBlockIndex (L ^ k) N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₁)) L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦
        Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) t₁
        ((torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) r.1.1, r.1.2), r.2) (torusReduce (Fin 3)
        hN e.1, e.2)) ∧ ∀ (V V' : Matrix s s ℂ) (r : ChamberSite (L ^ k * N₂) × s) (e : (Fin 3 →
        ZMod N₂) × s), barWeakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (L ^ k)
        (torusBlockIndex (L ^ k) N₂) M sc Γ cubeNeighbours π₂ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₂)) L k N₂) (fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦
        Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) V
        V' t₂ r e = copySign (L ^ k * N₁) (L ^ k * N₂) B r.1.1 * copySign N₁ N₂ Bu e.1 *
        barWeakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k) (torusBlockIndex (L ^ k)
        N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁))
        L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₁ + chamberSeamField (L ^
        k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) V
        V' t₁ ((torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) r.1.1, r.1.2), r.2) (torusReduce
        (Fin 3) hN e.1, e.2) := by
  have hT : L ^ k * N₂ = J * (L ^ k * N₁) := by rw [hN₂]; ring
  have hK : K₂ = J * K₁ :=
    Nat.eq_of_mul_eq_mul_left (NeZero.pos sc) (by rw [hK₂, hT, ← hK₁]; ring)
  have hX₁ : ∀ c ∈ Pt, ∀ c' ∈ Pt, ∀ ν, |c ν - c' ν| + 2 ≤ (K₁ : ℤ) := fun c hc c' hc' ν ↦ hYt c (hPt
      hc) c' (hPt hc') ν
  have hK₁₂ : (K₁ : ℤ) ≤ K₂ := by
    have h : K₁ ≤ K₂ := by rw [hK]; exact Nat.le_mul_of_pos_left K₁ (NeZero.pos J)
    exact_mod_cast h
  have hX₂ : ∀ c ∈ Pt, ∀ c' ∈ Pt, ∀ ν, |c ν - c' ν| + 2 ≤ (K₂ : ℤ) := fun c hc c' hc' ν ↦ (hX₁ c hc
      c' hc' ν).trans hK₁₂
  have htc : ∀ (N : ℕ) (x : Fin 3 → ℤ), ZMod.torusCast N x = latticeProj N x := fun N x ↦ by
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]
  have himg : ∀ K : ℕ, Pt.image (latticeProj K) = Pt.image (ZMod.torusCast K) := fun K ↦
      Finset.image_congr fun x _ ↦ (htc K x).symm
  have hcube₁ : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt → cubeIndex sc K₁ (ZMod.torusCast (L
      ^ k * N₁) x) ∈ Pt.image (latticeProj K₁) := fun x hx ↦ by
    rw [htc, cubeIndex_latticeProj hK₁]
    exact mem_image_of_mem _ hx
  have hcube₂ : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt → cubeIndex sc K₂ (ZMod.torusCast (L
      ^ k * N₂) x) ∈ Pt.image (latticeProj K₂) := fun x hx ↦ by
    rw [htc, cubeIndex_latticeProj hK₂]
    exact mem_image_of_mem _ hx
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hχ : ∀ ν : Fin 3, Complex.exp (Complex.I * q * ((fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi
      / q) (Set.powersetCard.ofSingleton ν) : ℝ)) = -1 := fun ν ↦ by
    have h : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [h, Complex.exp_pi_mul_I]
  have hβ₁ : IsTorusBlocks (L ^ k) (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₁) :=
      isTorusBlocks_torusCoarse (L ^ k) N₁
  have hβ₂ : IsTorusBlocks (L ^ k) (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₂) :=
      isTorusBlocks_torusCoarse (L ^ k) N₂
  have hs₁ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₁) := surjective_torusCoarse (L
      ^ k) N₁
  have hs₂ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₂) := surjective_torusCoarse (L
      ^ k) N₂
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hmemB : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt → x ∈ B := fun x hx ↦ hBY x (hPt hx)
  have hFtop : ∀ (x : Fin 3 → ZMod (L ^ k * N₂)) (μ : Fin 3), cubeIndex sc K₂ x ∈ Pt.image
      (latticeProj K₂) → F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) x, μ⟩ :=
      fun x μ hx ↦ by
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK₂ hyx.symm
    rw [torusReduce_latticeProj]
    exact (hF ⟨z, μ⟩ (hz.symm ▸ hy : latticeCoarse sc z ∈ Pt)).symm
  have hN3₂ : 3 * sc + L * L ^ k ≤ L ^ k * N₂ := hN3.trans (Nat.mul_le_mul_left (L ^ k)
      (Nat.le_of_dvd (NeZero.pos N₂) hN))
  rw [himg K₁] at ht₁
  rw [himg K₂] at ht₂
  refine ⟨fun r e ↦ ?_, fun V V' r e ↦ ?_⟩
  · refine weakenedMeanField_apply_eq_signs_mul_of_cover (n := 2) γ w ρ hK₁ hK₂ (mul_dvd_mul_left (L
      ^ k) hN) hdvd hodd hsc hN3 hN3₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ a b' hX₁ hX₂ (fun x hx μ ↦ ?_)
      (fun x hx σ ↦ ?_) (fun x hx ↦ ?_) ht₁ ht₂ (fun p hp ↦ ?_) (bp := torusReduce (Fin 3) hN) (fun
      y ↦ torusBlockIndex_torusReduce hN y) (σs := copySign (L ^ k * N₁) (L ^ k * N₂) B) (σu :=
      copySign N₁ N₂ Bu) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy h ↦ ?_) (fun c hc h ↦ ?_) r e
    · have h := expLinkC_add_chamberSeamField_signedPullback_apply_of_eq (q := q) (αχ := fun _ ↦
        Real.pi / q) hT (mul_dvd_mul_left (L ^ k) hN) hJ hχ F₁ F₂ (hFtop (ZMod.torusCast (L ^ k *
        N₂) x) μ (hcube₂ x hx))
      rw [torusReduce_torusCast] at h
      exact h
    · have h := expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree hN₂ hN hL ((dvd_mul_left
        (L ^ k) L).trans hdvd) q (fun _ ↦ Real.pi / q) F₁ F₂ hFtop (ZMod.torusCast (L ^ k * N₂) x,
        σ) (hcube₂ x hx)
      dsimp only at h
      rw [torusReduce_torusCast] at h
      exact h
    · have h := expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree hN hLN₁ hLN₂ hdvd q
        (fun _ ↦ Real.pi / q) F₁ F₂ hπ₂ hFtop (torusBlockIndex (L ^ k) N₂ (ZMod.torusCast (L ^ k *
        N₂) x)) (ZMod.torusCast (L ^ k * N₂) x) rfl (hcube₂ x hx)
      rw [← torusBlockIndex_torusReduce hN, torusReduce_torusCast] at h
      exact h
    · rw [htc, htc]
      exact ht p hp
    · rw [htc]
      exact copySign_latticeProj_eq_neg_one_pow hJ hT hB₂ (hmemB x hx)
    · exact copySign_torusBlockIndex_eq_of_cubeIndex_mem hJ hN₂ hK₂ hBu hBY hBBu hPt (hcube₂ x hx)
    · obtain ⟨z, hzB, rfl⟩ := mem_image.1 (mem_of_copySign_ne_zero hy)
      obtain ⟨x, hx, hxy⟩ := h
      rw [torusReduce_latticeProj, htc] at hxy
      have hxz : x = z := hB (mem_coe.2 (hmemB x hx)) (mem_coe.2 hzB) hxy
      exact ⟨x, hx, by rw [htc, hxz]⟩
    · obtain ⟨x, hx, hxc⟩ := h
      obtain ⟨v, hvc, hv⟩ := exists_cubeIndex_mem_of_copySign_ne_zero hN hK₁ hK₂ hBu hBY hBBu hPt hc
          ⟨_, hxc, hcube₁ x hx⟩
      obtain ⟨y, hy, hyv⟩ := mem_image.1 hv
      obtain ⟨z, rfl, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK₂ hyv.symm
      exact ⟨z, hy, by rw [htc]; exact hvc⟩
  · refine barWeakenedMeanField_apply_eq_signs_mul_of_cover (n := 2) γ w ρ hK₁ hK₂ (mul_dvd_mul_left
      (L ^ k) hN) hdvd hodd hsc hN3 hN3₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ a b' hX₁ hX₂ (fun x hx μ ↦ ?_)
      (fun x hx σ ↦ ?_) (fun x hx ↦ ?_) V V' ht₁ ht₂ (fun p hp ↦ ?_) (bp := torusReduce (Fin 3) hN)
      (fun y ↦ torusBlockIndex_torusReduce hN y) (σs := copySign (L ^ k * N₁) (L ^ k * N₂) B) (σu :=
      copySign N₁ N₂ Bu) (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy h ↦ ?_) (fun c hc h ↦ ?_) r e
    · have h := expLinkC_add_chamberSeamField_signedPullback_apply_of_eq (q := q) (αχ := fun _ ↦
        Real.pi / q) hT (mul_dvd_mul_left (L ^ k) hN) hJ hχ F₁ F₂ (hFtop (ZMod.torusCast (L ^ k *
        N₂) x) μ (hcube₂ x hx))
      rw [torusReduce_torusCast] at h
      exact h
    · have h := expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree hN₂ hN hL ((dvd_mul_left
        (L ^ k) L).trans hdvd) q (fun _ ↦ Real.pi / q) F₁ F₂ hFtop (ZMod.torusCast (L ^ k * N₂) x,
        σ) (hcube₂ x hx)
      dsimp only at h
      rw [torusReduce_torusCast] at h
      exact h
    · have h := expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree hN hLN₁ hLN₂ hdvd q
        (fun _ ↦ Real.pi / q) F₁ F₂ hπ₂ hFtop (torusBlockIndex (L ^ k) N₂ (ZMod.torusCast (L ^ k *
        N₂) x)) (ZMod.torusCast (L ^ k * N₂) x) rfl (hcube₂ x hx)
      rw [← torusBlockIndex_torusReduce hN, torusReduce_torusCast] at h
      exact h
    · rw [htc, htc]
      exact ht p hp
    · rw [htc]
      exact copySign_latticeProj_eq_neg_one_pow hJ hT hB₂ (hmemB x hx)
    · exact copySign_torusBlockIndex_eq_of_cubeIndex_mem hJ hN₂ hK₂ hBu hBY hBBu hPt (hcube₂ x hx)
    · obtain ⟨z, hzB, rfl⟩ := mem_image.1 (mem_of_copySign_ne_zero hy)
      obtain ⟨x, hx, hxy⟩ := h
      rw [torusReduce_latticeProj, htc] at hxy
      have hxz : x = z := hB (mem_coe.2 (hmemB x hx)) (mem_coe.2 hzB) hxy
      exact ⟨x, hx, by rw [htc, hxz]⟩
    · obtain ⟨x, hx, hxc⟩ := h
      obtain ⟨v, hvc, hv⟩ := exists_cubeIndex_mem_of_copySign_ne_zero hN hK₁ hK₂ hBu hBY hBBu hPt hc
          ⟨_, hxc, hcube₁ x hx⟩
      obtain ⟨y, hy, hyv⟩ := mem_image.1 hv
      obtain ⟨z, rfl, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK₂ hyv.symm
      exact ⟨z, hy, by rw [htc]; exact hvc⟩

/-! ### The entries of `H^#`, `H̄^#` along the reduced covering legs -/

/-- HYPOTHESES, said first: the sizes and the common lift of
`weakenedMeanField_apply_eq_copySign_mul_of_agree`, with `B` containing the sites over the cubes
at distance at most one from `Ỹ` (the cubes that carry the admissible pair endpoints, QED3.tex
31a47c5 l.13100–13102, l.13259–13261); `hF`: the seam-free connections have equal lifts on the
links based within one cube of `Ỹ` (the hypothesis of `AgreeOnFlat`, l.13095–13097); the
parameters vanish off the reductions of `P̃ ⊆ Ỹ` and agree along the lift. No analytic premise.
**The entries of the evaluation matrices `H^#`, `H̄^#` of the two tori along the reduced covering
legs** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13267 at `k ≥ 1`: the rows
"used by ordinary fields and admissible pair endpoints", "the finite pair rows give the same
pair fields"): for every unit label `u` of the top torus and every covering leg over `B`,
`σ_u(u) H^#₁(pr u, λ₁ g) = σ(λ₂ g) H^#₂(u, λ₂ g)`, and the same for `H̄^#` at the transports of
`-B_i` (any `V`, `V'`): the premises `hP`, `hQ` of
`copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj` at one connection. The rows are
`weakenedMeanField_apply_eq_copySign_mul_of_agree`; the Hölder weights agree
(`torusSupDist_latticeProj`); a covering pair whose second row is not zero has its second site
over `P̃` (`exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero`), so its six-path links
lie within one cube of `Ỹ` (`abs_latticeCoarse_site_sub_le_one_of_mem_pathLinks`) and the
transports differ by the signs of the copy
(`copySign_mul_copySign_mul_pairTransport_add_chamberSeamField`; `pairTransport_neg_eq_inv`). -/
theorem copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree
    {L k N₁ N₂ J K₁ K₂ sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁)
    (hK₂ : sc * K₂ = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (M q : ℝ) (hq : q ≠ 0) (a b' α : ℝ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (F₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (hF : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → F₁ (linkLatticeProj (L ^ k * N₁) l) = F₂ (linkLatticeProj (L ^ k * N₂) l))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ Pt, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) :
    (∀ (u : (Fin 3 → ZMod N₂) × s) (lg : CoverLeg B sc s), copySign N₁ N₂ Bu u.1 * evalMatrix
        (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k) (torusBlockIndex (L ^ k)
        N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁))
        L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₁ + chamberSeamField (L ^
        k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        t₁) (Matrix.holderQuotient (s := s) (fun x : HolderPair (L ^ k * N₁) sc ↦ x.1.1) (fun x ↦
        x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
        (fun x ↦ pairTransport q (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) x.1.1.1
        x.1.2.1)) (torusReduce (Fin 3) hN u.1, u.2) (coverLegProj hB lg) = copySign (L ^ k * N₁) (L
        ^ k * N₂) B (legSite (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN)
        hB) lg)) * evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (L ^ k)
        (torusBlockIndex (L ^ k) N₂) M sc Γ cubeNeighbours π₂ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₂)) L k N₂) (fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦
        Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        t₂) (Matrix.holderQuotient (s := s) (fun x : HolderPair (L ^ k * N₂) sc ↦ x.1.1) (fun x ↦
        x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
        (fun x ↦ pairTransport q (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) x.1.1.1
        x.1.2.1)) u (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB) lg)) ∧
        ∀ (V V' : Matrix s s ℂ) (u : (Fin 3 → ZMod N₂) × s) (lg : CoverLeg B sc s), copySign N₁ N₂
        Bu u.1 * evalMatrix (barWeakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k)
        (torusBlockIndex (L ^ k) N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₁)) L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦
        Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) V
        V' t₁) (Matrix.holderQuotient (s := s) (fun x : HolderPair (L ^ k * N₁) sc ↦ x.1.1) (fun x ↦
        x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
        (fun x ↦ pairTransport q (-(F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)) x.1.1.1
        x.1.2.1)) (torusReduce (Fin 3) hN u.1, u.2) (coverLegProj hB lg) = copySign (L ^ k * N₁) (L
        ^ k * N₂) B (legSite (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN)
        hB) lg)) * evalMatrix (barWeakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (L ^ k)
        (torusBlockIndex (L ^ k) N₂) M sc Γ cubeNeighbours π₂ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₂)) L k N₂) (fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦
        Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) V
        V' t₂) (Matrix.holderQuotient (s := s) (fun x : HolderPair (L ^ k * N₂) sc ↦ x.1.1) (fun x ↦
        x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
        (fun x ↦ pairTransport q (-(F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)) x.1.1.1
        x.1.2.1)) u (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB) lg) :=
        by
  have hsc0 : 0 < sc := NeZero.pos sc
  have h2 : 2 * sc < L ^ k * N₁ := lt_of_lt_of_le (by omega) ((Nat.le_add_right (3 * sc) (L * L ^
      k)).trans hN3)
  have hT₁₂ : L ^ k * N₁ ≤ L ^ k * N₂ := Nat.mul_le_mul_left (L ^ k) (Nat.le_of_dvd (NeZero.pos N₂)
      hN)
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hBYw : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B := fun z hz ↦ hBY z _ hz fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one
  have hFw : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), latticeCoarse sc l.site ∈ Pt → F₁
      (linkLatticeProj (L ^ k * N₁) l) = F₂ (linkLatticeProj (L ^ k * N₂) l) := fun l hl ↦ hF l ⟨_,
      hPt hl, fun μ ↦ by rw [sub_self, abs_zero]; exact zero_le_one⟩
  have hA := weakenedMeanField_apply_eq_copySign_mul_of_agree γ w ρ hN hJ hN₂ hK₁ hK₂ hdvd hodd hN3
      hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ M q hq a b' hBu hB hBYw hBBu hPt hYt F₁ F₂ hFw ht₁ ht₂ ht
  have htc : ∀ (N : ℕ) (x : Fin 3 → ℤ), ZMod.torusCast N x = latticeProj N x := fun N x ↦ by
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]
  have ht₁' : ∀ a, a ∉ Pt.image (ZMod.torusCast K₁) → t₁ a = 0 := fun a ha ↦ ht₁ a (by rwa
      [Finset.image_congr fun x _ ↦ (htc K₁ x).symm])
  have hdz : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.1.1 : Fin 3 → ℤ) μ - (r.1.2.1 : Fin 3 →
      ℤ) μ| < ((L ^ k * N₁ : ℕ) : ℤ) := fun r μ ↦ by
    have h1 := r.2.2 μ
    have h3 : ((2 * sc : ℕ) : ℤ) < ((L ^ k * N₁ : ℕ) : ℤ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat] at h3
    linarith
  have hdz₂ : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.1.1 : Fin 3 → ℤ) μ - (r.1.2.1 : Fin 3 →
      ℤ) μ| < ((L ^ k * N₂ : ℕ) : ℤ) := fun r μ ↦ (hdz r μ).trans_le (by exact_mod_cast hT₁₂)
  have hd : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.2.1 : Fin 3 → ℤ) μ - (r.1.1.1 : Fin 3 → ℤ)
      μ| < ((L ^ k * N₁ : ℕ) : ℤ) := fun r μ ↦ by
    rw [abs_sub_comm]
    exact hdz r μ
  have hd₂ : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.2.1 : Fin 3 → ℤ) μ - (r.1.1.1 : Fin 3 →
      ℤ) μ| < ((L ^ k * N₂ : ℕ) : ℤ) := fun r μ ↦ by
    rw [abs_sub_comm]
    exact hdz₂ r μ
  have hD : ∀ r : CoverPair B sc, (fun x : HolderPair (L ^ k * N₂) sc ↦ (max (ZMod.torusSupDist
      x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (coverPairProj hB₂ r) = (fun x : HolderPair
      (L ^ k * N₁) sc ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
      (coverPairProj hB r) := fun r ↦ by
    change (max (ZMod.torusSupDist (latticeProj (L ^ k * N₂) (r.1.1.1 : Fin 3 → ℤ)) (latticeProj (L
        ^ k * N₂) (r.1.2.1 : Fin 3 → ℤ)) : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α = (max (ZMod.torusSupDist
        (latticeProj (L ^ k * N₁) (r.1.1.1 : Fin 3 → ℤ)) (latticeProj (L ^ k * N₁) (r.1.2.1 : Fin 3
        → ℤ)) : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α
    rw [torusSupDist_latticeProj (hdz₂ r), torusSupDist_latticeProj (hdz r)]
  have hUkey : ∀ r : CoverPair B sc, latticeCoarse sc (r.1.2.1 : Fin 3 → ℤ) ∈ Pt → copySign (L ^ k *
      N₁) (L ^ k * N₂) B (latticeProj (L ^ k * N₂) (r.1.1.1 : Fin 3 → ℤ)) * copySign (L ^ k * N₁) (L
      ^ k * N₂) B (latticeProj (L ^ k * N₂) (r.1.2.1 : Fin 3 → ℤ)) * pairTransport q (F₂ +
      chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (latticeProj (L ^ k * N₂) (r.1.1.1 : Fin 3
      → ℤ)) (latticeProj (L ^ k * N₂) (r.1.2.1 : Fin 3 → ℤ)) = pairTransport q (F₁ +
      chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (latticeProj (L ^ k * N₁) (r.1.1.1 : Fin 3
      → ℤ)) (latticeProj (L ^ k * N₁) (r.1.2.1 : Fin 3 → ℤ)) := fun r hP ↦
      copySign_mul_copySign_mul_pairTransport_add_chamberSeamField hq hB₂ F₁ F₂ r.1.1.1.2 r.1.2.1.2
      (hd r) (hd₂ r) fun w hw l hl ↦ hF l ⟨_, hPt hP,
      abs_latticeCoarse_site_sub_le_one_of_mem_pathLinks (M := sc) r.2.2 hw hl⟩
  have hover : ∀ (r : CoverPair B sc) (x₀ : Fin 3 → ℤ), (fun ν ↦ x₀ ν / (sc : ℤ)) ∈ Pt →
      ZMod.torusCast (L ^ k * N₁) x₀ = latticeProj (L ^ k * N₁) (r.1.2.1 : Fin 3 → ℤ) →
      latticeCoarse sc (r.1.2.1 : Fin 3 → ℤ) ∈ Pt := fun r x₀ hx₀ he ↦ by
    have hxz : x₀ = (r.1.2.1 : Fin 3 → ℤ) := hB (mem_coe.2 (hBYw x₀ (hPt hx₀))) (mem_coe.2
        r.1.2.1.2) ((htc _ x₀).symm.trans he)
    rw [← hxz]
    exact hx₀
  refine ⟨fun u lg ↦ ?_, fun V V' u lg ↦ ?_⟩
  · refine copySign_mul_evalMatrix_holderQuotient_coverLegProj (mul_dvd_mul_left (L ^ k) hN) hN hB _
      _ hA.1 q _ _ _ _ hD (fun r β' e hne ↦ ?_) u lg
    obtain ⟨x₀, hx₀, hx₀e⟩ := (exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero γ w ρ hK₁ _ M
        Γ π₁ _ a b' _ _ ht₁' hne).1
    exact hUkey r (hover r x₀ hx₀ hx₀e)
  · refine copySign_mul_evalMatrix_holderQuotient_coverLegProj (mul_dvd_mul_left (L ^ k) hN) hN hB _
      _ (hA.2 V V') q _ _ _ _ hD (fun r β' e hne ↦ ?_) u lg
    obtain ⟨x₀, hx₀, hx₀e⟩ := (exists_torusCast_eq_of_barWeakenedMeanField_apply_ne_zero γ w ρ hK₁ _
        M Γ π₁ _ a b' _ _ V V' ht₁' hne).1
    have hk := hUkey r (hover r x₀ hx₀ hx₀e)
    have hc := copySign_mul_self (N₁ := L ^ k * N₁) (mem_image_of_mem (latticeProj (L ^ k * N₂))
        r.1.1.1.2)
    have hc' := copySign_mul_self (N₁ := L ^ k * N₁) (mem_image_of_mem (latticeProj (L ^ k * N₂))
        r.1.2.1.2)
    rw [pairTransport_neg_eq_inv, pairTransport_neg_eq_inv, ← hk, mul_inv, mul_inv,
        inv_eq_of_mul_eq_one_right hc, inv_eq_of_mul_eq_one_right hc']

/-! ### The shifts by `J_k^#`, `J̄_k^#` along the signed generator map -/

/-- HYPOTHESES, said first: the sizes and the common lift of
`copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree`; a polymer `X` in the
reduction of `Ỹ`; TWO pairs of seam-free connections `(F₁, F₂)`, `(F₁', F₂')` (in the step:
`A_i + 𝒞_i` and `A_i + 𝒞_i + Z_i(s')`, the connections `B_i(t)` at `t = 0, 1`, QED3.tex
31a47c5 l.13256) with equal lifts on the links based within one cube of `Ỹ`; the fermion
parameters vanish off the reductions of `P̃ ⊆ Ỹ` and agree along the lift. No analytic premise.
**The shifts by `J_k^#`, `J̄_k^#` commute with the signed generator map on the legs admissible
for a polymer, at the phase maps of the chain** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13259–13267 at `k ≥ 1`: "`t = 0, 1` give the same `J_k^#`"): for `v`
in the span of the legs admissible for `X`, `copyFirstLegMap` carries the shift of `v` by
`J^# = H^#(s'', B') - H^#(s'', B)`, `J̄^# = H̄^#(s'', B') - H̄^#(s'', B)` of the smaller torus
(`weakenedSharpShift`, `barWeakenedSharpShift` at the seam connections) to the shift of
`copyFirstLegMap v` by those of the top torus: the premise `hJ` of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_of_shift` and of its form at `i = 2`
(`copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj` with the entries of
`copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree` at both connections). -/
theorem copyFirstLegMap_comp_pairMap_shiftRows_weakenedSharpShift_of_agree
    {L k N₁ N₂ J K₁ K₂ sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁)
    (hK₂ : sc * K₂ = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (F₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (hF : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → F₁ (linkLatticeProj (L ^ k * N₁) l) = F₂ (linkLatticeProj (L ^ k * N₂) l))
    (F₁' : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂' : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (hF' : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ|
        ≤ 1) → F₁' (linkLatticeProj (L ^ k * N₁) l) = F₂' (linkLatticeProj (L ^ k * N₂) l))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ Pt, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) :
    ∀ v ∈ supportSpan ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s | IsActivityLeg
        (ZMod.torusCast (L ^ k * N₁)) sc K₁ X ξ}), ((copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN)
        hN Bu B sc s) ∘ₗ pairMap (shiftRows activityLegSet (weakenedSharpShift (sc := sc) γ w ρ
        (ZMod.torusCast (L ^ k * N₁)) L (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap
        (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q a b' α (L ^ k) (F₁' + chamberSeamField (L ^ k * N₁)
        fun _ ↦ Real.pi / q) (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) t₁))
        (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ (ZMod.torusCast (L ^ k *
        N₁)) L (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k
        ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q
        a b' α (L ^ k) V V' (F₁' + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) t₁))) v = (pairMap (shiftRows
        activityLegSet (weakenedSharpShift (sc := sc) γ w ρ (ZMod.torusCast (L ^ k * N₂)) L
        (torusBlockIndex (L ^ k) N₂) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k
        ZMod.torusLift) π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q
        a b' α (L ^ k) (F₂' + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) t₂)) (shiftRows activityLegSet
        (barWeakenedSharpShift (sc := sc) γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (torusBlockIndex (L
        ^ k) N₂) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) π₂ (expPhaseC
        q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q a b' α (L ^ k) V V' (F₂' +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (F₂ + chamberSeamField (L ^ k * N₂) fun _
        ↦ Real.pi / q) t₂)) ∘ₗ copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s) v := by
  intro v hv
  have hsc0 : 0 < sc := NeZero.pos sc
  have h2 : 2 * sc < L ^ k * N₁ := lt_of_lt_of_le (by omega) ((Nat.le_add_right (3 * sc) (L * L ^
      k)).trans hN3)
  have hE := copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree γ w ρ hN hJ hN₂ hK₁ hK₂
      hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ (m + ρ / 2 * ∑ i, w i) q hq a b' α hBu hB hBY
      hBBu hPt hYt F₁ F₂ hF ht₁ ht₂ ht
  have hE' := copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree γ w ρ hN hJ hN₂ hK₁
      hK₂ hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ (m + ρ / 2 * ∑ i, w i) q hq a b' α hBu hB
      hBY hBBu hPt hYt F₁' F₂' hF' ht₁ ht₂ ht
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  unfold weakenedSharpShift barWeakenedSharpShift
  refine copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj (mul_dvd_mul_left (L ^ k) hN) hN hK₁
      Bu hB hBY h2 hX _ _ _ _ (fun u lg ↦ ?_) (fun u lg ↦ ?_) hv
  · rw [Matrix.sub_apply, Matrix.sub_apply, mul_sub, mul_sub]
    exact congrArg₂ (· - ·) (hE'.1 u lg) (hE.1 u lg)
  · rw [Matrix.sub_apply, Matrix.sub_apply, mul_sub, mul_sub]
    exact congrArg₂ (· - ·) (hE'.2 V V' u lg) (hE.2 V V' u lg)

/-! ### The clauses `i = 1, 2` of the ingredient `hV` -/

/-- HYPOTHESES, said first. The sizes and the common lift of
`copyFirstLegMap_comp_pairMap_shiftRows_weakenedSharpShift_of_agree` (`B` over the cubes at
distance at most one from `Ỹ`), a polymer `X` in the reduction of `Ỹ`, parameters whose fermion
part vanishes off the reductions of `P̃ ⊆ Ỹ` and agrees along the lift (QED3.tex 31a47c5
l.13115–13116). `h0`, `h1`: the seam-free connections `A_i + 𝒞_i` and `A_i + 𝒞_i + Z_i(s')`
(`B_i(t)` at `t = 0, 1`, l.13256) have equal lifts on the links based within one cube of `Ỹ`
(l.13095–13097; at the projected photon family `h1` follows from `h0`, l.13249–13254).
`hsupp`: the incoming activity of the smaller torus at the shifted pair is a polynomial in the
legs admissible for `X` (the activity space, NLM1 §2.2). `hE0`, `hEZ`: the incoming activities
correspond at `X` and its cube lift under the signed generator map, at `(A_i, 𝒞_i)` and at
`(A_i + Z_i(s'), 𝒞_i)` (l.13268–13269; theorems of
`Renormalization/ChamberIncomingRemainderCopyLift` at the incoming remainder of the flow). No
analytic premise.
**The clause `i = 1` of the ingredient `hV` of `map_chamberFiniteActivity_copyLift_seam`, at the
phase maps of the chain** (NLM1 eq:rgnl-G2; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13259–13269 at `k ≥ 1`): `copyFirstAlgMap` carries `G₂(σ₁, X)` of the smaller torus to
`G₂(σ₂, copyLift '' X)` of the top torus, at the seam connections
(`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_of_shift` with the shift commutation
`copyFirstLegMap_comp_pairMap_shiftRows_weakenedSharpShift_of_agree`). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_of_agree
    {L k N₁ N₂ J K₁ K₂ K₁' K₂' sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁]
        [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁)
    (hK₂ : sc * K₂ = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N₁))
        (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁)
        ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N₂))
        (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod K₂) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂)
        ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → σ₁ (.inr a) = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → σ₂ (.inr a) = 0)
    (ht : ∀ p ∈ Pt, σ₁ (.inr (latticeProj K₁ p)) = σ₂ (.inr (latticeProj K₂ p)))
    (h0 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * N₁) l) = (𝒜₂ + 𝒞₂) (linkLatticeProj (L ^ k * N₂)
        l))
    (h1 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → (𝒜₁ + 𝒞₁ + Z₁ fun i ↦ σ₁ (.inl i)) (linkLatticeProj (L ^ k * N₁) l) = (𝒜₂ + 𝒞₂ + Z₂ fun
        i ↦ σ₂ (.inl i)) (linkLatticeProj (L ^ k * N₂) l))
    (hsupp : E₁ X (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) + Z₁ fun i ↦ σ₁ (.inl
        i), 𝒞₁) ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s | IsActivityLeg
        (ZMod.torusCast (L ^ k * N₁)) sc K₁ X ξ}))
    (hE0 : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s) (E₁ X
        (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q), 𝒞₁)) = E₂ (X.image (copyLift hK
        Yt)) (𝒜₂ + (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q), 𝒞₂))
    (hEZ : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s) (E₁ X
        (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) + Z₁ fun i ↦ σ₁ (.inl i), 𝒞₁)) =
        E₂ (X.image (copyLift hK Yt)) (𝒜₂ + (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) + Z₂
        fun i ↦ σ₂ (.inl i), 𝒞₂)) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s (ExteriorAlgebra.map (LinearMap.inr ℂ
        (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _) (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k
        * N₁)) L (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k
        ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q
        a b' α (L ^ k) V V' Z₁ (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)) 𝒞₁ E₁ y₁ 1
        X σ₁)) = ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (torusBlockIndex (L ^ k) N₂) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) π₂ (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q a b' α (L ^ k) V V' Z₂ (𝒜₂ +
        (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)) 𝒞₂ E₂ y₂ 1 (X.image (copyLift hK Yt))
        σ₂) := by
  have hC := copyFirstLegMap_comp_pairMap_shiftRows_weakenedSharpShift_of_agree γ w ρ hN hJ hN₂ hK₁
      hK₂ hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' hBu hB hBY hBBu hPt hYt
      hX (𝒜₁ + 𝒞₁) (𝒜₂ + 𝒞₂) h0 (𝒜₁ + 𝒞₁ + Z₁ fun i ↦ σ₁ (.inl i)) (𝒜₂ + 𝒞₂ + Z₂ fun i ↦ σ₂ (.inl
      i)) h1 (t₁ := fun c ↦ σ₁ (.inr c)) (t₂ := fun c ↦ σ₂ (.inr c)) ht₁ ht₂ ht
  have e₁ : 𝒜₁ + 𝒞₁ + chamberSeamField (L ^ k * N₁) (fun _ ↦ Real.pi / q) = 𝒜₁ + chamberSeamField (L
      ^ k * N₁) (fun _ ↦ Real.pi / q) + 𝒞₁ := add_right_comm _ _ _
  have e₂ : 𝒜₂ + 𝒞₂ + chamberSeamField (L ^ k * N₂) (fun _ ↦ Real.pi / q) = 𝒜₂ + chamberSeamField (L
      ^ k * N₂) (fun _ ↦ Real.pi / q) + 𝒞₂ := add_right_comm _ _ _
  have f₁ : 𝒜₁ + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)) + chamberSeamField (L ^ k * N₁) (fun _ ↦ Real.pi / q)
      = 𝒜₁ + chamberSeamField (L ^ k * N₁) (fun _ ↦ Real.pi / q) + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)) :=
      by
    abel
  have f₂ : 𝒜₂ + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i)) + chamberSeamField (L ^ k * N₂) (fun _ ↦ Real.pi / q)
      = 𝒜₂ + chamberSeamField (L ^ k * N₂) (fun _ ↦ Real.pi / q) + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i)) :=
      by
    abel
  rw [e₁, e₂, f₁, f₂] at hC
  exact copyFirstAlgMap_map_inr_weakenedFirstFamily_one_of_shift (n := L ^ k) hN γ w ρ _ _ _ _ m Γ _
      _ π₁ π₂ _ _ q a b' α (L ^ k) V V' Z₁ Z₂ _ 𝒞₁ _ 𝒞₂ E₁ E₂ y₁ y₂ X (X.image (copyLift hK Yt)) σ₁
      σ₂ hsupp hE0 hEZ hC

/-- HYPOTHESES, said first: those of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_of_agree` on the sizes, the
common lift, the parameters and the connections (`h0`, `h1`). `hsupp`: `y₁(X)` is a polynomial in
the legs admissible for `X`; `hy`: the families `y_i` correspond at `X` and its cube lift under
the signed generator map (in the chain `y_i` is the local mass term, a finite formula on the
lift, QED3.tex 31a47c5 l.13217–13220, l.13276–13277). No analytic premise.
**The clause `i = 2` of the ingredient `hV` of `map_chamberFiniteActivity_copyLift_seam`, at the
phase maps of the chain** (NLM1 eq:rgnl-G3; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13259–13267 at `k ≥ 1`): `copyFirstAlgMap` carries `G₃(σ₁, X) = y₁(X; ψ^# + J^# Ψ) - y₁(X)`
of the smaller torus to `G₃(σ₂, copyLift '' X)` of the top torus
(`copyFirstAlgMap_map_inr_weakenedFirstFamily_two_of_shift`, the same shift commutation). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_of_agree
    {L k N₁ N₂ J K₁ K₂ K₁' K₂' sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁]
        [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (hN : N₁ ∣ N₂) (hK : K₁ ∣ K₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁)
    (hK₂ : sc * K₂ = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N₁))
        (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁)
        ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N₂))
        (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod K₂) → (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) → ExteriorAlgebra ℂ (FirstLeg (L ^ k *
        N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) → ExteriorAlgebra ℂ (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂)
        ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    {X : Finset (Fin 3 → ZMod K₁)} (hX : X ⊆ Yt.image (latticeProj K₁))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → σ₁ (.inr a) = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → σ₂ (.inr a) = 0)
    (ht : ∀ p ∈ Pt, σ₁ (.inr (latticeProj K₁ p)) = σ₂ (.inr (latticeProj K₂ p)))
    (h0 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * N₁) l) = (𝒜₂ + 𝒞₂) (linkLatticeProj (L ^ k * N₂)
        l))
    (h1 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → (𝒜₁ + 𝒞₁ + Z₁ fun i ↦ σ₁ (.inl i)) (linkLatticeProj (L ^ k * N₁) l) = (𝒜₂ + 𝒞₂ + Z₂ fun
        i ↦ σ₂ (.inl i)) (linkLatticeProj (L ^ k * N₂) l))
    (hsupp : y₁ X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * N₁) sc s | IsActivityLeg
        (ZMod.torusCast (L ^ k * N₁)) sc K₁ X ξ}))
    (hy : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s) (y₁ X) =
        y₂ (X.image (copyLift hK Yt))) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s (ExteriorAlgebra.map (LinearMap.inr ℂ
        (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _) (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k
        * N₁)) L (torusBlockIndex (L ^ k) N₁) m Γ (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k
        ZMod.torusLift) π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)) q
        a b' α (L ^ k) V V' Z₁ (𝒜₁ + (chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)) 𝒞₁ E₁ y₁ 2
        X σ₁)) = ExteriorAlgebra.map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (torusBlockIndex (L ^ k) N₂) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) π₂ (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)) q a b' α (L ^ k) V V' Z₂ (𝒜₂ +
        (chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)) 𝒞₂ E₂ y₂ 2 (X.image (copyLift hK Yt))
        σ₂) := by
  have hC := copyFirstLegMap_comp_pairMap_shiftRows_weakenedSharpShift_of_agree γ w ρ hN hJ hN₂ hK₁
      hK₂ hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' hBu hB hBY hBBu hPt hYt
      hX (𝒜₁ + 𝒞₁) (𝒜₂ + 𝒞₂) h0 (𝒜₁ + 𝒞₁ + Z₁ fun i ↦ σ₁ (.inl i)) (𝒜₂ + 𝒞₂ + Z₂ fun i ↦ σ₂ (.inl
      i)) h1 (t₁ := fun c ↦ σ₁ (.inr c)) (t₂ := fun c ↦ σ₂ (.inr c)) ht₁ ht₂ ht
  have e₁ : 𝒜₁ + 𝒞₁ + chamberSeamField (L ^ k * N₁) (fun _ ↦ Real.pi / q) = 𝒜₁ + chamberSeamField (L
      ^ k * N₁) (fun _ ↦ Real.pi / q) + 𝒞₁ := add_right_comm _ _ _
  have e₂ : 𝒜₂ + 𝒞₂ + chamberSeamField (L ^ k * N₂) (fun _ ↦ Real.pi / q) = 𝒜₂ + chamberSeamField (L
      ^ k * N₂) (fun _ ↦ Real.pi / q) + 𝒞₂ := add_right_comm _ _ _
  have f₁ : 𝒜₁ + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)) + chamberSeamField (L ^ k * N₁) (fun _ ↦ Real.pi / q)
      = 𝒜₁ + chamberSeamField (L ^ k * N₁) (fun _ ↦ Real.pi / q) + 𝒞₁ + Z₁ (fun i ↦ σ₁ (.inl i)) :=
      by
    abel
  have f₂ : 𝒜₂ + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i)) + chamberSeamField (L ^ k * N₂) (fun _ ↦ Real.pi / q)
      = 𝒜₂ + chamberSeamField (L ^ k * N₂) (fun _ ↦ Real.pi / q) + 𝒞₂ + Z₂ (fun i ↦ σ₂ (.inl i)) :=
      by
    abel
  rw [e₁, e₂, f₁, f₂] at hC
  exact copyFirstAlgMap_map_inr_weakenedFirstFamily_two_of_shift (n := L ^ k) hN γ w ρ _ _ _ _ m Γ _
      _ π₁ π₂ _ _ q a b' α (L ^ k) V V' Z₁ Z₂ _ 𝒞₁ _ 𝒞₂ E₁ E₂ y₁ y₂ X (X.image (copyLift hK Yt)) σ₁
      σ₂ hsupp hy hC

end AbelianGauge.Extraction
