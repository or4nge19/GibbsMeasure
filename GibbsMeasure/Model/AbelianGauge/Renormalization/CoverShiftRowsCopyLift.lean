/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroCommonLiftColumns
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstFamilyCopyLift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSubstitutionColumns
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality

/-!
# The shifts by `J_k^#`, `J̄_k^#` along the signed generator map at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13267 at `k ≥ 1` ("The supported-row
lemma identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair
endpoints ... Thus these are polynomials in just the identified generators. The finite pair rows
give the same pair fields; `t = 0, 1` give the same `J_k^#`"): the shift
`ψ^# ↦ ψ^# + J^# Ψ`, `ψ̄^# ↦ ψ̄^# + J̄^# Ψ̄` of the first families `G₂`, `G₃` (NLM1 eq:rgnl-G2,
eq:rgnl-G3; `shiftRows activityLegSet (fromBlocks 0 0 Pᵀ 0)` on the generators of the first
localization) commutes with the signed generator map `copyFirstLegMap` of the common lift on the
legs admissible for a polymer, as soon as the entries of the shift matrices of the two tori
correspond along the reduced covering legs. The level-zero form of the column identity is
`copySpinorMap_pairMap_eq_of_coverLegProj` (`Renormalization/LevelZeroCommonLiftColumns`).

* `ExteriorAlgebra.pairMap_shiftRows_apply`: a shift is the identity plus the substitution by
  its rows.
* `Extraction.copyFirstLegMap_single_inr_coverLegProj`: the signed generator map on the generator
  of a reduced covering leg.
* **`Extraction.copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj`**: the commutation on the
  span of the legs admissible for a polymer in the reduction of `Ỹ`, from the entries.
* `Extraction.map_copyFirstLegMap_map_pairMap_shiftRows_eq_of_coverLegProj`: the same on the
  Grassmann subalgebra of those legs.
* `Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_one_of_shift`,
  `Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_two_of_shift`: the clauses `i = 1, 2`
  of the ingredient `hV` of `map_chamberFiniteActivity_copyLift`, REDUCED to the commutation of
  the shifts on a set of legs carrying the activities and to the correspondence of the incoming
  activities.

The entries at the weakened mean fields of the chain are proved in
`Renormalization/CoverShiftRowsCopyLiftAgree`. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace ExteriorAlgebra

variable {R κ : Type*} [CommRing R] [Fintype κ] [LinearOrder κ]

/-- **A shift is the identity plus the substitution by its rows**:
`ψ_j ↦ ψ_j + [j ∈ U] ∑_k T j k ψ_k` (both bars), read on a vector (home: `RowSubstitution`, after
`mul_shiftRows_apply`). -/
theorem pairMap_shiftRows_apply (U : Finset κ) (T T' : Matrix κ κ R) (v : κ ×ₗ Fin 2 → R) :
    pairMap (shiftRows U T) (shiftRows U T') v =
      v + pairMap (Matrix.of fun k j ↦ if j ∈ U then T j k else 0)
        (Matrix.of fun k j ↦ if j ∈ U then T' j k else 0) v := by
  funext g
  obtain ⟨⟨k, c⟩, rfl⟩ := toLex.surjective g
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · rw [Pi.add_apply, pairMap_apply_toLex_zero, pairMap_apply_toLex_zero]
    simp [shiftRows, Matrix.one_apply, add_mul, Finset.sum_add_distrib]
  · rw [Pi.add_apply, pairMap_apply_toLex_one, pairMap_apply_toLex_one]
    simp [shiftRows, Matrix.one_apply, add_mul, Finset.sum_add_distrib]

end ExteriorAlgebra

namespace AbelianGauge.Extraction

open OddCover

/-- **The signed generator map of the first localization on the generator of a reduced covering
leg** ([CV1, Proposition 5.1]; the form of `copyLegMap_single_coverLegProj` on the generators
`FirstLeg`): the generator of the reduction to the smaller torus of a covering leg over `B` goes
to `copySign` of its first site times the generator of its reduction to the top torus
(`copyFirstLegMap_comp_extendByZero_lexMap_inr`, `ExteriorAlgebra.extendByZero_single`). -/
theorem copyFirstLegMap_single_inr_coverLegProj {N₁ N₂ Nu₁ Nu₂ sc : ℕ} [NeZero N₁] [NeZero N₂]
    (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂) (Bu : Finset (Fin 3 → ℤ)) {B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ))) {s : Type*}
    [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] (h2 : 2 * sc < N₁)
    (lg : CoverLeg B sc s) (b : Fin 2) :
    copyFirstLegMap hN hNu Bu B sc s (Pi.single (toLex (Sum.inr (coverLegProj hB lg), b)) 1) =
      copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) •
        Pi.single (toLex (Sum.inr (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg), b)) 1 := by
  let _ : LinearOrder (ActivityLeg N₁ sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) Sum.inr_injective
  let _ : LinearOrder (ActivityLeg N₂ sc s) :=
    LinearOrder.lift' (Sum.inr : _ → FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) Sum.inr_injective
  have e₁ := extendByZero_single (R := ℂ)
    (lexMap_injective (Sum.inr_injective (α := (Fin 3 → ZMod Nu₁) × s)
      (β := ActivityLeg N₁ sc s))) (toLex (coverLegProj hB lg, b)) 1
  have e₂ := extendByZero_single (R := ℂ)
    (lexMap_injective (Sum.inr_injective (α := (Fin 3 → ZMod Nu₂) × s)
      (β := ActivityLeg N₂ sc s)))
    (toLex (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg, b)) 1
  have hc := LinearMap.congr_fun (copyFirstLegMap_comp_extendByZero_lexMap_inr (Bu := Bu)
    (B := B) (sc := sc) (s := s) hN hNu) (Pi.single (toLex (coverLegProj hB lg, b)) 1)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e₁,
    copyLegMap_single_coverLegProj hN hB h2 lg b, map_smul, e₂] at hc
  exact hc

/-- HYPOTHESES, said first: the sizes (`s_c K = N₁`, `N₁ ∣ N₂`, `N_{u,1} ∣ N_{u,2}`,
`2 s_c < N₁`); the reduction to `(ℤ/N₁)³` is injective on `B`, which contains the sites over the
cubes at distance at most one from `Ỹ`; the polymer `X` lies in the reduction of `Ỹ`; `hP`,
`hQ`: the entries of the two pairs of matrices correspond at every unit label of the top torus
and every reduced covering leg over `B`, with the signs `copySign` of the copies of `B_u` (unit
labels) and of `B` (legs).
**The shift by the rows of `P`, `Q` commutes with the signed generator map on the legs admissible
for a polymer** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13267 at `k ≥ 1`;
the form at the levels `k ≥ 1` of `copySpinorMap_pairMap_eq_of_coverLegProj`): for `v` in the
span of the legs admissible for `X`, `copyFirstLegMap` carries the shifted vector
`v + (P₁, Q₁)-rows of v` of the smaller torus to the shift by `(P₂, Q₂)` of `copyFirstLegMap v`.
Every admissible leg is a reduced covering leg (`exists_coverLegProj_eq_of_isActivityLeg`), the
map on its generator is `copyFirstLegMap_single_inr_coverLegProj`, and the shift is the identity
plus the substitution by its rows (`ExteriorAlgebra.pairMap_shiftRows_apply`). -/
theorem copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj {N₁ N₂ Nu₁ Nu₂ sc K : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂] [NeZero sc] [NeZero K] (hN : N₁ ∣ N₂)
    (hNu : Nu₁ ∣ Nu₂) (hMK : sc * K = N₁) (Bu : Finset (Fin 3 → ℤ)) {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (h2 : 2 * sc < N₁)
    {s : Type*} [Fintype s] [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] {X : Finset (Fin 3 → ZMod K)}
    (hX : X ⊆ Yt.image (latticeProj K))
    (P₁ Q₁ : Matrix ((Fin 3 → ZMod Nu₁) × s) (ActivityLeg N₁ sc s) ℂ)
    (P₂ Q₂ : Matrix ((Fin 3 → ZMod Nu₂) × s) (ActivityLeg N₂ sc s) ℂ)
    (hP : ∀ (u : (Fin 3 → ZMod Nu₂) × s) (lg : CoverLeg B sc s),
      copySign Nu₁ Nu₂ Bu u.1 * P₁ (torusReduce (Fin 3) hNu u.1, u.2) (coverLegProj hB lg) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          P₂ u (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg))
    (hQ : ∀ (u : (Fin 3 → ZMod Nu₂) × s) (lg : CoverLeg B sc s),
      copySign Nu₁ Nu₂ Bu u.1 * Q₁ (torusReduce (Fin 3) hNu u.1, u.2) (coverLegProj hB lg) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          Q₂ u (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg))
    {v : FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ (Sum.inr '' {ξ : ActivityLeg N₁ sc s |
      IsActivityLeg (ZMod.torusCast N₁) sc K X ξ})) :
    copyFirstLegMap hN hNu Bu B sc s
        (pairMap (shiftRows activityLegSet (fromBlocks 0 0 P₁ᵀ 0))
          (shiftRows activityLegSet (fromBlocks 0 0 Q₁ᵀ 0)) v) =
      pairMap (shiftRows activityLegSet (fromBlocks 0 0 P₂ᵀ 0))
        (shiftRows activityLegSet (fromBlocks 0 0 Q₂ᵀ 0)) (copyFirstLegMap hN hNu Bu B sc s v) := by
  have hsingle : ∀ g : FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2,
      (ofLex g).1 ∈ Sum.inr '' {ξ : ActivityLeg N₁ sc s |
        IsActivityLeg (ZMod.torusCast N₁) sc K X ξ} →
      ((copyFirstLegMap hN hNu Bu B sc s).comp
          (pairMap (Matrix.of fun k j ↦ if j ∈ activityLegSet then
              (fromBlocks 0 0 P₁ᵀ 0 : Matrix (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) _ ℂ) j k
            else 0)
            (Matrix.of fun k j ↦ if j ∈ activityLegSet then
              (fromBlocks 0 0 Q₁ᵀ 0 : Matrix (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁)) _ ℂ) j k
            else 0)) -
        (pairMap (Matrix.of fun k j ↦ if j ∈ activityLegSet then
              (fromBlocks 0 0 P₂ᵀ 0 : Matrix (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) _ ℂ) j k
            else 0)
            (Matrix.of fun k j ↦ if j ∈ activityLegSet then
              (fromBlocks 0 0 Q₂ᵀ 0 : Matrix (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) _ ℂ) j k
            else 0)).comp (copyFirstLegMap hN hNu Bu B sc s) :
          (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
            (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ)) (Pi.single g 1) ∈
        (⊥ : Submodule ℂ (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂) ×ₗ Fin 2 → ℂ)) := by
    intro g hg
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
      LinearMap.comp_apply]
    obtain ⟨⟨j, b⟩, rfl⟩ := toLex.surjective g
    simp only [ofLex_toLex] at hg
    obtain ⟨ξ, hξ, rfl⟩ := hg
    obtain ⟨lg, rfl⟩ := exists_coverLegProj_eq_of_isActivityLeg hMK hB hBY hX hξ
    rw [copyFirstLegMap_single_inr_coverLegProj hN hNu Bu hB h2 lg b, map_smul]
    funext g₂
    obtain ⟨⟨l, c⟩, rfl⟩ := toLex.surjective g₂
    rw [Pi.smul_apply, smul_eq_mul, copyFirstLegMap_apply]
    obtain rfl | rfl : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    · rw [pairMap_single_zero_toLex_apply, pairMap_single_zero_toLex_apply]
      split_ifs
      · rcases l with u | ξ'
        · simpa [activityLegSet] using hP u lg
        · simp [activityLegSet]
      · simp
    · rw [pairMap_single_one_toLex_apply, pairMap_single_one_toLex_apply]
      split_ifs
      · rcases l with u | ξ'
        · simpa [activityLegSet] using hQ u lg
        · simp [activityLegSet]
      · simp
  have key := apply_mem_supportSpan _ hsingle hv
  rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero, LinearMap.comp_apply,
    LinearMap.comp_apply] at key
  rw [pairMap_shiftRows_apply, pairMap_shiftRows_apply, map_add]
  exact congrArg (copyFirstLegMap hN hNu Bu B sc s v + ·) key

/-- HYPOTHESES, said first: those of `copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj`.
**The shift commutes with the signed generator map on the Grassmann subalgebra of the legs
admissible for a polymer** (`ExteriorAlgebra.map_congr_of_mem_supportAlg`). -/
theorem map_copyFirstLegMap_map_pairMap_shiftRows_eq_of_coverLegProj {N₁ N₂ Nu₁ Nu₂ sc K : ℕ}
    [NeZero N₁] [NeZero N₂] [NeZero Nu₁] [NeZero Nu₂] [NeZero sc] [NeZero K] (hN : N₁ ∣ N₂)
    (hNu : Nu₁ ∣ Nu₂) (hMK : sc * K = N₁) (Bu : Finset (Fin 3 → ℤ)) {Yt B : Finset (Fin 3 → ℤ)}
    (hB : Set.InjOn (latticeProj N₁) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B) (h2 : 2 * sc < N₁)
    {s : Type*} [Fintype s] [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] {X : Finset (Fin 3 → ZMod K)}
    (hX : X ⊆ Yt.image (latticeProj K))
    (P₁ Q₁ : Matrix ((Fin 3 → ZMod Nu₁) × s) (ActivityLeg N₁ sc s) ℂ)
    (P₂ Q₂ : Matrix ((Fin 3 → ZMod Nu₂) × s) (ActivityLeg N₂ sc s) ℂ)
    (hP : ∀ (u : (Fin 3 → ZMod Nu₂) × s) (lg : CoverLeg B sc s),
      copySign Nu₁ Nu₂ Bu u.1 * P₁ (torusReduce (Fin 3) hNu u.1, u.2) (coverLegProj hB lg) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          P₂ u (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg))
    (hQ : ∀ (u : (Fin 3 → ZMod Nu₂) × s) (lg : CoverLeg B sc s),
      copySign Nu₁ Nu₂ Bu u.1 * Q₁ (torusReduce (Fin 3) hNu u.1, u.2) (coverLegProj hB lg) =
        copySign N₁ N₂ B (legSite (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg)) *
          Q₂ u (coverLegProj (injOn_latticeProj_of_dvd hN hB) lg))
    {x : ExteriorAlgebra ℂ (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg N₁ sc s |
      IsActivityLeg (ZMod.torusCast N₁) sc K X ξ})) :
    map (copyFirstLegMap hN hNu Bu B sc s)
        (map (pairMap (shiftRows activityLegSet (fromBlocks 0 0 P₁ᵀ 0))
          (shiftRows activityLegSet (fromBlocks 0 0 Q₁ᵀ 0))) x) =
      map (pairMap (shiftRows activityLegSet (fromBlocks 0 0 P₂ᵀ 0))
        (shiftRows activityLegSet (fromBlocks 0 0 Q₂ᵀ 0)))
          (map (copyFirstLegMap hN hNu Bu B sc s) x) := by
  have h := map_congr_of_mem_supportAlg
    (f := (copyFirstLegMap hN hNu Bu B sc s).comp
      (pairMap (shiftRows activityLegSet (fromBlocks 0 0 P₁ᵀ 0))
        (shiftRows activityLegSet (fromBlocks 0 0 Q₁ᵀ 0))))
    (g := (pairMap (shiftRows activityLegSet (fromBlocks 0 0 P₂ᵀ 0))
      (shiftRows activityLegSet (fromBlocks 0 0 Q₂ᵀ 0))).comp (copyFirstLegMap hN hNu Bu B sc s))
    (fun v hv ↦ copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj hN hNu hMK Bu hB hBY h2 hX
      P₁ Q₁ P₂ Q₂ hP hQ hv) hx
  rwa [← map_comp_map, ← map_comp_map, AlgHom.comp_apply, AlgHom.comp_apply] at h

variable {N₁ N₂ Nu₁ Nu₂ sc : ℕ} {Bu B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- PREMISES, said first: `hE0`, `hEZ`, the incoming activities correspond at the polymers under
the signed generator map of the first localization, at the connection pairs `(A_i, 𝒞_i)` and
`(A_i + Z_i(s'), 𝒞_i)` (QED3.tex 31a47c5 l.13268–13269; at the incoming remainder of the flow
they are theorems of `Renormalization/ChamberIncomingRemainderCopyLift`); `hsupp`, the activity
of the smaller torus at the shifted pair lies in the Grassmann subalgebra of a set `S` of
generators; `hJ`, the shifts by `(J^#, J̄^#)` of the two tori commute with the signed generator
map on the span of `S` (`copyFirstLegMap_pairMap_shiftRows_eq_of_coverLegProj` from the entries).
None of the four is proved here.
**The first family `G₂` along the signed generator map** (NLM1 eq:rgnl-G2; QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13266–13269 at `k ≥ 1`): `copyFirstAlgMap` carries
`G₂(σ₁, X₁) = 𝓔₁(X₁; A₁ + Z₁, 𝒞₁; ψ^# + J^# Ψ) - 𝓔₁(X₁; A₁, 𝒞₁)` of the smaller torus to
`G₂(σ₂, X₂)` of the top torus. This is the clause `i = 1` of the ingredient `hV` of
`map_chamberFiniteActivity_copyLift`, REDUCED to the four premises
(`ExteriorAlgebra.map_congr_of_mem_supportAlg`, `copyFirstAlgMap_map_inr`). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_one_of_shift {n L K₁ K₂ K₁' K₂' : ℕ}
    [NeZero n]
    [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂] (hN : N₁ ∣ N₂) [DecidableEq s]
    [Fintype s] {Bc₁ Bc₂ : Type*} [DecidableEq Bc₁] [DecidableEq Bc₂]
    [LinearOrder (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * N₁))) (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * N₂)))
    (β₁ : (Fin 3 → ZMod (n * N₁)) → Fin 3 → ZMod N₁)
    (β₂ : (Fin 3 → ZMod (n * N₂)) → Fin 3 → ZMod N₂) (m : ℝ) (Γ : Matrix s s ℂ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (n * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * N₁)) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (n * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * N₂)) × SignedPerm (Fin 3) → ℂ))
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (ψ₁ : (CubicalCell (Fin 3 → ZMod (n * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψ₂ : (CubicalCell (Fin 3 → ZMod (n * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ)
    (A₁ C₁ : LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ)
    (A₂ C₂ : LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (X₁ : Finset (Fin 3 → ZMod K₁)) (X₂ : Finset (Fin 3 → ZMod K₂))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    {S : Set (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁))}
    (hsupp : E₁ X₁ (A₁ + Z₁ fun i ↦ σ₁ (.inl i), C₁) ∈ supportAlg ℂ S)
    (hE0 : map (copyFirstLegMap (mul_dvd_mul_left n hN) hN Bu B sc s) (E₁ X₁ (A₁, C₁)) =
      E₂ X₂ (A₂, C₂))
    (hEZ : map (copyFirstLegMap (mul_dvd_mul_left n hN) hN Bu B sc s)
        (E₁ X₁ (A₁ + Z₁ fun i ↦ σ₁ (.inl i), C₁)) =
      E₂ X₂ (A₂ + Z₂ fun i ↦ σ₂ (.inl i), C₂))
    (hJ : ∀ v ∈ supportSpan ℂ S,
      ((copyFirstLegMap (mul_dvd_mul_left n hN) hN Bu B sc s) ∘ₗ
        pairMap
          (shiftRows activityLegSet (weakenedSharpShift (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b'
            α ℓ₁ (A₁ + C₁ + Z₁ fun i ↦ σ₁ (.inl i)) (A₁ + C₁) fun c ↦ σ₁ (.inr c)))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a
            b' α ℓ₁ V V' (A₁ + C₁ + Z₁ fun i ↦ σ₁ (.inl i)) (A₁ + C₁)
            fun c ↦ σ₁ (.inr c)))) v =
        (pairMap
          (shiftRows activityLegSet (weakenedSharpShift (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b'
            α ℓ₁ (A₂ + C₂ + Z₂ fun i ↦ σ₂ (.inl i)) (A₂ + C₂) fun c ↦ σ₂ (.inr c)))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a
            b' α ℓ₁ V V' (A₂ + C₂ + Z₂ fun i ↦ σ₂ (.inl i)) (A₂ + C₂)
            fun c ↦ σ₂ (.inr c))) ∘ₗ
          copyFirstLegMap (mul_dvd_mul_left n hN) hN Bu B sc s) v) :
    copyFirstAlgMap (mul_dvd_mul_left n hN) hN Bu B sc s
        (map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' Z₁ A₁ C₁ E₁ y₁ 1 X₁
            σ₁)) =
      map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V' Z₂ A₂ C₂ E₂ y₂ 1 X₂
          σ₂) := by
  rw [copyFirstAlgMap_map_inr]
  refine congrArg _ ?_
  simp only [weakenedFirstFamily, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub]
  have h := map_congr_of_mem_supportAlg hJ hsupp
  rw [← map_comp_map, ← map_comp_map, AlgHom.comp_apply, AlgHom.comp_apply] at h
  rw [h, hEZ, hE0]

/-- PREMISES, said first: `hy`, the families `y_i` correspond at the polymers under the signed
generator map; `hsupp`, `y₁(X₁)` lies in the Grassmann subalgebra of a set `S` of generators;
`hJ`, the shifts by `(J^#, J̄^#)` of the two tori commute with the signed generator map on the
span of `S`. None of the three is proved here.
**The first family `G₃` along the signed generator map** (NLM1 eq:rgnl-G3; QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13266–13267 at `k ≥ 1`): `copyFirstAlgMap` carries
`G₃(σ₁, X₁) = y₁(X₁; ψ^# + J^# Ψ) - y₁(X₁)` of the smaller torus to `G₃(σ₂, X₂)` of the top
torus. This is the clause `i = 2` of the ingredient `hV` of
`map_chamberFiniteActivity_copyLift`, REDUCED to the three premises. -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_two_of_shift {n L K₁ K₂ K₁' K₂' : ℕ}
    [NeZero n]
    [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero K₁] [NeZero K₂] (hN : N₁ ∣ N₂) [DecidableEq s]
    [Fintype s] {Bc₁ Bc₂ : Type*} [DecidableEq Bc₁] [DecidableEq Bc₂]
    [LinearOrder (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * N₁))) (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (n * N₂)))
    (β₁ : (Fin 3 → ZMod (n * N₁)) → Fin 3 → ZMod N₁)
    (β₂ : (Fin 3 → ZMod (n * N₂)) → Fin 3 → ZMod N₂) (m : ℝ) (Γ : Matrix s s ℂ)
    (τ₁ : (CubicalCell (Fin 3 → ZMod (n * N₁)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * N₁)) × SignedPerm (Fin 3) → ℂ))
    (τ₂ : (CubicalCell (Fin 3 → ZMod (n * N₂)) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (n * N₂)) × SignedPerm (Fin 3) → ℂ))
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (ψ₁ : (CubicalCell (Fin 3 → ZMod (n * N₁)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₁) → ℂˣ)
    (ψ₂ : (CubicalCell (Fin 3 → ZMod (n * N₂)) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N₂) → ℂˣ)
    (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (V V' : Matrix s s ℂ)
    (Z₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ)
    (Z₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂') → ℂ) →
      LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ)
    (A₁ C₁ : LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ)
    (A₂ C₂ : LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ)
    (E₁ : Finset (Fin 3 → ZMod K₁) →
      (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * N₁)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (E₂ : Finset (Fin 3 → ZMod K₂) →
      (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * N₂)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod K₁) →
      ExteriorAlgebra ℂ (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod K₂) →
      ExteriorAlgebra ℂ (FirstLeg (n * N₂) sc s (Fin 3 → ZMod N₂) ×ₗ Fin 2 → ℂ))
    (X₁ : Finset (Fin 3 → ZMod K₁)) (X₂ : Finset (Fin 3 → ZMod K₂))
    (σ₁ : ((Fin 3 → ZMod K₁) ⊕ (Fin 3 → ZMod K₁')) ⊕ (Fin 3 → ZMod K₁) → ℂ)
    (σ₂ : ((Fin 3 → ZMod K₂) ⊕ (Fin 3 → ZMod K₂')) ⊕ (Fin 3 → ZMod K₂) → ℂ)
    {S : Set (FirstLeg (n * N₁) sc s (Fin 3 → ZMod N₁))}
    (hsupp : y₁ X₁ ∈ supportAlg ℂ S)
    (hy : map (copyFirstLegMap (mul_dvd_mul_left n hN) hN Bu B sc s) (y₁ X₁) = y₂ X₂)
    (hJ : ∀ v ∈ supportSpan ℂ S,
      ((copyFirstLegMap (mul_dvd_mul_left n hN) hN Bu B sc s) ∘ₗ
        pairMap
          (shiftRows activityLegSet (weakenedSharpShift (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b'
            α ℓ₁ (A₁ + C₁ + Z₁ fun i ↦ σ₁ (.inl i)) (A₁ + C₁) fun c ↦ σ₁ (.inr c)))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a
            b' α ℓ₁ V V' (A₁ + C₁ + Z₁ fun i ↦ σ₁ (.inl i)) (A₁ + C₁)
            fun c ↦ σ₁ (.inr c)))) v =
        (pairMap
          (shiftRows activityLegSet (weakenedSharpShift (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b'
            α ℓ₁ (A₂ + C₂ + Z₂ fun i ↦ σ₂ (.inl i)) (A₂ + C₂) fun c ↦ σ₂ (.inr c)))
          (shiftRows activityLegSet (barWeakenedSharpShift (sc := sc) γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a
            b' α ℓ₁ V V' (A₂ + C₂ + Z₂ fun i ↦ σ₂ (.inl i)) (A₂ + C₂)
            fun c ↦ σ₂ (.inr c))) ∘ₗ
          copyFirstLegMap (mul_dvd_mul_left n hN) hN Bu B sc s) v) :
    copyFirstAlgMap (mul_dvd_mul_left n hN) hN Bu B sc s
        (map (LinearMap.inr ℂ (((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ p₁ L β₁ m Γ τ₁ π₁ ψ₁ q a b' α ℓ₁ V V' Z₁ A₁ C₁ E₁ y₁ 2 X₁
            σ₁)) =
      map (LinearMap.inr ℂ (((Fin 3 → ZMod N₂) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ p₂ L β₂ m Γ τ₂ π₂ ψ₂ q a b' α ℓ₁ V V' Z₂ A₂ C₂ E₂ y₂ 2 X₂
          σ₂) := by
  rw [copyFirstAlgMap_map_inr]
  refine congrArg _ ?_
  simp only [weakenedFirstFamily, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    map_sub]
  have h := map_congr_of_mem_supportAlg hJ hsupp
  rw [← map_comp_map, ← map_comp_map, AlgHom.comp_apply, AlgHom.comp_apply] at h
  rw [h, hy]

end AbelianGauge.Extraction
