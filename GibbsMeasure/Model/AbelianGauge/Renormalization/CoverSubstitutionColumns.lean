/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverFirstSubstitution
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverReconstructionSigns

/-!
# The columns of the local substitutions along the signed generator map at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13206–13210 at `k ≥ 1` ("The
reconstruction formulas ... involve only `Δ_y`, its type-`3` bonds, and the outward boundary pair.
Their membership indicators agree by common-lift separation"): the row correspondences `hT`,
`hTb` of `copyFirstAlgMap_map_prodMap_localSubstitutionMap`, column by column.

* `Extraction.copyFirstLegMap_apply`: the signed generator map `copyFirstLegMap` at a generator
  of the top torus is the sign of the label times the value at the reduced label; its matrix
  entries are `M l j = σ(l) [r l = j]`.
* `Extraction.mul_transpose_apply_of_apply_eq`, `Extraction.transpose_mul_apply_of_apply_eq`: the
  two sides of a row correspondence along a signed pullback of the generators.
* `Extraction.substitutionRows_mul_transpose_copyFirstLegMap_eq`: the row correspondence `hT`
  from the entries: the unit-label columns vanish on both sides; on an ordinary column and on a
  Hölder-pair column the rows of the two tori agree after the signs of the copy.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge.Extraction

open OddCover

variable {N₁ N₂ Nu₁ Nu₂ sc : ℕ} {Bu B : Finset (Fin 3 → ℤ)} {s : Type*}

/-- **The signed generator map of the first localization at a generator of the top torus**: the
value of `copyFirstLegMap v` at `(l, c)` is `σ(l) v(r l, c)`, with `r` the reduction of the unit
site (unit labels), of the site (ordinary legs) or of the two sites through `HolderPair.ofSites`
(Hölder legs), and `σ` the sign `copySign` of the copy of `B_u` at a unit label and of the copy
of `B` at the (first) site of a leg. -/
theorem copyFirstLegMap_apply (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    (v : FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁) ×ₗ Fin 2 → ℂ)
    (l : FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂)) (c : Fin 2) :
    copyFirstLegMap hN hNu Bu B sc s v (toLex (l, c)) =
      Sum.elim (fun a ↦ copySign Nu₁ Nu₂ Bu a.1)
          (Sum.elim (fun x : ChamberSite N₂ × s ↦ copySign N₁ N₂ B x.1.1)
            fun π : HolderPair N₂ sc × s ↦ copySign N₁ N₂ B π.1.1.1.1) l *
        v (toLex (Sum.map (fun a : (Fin 3 → ZMod Nu₂) × s ↦ (torusReduce (Fin 3) hNu a.1, a.2))
          (Sum.map (fun x : ChamberSite N₂ × s ↦ ((torusReduce (Fin 3) hN x.1.1, x.1.2), x.2))
            fun π : HolderPair N₂ sc × s ↦
              (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN π.1.1.1.1, π.1.1.1.2)
                (torusReduce (Fin 3) hN π.1.1.2.1, π.1.1.2.2), π.2)) l, c)) := by
  rcases l with a | x | π
  · simp only [copyFirstLegMap, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply,
      Function.ExtendByZero.linearMap_apply, extend_lexMap_inl_toLex_inl,
      extend_lexMap_inr_toLex_inl, add_zero, copyUnitMap, LinearMap.mulLeft_apply,
      LinearMap.funLeft_apply, Pi.mul_apply, ofLex_toLex, lexMap, Sum.elim_inl, Sum.map_inl]
  · simp only [copyFirstLegMap, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply,
      Function.ExtendByZero.linearMap_apply, extend_lexMap_inl_toLex_inr,
      extend_lexMap_inr_toLex_inr, zero_add, copyLegMap, LinearMap.mulLeft_apply,
      LinearMap.funLeft_apply, Pi.mul_apply, ofLex_toLex, lexMap, Sum.elim_inl, Sum.elim_inr,
      Sum.map_inl, Sum.map_inr]
  · simp only [copyFirstLegMap, LinearMap.add_apply, LinearMap.comp_apply, Pi.add_apply,
      Function.ExtendByZero.linearMap_apply, extend_lexMap_inl_toLex_inr,
      extend_lexMap_inr_toLex_inr, zero_add, copyLegMap, LinearMap.mulLeft_apply,
      LinearMap.funLeft_apply, Pi.mul_apply, ofLex_toLex, lexMap, Sum.elim_inr, Sum.map_inr]

section SignedPullback

variable {κ κ' ι : Type*} [LinearOrder κ] [Fintype κ] [Fintype κ']
  {F : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ' ×ₗ Fin 2 → ℂ)} {r : κ' → κ} {σ : κ' → ℂ}

omit [Fintype κ'] in
/-- **The right side of a row correspondence along a signed pullback**: if `F` is the pullback
along `r` weighted by `σ`, then `(T Mᵀ) i k = σ(k) T i (r k)` for the matrix
`M l j = F e_{(j,0)} (l, 0)`. -/
theorem mul_transpose_apply_of_apply_eq
    (hF : ∀ v l c, F v (toLex (l, c)) = σ l * v (toLex (r l, c)))
    (T : Matrix ι κ ℂ) (i : ι) (k : κ') :
    (T * (Matrix.of fun l j ↦ F (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ) i k =
      σ k * T i (r k) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hF, Pi.single_apply,
    toLex_inj, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  ring

omit [Fintype κ] in
/-- **The left side of a row correspondence along a signed pullback**:
`(Mᵀ T') j k = ∑_{l, r l = j} σ(l) T' l k`. -/
theorem transpose_mul_apply_of_apply_eq
    (hF : ∀ v l c, F v (toLex (l, c)) = σ l * v (toLex (r l, c)))
    (T' : Matrix κ' ι ℂ) (j : κ) (k : ι) :
    ((Matrix.of fun l j ↦ F (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ * T') j k =
      ∑ l, (if r l = j then σ l else 0) * T' l k := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, hF, Pi.single_apply,
    toLex_inj, Prod.mk.injEq, and_true, mul_ite, mul_one, mul_zero]

end SignedPullback

/-- PREMISES, said first: `hU`, every unit label of `U₁` is the reduction of a unit site of `B_u`
(on which the reduction is injective); `hord`, `hpair`, at such a label the rows of the two tori
agree after the signs of the copy on the ordinary columns and on the Hölder-pair columns.
**The row correspondence `hT` of a local substitution along `copyFirstLegMap`** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13206–13210 at `k ≥ 1`): the unit-label columns vanish on
both sides, the only label of the top torus over `pr b̃` carrying a sign is `pr b̃` itself, and
the two remaining column families are the premises. -/
theorem substitutionRows_mul_transpose_copyFirstLegMap_eq (hN : N₁ ∣ N₂) (hNu : Nu₁ ∣ Nu₂)
    [Fintype s] [LinearOrder (FirstLeg N₁ sc s (Fin 3 → ZMod Nu₁))]
    [LinearOrder (FirstLeg N₂ sc s (Fin 3 → ZMod Nu₂))] [NeZero N₁] [NeZero N₂] [NeZero Nu₁]
    [NeZero Nu₂] (p₁ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₁))
    (p₂ : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N₂)) (U₁ : Finset ((Fin 3 → ZMod Nu₁) × s))
    (T₁ T₂ : Matrix ((Fin 3 → ZMod Nu₁) × s) (ChamberSite N₁ × s) ℂ)
    (S₁ S₂ : Matrix ((Fin 3 → ZMod Nu₂) × s) (ChamberSite N₂ × s) ℂ)
    (hBu : Set.InjOn (latticeProj Nu₁) (Bu : Set (Fin 3 → ℤ)))
    (hU : ∀ a ∈ U₁, ∃ bt ∈ Bu, latticeProj Nu₁ bt = a.1)
    (hord : ∀ a ∈ U₁, ∀ bt ∈ Bu, latticeProj Nu₁ bt = a.1 → ∀ (x : ChamberSite N₂) (β : s),
      copySign N₁ N₂ B x.1 * T₁ a ((torusReduce (Fin 3) hN x.1, x.2), β) =
        copySign Nu₁ Nu₂ Bu (latticeProj Nu₂ bt) * S₁ (latticeProj Nu₂ bt, a.2) (x, β))
    (hpair : ∀ a ∈ U₁, ∀ bt ∈ Bu, latticeProj Nu₁ bt = a.1 → ∀ (π : HolderPair N₂ sc) (β : s),
      copySign N₁ N₂ B π.1.1.1 *
          (if (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN π.1.1.1, π.1.1.2)
              (torusReduce (Fin 3) hN π.1.2.1, π.1.2.2)).1.2 =
            chamberNeighbor p₁ (torusReduce (Fin 3) hN π.1.1.1, π.1.1.2) (Fin.last 3)
          then T₂ a ((torusReduce (Fin 3) hN π.1.1.1, π.1.1.2), β) else 0) =
        copySign Nu₁ Nu₂ Bu (latticeProj Nu₂ bt) *
          (if π.1.2 = chamberNeighbor p₂ π.1.1 (Fin.last 3)
          then S₂ (latticeProj Nu₂ bt, a.2) (π.1.1, β) else 0)) :
    ∀ j ∈ U₁.map Function.Embedding.inl, ∀ k,
      (substitutionRows (sc := sc) p₁ T₁ T₂ * (Matrix.of fun l j ↦
          copyFirstLegMap hN hNu Bu B sc s (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ) j k =
        ((Matrix.of fun l j ↦ copyFirstLegMap hN hNu Bu B sc s
          (Pi.single (toLex (j, 0)) 1) (toLex (l, 0)))ᵀ *
            substitutionRows (sc := sc) p₂ S₁ S₂) j k := by
  intro j hj k
  obtain ⟨a, ha, rfl⟩ := mem_map.1 hj
  obtain ⟨bt, hbt, hba⟩ := hU a ha
  have hF := copyFirstLegMap_apply (Bu := Bu) (B := B) (sc := sc) (s := s) hN hNu
  rw [mul_transpose_apply_of_apply_eq hF, transpose_mul_apply_of_apply_eq hF,
    Finset.sum_eq_single (Sum.inl (latticeProj Nu₂ bt, a.2))]
  · have hr : ((torusReduce (Fin 3) hNu (latticeProj Nu₂ bt), a.2) :
        (Fin 3 → ZMod Nu₁) × s) = a := Prod.ext (by rw [torusReduce_latticeProj, hba]) rfl
    rcases k with b | ⟨x, β⟩ | ⟨π, β⟩
    · simp [substitutionRows]
    · simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, hr, ite_true,
        substitutionRows, Matrix.of_apply, Function.Embedding.inl_apply]
      exact hord a ha bt hbt hba x β
    · simp only [Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, hr, ite_true,
        substitutionRows, Matrix.of_apply, Function.Embedding.inl_apply,
        HolderPair.ofSites_fst]
      exact hpair a ha bt hbt hba π β
  · intro l _ hl
    rcases l with a' | ξ
    · simp only [Function.Embedding.inl_apply, Sum.map_inl, Sum.inl.injEq, Sum.elim_inl]
      by_cases h : ((torusReduce (Fin 3) hNu a'.1, a'.2) : (Fin 3 → ZMod Nu₁) × s) = a
      · have hne : copySign Nu₁ Nu₂ Bu a'.1 = 0 := by
          by_contra h0
          obtain ⟨bt', hbt', hbt'e⟩ := mem_image.1 (mem_of_copySign_ne_zero h0)
          have h1 := congrArg Prod.fst h
          have h2 := congrArg Prod.snd h
          simp only at h1 h2
          rw [← hbt'e, torusReduce_latticeProj] at h1
          have he : bt' = bt := hBu (mem_coe.2 hbt') (mem_coe.2 hbt) (h1.trans hba.symm)
          exact hl (congrArg Sum.inl (Prod.ext (by rw [← hbt'e, he]) h2))
        simp only [hne, ite_self, zero_mul]
      · simp [h]
    · simp
  · intro h
    exact absurd (mem_univ _) h

end AbelianGauge.Extraction
