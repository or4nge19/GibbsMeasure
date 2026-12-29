/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProjectedFluctuationFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakeningCellsLift
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceIndexSymmetry

/-!
# The projection of a weakened photon fluctuation family is a weakened fluctuation family

QED3.tex 31a47c5 prop:rgcov-projected-system (l.12974–12979, proof l.12981–13054), photon half,
on the composite field (ROUTE OF RECORD, ruling 35; NARROWER THAN THE PRINT: the print states the
proposition for kernel systems of both kinds; here the photon fluctuation family only, the fermion
families stay the torus's own). For odd `L`, `M`, `K''` and `K' ∣ K''`:

* `IsWeakenedFluctuationFamily.apply_eq_of_torusReduce_eq`: a family of the predicate at block
  count `K''`, read at pulled-back data, takes equal values on links with equal reductions. This is
  the predicate's symmetry clause at the deck translations (`r = 1`, `aH = L K' v`, `aR = K' v`,
  signs `1`): the print's "These operators commute with the smaller period translations: parameter
  covariance proves this" (l.12959–12960);
* `IsWeakenedFluctuationFamily.comp_eq_projectedFluctuationFamily`: hence the top field at
  pulled-back data is the periodic pullback of the projection (at every lift);
* `IsWeakenedFluctuationFamily.projectedFluctuationFamily_isLocallyRegular`,
  `IsWeakenedFluctuationFamily.dependsOn_projectedFluctuationFamily`: two clauses of the
  projection;
* `isWeakenedFluctuationFamily_projectedFluctuationFamily`: THE CLOSURE: the projection of every
  family of the predicate is a family of the predicate, at the same radii, charge and exponents,
  with no factor (the component clauses at `k ≥ 1` and at `k = 0` by the lifted component,
  l.13024–13036, the symmetry clause by the lifted symmetry and the deck periodicity,
  l.13046–13049);
* `exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_weakenedBasisFluctuation`: its
  corollary at the torus's own top family under the native charge ceiling, whose constants do not
  depend on the block counts;
* `exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_witness`: the corollary's
  hypotheses hold jointly at a cover of degree `3` (`L = 3`, `k = 1`, `M = 9`, `K' = 13`,
  `K'' = 39`).

Nothing here compares the projection with the smaller torus's own family (they differ away from
full strength); nothing here is a step of the print's proof until the agreement theorem of the two
flows exists.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

section Closure

variable {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] {κb : Type*}
  [Fintype κb] {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} {r p₀ e ε θ : ℝ}
  {Z : ((Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ) →
    ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ}

namespace IsWeakenedFluctuationFamily

/-- **Deck periodicity of a family of the predicate at pulled-back data** (QED3.tex 31a47c5
l.12959–12960, "These operators commute with the smaller period translations: parameter
covariance proves this"): for odd `L`, `M`, `K''` and `K' ∣ K''`, the field `Z(z ∘ ρ, s' ∘ p)` of
a family of the predicate at block count `K''` takes equal values on two links whose sites have
the same reduction to `(ℤ/L^k L M K')³` and whose directions agree. Proof: the two sites differ by
`L^k L M K' v` (`exists_eq_add_of_torusReduce_eq`); the clause `linkMap_blockSymm` at the deck
translation `r = 1`, `aH = L K' v`, `aR = K' v`, signs `1`: the index permutation is the deck
translation of the indices, which fixes `ρ` (`sliceIndexReduce_sliceBasisSignedPerm_one`), the
link map is the translation by `L^k M aH` (`linkMap_blockSymm_one_eq_add`), the parameter maps
fix `p` (`torusReduce_blockSymm_one_one_smul`), and the sign is `1`. -/
theorem apply_eq_of_torusReduce_eq (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z)
    (hL : Odd L) (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'')
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ)
    {l₁ l₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3)}
    (hs : torusReduce (Fin 3)
        (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l₁.site =
      torusReduce (Fin 3)
        (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l₂.site)
    (hd : l₁.dir = l₂.dir) :
    Z (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) t)) l₁ =
      Z (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) t)) l₂ := by
  obtain ⟨v, hv⟩ := exists_eq_add_of_torusReduce_eq _ hs
  have hG : blockSymm M (1 : SignedPerm (Fin 3)) (fun i ↦ ((L * K' : ℕ) : ℤ) * (v i : ℤ)) =
      blockSymm (M * L) 1 (fun i ↦ (K' : ℤ) * (v i : ℤ)) := by
    refine SemidirectProduct.ext ?_ rfl
    simp only [blockSymm, one_smul, sub_self, zero_add]
    congr 1
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have ht : ∀ i, blockSignChange (Fin 3) L (1 : SignedPerm (Fin 3)).left (bE i) =
      (((1 : κb → ℤˣ) i : ℤ) : ℝ) • (bE i : EuclideanSpace ℝ (BlockBond (Fin 3) L)) :=
    fun i ↦ by
      rw [SemidirectProduct.one_left, blockSignChange_one]
      simp
  have ha : (M : ℤ) • (fun i ↦ (K' : ℤ) * (v i : ℤ)) + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
      (1 : SignedPerm (Fin 3)) • (fun _ ↦ ((M / 2 : ℕ) : ℤ)) =
        fun i ↦ ((M * K' : ℕ) : ℤ) * (v i : ℤ) := by
    rw [one_smul, add_sub_cancel_right]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have key := hZ.linkMap_blockSymm hL hM hK''
    (show (1 : SignedPerm (Fin 3)).right = 1 from rfl)
    (fun i ↦ ((L * K' : ℕ) : ℤ) * (v i : ℤ)) (fun i ↦ (K' : ℤ) * (v i : ℤ)) hG 1 ht
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun Υ ↦ by
      rw [ha, sliceBasisSignedPerm_one_left]
      simp only [sliceIndexReduce_sliceBasisSignedPerm_one, Pi.one_apply, Units.val_one,
        Int.cast_one, one_mul])
    (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t)) l₂
  rw [linkMap_blockSymm_one_eq_add] at key
  have hl : l₁ = ⟨l₂.site + fun i ↦ ((L ^ k * M : ℕ) : ZMod (L ^ k * (L * (M * K'')))) *
      ((((L * K' : ℕ) : ℤ) * (v i : ℤ) : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l₂.dir⟩ :=
    LatticeLink.ext (hv.trans (congrArg (l₂.site + ·) (funext fun μ ↦ by push_cast; ring))) hd
  have hσ : (fun c : (Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') ↦
      σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h)
        (Sum.map (blockSymm 1 1 (fun i ↦ ((L * K' : ℕ) : ℤ) * (v i : ℤ)) • ·)
          (blockSymm 1 1 (fun i ↦ (K' : ℤ) * (v i : ℤ)) • ·) c))) =
      fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h) t) := by
    funext c
    rcases c with c | c
    · simp only [Sum.map_inl, torusReduce_blockSymm_one_one_smul]
    · simp only [Sum.map_inr, torusReduce_blockSymm_one_one_smul]
  rw [hl]
  refine key.trans ?_
  simp only [SemidirectProduct.one_left, SemidirectProduct.one_right, Pi.one_apply,
    Equiv.Perm.coe_one, id_eq, Units.val_one, Int.cast_one, one_mul]
  exact congrArg (fun s ↦ Z (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) s l₂) hσ

/-- **The top field at pulled-back data is the periodic pullback of the projection**, for every
family of the predicate at odd `L`, `M`, `K''` (the statement of
`weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily` for every such family): by the deck
periodicity `apply_eq_of_torusReduce_eq`, every lift of a link gives the value of the projection.
-/
theorem comp_eq_projectedFluctuationFamily
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z) (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'')
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    Z (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) t)) =
      fun l ↦ projectedFluctuationFamily hL h Z z σ'
        ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k)
          (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l.site, l.dir⟩ := by
  funext l
  refine hZ.apply_eq_of_torusReduce_eq hL hM hK'' h z σ' ?_ ?_
  · exact (torusReduce_intCast_valMinAbs _ _).symm
  · rfl

/-- **The projection of a family of the predicate is locally regular on the box and the
polydisc** (the clause `isLocallyRegular`; QED3.tex 31a47c5 prop:rgnl-contour-domains
l.11293–11297 and the isometric pullback of fields, l.13019–13021): at the same radius, box radius,
charge, exponent and Hölder exponent, for every family of the predicate at odd `L`, `M`, `K''`. No
factor and no image sum enters. -/
theorem projectedFluctuationFamily_isLocallyRegular
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z) (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'')
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (hz : ∀ c, |z c| ≤ p₀) (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ)
    (hσ' : ∀ i, ‖σ' i‖ ≤ r) :
    IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      (projectedFluctuationFamily hL h Z z σ') := by
  have hreg := hZ.isLocallyRegular
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) (fun Υ ↦ hz _)
    (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t)) (fun t ↦ hσ' _)
  rw [hZ.comp_eq_projectedFluctuationFamily hL hM hK'' h z σ'] at hreg
  exact IsLocallyRegular.of_comp_torusReduce _ hreg

/-- **The projection reads only the coordinates over the active root cubes** (the clause
`dependsOn`; QED3.tex 31a47c5 l.11586–11588): the top's clause at the pulled-back parameters and
the preimage of `Y`, since a parameter cube of the cover reduces into the parameter cube of the
reduced label (`inParamCube_torusReduce`), the sites of a reduced index are the reductions of
sites (`sliceBasisSites_sliceIndexReduce`) and the cube of a reduced site is the reduced cube
(`OddCover.cubeIndex_torusReduce`). No oddness of `M` or `K''` and no periodicity. -/
theorem dependsOn_projectedFluctuationFamily
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z) (hL : Odd L) (h : K' ∣ K'')
    {σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ} {Y : Finset (Fin 3 → ZMod (L * K'))}
    (hY : ∀ c, σ' (.inr c) ≠ 0 → ∀ y, InParamCube L c y → y ∈ Y) :
    DependsOn (fun z ↦ projectedFluctuationFamily hL h Z z σ')
      {Υ' | ∀ x ∈ sliceBasisSites L (M * K') Υ', cubeIndex M (L * K') x ∈ Y} := by
  have htop := hZ.dependsOn
    (σ' := fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t))
    (Y := univ.filter fun y ↦ torusReduce (Fin 3) (mul_dvd_mul_left L h) y ∈ Y)
    (fun c hc y hy ↦ mem_filter.2 ⟨mem_univ _, hY (torusReduce (Fin 3) h c) hc _
      (inParamCube_torusReduce (mul_dvd_mul_left L h) h rfl hy)⟩)
  intro z₁ z₂ hz
  have key : Z (fun Υ ↦ z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) t)) =
      Z (fun Υ ↦ z₂ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) t)) := by
    refine htop fun Υ hΥ ↦ hz (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) ?_
    intro x hx
    rw [sliceBasisSites_sliceIndexReduce, mem_image] at hx
    obtain ⟨x'', hx'', rfl⟩ := hx
    rw [OddCover.cubeIndex_torusReduce (m := M) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
      (mul_dvd_mul_left L h) (by ring)]
    exact (mem_filter.1 (hΥ x'' hx'')).2
  funext l
  exact congrFun key _

end IsWeakenedFluctuationFamily

/-- **THE CLOSURE THEOREM: the projection of a weakened photon fluctuation family is a weakened
photon fluctuation family** (QED3.tex 31a47c5 prop:rgcov-projected-system l.12974–12979, photon
half, proof l.12981–13054; NARROWER THAN THE PRINT, ruling 35: the photon fluctuation family only,
on the composite field). For odd `L`, `M`, `K''` (l.4259, l.5989, l.12926), `K' ∣ K''`,
`2 ≤ L^k M` and `2 ≤ L K'`: if `Z` satisfies the ten clauses at block count `K''`, its
projection satisfies them at block count `K'` at the SAME polydisc radius, box radius, charge,
exponent and Hölder exponent, with no factor: every clause is pulled back.
Clauses: `differentiable`, `map_add`, `map_smul`, `star_apply` by composition; `isLocallyRegular` by
the deck periodicity and descent; `dependsOn` by the preimage of the active cubes; `one` by the
exact cover consistency at full strength; the two component clauses by the lifted component
(`Polymer.componentPremises_comp_torusReduce`, l.13024–13036) at the lift of the link;
`linkMap_blockSymm` by the top's clause at the pulled-back coordinates (the index permutation
commutes with the reduction, `sliceIndexReduce_sliceBasisSignedPerm`), the parameter maps commute
with `p` (`torusReduce_smul`), and the image of the lift is a lift of the image
(`torusReduce_linkMap`), read at the symmetric lift by the deck periodicity (l.13046–13049). -/
theorem isWeakenedFluctuationFamily_projectedFluctuationFamily
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z) (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'') (h2 : 2 ≤ L ^ k * M) (hK2 : 2 ≤ L * K') :
    IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ (projectedFluctuationFamily hL h Z) := by
  have hT : L ^ k * (L * (M * K')) ∣ L ^ k * (L * (M * K'')) :=
    mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
  have hlift : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      torusReduce (Fin 3) hT
        (fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K''))))) = l.site :=
    fun l ↦ torusReduce_intCast_valMinAbs hT l.site
  exact
    { differentiable := fun z l ↦ differentiable_projectedFluctuationFamily hL h hZ z l
      map_add := fun z z' σ' ↦ projectedFluctuationFamily_add hL h hZ z z' σ'
      map_smul := fun c z σ' ↦ projectedFluctuationFamily_smul hL h hZ c z σ'
      star_apply := fun z σ' ↦ star_projectedFluctuationFamily hL h hZ z σ'
      isLocallyRegular := fun z hz σ' hσ' ↦
        hZ.projectedFluctuationFamily_isLocallyRegular hL hM hK'' h z hz σ' hσ'
      dependsOn := fun hY ↦ hZ.dependsOn_projectedFluctuationFamily hL h hY
      apply_congr_of_weakeningCells := fun hL1 hk hLM z {_} {_} {_} {_} hc ha hat {_} hD l
          hl ↦ by
        obtain ⟨hc', ha', hat', hD'⟩ := Polymer.componentPremises_comp_torusReduce
          (mul_dvd_mul_left L h) h rfl rfl hc ha hat hD
        have hcube : ∀ x : Fin 3 → ZMod (L ^ k * (L * (M * K''))),
            torusReduce (Fin 3) (mul_dvd_mul_left L h) (cubeIndex (L ^ k * M) (L * K'') x) =
              cubeIndex (L ^ k * M) (L * K') (torusReduce (Fin 3) hT x) := fun x ↦
          (OddCover.cubeIndex_torusReduce (m := L ^ k * M) hT (mul_dvd_mul_left L h)
            (by ring) x).symm
        refine hZ.apply_congr_of_weakeningCells hL1 hk hLM
          (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) hc' ha' hat' hD'
          ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩ ?_
        rcases hl with hl | hl
        · refine .inl (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [hcube, hlift l]
          exact hl
        · refine .inr (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [hcube, map_add, torusReduce_single, hlift l]
          exact hl
      one := fun z ↦ projectedFluctuationFamily_one hL hM hK'' h h2 hK2 hZ z
      linkMap_blockSymm := fun hL' _ _ {g} hr aH aR hG t ht z z' hz σ' l ↦ by
        have key := hZ.linkMap_blockSymm hL' hM hK'' hr aH aR hG t ht
          (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
          (fun Υ ↦ z' (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
          (fun Υ ↦ by
            rw [← sliceBasisSignedPerm_left_sliceIndexReduce hL' (mul_dvd_mul_left M h) hr _ t,
              sliceIndexReduce_sliceBasisSignedPerm hL' (mul_dvd_mul_left M h) hr _ t]
            exact hz _)
          (fun u ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
            (torusReduce (Fin 3) h) u))
          ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩
        have hB := torusReduce_linkMap hT (blockSymm (L ^ k * M) g aH) g.right
          (fun i ↦ g.left (g.right i))
          ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩
        have hl : (⟨torusReduce (Fin 3) hT
            (fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K''))))), l.dir⟩ :
              LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) = l :=
          LatticeLink.ext (hlift l) rfl
        rw [hl] at hB
        refine (hZ.apply_eq_of_torusReduce_eq hL hM hK'' h z' σ' ?_ ?_).trans (key.trans ?_)
        · exact (torusReduce_intCast_valMinAbs hT _).trans (congrArg LatticeLink.site hB).symm
        · exact (congrArg LatticeLink.dir hB).symm
        · exact congrArg (fun s ↦ ((g.left (g.right l.dir) : ℤ) : ℂ) *
            Z (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) s
              ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩)
            (funext fun c ↦ by
              rcases c with c | c <;> simp only [Sum.map_inl, Sum.map_inr, torusReduce_smul])
      levelZero_apply_congr_of_weakeningCells := fun hk hLM z {_} {_} {_} {_} hc ha hat {_} hD l
          hl ↦ by
        obtain ⟨hc', ha', hat', hD'⟩ := Polymer.componentPremises_comp_torusReduce
          (mul_dvd_mul_left L h) h rfl rfl hc ha hat hD
        have hcube : ∀ x : Fin 3 → ZMod (L ^ k * (L * (M * K''))),
            torusReduce (Fin 3) (mul_dvd_mul_left L h) (cubeIndex M (L * K'') x) =
              cubeIndex M (L * K') (torusReduce (Fin 3) hT x) := fun x ↦
          (OddCover.cubeIndex_torusReduce (m := M) hT (mul_dvd_mul_left L h)
            (by rw [hk, pow_zero]; ring) x).symm
        refine hZ.levelZero_apply_congr_of_weakeningCells hk hLM
          (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)) hc' ha' hat' hD'
          ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩ ?_
        rcases hl with hl | hl
        · refine .inl (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [hcube, hlift l]
          exact hl
        · refine .inr (mem_filter.2 ⟨mem_univ _, ?_⟩)
          rw [hcube, map_add, torusReduce_single, hlift l]
          exact hl }

end Closure

/-- **The projection of the torus's own top family is a weakened fluctuation family under the
native charge ceiling** (the instance the route needs: QED3.tex 31a47c5 l.12971–12972, "Project
directly from the chosen top system"; ruling 35): for odd `L` and `0 ≤ θ < 1` there are photon
constants `C ≥ 0`, `γ > 0` (those of `isWeakenedFluctuationFamily_weakenedBasisFluctuation`, which
do not depend on the block counts) such that for all block counts `K' ∣ K''` with `M`, `K''` odd,
every level `k` with `9 ≤ L^k M`, `2 ≤ L K'`, `2 ≤ M`, every radius and charge under the native
ceiling, the projection of `weakenedBasisFluctuation (L^k) L M (L K'') M K'' k bE` satisfies every
clause at block count `K'`. -/
theorem exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_weakenedBasisFluctuation
    {L : ℕ} [NeZero L] (hL : Odd L) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (M K' K'' k : ℕ) [NeZero M] [NeZero K'] [NeZero K'']
      (h : K' ∣ K''), Odd M → Odd K'' → 9 ≤ L ^ k * M → 2 ≤ L * K' → 2 ≤ M →
      ∀ r : ℝ, 1 ≤ r → minimizerParamCount (Fin 3) * Real.log r ≤ γ / 2 * M →
      rootParamCount (Fin 3) * Real.log r ≤ γ / 2 * (L * M) →
      ∀ {e ε p₀ : ℝ}, 0 < e → 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
      2 * (C * r ^ (minimizerParamCount (Fin 3) + rootParamCount (Fin 3))) * e ^ (ε / 4) ≤ 1 →
      IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)) := by
  obtain ⟨C, γ, hC, hγ, H⟩ := isWeakenedFluctuationFamily_weakenedBasisFluctuation hL hθ0 hθ1 bE
  refine ⟨C, γ, hC, hγ, fun M K' K'' k _ _ _ h hM hK'' h9 hK2 hM2 r hr hl₁ hl₂ e ε p₀ he hp₀ hp
    hch ↦ ?_⟩
  have hK2' : 2 ≤ L * K'' :=
    hK2.trans (Nat.mul_le_mul_left L (Nat.le_of_dvd (NeZero.pos K'') h))
  exact isWeakenedFluctuationFamily_projectedFluctuationFamily
    (H M K'' k h9 hK2' hM2 r hr hl₁ hl₂ he hp₀ hp hch) hL hM hK'' h (le_trans (by norm_num) h9)
    hK2

/-- **Witness of the closure at a cover of degree `3`**: at `L = 3`, level `k = 1`, `M = 9`, the
smaller block count `K' = 13` and the top block count `K'' = 39`, the radius `r = 1`,
`ε = 1/200`, `θ = 0` and the box radius `p₀ = 0`, some charge `e > 0` makes the projection of the
top torus's own family a weakened fluctuation family at block count `13`, for every orthonormal
basis of the axial kernel. Not witnessed: that the projection is nonzero or differs from the
smaller torus's own family (it is expected to differ away from full strength); the print's sizes
(`L ≥ 4^8`, `4 L < M`). -/
theorem exists_isWeakenedFluctuationFamily_projectedFluctuationFamily_witness {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) 3)) :
    ∃ e : ℝ, 0 < e ∧ IsWeakenedFluctuationFamily 3 1 9 13 bE 1 0 e (1 / 200) 0
      (projectedFluctuationFamily (L := 3) (k := 1) ⟨1, rfl⟩ (⟨3, rfl⟩ : (13 : ℕ) ∣ 39)
        (weakenedBasisFluctuation (3 ^ 1) 3 9 (3 * 39) 9 39 1 bE)) := by
  obtain ⟨γ, hγ, H⟩ := exists_chargeCeiling_isWeakenedFluctuationFamily_weakenedBasisFluctuation
    (L := 3) ⟨1, rfl⟩ le_rfl one_pos bE
  have hlog₁ : minimizerParamCount (Fin 3) * Real.log 1 ≤ γ / 2 * ((9 : ℕ) : ℝ) := by
    rw [Real.log_one, mul_zero]
    positivity
  have hlog₂ : rootParamCount (Fin 3) * Real.log 1 ≤ γ / 2 * (((3 : ℕ) : ℝ) * ((9 : ℕ) : ℝ)) := by
    rw [Real.log_one, mul_zero]
    positivity
  obtain ⟨ē, hē, hP⟩ := H 9 39 1 (by norm_num) (by norm_num) (by norm_num) 1 le_rfl hlog₁ hlog₂
    (1 / 200) (by norm_num)
  exact ⟨ē, hē, isWeakenedFluctuationFamily_projectedFluctuationFamily
    (hP ē hē le_rfl 0 le_rfl (Real.rpow_nonneg hē.le _)) ⟨1, rfl⟩ ⟨4, rfl⟩ ⟨19, rfl⟩
    (⟨3, rfl⟩ : (13 : ℕ) ∣ 39) (by norm_num) (by norm_num)⟩

end AbelianGauge
