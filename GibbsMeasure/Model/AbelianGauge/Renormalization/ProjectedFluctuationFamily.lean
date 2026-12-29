/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationCover
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFluctuationCover

/-!
# The projected photon fluctuation family of a smaller torus

REVIEWED (RV222), RE-SIGNED by ruling 224 item 2: the top block count is a free number `K''`
with a divisibility proof `K' ∣ K''` as typing argument (no cover degree in the type, no
transport at the flow's sides); the oddness of `L` stays a typing argument of the index map and
the symmetric lift stays. Nothing counted; nothing here is a step of the print's proof until the
agreement theorem of the two flows exists.

QED3.tex 31a47c5 l.12953–12967: a parameter family of the top system projects to
`Õ(s) = O₂(p^* s)` restricted to the character subspace, with the kernel
eq:rgcov-signed-image-kernel (l.12963–12967); the photon character is `χ = 1`. On the composite
field `Z(s')ζ` of eq:rgnl-weakened-photon (l.11271–11273) this is the top field at the pulled-back
coordinates `ζ ∘ ρ` and parameters `s' ∘ p`, read at a lift of the link: the column sum of the
image kernel is the sum over the fibre of `ζ ∘ ρ`. No factor enters; the image sums are inside
the object and are not estimated. The route is generalised in the photon family only (NARROWER
THAN THE PRINT: prop:rgcov-projected-system, l.12974–12979, is printed for kernel systems of both
kinds).

* `projectedFluctuationFamily`: the projection of a top family of block count `K''` to the block
  count `K'`, `K' ∣ K''`;
* `differentiable_projectedFluctuationFamily`, `projectedFluctuationFamily_add`,
  `projectedFluctuationFamily_smul`, `star_projectedFluctuationFamily`: the clauses
  `differentiable`, `map_add`, `map_smul`, `star_apply` of `IsWeakenedFluctuationFamily` for the
  projection of every top family that has them (composition);
* `projectedFluctuationFamily_one`: the clause `one`, from the top's clause and the exact cover
  consistency at full strength (l.12977–12978, the exact operators of the smaller torus);
* `projectedFluctuationFamily_weakenedBasisFluctuation_eq_periodize`: at the torus's own top
  family the projection is the periodised field of the cover layer applied to the coordinates
  (the column sum over the fibre; no oddness and no size hypothesis);
* `weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily`: at the torus's own top family the
  top field at pulled-back data is the periodic pullback of the projected field (the cover
  identities of the weakened field at every section);
* `IsLocallyRegular.of_comp_torusReduce`, `projectedFluctuationFamily_isLocallyRegular`: the
  clause `isLocallyRegular` of the projection of the torus's own top family, by pullback; no
  factor and no image sum enters (the print's isometric pullback of fields, l.13019–13021).

NOT here: the clauses `dependsOn`, `apply_congr_of_weakeningCells`, `linkMap_blockSymm` and
`levelZero_apply_congr_of_weakeningCells` of the projection and the instance of
`IsWeakenedFluctuationFamily` (ProjectedFluctuationFamilyClosure.lean: the closure theorem).
Away from full strength the projection of the torus's own top family is NOT shown equal to the
smaller torus's own family; it is expected to differ (see the definition).

## References

* QED3.tex 31a47c5: l.11229–11232, l.11269–11276, l.12925–12984, l.13019–13021.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace LatticeGauge.Abelian

/-- **The symmetric representative lifts the sites**: for `m ∣ n`, reading every coordinate of a
site of `(ℤ/m)³` by its representative of least absolute value (`ZMod.valMinAbs`, the
representative of `minimalLift`) gives a site of `(ℤ/n)³` that reduces to it. -/
theorem torusReduce_intCast_valMinAbs {m n : ℕ} (h : m ∣ n) (x : Fin 3 → ZMod m) :
    torusReduce (Fin 3) h (fun μ ↦ (((x μ).valMinAbs : ℤ) : ZMod n)) = x := by
  funext μ
  rw [torusReduce_apply, map_intCast, ZMod.coe_valMinAbs]

/-- **Local regularity descends along the reduction of the tori**: for `m ∣ m'`, if the periodic
pullback `l ↦ B ⟨p l.site, l.dir⟩` of a link field `B` on `(ℤ/m)³` to `(ℤ/m')³` is locally regular
on the whole torus, so is `B`. Every site of `(ℤ/m)³` is the reduction of a site, and the
reduction maps the translates by `e_α` and by an integer displacement to the same translates. -/
theorem IsLocallyRegular.of_comp_torusReduce {m m' : ℕ} [NeZero m] (h : m ∣ m') {n : ℕ}
    {θ t₁ t₂ t₃ : ℝ} {B : LatticeLink (Fin 3 → ZMod m) (Fin 3) → ℂ}
    (hB : IsLocallyRegular n Set.univ θ t₁ t₂ t₃
      fun l : LatticeLink (Fin 3 → ZMod m') (Fin 3) ↦ B ⟨torusReduce (Fin 3) h l.site, l.dir⟩) :
    IsLocallyRegular n Set.univ θ t₁ t₂ t₃ B := by
  obtain ⟨h₁, h₂, h₃⟩ := hB
  have hr : ∀ r : Fin 3 → ℤ, torusReduce (Fin 3) h (fun σ ↦ (r σ : ZMod m')) =
      fun σ ↦ (r σ : ZMod m) := fun r ↦ funext fun σ ↦ by rw [torusReduce_apply, map_intCast]
  refine ⟨fun y _ μ _ ↦ ?_, fun y _ α _ μ _ _ ↦ ?_, fun y r α μ hrn _ _ _ _ _ _ _ _ ↦ ?_⟩
  · obtain ⟨y', rfl⟩ := torusReduce_surjective h y
    exact h₁ y' (Set.mem_univ _) μ (Set.mem_univ _)
  · obtain ⟨y', rfl⟩ := torusReduce_surjective h y
    have := h₂ y' (Set.mem_univ _) α (Set.mem_univ _) μ (Set.mem_univ _) (Set.mem_univ _)
    simpa only [map_add, torusReduce_single] using this
  · obtain ⟨y', rfl⟩ := torusReduce_surjective h y
    have := h₃ y' r α μ hrn (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    simpa only [map_add, torusReduce_single, hr] using this

end LatticeGauge.Abelian

namespace AbelianGauge

variable {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K'']

/-- REVIEWED DEFINITION (RV222; re-signed by ruling 224 item 2. Data only: a function of the top
family; the oddness of `L` and the divisibility `K' ∣ K''` only type the index maps
`sliceIndexReduce` and `torusReduce`, as there, and the value does not depend on their proofs).
**The projected photon fluctuation family** (QED3.tex 31a47c5 l.12953–12967 at the photon
character `χ = 1`, read on the composite field of eq:rgnl-weakened-photon l.11271–11273;
prop:rgcov-projected-system l.12974–12979): for a family `Z` on the top torus of block count
`K''` and `K' ∣ K''` (cover degree `K'' / K'`; `L` or `1` at the flow), the family of the torus
of block count `K'`
`Z̃(z, s')(l) = Z(z ∘ ρ, s' ∘ p)(l̃)`, `ρ = sliceIndexReduce` the reduction of the fluctuation
indices, `p` the reduction of both parameter tori (`torusReduce`), `l̃` the lift of the link by
the symmetric representative of its site.

At the torus's own top family the object IS the composite of the two image-sum kernels
`H̃(s) (C E) C̃(s')` of eq:rgcov-signed-image-kernel applied to the coordinates: it is the
periodised top field applied to `z`
(`projectedFluctuationFamily_weakenedBasisFluctuation_eq_periodize`), and for odd sizes that
periodisation is the composite of the periodised factors
(`periodize_weakenedFluctuation_comp_torusReduce` and its `_of_eq_one` form); evaluating the top
operator on the periodic coordinates performs the image sums.

The print's projection is defined for families that commute with the smaller period
translations (l.12959–12962). A family with the clause `linkMap_blockSymm` at odd `L`, `M`, `K''`
does: its field at pulled-back data takes equal values on links with equal reductions (for the
torus's own top family `weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily`; for every
family of the predicate `IsWeakenedFluctuationFamily.apply_eq_of_torusReduce_eq`, in
ProjectedFluctuationFamilyClosure.lean), and then every lift gives this value. For any other
family the value at the symmetric representative is a definitional choice with no printed
counterpart.

Away from full strength the projection of the torus's own top family is not the smaller torus's
own family in general: the far-lift image sums of the exact photon minimiser, which separate the
two, are computed numerically non-zero at `(L, k, ℓ₁) = (5, 1, 5)` and cover degree `3` (about
1.8 and 20 percent of the nearest-lift term at two rows); this is not a Lean statement and
nothing is computed at the print's sizes. -/
def projectedFluctuationFamily {κb : Type*} (hL : Odd L) (h : K' ∣ K'')
    (Z : ((Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ) →
      ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) : ℂ :=
  Z (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t))
    ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩

variable {κb : Type*} [Fintype κb]
  {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} {r p₀ e ε θ : ℝ}
  {Z : ((Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ) →
    ((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ}

/-- **The projected family is holomorphic in the parameters** (the clause `differentiable`,
QED3.tex 31a47c5 l.6064, l.11216): the top's clause composed with the linear pullback `s' ↦ s' ∘ p`
of the parameters. -/
theorem differentiable_projectedFluctuationFamily (hL : Odd L) (h : K' ∣ K'')
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) :
    Differentiable ℂ fun σ' ↦ projectedFluctuationFamily hL h Z z σ' l := by
  have hp : Differentiable ℂ fun σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ ↦
      fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h) t) :=
    differentiable_pi.2 fun t ↦ differentiable_apply _
  exact (hZ.differentiable
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩).comp hp

/-- **The projected family is additive in the box coordinates** (the clause `map_add`, QED3.tex
31a47c5 l.11271–11273): the pullback of coordinates is additive. -/
theorem projectedFluctuationFamily_add (hL : Odd L) (h : K' ∣ K'')
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z)
    (z z' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    projectedFluctuationFamily hL h Z (z + z') σ' =
      projectedFluctuationFamily hL h Z z σ' + projectedFluctuationFamily hL h Z z' σ' :=
  funext fun l ↦ congrFun (hZ.map_add
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun Υ ↦ z' (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t)))
    ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩

/-- **The projected family is homogeneous in the box coordinates** (the clause `map_smul`,
QED3.tex 31a47c5 l.11271–11273). -/
theorem projectedFluctuationFamily_smul (hL : Odd L) (h : K' ∣ K'')
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z) (c : ℝ)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    projectedFluctuationFamily hL h Z (c • z) σ' =
      (c : ℂ) • projectedFluctuationFamily hL h Z z σ' :=
  funext fun l ↦ congrFun (hZ.map_smul c
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t)))
    ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩

/-- **The projected family is real at real coordinates** (the clause `star_apply`, QED3.tex
31a47c5 l.6064–6065, l.11230–11232): conjugation commutes with the pullback of the
parameters. -/
theorem star_projectedFluctuationFamily (hL : Odd L) (h : K' ∣ K'')
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    star (projectedFluctuationFamily hL h Z z σ') =
      projectedFluctuationFamily hL h Z z (star σ') :=
  funext fun l ↦ congrFun (hZ.star_apply
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t)))
    ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩

/-- **At full strength the projected family is the exact photon field of the smaller torus** (the
clause `one`, QED3.tex 31a47c5 l.6065–6066, l.11229–11230; prop:rgcov-projected-system
l.12977–12978, "At full strength its operators are the exact smaller-torus operators"): from the
top's clause `one`, the full-strength identity of the native field on both tori, and the exact
cover consistency of the weakened field at full strength (both branches of the row side
`L ^ k`). Odd `L` (l.4259), odd `M` and odd top count `K''` (the odd tori of l.12926: `ℓ` odd,
`ℓ_i / (L M)` odd); `2 ≤ L^k M` and `2 ≤ L K'` as in the native clause. -/
theorem projectedFluctuationFamily_one (hL : Odd L) (hM : Odd M) (hK'' : Odd K'')
    (h : K' ∣ K'') (h2 : 2 ≤ L ^ k * M) (hK2 : 2 ≤ L * K')
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ Z)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) :
    projectedFluctuationFamily hL h Z z 1 =
      chamberPhotonField L k (L * (M * K')) rfl (chamberBlockFluctuation L (M * K') k bE z) := by
  have hK2' : 2 ≤ L * K'' :=
    hK2.trans (Nat.mul_le_mul_left L (Nat.le_of_dvd (NeZero.pos K'') h))
  have hcov : weakenedFluctuation (L ^ k) L M (L * K'') M K'' k bE 1 1 *ᵥ
        (fun Υ ↦ ((z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) : ℝ) : ℂ)) =
      fun l ↦ (weakenedFluctuation (L ^ k) L M (L * K') M K' k bE 1 1 *ᵥ fun Υ ↦ (z Υ : ℂ))
        ⟨torusReduce (Fin 3)
          (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l.site,
          l.dir⟩ := by
    by_cases hn1 : L ^ k = 1
    · exact weakenedFluctuation_one_mulVec_comp_sliceIndexReduce_of_eq_one hn1 (by ring)
        (by ring) hM (mul_dvd_mul_left L h) rfl rfl hL hM hK'' h
        (mul_dvd_mul_left M h) k bE fun Υ ↦ (z Υ : ℂ)
    · exact weakenedFluctuation_one_mulVec_comp_sliceIndexReduce hn1 (by ring) (by ring) h2 hK2
        hK2' hL.pow hM (hL.mul hK'') (mul_dvd_mul_left L h) rfl rfl hL hM
        hK'' h (mul_dvd_mul_left M h) k bE fun Υ ↦ (z Υ : ℂ)
  have htop := chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L
    (M * K'') k bE hL (M := M) (K := L * K'') M K'' (by ring) h2 hK2'
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
  have href := chamberPhotonField_chamberBlockFluctuation_eq_weakenedBasisFluctuation L (M * K')
    k bE hL (M := M) (K := L * K') M K' (by ring) h2 hK2 z
  funext l
  have hπ : (⟨torusReduce (Fin 3)
      (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
      (fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K''))))), l.dir⟩ :
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) = l :=
    LatticeLink.ext (torusReduce_intCast_valMinAbs _ _) rfl
  have hone := congrFun (hZ.one (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ)))
    ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩
  rw [href]
  exact (hone.trans (congrFun htop _)).trans ((congrFun hcov _).trans
    (congrArg (fun l' ↦ (weakenedFluctuation (L ^ k) L M (L * K') M K' k bE 1 1 *ᵥ
      fun Υ ↦ (z Υ : ℂ)) l') hπ))

/-- **At the torus's own top family the projection is the periodised field of the cover layer**
(QED3.tex 31a47c5 eq:rgcov-signed-image-kernel l.12963–12967 at `χ = 1`, on the composite field of
eq:rgnl-weakened-photon l.11271–11273): `Z̃(z, s') = periodize l̃ ρ 1 𝒵(p^* s'_M, p^* s'_{LM}) z`,
the row lifted by the symmetric representative and the columns summed over the fibres of the
reduction `ρ` of the fluctuation indices with weight `1`: each column of the top is used once, no
count of the fibre, no sign, no normalisation. No oddness of the tori and no size condition: an
identity of finite sums (`Matrix.periodize_mulVec`). The cover layer's statements about this
periodisation (`periodize_weakenedFluctuation_comp_torusReduce`,
`periodize_weakenedFluctuation_apply_eq_singleCopy`) therefore apply to the projection of the
torus's own top family. -/
theorem projectedFluctuationFamily_weakenedBasisFluctuation_eq_periodize [DecidableEq κb]
    (hL : Odd L) (h : K' ∣ K'') (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z σ' =
      periodize (fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) ↦
          (⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩ :
            LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3)))
        (sliceIndexReduce κb hL (mul_dvd_mul_left M h)) 1
        (weakenedFluctuation (L ^ k) L M (L * K'') M K'' k bE
          (fun x ↦ σ' (.inl (torusReduce (Fin 3) (mul_dvd_mul_left L h) x)))
          (fun x ↦ σ' (.inr (torusReduce (Fin 3) h x)))) *ᵥ fun Υ ↦ (z Υ : ℂ) := by
  funext l
  simp only [periodize_mulVec, Pi.one_apply, one_mul]
  rfl

/-- **At the torus's own top family the top field at pulled-back data is the periodic pullback of
the projected field** (QED3.tex 31a47c5 l.12953–12967 at `χ = 1`): for odd `L`, `M`, `K''`,
`Z_top(ζ ∘ ρ, s' ∘ p)(l) = Z̃(ζ, s')(π l)`, `π` the reduction of the links. From the cover
identities of the weakened field at pulled-back parameters, at every section
(LineFluctuationCover.lean:94 at the sides `L^k ≠ 1`, LevelZeroFluctuationCover.lean:254 at the
side `1`), applied at the lift of the definition: the top field at pulled-back data is the
pullback of the composite of the periodic images, so its value at a link is its value at the
lift of the reduced link. -/
theorem weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily (hL : Odd L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'')
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE
        (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
        (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
          (torusReduce (Fin 3) h) t)) =
      fun l ↦ projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z σ'
        ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k)
          (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l.site, l.dir⟩ := by
  classical
  have hs₂ := sliceIndexReduce_surjective (ι := Fin 3) (κ := κb) hL (mul_dvd_mul_left M h)
  have hlift : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
      (⟨torusReduce (Fin 3)
        (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
        (fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K''))))), l.dir⟩ :
          LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) = l :=
    fun l ↦ LatticeLink.ext (torusReduce_intCast_valMinAbs _ _) rfl
  obtain ⟨X, hX⟩ : ∃ X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ,
      weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE
          (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
          (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
            (torusReduce (Fin 3) h) t)) =
        fun l ↦ X ⟨torusReduce (Fin 3)
          (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l.site,
          l.dir⟩ := by
    by_cases hn1 : L ^ k = 1
    · exact ⟨_, weakenedFluctuation_mulVec_comp_sliceIndexReduce_of_eq_one hn1 (by ring)
        (by ring) hM (mul_dvd_mul_left L h) rfl rfl hL hM hK'' h
        (mul_dvd_mul_left M h) k bE (fun t ↦ σ' (.inl t)) (fun t ↦ σ' (.inr t))
        (fun l ↦ ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))),
          l.dir⟩) hlift (Function.surjInv hs₂) (Function.surjInv_eq hs₂)
        fun Υ ↦ (z Υ : ℂ)⟩
    · exact ⟨_, weakenedFluctuation_mulVec_comp_sliceIndexReduce hn1 (by ring) (by ring) hL.pow
        hM (hL.mul hK'') (mul_dvd_mul_left L h) rfl rfl hL hM hK'' h
        (mul_dvd_mul_left M h) k bE (fun t ↦ σ' (.inl t)) (fun t ↦ σ' (.inr t))
        (fun l ↦ ⟨fun μ ↦ (((l.site μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))),
          l.dir⟩) hlift (Function.surjInv hs₂) (Function.surjInv_eq hs₂)
        fun Υ ↦ (z Υ : ℂ)⟩
  funext l
  exact (congrFun hX l).trans ((congrArg X (hlift ⟨torusReduce (Fin 3)
    (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l.site,
      l.dir⟩).symm).trans (congrFun hX ⟨fun μ ↦ (((torusReduce (Fin 3)
        (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h))) l.site
          μ).valMinAbs : ℤ) : ZMod (L ^ k * (L * (M * K'')))), l.dir⟩).symm)

/-- **The projection of the torus's own top family is locally regular on the box and the
polydisc** (the clause `isLocallyRegular`, QED3.tex 31a47c5 prop:rgnl-contour-domains
l.11293–11297; the print argues the `H_k` estimates of the projection by the isometric pullback
of fields, l.13019–13021): if
the top's own family has the clause at the radius `r` and the box radius `p₀`, its projection has
it at the same constants. The pulled-back coordinates stay in the box and the pulled-back
parameters in the polydisc, the top field there is the periodic pullback of the projected field
(`weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily`), and local regularity descends
(`IsLocallyRegular.of_comp_torusReduce`). No factor and no image sum enters. -/
theorem projectedFluctuationFamily_isLocallyRegular (hL : Odd L) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'')
    (hZ : IsWeakenedFluctuationFamily L k M K'' bE r p₀ e ε θ
      (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE))
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (hz : ∀ c, |z c| ≤ p₀) (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ)
    (hσ' : ∀ i, ‖σ' i‖ ≤ r) :
    IsLocallyRegular (L ^ k) Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      (projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z σ') := by
  have hreg := hZ.isLocallyRegular
    (fun Υ ↦ z (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ))
    (fun Υ ↦ hz _)
    (fun t ↦ σ' (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h) t)) (fun t ↦ hσ' _)
  rw [weakenedBasisFluctuation_comp_eq_projectedFluctuationFamily hL hM hK'' h bE z σ'] at hreg
  exact IsLocallyRegular.of_comp_torusReduce _ hreg

end AbelianGauge
