/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverDiracCellCopySign
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality

/-!
# The phases of the chain on two tori at connections agreeing over the copy of a polymer

QED3.tex 31a47c5 prop:rgcov-supported-rows l.13121–13124 ("connections agreeing on bonds meeting
`X̃`") for the phases of the chain (l.7640–7643): the nested phases `e^{i q τ_k B}` and the coarse
transports `e^{i q τ B(z', z)}` of the top torus at `B₂ = F₂ + A_χ` are those of the smaller torus
at `B₁ = F₁ + A_χ`, read at the reductions, as soon as the seam-free connections `F₂` and
`F₁ ∘ p` agree on the links based over the copy. These are the premises `hτ`, `hψc` of
`weakenedDiracCell_apply_eq_copySign_mul_of_agree` at the phase maps of the chain.

* `OddCover.nestedPhaseMap_pullback_torusReduce_of_eq`: the phase map at a pulled back
  connection, for a top side `T' = J T`;
* `OddCover.coarseTransportMap_pullback_torusReduce`: the coarse transports at a pulled back
  connection (the contour of a unit block of the top torus projects onto the contour of the
  reduced block: the two block centres move by the same period of the smaller torus);
* `OddCover.expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree`,
  `OddCover.expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree`.

Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ}

/-- **The phase map of the top torus at a pulled back connection, for a top side `T' = J T`**
(the phases of QED3.tex 31a47c5 l.7640–7643 on the two tori of l.12925–12927):
`nestedPhaseMap_pullback_siteProj` after the substitution `T' = J T`. -/
theorem nestedPhaseMap_pullback_torusReduce_of_eq {J T T' : ℕ} [NeZero J] [NeZero T] [NeZero T']
    (hT : T' = J * T) (hTT : T ∣ T') {L k : ℕ} (hL : 0 < L) (hk : L ^ k ∣ T)
    (A : CubicalCell (Fin (n + 1) → ZMod T) (Fin (n + 1)) 1 → ℂ)
    (v : (Fin (n + 1) → ZMod T') × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap (ZMod.torusCast T') L k ZMod.torusLift
        (fun c ↦ A (linkEquiv (torusReduce (Fin (n + 1)) hTT (linkEquiv.symm c).1,
          (linkEquiv.symm c).2))) v =
      nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift A
        (torusReduce (Fin (n + 1)) hTT v.1, v.2) := by
  subst hT
  exact nestedPhaseMap_pullback_siteProj hL hk A v

/-- **The coarse transports of the top torus at a pulled back connection** (FBM1's
`τ A(z', z)`, QED3.tex 31a47c5 l.7640–7643, on the two tori of l.12925–12927): for unit tori of
sides `N₁ ∣ N₂` with `L ∣ N₁`, site tori of sides `T₁ = L^k N₁ ∣ T₂`, the coarse transport of
`A ∘ p` at a unit block `z` of the top torus is the coarse transport of `A` at the reduction of
`z`. The lift of `z` is the lift of its reduction plus `N₁ w`; the centres of its block of side
`L^k` and of its block of side `L^{k+1}` both move by `L^k N₁ w`, a period of the smaller site
torus (`contourSumₗ_comp_addMonoidHom`). -/
theorem coarseTransportMap_pullback_torusReduce {N₁ N₂ T₁ T₂ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero T₁] [NeZero T₂] (hN : N₁ ∣ N₂) (hT : T₁ ∣ T₂) {L k : ℕ} (hL : 0 < L) (hLN : L ∣ N₁)
    (hT₁ : T₁ = L ^ k * N₁) (A : CubicalCell (Fin (n + 1) → ZMod T₁) (Fin (n + 1)) 1 → ℂ)
    (z : Fin (n + 1) → ZMod N₂) :
    coarseTransportMap (ZMod.torusCast T₂) L k N₂
        (fun c ↦ A (linkEquiv (torusReduce (Fin (n + 1)) hT (linkEquiv.symm c).1,
          (linkEquiv.symm c).2))) z =
      coarseTransportMap (ZMod.torusCast T₁) L k N₁ A (torusReduce (Fin (n + 1)) hN z) := by
  obtain ⟨N', rfl⟩ := hLN
  subst hT₁
  have hlift : ZMod.torusLift z = ZMod.torusLift (torusReduce (Fin (n + 1)) hN z) +
      ((L : ℤ) * (N' : ℤ)) • (fun μ ↦ (((z μ).val / (L * N') : ℕ) : ℤ)) := by
    funext μ
    have hval : (torusReduce (Fin (n + 1)) hN z μ).val = (z μ).val % (L * N') :=
      val_torusReduce hN z μ
    simp only [ZMod.torusLift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hval]
    have h := (Nat.mod_add_div (z μ).val (L * N')).symm
    exact_mod_cast h
  have hbi : blockIndex L (ZMod.torusLift z) =
      blockIndex L (ZMod.torusLift (torusReduce (Fin (n + 1)) hN z)) +
        (N' : ℤ) • (fun μ ↦ (((z μ).val / (L * N') : ℕ) : ℤ)) := by
    rw [hlift, blockIndex_add_mul_smul hL]
  have hc1 : blockCenter (L ^ (k + 1)) (blockIndex L (ZMod.torusLift z)) =
      blockCenter (L ^ (k + 1)) (blockIndex L (ZMod.torusLift (torusReduce (Fin (n + 1)) hN z))) +
        ((L ^ k * (L * N') : ℕ) : ℤ) • (fun μ ↦ (((z μ).val / (L * N') : ℕ) : ℤ)) := by
    rw [hbi, blockCenter_add_smul,
      show ((L ^ (k + 1) : ℕ) : ℤ) * (N' : ℤ) = ((L ^ k * (L * N') : ℕ) : ℤ) by push_cast; ring]
  have hc0 : blockCenter (L ^ k) (ZMod.torusLift z) =
      blockCenter (L ^ k) (ZMod.torusLift (torusReduce (Fin (n + 1)) hN z)) +
        ((L ^ k * (L * N') : ℕ) : ℤ) • (fun μ ↦ (((z μ).val / (L * N') : ℕ) : ℤ)) := by
    rw [hlift, blockCenter_add_smul,
      show ((L ^ k : ℕ) : ℤ) * ((L : ℤ) * (N' : ℤ)) = ((L ^ k * (L * N') : ℕ) : ℤ) by
        push_cast; ring]
  have hper : ZMod.torusCast (L ^ k * (L * N')) (((L ^ k * (L * N') : ℕ) : ℤ) •
      (fun μ ↦ (((z μ).val / (L * N') : ℕ) : ℤ))) = 0 := by
    funext μ
    rw [ZMod.torusCast_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, Pi.zero_apply]
  have hf : ∀ y, torusReduce (Fin (n + 1)) hT (ZMod.torusCast T₂ y) =
      ZMod.torusCast (L ^ k * (L * N')) y := fun y ↦ funext fun μ ↦ by
    simp only [torusReduce_apply, ZMod.torusCast_apply, map_intCast]
  have key : ∀ G : LatticeLink (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) → ℝ,
      contourSumₗ (fun ν ↦ ZMod.torusCast T₂ (Pi.single ν 1))
          (ZMod.torusCast T₂ (blockCenter (L ^ (k + 1)) (blockIndex L (ZMod.torusLift z))))
          (blockCenter (L ^ k) (ZMod.torusLift z) -
            blockCenter (L ^ (k + 1)) (blockIndex L (ZMod.torusLift z)))
          (fun l ↦ G ⟨torusReduce (Fin (n + 1)) hT l.site, l.dir⟩) =
        contourSumₗ (fun ν ↦ ZMod.torusCast (L ^ k * (L * N')) (Pi.single ν 1))
          (ZMod.torusCast (L ^ k * (L * N')) (blockCenter (L ^ (k + 1))
            (blockIndex L (ZMod.torusLift (torusReduce (Fin (n + 1)) hN z)))))
          (blockCenter (L ^ k) (ZMod.torusLift (torusReduce (Fin (n + 1)) hN z)) -
            blockCenter (L ^ (k + 1))
              (blockIndex L (ZMod.torusLift (torusReduce (Fin (n + 1)) hN z)))) G := by
    intro G
    have h := contourSumₗ_comp_addMonoidHom (torusReduce (Fin (n + 1)) hT)
      (fun ν ↦ ZMod.torusCast T₂ (Pi.single ν 1))
      (ZMod.torusCast T₂ (blockCenter (L ^ (k + 1)) (blockIndex L (ZMod.torusLift z))))
      (blockCenter (L ^ k) (ZMod.torusLift z) -
        blockCenter (L ^ (k + 1)) (blockIndex L (ZMod.torusLift z))) G
    refine h.trans ?_
    simp only [hf]
    rw [hc1, hc0, map_add, hper, add_zero, add_sub_add_right_eq_sub]
  have hfield : latticeLinkField
      (fun c ↦ A (linkEquiv (torusReduce (Fin (n + 1)) hT (linkEquiv.symm c).1,
        (linkEquiv.symm c).2))) =
      fun l ↦ latticeLinkField A ⟨torusReduce (Fin (n + 1)) hT l.site, l.dir⟩ := by
    funext l
    simp only [latticeLinkField, Equiv.symm_apply_apply]
  rw [coarseTransportMap_apply, coarseTransportMap_apply, hfield, LinearMap.complexExtend_apply,
    LinearMap.complexExtend_apply, key (fun l ↦ (latticeLinkField A l).re),
    key (fun l ↦ (latticeLinkField A l).im)]

/-- PREMISE, said first: `hF`, the seam-free connections `F₂` and `F₁ ∘ p` agree on the links
based over the cubes of `Y` (part of the hypothesis of prop:rgcov-supported-rows, QED3.tex
31a47c5 l.13121–13124).
**The nested phases of the two tori over the copy** (the premise `hτ` of
`weakenedDiracCell_apply_eq_copySign_mul_of_agree` at the phase maps of the chain; QED3.tex
31a47c5 l.7640–7643, l.12925–12930): for `N₂ = J N₁`, `L` odd and `L^k ∣ s_c`, the phase
`e^{i q τ_k (F₂ + A_χ)}` at a chamber site `v` over `Y` is the phase `e^{i q τ_k (F₁ + A_χ)}` at
the reduction of `v`. The phases read the links based in the cube of `v`
(`expPhaseC_nestedPhaseMap_congr_of_cubeIndex`), the phase map does not see the seams
(`nestedPhaseMap_seam_eq_zero`) and commutes with the pullback
(`nestedPhaseMap_pullback_torusReduce_of_eq`). -/
theorem expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree {J L k N₁ N₂ K₂ sc : ℕ}
    [NeZero J] [NeZero L] [NeZero N₁] [NeZero N₂] (hN₂ : N₂ = J * N₁) (hN : N₁ ∣ N₂) (hL : Odd L)
    (hk : L ^ k ∣ sc) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (F₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) {Y : Finset (Fin 3 → ZMod K₂)}
    (hF : ∀ x μ, cubeIndex sc K₂ x ∈ Y →
      F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) x, μ⟩)
    (v : (Fin 3 → ZMod (L ^ k * N₂)) × SignedPerm (Fin 3)) (hv : cubeIndex sc K₂ v.1 ∈ Y) :
    expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift)
        (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) αχ) (LatticeLink.equivCubicalCell.symm c))
        (torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) v.1, v.2) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift)
        (fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) αχ) (LatticeLink.equivCubicalCell.symm c))
        v := by
  have hLpos : 0 < L := hL.pos
  have hT : L ^ k * N₂ = J * (L ^ k * N₁) := by rw [hN₂]; ring
  have hsplit : ∀ {M : ℕ} [NeZero M] (F : LatticeLink (Fin 3 → ZMod M) (Fin 3) → ℂ),
      L ^ k ∣ M → nestedPhaseMap (ZMod.torusCast M) L k ZMod.torusLift
          (fun c ↦ (F + chamberSeamField M αχ) (LatticeLink.equivCubicalCell.symm c)) =
        nestedPhaseMap (ZMod.torusCast M) L k ZMod.torusLift
          (fun c ↦ F (LatticeLink.equivCubicalCell.symm c)) := by
    intro M _ F hM
    have e : (fun b ↦ (F + chamberSeamField M αχ) (LatticeLink.equivCubicalCell.symm b)) =
        (fun b ↦ F (LatticeLink.equivCubicalCell.symm b)) +
          fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ M) αχ b : ℝ) : ℂ) := by
      funext b
      simp only [Pi.add_apply, chamberSeamField, Equiv.apply_symm_apply]
    rw [e, map_add, nestedPhaseMap_seam_eq_zero hLpos hM, add_zero]
  have hloc := expPhaseC_nestedPhaseMap_congr_of_cubeIndex (n := 2) (N' := N₂) (K := K₂) hL hk q
    (Y := Y)
    (A₁ := fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) αχ) (LatticeLink.equivCubicalCell.symm c))
    (A₂ := fun c ↦ ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) ↦
        F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) l.site, l.dir⟩) +
      chamberSeamField (L ^ k * N₂) αχ) (LatticeLink.equivCubicalCell.symm c))
    (fun x μ hx ↦ by
      simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
        LatticeLink.equivProd_symm_apply, Pi.add_apply]
      rw [hF x μ hx]) v hv
  rw [hloc]
  refine Units.ext ?_
  simp only [coe_expPhaseC]
  rw [hsplit F₁ (dvd_mul_right _ _), hsplit _ (dvd_mul_right _ _)]
  have hA : (fun b ↦ F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN)
        (LatticeLink.equivCubicalCell.symm b).site, (LatticeLink.equivCubicalCell.symm b).dir⟩) =
      fun c ↦ F₁ (LatticeLink.equivCubicalCell.symm
        (linkEquiv (torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) (linkEquiv.symm c).1,
          (linkEquiv.symm c).2))) := by
    funext c
    obtain ⟨⟨y, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  rw [hA, nestedPhaseMap_pullback_torusReduce_of_eq (n := 2) hT (mul_dvd_mul_left (L ^ k) hN)
    hLpos (dvd_mul_right _ _) (fun b ↦ F₁ (LatticeLink.equivCubicalCell.symm b)) v]

/-- PREMISES, said first: `hF` as in
`expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree`; the coarse blocks `π₂` of the top
torus are aligned blocks of side `L L^k` of its site torus.
**The coarse transports of the two tori over the copy** (the premise `hψc` of
`weakenedDiracCell_apply_eq_copySign_mul_of_agree` at the coarse phases of the chain; QED3.tex
31a47c5 l.7640–7643, l.12925–12930): for `N₁ ∣ N₂` with `L ∣ N₁`, `L ∣ N₂` and `L L^k ∣ s_c`, the
coarse phase `e^{i q τ (F₂ + A_χ)(z', z)}` at a unit block `e` in the coarse block of a site `x`
over `Y` is the coarse phase `e^{i q τ (F₁ + A_χ)(z', z)}` at the reduction of `e`
(`expPhaseC_coarseTransportMap_congr_of_cubeIndex`, `coarseTransportMap_seam_eq_zero`,
`coarseTransportMap_pullback_torusReduce`). -/
theorem expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree {L k N₁ N₂ K₂ sc : ℕ}
    [NeZero L] [NeZero N₁] [NeZero N₂] {Bc₂ : Type*} (hN : N₁ ∣ N₂) (hLN₁ : L ∣ N₁)
    (hLN₂ : L ∣ N₂) (hk : L * L ^ k ∣ sc) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (F₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ) {Y : Finset (Fin 3 → ZMod K₂)}
    {π₂ : (Fin 3 → ZMod N₂) → Bc₂}
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (hF : ∀ x μ, cubeIndex sc K₂ x ∈ Y →
      F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) x, μ⟩)
    (e : Fin 3 → ZMod N₂) (x : Fin 3 → ZMod (L ^ k * N₂))
    (he : π₂ e = π₂ (torusBlockIndex (L ^ k) N₂ x)) (hx : cubeIndex sc K₂ x ∈ Y) :
    expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁)) L k N₁)
        (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) αχ) (LatticeLink.equivCubicalCell.symm c))
        (torusReduce (Fin 3) hN e) =
      expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂)
        (fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) αχ) (LatticeLink.equivCubicalCell.symm c))
        e := by
  have hLpos : 0 < L := NeZero.pos L
  obtain ⟨N₁', rfl⟩ := hLN₁
  obtain ⟨N₂', rfl⟩ := hLN₂
  have : NeZero N₁' := ⟨fun h ↦ NeZero.ne (L * N₁') (by rw [h, mul_zero])⟩
  have : NeZero N₂' := ⟨fun h ↦ NeZero.ne (L * N₂') (by rw [h, mul_zero])⟩
  have he' : torusBlockIndex L N₂' e =
      torusBlockIndex L N₂' (torusBlockIndex (L ^ k) (L * N₂') x) := by
    obtain ⟨x', rfl⟩ := surjective_torusCoarse (n := 2) (L ^ k) (L * N₂') e
    exact ((isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ k) L N₂').2 x' x).2
      ((hπ₂.2 x' x).1 he)
  have hsplit : ∀ {M' : ℕ} [NeZero M']
      (F : LatticeLink (Fin 3 → ZMod (L ^ k * (L * M'))) (Fin 3) → ℂ),
      coarseTransportMap (ZMod.torusCast (L ^ k * (L * M'))) L k (L * M')
          (fun c ↦ (F + chamberSeamField (L ^ k * (L * M')) αχ)
            (LatticeLink.equivCubicalCell.symm c)) =
        coarseTransportMap (ZMod.torusCast (L ^ k * (L * M'))) L k (L * M')
          (fun c ↦ F (LatticeLink.equivCubicalCell.symm c)) := by
    intro M' _ F
    have e : (fun b ↦ (F + chamberSeamField (L ^ k * (L * M')) αχ)
          (LatticeLink.equivCubicalCell.symm b)) =
        (fun b ↦ F (LatticeLink.equivCubicalCell.symm b)) +
          fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * M')) αχ b : ℝ) : ℂ) := by
      funext b
      simp only [Pi.add_apply, chamberSeamField, Equiv.apply_symm_apply]
    rw [e, map_add, coarseTransportMap_seam_eq_zero (n := 2) k αχ, add_zero]
  have hloc := expPhaseC_coarseTransportMap_congr_of_cubeIndex (n := 2) (N' := N₂') (K := K₂) hk
    q (Y := Y)
    (A₁ := fun c ↦ (F₂ + chamberSeamField (L ^ k * (L * N₂')) αχ)
      (LatticeLink.equivCubicalCell.symm c))
    (A₂ := fun c ↦ ((fun l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N₂'))) (Fin 3) ↦
        F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) l.site, l.dir⟩) +
      chamberSeamField (L ^ k * (L * N₂')) αχ) (LatticeLink.equivCubicalCell.symm c))
    (fun x μ hx ↦ by
      simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
        LatticeLink.equivProd_symm_apply, Pi.add_apply]
      rw [hF x μ hx]) e x he' hx
  rw [hloc]
  refine Units.ext ?_
  simp only [coe_expPhaseC]
  rw [hsplit F₁, hsplit _]
  have hA : (fun b ↦ F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN)
        (LatticeLink.equivCubicalCell.symm b).site, (LatticeLink.equivCubicalCell.symm b).dir⟩) =
      fun c ↦ F₁ (LatticeLink.equivCubicalCell.symm
        (linkEquiv (torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) (linkEquiv.symm c).1,
          (linkEquiv.symm c).2))) := by
    funext c
    obtain ⟨⟨y, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  rw [hA, coarseTransportMap_pullback_torusReduce (n := 2) hN (mul_dvd_mul_left (L ^ k) hN)
    hLpos (dvd_mul_right L N₁') rfl (fun b ↦ F₁ (LatticeLink.equivCubicalCell.symm b)) e]

end AbelianGauge.OddCover
