/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverProjectedFermionBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSeamPullback
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberSubvolume
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverParametrix
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockIntertwining
public import GibbsMeasure.Model.ChamberDirac.BoundaryCharacter
public import GibbsMeasure.Model.ChamberDirac.BlockedChartUnits
public import GibbsMeasure.Model.ChamberDirac.LevelZeroGauge
public import GibbsMeasure.Model.LatticeGauge.Abelian.NestedContourSymmetry

/-!
# The block phases of the top torus are the pullback of those of the smaller torus

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12974–13054). On the two tori `T₂ → T₁`
(l.12925–12927) the top system is evaluated at the pulled back connection,
`Õ(s, A) = O₂(p*s, p*A)` (l.12952); the averaging phases of a connection are
`φ_B = e^{i e_k η_k (τ_k B)}` (l.7640–7643). This file computes the phases of the top torus at the
chain's connection `B ∘ p + A_χ` (the pulled back connection plus the cover's own seam,
l.6428–6431):

* `LatticeGauge.Abelian.pathSum_comp_addMonoidHom`, `contourSumₗ_comp_addMonoidHom`,
  `nestedContourSumₗ_comp_addMonoidHom`: the path, contour and nested contour sums are natural in
  an additive map of the lattices;
* `OddCover.nestedPhaseMap_pullback_siteProj`: for `L^k ∣ T` the phase map of the cover at a
  pulled back connection is that of the smaller torus at the projected site;
* `OddCover.chamberSitePhase_pullback_add_chamberSeamField`: the phases of the cover at
  `B ∘ p + A_χ` are the UNSIGNED pullback of the phases of the smaller torus at `B + A_χ` (the
  phase map does not see the seam, `nestedPhaseMap_seam_eq_zero`);
* `OddCover.fermionSignCircle_eq_of_isTorusBlocks`: the antiperiodic sign `σ` is constant on
  aligned blocks whose side divides the side of the smaller torus;
* `AffineSignedPerm.penalizedOperatorC_mul_of_block_eq`,
  `AffineSignedPerm.chartPenalizedOperatorC_mul_of_block_eq`: phases constant on the coarse blocks
  do not change the penalized operator nor its local operators.

So the signed pullback `(ψ₁ ∘ p) σ` of the statements of theorem F is NOT the cover's phase field
of the chain; the two differ by `σ`, which is constant on the coarse blocks, and give the same
operators.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

namespace LatticeGauge.Abelian

/-- **Path sums are natural in an additive map of the lattices**: the path sum of a pulled back
field from `x` is the path sum of the field along the image steps from `f x`. -/
theorem pathSum_comp_addMonoidHom {X X' ι M : Type*} [AddGroup X] [AddGroup X']
    [AddCommGroup M] (f : X →+ X') (e : ι → X) (A : LatticeLink X' ι → M) (x : X)
    (w : List (ι × Bool)) :
    pathSum e (fun l ↦ A ⟨f l.site, l.dir⟩) x w = pathSum (fun ν ↦ f (e ν)) A (f x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    have h : f (stepTarget e x s) = stepTarget (fun ν ↦ f (e ν)) (f x) s := by
      unfold stepTarget
      split_ifs <;> simp only [map_add, map_sub]
    rw [pathSum_cons, pathSum_cons, ih, h]
    simp only [map_sub]

/-- **Contour averages are natural in an additive map of the lattices.** -/
theorem contourSumₗ_comp_addMonoidHom {X X' ι : Type*} [AddCommGroup X] [AddCommGroup X']
    [Fintype ι] [DecidableEq ι] (f : X →+ X') (e : ι → X) (x : X) (m : ι → ℤ)
    (A : LatticeLink X' ι → ℝ) :
    contourSumₗ e x m (fun l ↦ A ⟨f l.site, l.dir⟩) = contourSumₗ (fun ν ↦ f (e ν)) (f x) m A := by
  simp only [contourSumₗ_apply, pathSum_comp_addMonoidHom]

/-- **Nested contour sums are natural in an additive map of the lattices**: for `p : ℤ^ι → X`
and `f : X → X'` additive, the nested contour sum of a field pulled back along `f` is the nested
contour sum of the field for the quotient map `f ∘ p`. -/
theorem nestedContourSumₗ_comp_addMonoidHom {X X' ι : Type*} [AddCommGroup X] [AddCommGroup X']
    [Fintype ι] [DecidableEq ι] (p : (ι → ℤ) →+ X) (f : X →+ X') (L k : ℕ) (y : ι → ℤ)
    (A : LatticeLink X' ι → ℝ) :
    nestedContourSumₗ p L k y (fun l ↦ A ⟨f l.site, l.dir⟩) =
      nestedContourSumₗ (f.comp p) L k y A := by
  simp only [nestedContourSumₗ, LinearMap.sum_apply, contourSumₗ_comp_addMonoidHom,
    AddMonoidHom.comp_apply]

end LatticeGauge.Abelian

namespace AffineSignedPerm

section BlockConst

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N : ℕ} [NeZero N]
  {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] [Finite Bc]

/-- **Phases constant on the coarse blocks leave both block means unchanged** (FBM1
(block-algebra)): for aligned surjective blocks `β₁` of side `ℓ₁ > 0` and `c` constant on the
blocks of `π ∘ β₁`, `Q♯Q` and `Q♯ Π_π(ψ_L) Q` at the phases `ψ · c` are those at `ψ`. -/
theorem blockLiftUnits_mul_blockAverageUnits_mul_of_block_eq {ℓ₁ : ℕ} (hℓ₁ : 0 < ℓ₁)
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hs₁ : Surjective β₁)
    (π : B₁ → Bc) (ψL : B₁ → ℂˣ) (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (c : (Fin (n + 1) → ZMod N) → ℂˣ) (hc : ∀ x x', π (β₁ x) = π (β₁ x') → c x = c x') :
    blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * c v.1) *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * c v.1) =
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
            β₁ v.1) ψ ∧
    blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * c v.1) * blockMeanUnits (s := s) π ψL *
      blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (fun v ↦ ψ v * c v.1) =
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ * blockMeanUnits (s := s) π ψL *
        blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          ψ := by
  have hN := fun e ↦ hβ₁.card_filter_fst_eq hℓ₁ hs₁ e
  constructor
  · rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits]
    exact blockMeanUnits_mul_of_block_eq _ ψ (fun v ↦ c v.1) fun v v' h ↦ hc _ _ (congrArg π h)
  · rw [blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits _ hN,
      blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits _ hN]
    simp only [← mul_assoc]
    exact blockMeanUnits_mul_of_block_eq _ (fun v ↦ ψL (β₁ v.1) * ψ v) (fun v ↦ c v.1)
      fun v v' h ↦ hc _ _ h

/-- **Phases constant on the coarse blocks do not change the penalized operator.** -/
theorem penalizedOperatorC_mul_of_block_eq (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    {ℓ₁ : ℕ} (hℓ₁ : 0 < ℓ₁) {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hs₁ : Surjective β₁) (M : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc) (ψL : B₁ → ℂˣ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (c : (Fin (n + 1) → ZMod N) → ℂˣ) (hc : ∀ x x', π (β₁ x) = π (β₁ x') → c x = c x')
    (cf : Bool × Bool → ℂ) :
    penalizedOperatorC γ w ρ p β₁ M Γ π ψL z (fun v ↦ ψ v * c v.1) cf =
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ cf := by
  obtain ⟨h1, h2⟩ :=
    blockLiftUnits_mul_blockAverageUnits_mul_of_block_eq (s := s) hℓ₁ hβ₁ hs₁ π ψL ψ c hc
  rw [penalizedOperatorC, penalizedOperatorC, h1, h2]

/-- **Phases constant on the coarse blocks do not change the local penalized operators.** -/
theorem chartPenalizedOperatorC_mul_of_block_eq {K : ℕ} [NeZero K] (L : ℕ) [NeZero L]
    {ℓ₁ : ℕ} [NeZero ℓ₁] {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hs₁ : Surjective β₁) (M : ℝ) (J sc : ℕ) (Γ : Matrix s s ℂ) (π : B₁ → Bc) (ψL : B₁ → ℂˣ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (c : (Fin (n + 1) → ZMod N) → ℂˣ) (hc : ∀ x x', π (β₁ x) = π (β₁ x') → c x = c x')
    (cf : Bool × Bool → ℂ) (k : Fin (n + 1) → ZMod K) :
    chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z (fun v ↦ ψ v * c v.1) cf k =
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf k := by
  obtain ⟨h1, h2⟩ := blockLiftUnits_mul_blockAverageUnits_mul_of_block_eq (s := s)
    (NeZero.pos ℓ₁) hβ₁ hs₁ π ψL ψ c hc
  rw [chartPenalizedOperatorC, chartPenalizedOperatorC, h1, h2]

end BlockConst

end AffineSignedPerm

namespace AbelianGauge.OddCover

variable {n : ℕ} {J T : ℕ} [NeZero J] [NeZero T]

/-- **The lift of a site of the cover is the lift of its projection plus a period**: for
`L^k ∣ T`, `⌊x⌋ = ⌊p x⌋ + L^k w` with `w = (T / L^k) ⌊x / T⌋` in the coordinates `0 ≤ x < J T`,
and `L^k w` is a period of `(ℤ/T)^{n+1}`. -/
theorem torusLift_eq_torusLift_siteProj_add {L k : ℕ} (hk : L ^ k ∣ T)
    (x : Fin (n + 1) → ZMod (J * T)) :
    ZMod.torusLift x = ZMod.torusLift (siteProj J T x) +
        ((L ^ k : ℕ) : ℤ) • (fun μ ↦ (((T / L ^ k) * ((x μ).val / T) : ℕ) : ℤ)) ∧
      ZMod.torusCast T
        (((L ^ k : ℕ) : ℤ) • (fun μ ↦ (((T / L ^ k) * ((x μ).val / T) : ℕ) : ℤ))) = 0 := by
  have h1 : ∀ μ, L ^ k * (T / L ^ k * ((x μ).val / T)) = T * ((x μ).val / T) := fun μ ↦ by
    rw [← mul_assoc, Nat.mul_div_cancel' hk]
  refine ⟨funext fun μ ↦ ?_, funext fun μ ↦ ?_⟩
  · have hval : (siteProj J T x μ).val = (x μ).val % T := val_siteProj (J := J) (N := T) x μ
    have hN : (x μ).val = (x μ).val % T + L ^ k * (T / L ^ k * ((x μ).val / T)) := by
      rw [h1]
      exact (Nat.mod_add_div _ _).symm
    simp only [ZMod.torusLift_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hval]
    exact_mod_cast hN
  · have e : ((L ^ k : ℕ) : ℤ) * (((T / L ^ k * ((x μ).val / T) : ℕ)) : ℤ) =
        ((T * ((x μ).val / T) : ℕ) : ℤ) := by
      rw [← Nat.cast_mul, h1]
    rw [ZMod.torusCast_apply, Pi.smul_apply, smul_eq_mul, e, Int.cast_natCast, Nat.cast_mul,
      ZMod.natCast_self, zero_mul, Pi.zero_apply]

/-- **The phase map of the cover at a pulled back connection** (ROUTE NOTE: theorem F is not in
the print; the phases of l.7640–7643 on the two tori of l.12925–12927): for `0 < L` and
`L^k ∣ T`, `τ_k (A ∘ p) (v) = τ_k (A) (p v)`. -/
theorem nestedPhaseMap_pullback_siteProj {L k : ℕ} (hL : 0 < L) (hk : L ^ k ∣ T)
    (A : CubicalCell (Fin (n + 1) → ZMod T) (Fin (n + 1)) 1 → ℂ)
    (v : (Fin (n + 1) → ZMod (J * T)) × SignedPerm (Fin (n + 1))) :
    nestedPhaseMap (ZMod.torusCast (J * T)) L k ZMod.torusLift
        (fun c ↦ A (linkEquiv (siteProj J T (linkEquiv.symm c).1, (linkEquiv.symm c).2))) v =
      nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift A (siteProj J T v.1, v.2) := by
  have hc : (AddMonoidHom.mk' (siteProj (ι := Fin (n + 1)) J T) (siteProj_add J T)).comp
      (ZMod.torusCast (J * T)) = ZMod.torusCast T :=
    AddMonoidHom.ext fun y ↦ siteProj_torusCast (J := J) (N := T) y
  obtain ⟨hlift, hper⟩ := torusLift_eq_torusLift_siteProj_add (J := J) hk v.1
  have key : ∀ G : LatticeLink (Fin (n + 1) → ZMod T) (Fin (n + 1)) → ℝ,
      Abelian.nestedContourSumₗ (ZMod.torusCast (J * T)) L k (ZMod.torusLift v.1)
          (fun l ↦ G ⟨siteProj J T l.site, l.dir⟩) =
        Abelian.nestedContourSumₗ (ZMod.torusCast T) L k (ZMod.torusLift (siteProj J T v.1))
          G := by
    intro G
    have h := Abelian.nestedContourSumₗ_comp_addMonoidHom (ZMod.torusCast (J * T))
      (AddMonoidHom.mk' (siteProj J T) (siteProj_add J T)) L k (ZMod.torusLift v.1) G
    rw [hc] at h
    refine h.trans ?_
    rw [hlift, Abelian.nestedContourSumₗ_add_pow_smul (ZMod.torusCast T) hL _ _ hper]
  have hfield : latticeLinkField
      (fun c ↦ A (linkEquiv (siteProj J T (linkEquiv.symm c).1, (linkEquiv.symm c).2))) =
      fun l ↦ latticeLinkField A ⟨siteProj J T l.site, l.dir⟩ := by
    funext l
    simp only [latticeLinkField, Equiv.symm_apply_apply]
  rw [nestedPhaseMap_apply, nestedPhaseMap_apply, hfield, LinearMap.complexExtend_apply,
    LinearMap.complexExtend_apply, key (fun l ↦ (latticeLinkField A l).re),
    key (fun l ↦ (latticeLinkField A l).im)]

omit [NeZero J] in
/-- **The antiperiodic sign is constant on aligned blocks** whose side `a` divides the side `T`
of the smaller torus: `σ(x) = e^{i π ∑ ⌊x_μ / T⌋}` reads `x` only through `⌊x / a⌋`. -/
theorem fermionSignCircle_eq_of_isTorusBlocks {ι B : Type*} [Fintype ι] {a : ℕ} (ha : a ∣ T)
    {β : (ι → ZMod (J * T)) → B} (hβ : IsTorusBlocks a β) {x x' : ι → ZMod (J * T)}
    (h : β x = β x') :
    fermionSignCircle (J := J) (N := T) x = fermionSignCircle (J := J) (N := T) x' := by
  obtain ⟨c, rfl⟩ := ha
  have hμ : ∀ μ, (x μ).val / (a * c) = (x' μ).val / (a * c) := fun μ ↦ by
    rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, (hβ.2 x x').1 h μ]
  simp only [fermionSignCircle, hμ]

/-- **The block phases of the top torus at the chain's connection are the UNSIGNED pullback**
(ROUTE NOTE: theorem F is not in the print; the phases `φ_B = e^{i e_k η_k (τ_k B)}` of
l.7640–7643 on the two tori of l.12925–12927, at the top system's connection `p*A` of l.12952 plus
the cover's own seam `A_χ`, l.6428–6431): for `L^k ∣ T`, the phases of the cover at
`B ∘ p + A_χ` are those of the smaller torus at `B + A_χ` read at `p x`. The phase map sees
neither seam (`nestedPhaseMap_seam_eq_zero`). The signed pullback `(ψ₁ ∘ p) σ` of the statements
of theorem F differs from these phases by `σ`, which is constant on the coarse blocks
(`fermionSignCircle_eq_of_isTorusBlocks`); the operators agree
(`penalizedOperatorC_mul_of_block_eq`). -/
theorem chamberSitePhase_pullback_add_chamberSeamField (L k : ℕ) [NeZero L] (hk : L ^ k ∣ T)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (x : Fin 3 → ZMod (J * T)) :
    chamberSitePhase L k q
        ((fun l ↦ B ⟨siteProj J T l.site, l.dir⟩) + chamberSeamField (J * T) αχ) x =
      chamberSitePhase L k q (B + chamberSeamField T αχ) (siteProj J T x) := by
  have hL : 0 < L := NeZero.pos L
  have hsplit : ∀ {M : ℕ} [NeZero M] (F : LatticeLink (Fin 3 → ZMod M) (Fin 3) → ℂ)
      (y : Fin 3 → ZMod M), L ^ k ∣ M →
      chamberSitePhase L k q (F + chamberSeamField M αχ) y = chamberSitePhase L k q F y := by
    intro M _ F y hM
    refine Units.ext ?_
    simp only [chamberSitePhase, coe_expPhaseC]
    have e : (fun b ↦ (F + chamberSeamField M αχ) (LatticeLink.equivCubicalCell.symm b)) =
        (fun b ↦ F (LatticeLink.equivCubicalCell.symm b)) +
          fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ M) αχ b : ℝ) : ℂ) := by
      funext b
      simp only [Pi.add_apply, chamberSeamField, Equiv.apply_symm_apply]
    rw [e, map_add, nestedPhaseMap_seam_eq_zero hL hM, add_zero]
  rw [hsplit _ _ (hk.mul_left J), hsplit _ _ hk]
  refine Units.ext ?_
  simp only [chamberSitePhase, coe_expPhaseC]
  have hA : (fun b ↦ B ⟨siteProj J T (LatticeLink.equivCubicalCell.symm b).site,
      (LatticeLink.equivCubicalCell.symm b).dir⟩) = fun c ↦
        B (LatticeLink.equivCubicalCell.symm
          (linkEquiv (siteProj J T (linkEquiv.symm c).1, (linkEquiv.symm c).2))) := by
    funext c
    obtain ⟨⟨y, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective c
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  rw [hA, nestedPhaseMap_pullback_siteProj hL hk (fun b ↦ B (LatticeLink.equivCubicalCell.symm b))
    (x, 1)]

end AbelianGauge.OddCover
