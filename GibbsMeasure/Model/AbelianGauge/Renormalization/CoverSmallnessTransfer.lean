/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Matrix.WeightedImageNorm
public import GibbsMeasure.Model.ChamberDirac.CharacterRowBounds
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedPolymerSpec

/-!
# Theorem F: the smallness of the cover from that of the smaller torus

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054). The print asserts that pullback
preserves the parameter polydisc and the connection domains (l.12941). This file proves the part
of that sentence that the route uses, for the smallness hypotheses of the polymer specification
`exists_perturbedPolymerKernelSym_spec` (not the print's domains as sets): at the cover data chosen
as the signed pullback of the data of the smaller torus (`σ = fermionSignCircle`, `p = siteProj`),

* the pointwise hypotheses hold verbatim: `norm_signedPullback_sub_gaugeLinkField_le` (link field
  against the pulled back gauge, `g₂ = σ · (g₁ ∘ p)`),
  `exists_norm_signedPullback_phase_sub_le`, `exists_norm_signedPullback_coarsePhase_sub_le` (the
  fine and coarse phases), `blockMean_one_mul_blockMean_pullback_eq` (the nesting identity);
* the global hypothesis does not grow: `weightedRowNorm_signedPullback_sub_le`,
  `‖F₂ - G₂‖ ≤ ‖F₁ - G₁‖` in the exponentially weighted row norms of the two tori, for the
  penalized operator `F` and the blocked operator `G` at the background. The sign gauge
  conjugates both operators of the cover by one diagonal unitary; the plain pullbacks are
  weight-one images of the operators of the smaller torus
  (`isWeightedImage_penalizedOperatorC_pullback`, `isWeightedImage_blockedChamberDirac_pullback`);
  both have sup range `L ℓ₁ < N / 4`, so
  `Matrix.IsWeightedImage.weightedRowNorm_le_of_injOn_support` applies.

Host lemmas: the complex chamber operator along a covering map
(`AffineSignedPerm.isWeightedImage_chamberDiracC_of_map_add`, `..._blockedChamberDiracC_...`), the
weight-one image of a block mean with complex phases, and the torus facts
(`OddCover.eq_of_siteProj_eq_of_torusSupDist_lt`, `OddCover.torusDist_le_torusDist_siteProj`,
`OddCover.siteProj_cubeIndex`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker NNReal

namespace AffineSignedPerm

section ComplexDescent

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [DecidableEq X] [DecidableEq Y] in
/-- **The complex bond phases of a pulled back link field are pulled back** along a site map with
`π (y + p v) = π y + p' v`. -/
theorem bondPhaseC_eq_of_map_add {p : (Fin (n + 1) → ℤ) →+ Y} {p' : (Fin (n + 1) → ℤ) →+ X}
    {π : Y → X} (hπ : ∀ y v, π (y + p v) = π y + p' v)
    {z : CubicalCell Y (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ y μ, z (linkEquiv (y, μ)) = z' (linkEquiv (π y, μ)))
    (x : Y × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p z x i = bondPhaseC p' z' (Prod.map π id x) i := by
  have hsub : ∀ y v, π (y - p v) = π y - p' v := fun y v ↦ by
    rw [eq_sub_iff_add_eq, ← hπ, sub_add_cancel]
  simp only [bondPhaseC, Prod.map, id, hz, hsub]

/-- **The chamber Dirac matrix of a complex link field on a covering torus is the image of weight
one of that of the base** (`isWeightedImage_chamberDirac_of_map_add` at complex link fields): for a
site map with `π (y + p v) = π y + p' v` and the link field pulled back by `π`. -/
theorem isWeightedImage_chamberDiracC_of_map_add [Finite X] [Fintype Y] [Fintype s]
    {p : (Fin (n + 1) → ℤ) →+ Y} {p' : (Fin (n + 1) → ℤ) →+ X} {π : Y → X}
    (hπ : ∀ y v, π (y + p v) = π y + p' v) (M : ℝ)
    {z : CubicalCell Y (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ y μ, z (linkEquiv (y, μ)) = z' (linkEquiv (π y, μ))) :
    IsWeightedImage (Prod.map (Prod.map π id) id) 1 (chamberDiracC p γ w ρ M z)
      (chamberDiracC p' γ w ρ M z') := by
  have := Fintype.ofFinite X
  rw [chamberDiracC, chamberDiracC]
  refine (IsWeightedImage.one.smul _).sub (IsWeightedImage.sum _ fun i _ ↦ ?_)
  refine isWeightedImage_hoppingMatrix (f := Prod.map π id) (N := (chamberNeighbor p · i))
    (N' := (chamberNeighbor p' · i)) (fun x ↦ prodMap_chamberNeighbor hπ x i) fun x ↦ ?_
  rw [bondPhaseC_eq_of_map_add hπ hz]
  rfl

/-- **The blocked chamber operator of a complex link field on a covering torus is the image of
weight one of that of the base**, when the two means are. -/
theorem isWeightedImage_blockedChamberDiracC_of_map_add [Fintype X] [Fintype Y] [Fintype s]
    {p : (Fin (n + 1) → ℤ) →+ Y} {p' : (Fin (n + 1) → ℤ) →+ X} {π : Y → X}
    (hπ : ∀ y v, π (y + p v) = π y + p' v) (M : ℝ)
    {z : CubicalCell Y (Fin (n + 1)) 1 → ℂ} {z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ y μ, z (linkEquiv (y, μ)) = z' (linkEquiv (π y, μ))) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₁' P_L' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : IsWeightedImage (Prod.map (Prod.map π id) id) 1 P₁ P₁')
    (hL : IsWeightedImage (Prod.map (Prod.map π id) id) 1 P_L P_L') (c : Bool × Bool → ℂ) :
    IsWeightedImage (Prod.map (Prod.map π id) id) 1
      (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c)
      (blockedChamberDiracC γ w ρ p' M z' (1 ⊗ₖ Γ) P₁' P_L' c) := by
  rw [blockedChamberDiracC, blockedChamberDiracC]
  exact (isWeightedImage_chamberDiracC_of_map_add γ w ρ hπ M hz).add (IsWeightedImage.sum _
    fun a _ ↦ (IsWeightedImage.penaltyPiece
      (isWeightedImage_one_kronecker (Prod.map π id) 1 Γ) h₁ hL a).smul _)

end ComplexDescent

section MeanDescent

variable {V' V s B₂ B₁ : Type*} [Fintype V'] [Fintype V] [DecidableEq V'] [DecidableEq V]
  [DecidableEq s] [Fintype s] [DecidableEq B₂] [DecidableEq B₁]

/-- **A block mean with complex phases is a diagonal conjugate of the mean without phases**:
`Π_ψ = diag(ψ⁻¹) Π⁰ diag(ψ)`. -/
theorem blockMeanUnits_eq_diagonal_mul_blockMean_one_mul_diagonal (β : V → B₁) (ψ : V → ℂˣ) :
    blockMeanUnits (s := s) β ψ =
      diagonal (fun a : V × s ↦ (((ψ a.1)⁻¹ : ℂˣ) : ℂ)) * blockMean β 1 *
        diagonal fun a : V × s ↦ (ψ a.1 : ℂ) := by
  ext a b
  rw [mul_diagonal, diagonal_mul, blockMeanUnits_apply, blockMean_one_apply]
  split_ifs <;> ring

omit [DecidableEq V'] in
/-- **The block mean of plainly pulled back phases is the image of weight one of the block mean**,
when the projection maps every block bijectively onto a block. -/
theorem isWeightedImage_blockMean_comp (pr : V' → V) {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)}) (φ : V → Circle) :
    IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) 1 (blockMean β₂ fun v ↦ φ (pr v))
      (blockMean β₁ φ) := by
  have h := isWeightedImage_blockMean (s := s) pr hbij (σ := 1) (fun _ ↦ mul_one 1)
    (φ₂ := fun v ↦ φ (pr v)) (φ₁ := φ) 1 (fun _ ↦ by simp)
  intro a j
  simpa using h a j

omit [DecidableEq V'] in
/-- **The block mean with complex phases of plainly pulled back phases is the image of weight one
of the block mean**, when the projection maps every block bijectively onto a block. -/
theorem isWeightedImage_blockMeanUnits_comp (pr : V' → V) {β₂ : V' → B₂} {β₁ : V → B₁}
    (hbij : ∀ a, Set.BijOn pr {x | β₂ x = β₂ a} {y | β₁ y = β₁ (pr a)}) (ψ : V → ℂˣ) :
    IsWeightedImage (fun a : V' × s ↦ (pr a.1, a.2)) 1 (blockMeanUnits β₂ fun v ↦ ψ (pr v))
      (blockMeanUnits β₁ ψ) := by
  classical
  rw [blockMeanUnits_eq_diagonal_mul_blockMean_one_mul_diagonal,
    blockMeanUnits_eq_diagonal_mul_blockMean_one_mul_diagonal]
  exact (isWeightedImage_blockMean_comp (s := s) pr hbij 1).diagonal_mul_mul_diagonal
    (fun a : V × s ↦ (((ψ a.1)⁻¹ : ℂˣ) : ℂ)) fun a ↦ (ψ a.1 : ℂ)

end MeanDescent

/-- `‖σ u - σ G‖ = ‖u - G‖` for unimodular `σ`, `u`, `G`. -/
theorem norm_coe_mul_sub_coe_mul_left (σ u G : Circle) :
    ‖((σ * u : Circle) : ℂ) - ((σ * G : Circle) : ℂ)‖ = ‖(u : ℂ) - (G : ℂ)‖ := by
  rw [Circle.coe_mul, Circle.coe_mul, ← mul_sub, norm_mul, Circle.norm_coe, one_mul]

end AffineSignedPerm

namespace AbelianGauge.OddCover

section Torus

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N]

omit [NeZero J] [NeZero N] in
/-- **Two sites of the cover over one site of the smaller torus are equal if they are closer than
`N`**: the difference of two lifts is a multiple of `N` in every direction. -/
theorem eq_of_siteProj_eq_of_torusSupDist_lt {x y : Fin (n + 1) → ZMod (J * N)}
    (hxy : siteProj J N x = siteProj J N y) (hd : ZMod.torusSupDist x y < N) : x = y := by
  funext μ
  have hμ : ZMod.castHom (Dvd.intro_left J rfl) (ZMod N) (x μ - y μ) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congrFun hxy μ
  have hd' : (x μ - y μ).valMinAbs.natAbs < N :=
    (ZMod.natAbs_valMinAbs_le_torusSupDist x y μ).trans_lt hd
  have h0 : (((x μ - y μ).valMinAbs : ℤ) : ZMod N) = 0 := by
    calc (((x μ - y μ).valMinAbs : ℤ) : ZMod N)
        = ZMod.castHom (Dvd.intro_left J rfl) (ZMod N)
            (((x μ - y μ).valMinAbs : ℤ) : ZMod (J * N)) := (map_intCast _ _).symm
      _ = ZMod.castHom (Dvd.intro_left J rfl) (ZMod N) (x μ - y μ) := by
          rw [ZMod.coe_valMinAbs]
      _ = 0 := hμ
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  have hv : (x μ - y μ).valMinAbs = 0 :=
    Int.eq_zero_of_abs_lt_dvd h0 (by rw [Int.abs_eq_natAbs]; exact_mod_cast hd')
  exact sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 hv)

omit [NeZero J] [NeZero N] in
/-- **The projection keeps the `ℓ¹` distance of two sites within half the smaller side**: if the
sup distance on the cover is at most `N / 2`, every periodic coordinate distance is kept. -/
theorem torusDist_le_torusDist_siteProj {x y : Fin (n + 1) → ZMod (J * N)}
    (hd : 2 * ZMod.torusSupDist x y ≤ N) :
    torusDist x y ≤ torusDist (siteProj J N x) (siteProj J N y) := by
  unfold torusDist
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  have hν : (x ν - y ν).valMinAbs.natAbs ≤ N / 2 := by
    have := ZMod.natAbs_valMinAbs_le_torusSupDist x y ν
    omega
  have he : (((x ν - y ν).valMinAbs : ℤ) : ZMod N) =
      ((siteProj J N x ν - siteProj J N y ν).valMinAbs : ZMod N) := by
    rw [ZMod.coe_valMinAbs]
    calc (((x ν - y ν).valMinAbs : ℤ) : ZMod N)
        = ZMod.castHom (Dvd.intro_left J rfl) (ZMod N)
            (((x ν - y ν).valMinAbs : ℤ) : ZMod (J * N)) := (map_intCast _ _).symm
      _ = ZMod.castHom (Dvd.intro_left J rfl) (ZMod N) (x ν - y ν) := by
          rw [ZMod.coe_valMinAbs]
      _ = siteProj J N x ν - siteProj J N y ν := map_sub _ _ _
  exact_mod_cast ZMod.natAbs_min_of_le_div_two N _ _ he hν

/-- **The cube of the projection of a site is the projection of its cube**, for `s_c K = N`. -/
theorem siteProj_cubeIndex {sc : ℕ} (hN : sc * K = N) (x : Fin (n + 1) → ZMod (J * N)) :
    siteProj J K (cubeIndex sc (J * K) x) = cubeIndex sc K (siteProj J N x) := by
  funext μ
  change siteProj J K (cubeIndex sc (J * K) x) μ = (((siteProj J N x μ).val / sc : ℕ) : ZMod K)
  have e : (x μ).val % N / sc = (x μ).val / sc % K := by
    have h := Nat.mod_mul_right_div_self (x μ).val sc K
    rwa [hN] at h
  rw [val_siteProj, e, ZMod.natCast_mod]
  simp only [siteProj, cubeIndex, map_natCast]

/-- **The projection of a site over the neighbours of a cube lies over the neighbours of the
projected cube**, for `s_c K = N`. -/
theorem siteProj_mem_cubeSites_cubeNeighbours {sc : ℕ} (hN : sc * K = N)
    {k : Fin (n + 1) → ZMod (J * K)} {x : Fin (n + 1) → ZMod (J * N)}
    (hx : x ∈ cubeSites sc (J * K) (cubeNeighbours k : Set (Fin (n + 1) → ZMod (J * K)))) :
    siteProj J N x ∈
      cubeSites sc K (cubeNeighbours (siteProj J K k) : Set (Fin (n + 1) → ZMod K)) := by
  simp only [cubeSites, Set.mem_preimage, Finset.mem_coe, cubeNeighbours,
    Fintype.mem_piFinset] at hx ⊢
  rw [← siteProj_cubeIndex hN]
  intro μ
  have h := hx μ
  simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
  simp only [siteProj]
  rcases h with h | h | h <;> simp [h]

/-- **The projection maps the aligned blocks of the cover bijectively onto those of the smaller
torus** (`bijOn_siteProj_blockIndex` at aligned block maps of one side). -/
theorem bijOn_siteProj_of_isTorusBlocks {a : ℕ} {B₂ B₁ : Type*}
    {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₂ : IsTorusBlocks a β₂) (hβ₁ : IsTorusBlocks a β₁) (x : Fin (n + 1) → ZMod (J * N)) :
    Set.BijOn (siteProj J N) {x' | β₂ x' = β₂ x} {y | β₁ y = β₁ (siteProj J N x)} := by
  obtain ⟨c, hc⟩ := hβ₁.1
  have e₂ : {x' | β₂ x' = β₂ x} = {x' | (fun i ↦ (x' i).val / a) = fun i ↦ (x i).val / a} :=
    Set.ext fun x' ↦ (hβ₂.2 x' x).trans funext_iff.symm
  have e₁ : {y | β₁ y = β₁ (siteProj J N x)} =
      {y | (fun i ↦ (y i).val / a) = fun i ↦ (siteProj J N x i).val / a} :=
    Set.ext fun y ↦ (hβ₁.2 y (siteProj J N x)).trans funext_iff.symm
  rw [e₂, e₁]
  exact bijOn_siteProj_blockIndex hc x

/-- **Sites of one aligned block of the cover project into one aligned block.** -/
theorem siteProj_block_eq {a : ℕ} {B₂ B₁ : Type*}
    {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₂ : IsTorusBlocks a β₂) (hβ₁ : IsTorusBlocks a β₁) {x y : Fin (n + 1) → ZMod (J * N)}
    (h : β₂ x = β₂ y) : β₁ (siteProj J N x) = β₁ (siteProj J N y) :=
  (bijOn_siteProj_of_isTorusBlocks hβ₂ hβ₁ y).mapsTo h

omit [NeZero J] [NeZero N] in
/-- **The projection is additive along the integer steps.** -/
theorem siteProj_add_torusCast (y : Fin (n + 1) → ZMod (J * N)) (v : Fin (n + 1) → ℤ) :
    siteProj J N (y + ZMod.torusCast (J * N) v) = siteProj J N y + ZMod.torusCast N v :=
  funext fun ν ↦ by
    simp only [siteProj, Pi.add_apply, map_add, ZMod.torusCast_apply, map_intCast]

/-- **(a) of the transfer, the link field** (ROUTE NOTE: theorem F is not in the print; this is
the part of l.12941 "pullback preserves the parameter polydisc and the connection domains" that
the route uses, for the closeness hypothesis of the polymer specification, not for the print's
domain as a set): for `s_c K = N`, if the link field `u₁` of the smaller torus is within `δ` of
the gauge `g₁ k` on the neighbours of every cube `k`, the signed pullback `(u₁ ∘ p) · dσ` is
within `δ` of the gauge `σ · (g₁ (p k) ∘ p)` on the neighbours of every cube `k` of the cover. -/
theorem norm_signedPullback_sub_gaugeLinkField_le {sc : ℕ} (hN : sc * K = N)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (g₁ : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) {δ : ℝ}
    (hu₁ : ∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k : Set (Fin (n + 1) → ZMod K)) →
      ‖(u₁ (linkEquiv (x, μ)) : ℂ) -
        gaugeLinkField (ZMod.torusCast N) (g₁ k) (linkEquiv (x, μ))‖ ≤ δ)
    (k : Fin (n + 1) → ZMod (J * K)) (x : Fin (n + 1) → ZMod (J * N)) (μ : Fin (n + 1))
    (hx : x ∈ cubeSites sc (J * K) (cubeNeighbours k : Set (Fin (n + 1) → ZMod (J * K)))) :
    ‖(((fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
        gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N)) :
          CubicalCell (Fin (n + 1) → ZMod (J * N)) (Fin (n + 1)) 1 → Circle)
          (linkEquiv (x, μ)) : ℂ) -
      gaugeLinkField (ZMod.torusCast (J * N))
        (fun y ↦ fermionSignCircle y * g₁ (siteProj J K k) (siteProj J N y))
        (linkEquiv (x, μ))‖ ≤ δ := by
  have h := hu₁ (siteProj J K k) (siteProj J N x) μ (siteProj_mem_cubeSites_cubeNeighbours hN hx)
  rw [gaugeLinkField_linkEquiv] at h
  rw [Pi.mul_apply, gaugeLinkField_linkEquiv, gaugeLinkField_linkEquiv]
  simp only [Equiv.symm_apply_apply]
  rw [siteProj_add_torusCast]
  have e : ((fermionSignCircle x * g₁ (siteProj J K k) (siteProj J N x))⁻¹ *
      (fermionSignCircle (x + ZMod.torusCast (J * N) (Pi.single μ 1)) *
        g₁ (siteProj J K k) (siteProj J N x + ZMod.torusCast N (Pi.single μ 1))) : Circle) =
      (fermionSignCircle x)⁻¹ * fermionSignCircle (x + ZMod.torusCast (J * N) (Pi.single μ 1)) *
        ((g₁ (siteProj J K k) (siteProj J N x))⁻¹ *
          g₁ (siteProj J K k) (siteProj J N x + ZMod.torusCast N (Pi.single μ 1))) := by
    rw [mul_inv, mul_mul_mul_comm]
  rw [e, mul_comm (u₁ (linkEquiv (siteProj J N x, μ))), norm_coe_mul_sub_coe_mul_left]
  exact h

/-- **(a) of the transfer, the fine phases** (ROUTE NOTE: theorem F is not in the print; part of
l.12941 for the closeness hypothesis of the spec): for `s_c K = N` and aligned blocks of one side
on both tori, if `φ₁'` is within `r` of `φ₁ · g₁ k · (c₁ ∘ β₁)` on the neighbours of every cube `k`
for some block phases `c₁`, then the signed pullback `(φ₁' ∘ p) σ` is within `r` of
`(φ₁ ∘ p) · σ (g₁ (p k) ∘ p) · (c₂ ∘ β₂)` on the neighbours of every cube `k` of the cover, for
block phases `c₂` of the cover. -/
theorem exists_norm_signedPullback_phase_sub_le {sc a : ℕ} (hN : sc * K = N) {B₂ B₁ : Type*}
    {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₂ : IsTorusBlocks a β₂) (hβ₁ : IsTorusBlocks a β₁)
    (φ₁ φ₁' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (g₁ : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) {r : ℝ}
    (hφ₁ : ∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k : Set (Fin (n + 1) → ZMod K)) →
      ‖(φ₁' v : ℂ) - (φ₁ v * g₁ k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ r)
    (k : Fin (n + 1) → ZMod (J * K)) :
    ∃ c₂ : B₂ → Circle, ∀ v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc (J * K) (cubeNeighbours k : Set (Fin (n + 1) → ZMod (J * K))) →
      ‖((φ₁' (siteProj J N v.1, v.2) * fermionSignCircle v.1 : Circle) : ℂ) -
        (φ₁ (siteProj J N v.1, v.2) *
          (fermionSignCircle v.1 * g₁ (siteProj J K k) (siteProj J N v.1)) * c₂ (β₂ v.1) :
            Circle)‖ ≤ r := by
  obtain ⟨c₁, hc₁⟩ := hφ₁ (siteProj J K k)
  have hf : FactorsThrough (fun x ↦ c₁ (β₁ (siteProj J N x))) β₂ :=
    fun x y h ↦ congrArg c₁ (siteProj_block_eq hβ₂ hβ₁ h)
  refine ⟨extend β₂ (fun x ↦ c₁ (β₁ (siteProj J N x))) 1, fun v hv ↦ ?_⟩
  rw [hf.extend_apply 1 v.1, mul_comm (φ₁' (siteProj J N v.1, v.2)),
    mul_left_comm (φ₁ (siteProj J N v.1, v.2)), mul_assoc (fermionSignCircle v.1),
    norm_coe_mul_sub_coe_mul_left]
  exact hc₁ (siteProj J N v.1, v.2) (siteProj_mem_cubeSites_cubeNeighbours hN hv)

/-- **(a) of the transfer, the coarse phases** (ROUTE NOTE: theorem F is not in the print; part
of l.12941 for the closeness hypothesis of the spec): for `s_c K = N` and aligned coarse blocks
of one side on both tori, if `φL₁` is within `r` of `g₁ k · (cL ∘ βL₁)` on the neighbours of every
cube `k`, then `(φL₁ ∘ p) σ` is within `r` of `σ (g₁ (p k) ∘ p) · (cL₂ ∘ βL₂)` on the neighbours
of every cube `k` of the cover. -/
theorem exists_norm_signedPullback_coarsePhase_sub_le {sc a : ℕ} (hN : sc * K = N)
    {C₂ C₁ : Type*} {βL₂ : (Fin (n + 1) → ZMod (J * N)) → C₂}
    {βL₁ : (Fin (n + 1) → ZMod N) → C₁} (hβ₂ : IsTorusBlocks a βL₂) (hβ₁ : IsTorusBlocks a βL₁)
    (φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (g₁ : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) {r : ℝ}
    (hφL₁ : ∀ k, ∃ cL : C₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k : Set (Fin (n + 1) → ZMod K)) →
      ‖(φL₁ v : ℂ) - (g₁ k v.1 * cL (βL₁ v.1) : Circle)‖ ≤ r)
    (k : Fin (n + 1) → ZMod (J * K)) :
    ∃ cL₂ : C₂ → Circle, ∀ v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc (J * K) (cubeNeighbours k : Set (Fin (n + 1) → ZMod (J * K))) →
      ‖((φL₁ (siteProj J N v.1, v.2) * fermionSignCircle v.1 : Circle) : ℂ) -
        (fermionSignCircle v.1 * g₁ (siteProj J K k) (siteProj J N v.1) * cL₂ (βL₂ v.1) :
          Circle)‖ ≤ r := by
  obtain ⟨cL, hcL⟩ := hφL₁ (siteProj J K k)
  have hf : FactorsThrough (fun x ↦ cL (βL₁ (siteProj J N x))) βL₂ :=
    fun x y h ↦ congrArg cL (siteProj_block_eq hβ₂ hβ₁ h)
  refine ⟨extend βL₂ (fun x ↦ cL (βL₁ (siteProj J N x))) 1, fun v hv ↦ ?_⟩
  rw [hf.extend_apply 1 v.1, mul_comm (φL₁ (siteProj J N v.1, v.2)),
    mul_assoc (fermionSignCircle v.1), norm_coe_mul_sub_coe_mul_left]
  exact hcL (siteProj J N v.1, v.2) (siteProj_mem_cubeSites_cubeNeighbours hN hv)

/-- **(a) of the transfer, the nesting identity** (ROUTE NOTE: theorem F is not in the print;
part of l.12941 for the hypothesis `Π⁰_L Π₁^φ = Π⁰_L` of the spec): for aligned unit blocks of one
side on both tori, the nesting identity of the smaller torus at `φ₁` gives that of the cover at
the plain pullback `φ₁ ∘ p` (the identity forces `φ₁` to be constant on the blocks,
`eq_of_blockMean_one_mul_blockMean_eq`, and the pullback is constant on the cover's blocks). -/
theorem blockMean_one_mul_blockMean_pullback_eq {a : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
    {B₂ B₁ Bc₂ Bc : Type*} [DecidableEq B₂] [DecidableEq B₁] [DecidableEq Bc₂] [DecidableEq Bc]
    {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ₂ : IsTorusBlocks a β₂) (hβ₁ : IsTorusBlocks a β₁) (π₂ : B₂ → Bc₂) (π₁ : B₁ → Bc)
    (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hL₁ : blockMean (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (π₁ ∘ β₁) v.1) 1 *
        blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ (π₁ ∘ β₁) v.1) 1) :
    blockMean (s := s)
        (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (π₂ ∘ β₂) v.1) 1 *
        blockMean (fun v ↦ β₂ v.1) (fun v ↦ φ₁ (siteProj J N v.1, v.2)) =
      blockMean (fun v ↦ (π₂ ∘ β₂) v.1) 1 := by
  rcases isEmpty_or_nonempty s with hs | hs
  · ext x _
    exact (IsEmpty.false x.2).elim
  · have hc : ∀ v v' : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)),
        β₂ v.1 = β₂ v'.1 → φ₁ (siteProj J N v.1, v.2) = φ₁ (siteProj J N v'.1, v'.2) :=
      fun v v' h ↦ eq_of_blockMean_one_mul_blockMean_eq (s := s)
        (β := fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (π₁ ∘ β₁) v.1)
        (β₁ := fun v ↦ β₁ v.1) (fun _ _ h ↦ congrArg π₁ h) hL₁
        (v := (siteProj J N v'.1, v'.2)) (v' := (siteProj J N v.1, v.2))
        (siteProj_block_eq hβ₂ hβ₁ h)
    have e := blockMean_mul_of_forall_eq (s := s)
      (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1) 1
      (fun v ↦ φ₁ (siteProj J N v.1, v.2)) hc
    simp only [Pi.one_apply, one_mul] at e
    rw [e]
    exact blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1) π₂

end Torus

section Operators

variable {n : ℕ} {J N : ℕ} [NeZero J] [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  {L ℓ₁ : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁] [DecidableEq Bc] [DecidableEq B₂]
  [DecidableEq Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

omit [NeZero J] [NeZero N] [DecidableEq s] [Fintype s] in
/-- The chamber projection is the product map of the projection of the sites. -/
theorem prodMap_siteProj_eq_chamberProj :
    (Prod.map (Prod.map (siteProj J N) id) id :
      ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s → _) = chamberProj J N :=
  funext fun _ ↦ rfl

/-- **The penalized operator of the cover at the plain pullback is the image of weight one of that
of the smaller torus** (ROUTE NOTE: theorem F is not in the print): for surjective aligned unit
blocks of side `ℓ₁` and coarse blocks of side `L ℓ₁` of each torus and coarse phases with
`ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`, at the link field `z₁ ∘ p` and the phases `ψ₁ ∘ p`. -/
theorem isWeightedImage_penalizedOperatorC_pullback [NeZero ℓ₁] [Fintype B₁] [Finite Bc]
    [Fintype B₂] [Finite Bc₂] (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁) (hs₂ : Surjective β₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂))
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ) :
    IsWeightedImage (chamberProj J N) 1
      (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        (fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) cf)
      (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) := by
  have hc₁ := hβ₁.card_filter_fst_eq (Nat.pos_of_ne_zero (NeZero.ne ℓ₁)) hs₁
  have hc₂ := hβ₂.card_filter_fst_eq (Nat.pos_of_ne_zero (NeZero.ne ℓ₁)) hs₂
  have h₁ : IsWeightedImage (Prod.map (Prod.map (siteProj J N) id) id) 1
      (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2)))
      (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) := by
    rw [blockLiftUnits_mul_blockAverageUnits, blockLiftUnits_mul_blockAverageUnits]
    exact isWeightedImage_blockMeanUnits_comp
      (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
      (bijOn_chamberBlock (bijOn_siteProj_of_isTorusBlocks hβ₂ hβ₁)) ψ₁
  have hL : IsWeightedImage (Prod.map (Prod.map (siteProj J N) id) id) 1
      (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) * blockMeanUnits (s := s) π₂ ψL₂ *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2)))
      (blockLiftUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
          blockMeanUnits (s := s) π₁ ψL₁ *
        blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) := by
    rw [blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits _ hc₂,
      blockLiftUnits_mul_blockMeanUnits_mul_blockAverageUnits _ hc₁]
    simp only [hψL]
    exact isWeightedImage_blockMeanUnits_comp
      (β₂ := π₂ ∘ fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
      (β₁ := π₁ ∘ fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
      (bijOn_chamberBlock (β₂ := π₂ ∘ β₂) (β₁ := π₁ ∘ β₁)
        (bijOn_siteProj_of_isTorusBlocks hπ₂ hπ₁)) fun u ↦ ψL₁ (β₁ u.1) * ψ₁ u
  rw [← prodMap_siteProj_eq_chamberProj]
  unfold penalizedOperatorC
  exact isWeightedImage_blockedChamberDiracC_of_map_add γ w ρ siteProj_add_torusCast M
    (fun y μ ↦ by simp only [Equiv.symm_apply_apply]) Γ h₁ hL cf

/-- **The blocked operator of the cover at the plain pullback is the image of weight one of that of
the smaller torus** (ROUTE NOTE: theorem F is not in the print): for aligned unit blocks of side
`ℓ₁` and coarse blocks of side `L ℓ₁` of each torus, at the link field `u₁ ∘ p` and the phases
`φ₁' ∘ p`, `φL₁ ∘ p`. -/
theorem isWeightedImage_blockedChamberDirac_pullback (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M' : ℝ)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    IsWeightedImage (chamberProj J N) 1
      (blockedChamberDirac γ w ρ (ZMod.torusCast (J * N)) M'
        (fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
        (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₂ v.1) fun v ↦ φ₁' (siteProj J N v.1, v.2))
        (blockMean (fun v ↦ (π₂ ∘ β₂) v.1) fun v ↦ φL₁ (siteProj J N v.1, v.2)) c)
      (blockedChamberDirac γ w ρ (ZMod.torusCast N) M' u₁ (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ (π₁ ∘ β₁) v.1) φL₁) c) := by
  have hu : ∀ (y : Fin (n + 1) → ZMod (J * N)) (μ : Fin (n + 1)),
      (fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
        (linkEquiv (y, μ)) = u₁ (linkEquiv (siteProj J N y, μ)) :=
    fun y μ ↦ by simp only [Equiv.symm_apply_apply]
  have h₁ : IsWeightedImage (Prod.map (Prod.map (siteProj J N) id) id) 1
      (blockMean (s := s)
        (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ β₂ v.1)
        fun v ↦ φ₁' (siteProj J N v.1, v.2))
      (blockMean (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        φ₁') :=
    isWeightedImage_blockMean_comp
      (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
      (bijOn_chamberBlock (bijOn_siteProj_of_isTorusBlocks hβ₂ hβ₁)) φ₁'
  have hL : IsWeightedImage (Prod.map (Prod.map (siteProj J N) id) id) 1
      (blockMean (s := s)
        (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (π₂ ∘ β₂) v.1)
        fun v ↦ φL₁ (siteProj J N v.1, v.2))
      (blockMean (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (π₁ ∘ β₁) v.1) φL₁) :=
    isWeightedImage_blockMean_comp
      (β₂ := fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (π₂ ∘ β₂) v.1)
      (β₁ := fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ (π₁ ∘ β₁) v.1)
      (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (siteProj J N v.1, v.2))
      (bijOn_chamberBlock (bijOn_siteProj_of_isTorusBlocks hπ₂ hπ₁)) φL₁
  rw [← prodMap_siteProj_eq_chamberProj]
  exact isWeightedImage_blockedChamberDirac_of_map_add γ w ρ siteProj_add_torusCast M' hu Γ h₁ hL
    c

/-- **The sign gauge of the penalized operator of the cover**: at the signed pullback data the
penalized operator of the cover is the plain pullback one conjugated by `diag(σ)`
(`penalizedOperatorC_gauge` at `h = σ`). -/
theorem penalizedOperatorC_signedPullback_eq_conj [Fintype B₂]
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ) :
    penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf =
      (gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N)))ᴴ *
        penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          (fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) cf *
        gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N)) := by
  have h := penalizedOperatorC_gauge γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
    (fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
    (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) (fermionSignCircle (J := J) (N := N)) 1 1 cf
  simp only [Pi.one_apply, mul_one, inv_one] at h
  exact h

/-- **The sign gauge of the blocked operator of the cover**: at the signed pullback background the
blocked operator of the cover is the plain pullback one conjugated by `diag(σ)`
(`blockedChamberDirac_mul_gaugeLinkField` at `g = σ`). -/
theorem blockedChamberDirac_signedPullback_eq_conj (M' : ℝ)
    (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    blockedChamberDirac γ w ρ (ZMod.torusCast (J * N)) M'
        ((fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N)))
        (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₂ v.1) fun v ↦
          φ₁' (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1)
        (blockMean (fun v ↦ (π₂ ∘ β₂) v.1) fun v ↦
          φL₁ (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1) c =
      (gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N)))ᴴ *
        blockedChamberDirac γ w ρ (ZMod.torusCast (J * N)) M'
          (fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
          (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₂ v.1) fun v ↦ φ₁' (siteProj J N v.1, v.2))
          (blockMean (fun v ↦ (π₂ ∘ β₂) v.1) fun v ↦ φL₁ (siteProj J N v.1, v.2)) c *
        gaugeDiag (n := n) (s := s) (fermionSignCircle (J := J) (N := N)) :=
  blockedChamberDirac_mul_gaugeLinkField (ZMod.torusCast (J * N)) γ w ρ
    (fun v : (Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1)) ↦ (π₂ ∘ β₂) v.1)
    (fun v ↦ β₂ v.1) M' _ (fermionSignCircle (J := J) (N := N)) Γ
    (fun v ↦ φ₁' (siteProj J N v.1, v.2)) (fun v ↦ φL₁ (siteProj J N v.1, v.2)) c

omit [DecidableEq s] [Fintype s] in
/-- An entry of a difference that does not vanish is an entry of one of the two matrices that does
not vanish; a common bound on the supports bounds the support of the difference. -/
theorem le_of_sub_apply_ne_zero {X : Type*} {A B : Matrix X X ℂ} {d : X → X → ℕ} {R : ℕ}
    (hA : ∀ a t, A a t ≠ 0 → d a t ≤ R) (hB : ∀ a t, B a t ≠ 0 → d a t ≤ R) {a t : X}
    (h : (A - B) a t ≠ 0) : d a t ≤ R := by
  rw [Matrix.sub_apply] at h
  by_cases hA0 : A a t = 0
  · exact hB a t fun hB0 ↦ h (by rw [hA0, hB0, sub_zero])
  · exact hA a t hA0

/-- **(b) of the transfer: the global smallness does not grow on the cover** (ROUTE NOTE: theorem
F is not in the print; this is the part of l.12941 "pullback preserves the parameter polydisc and
the connection domains" that the route uses for the hypothesis `‖F' - F_blocked‖ ≤ v` of the
polymer specification, not the print's polydisc as a set). For `θ ≥ 0`, `4 L ℓ₁ < N`, surjective
aligned unit blocks of side `ℓ₁` and coarse blocks of side `L ℓ₁` of each torus and coarse phases
with `ψL₂ ∘ β₂ = ψL₁ ∘ β₁ ∘ p`: the difference of the penalized operator of the cover at the signed
pullback data `(z₁ ∘ p) · dσ`, `(ψ₁ ∘ p) σ` and the blocked operator of the cover at the signed
pullback background `(u₁ ∘ p) · dσ`, `(φ₁' ∘ p) σ`, `(φL₁ ∘ p) σ` has weighted row norm, in the
weight `e^{(θ / ℓ₁) d}` of the cover, at most that of the difference on the smaller torus. -/
theorem weightedRowNorm_signedPullback_sub_le [NeZero L] [NeZero ℓ₁] [Fintype B₁] [Finite Bc]
    [Fintype B₂] [Finite Bc₂] {θ : ℝ} (hθ : 0 ≤ θ) (hβ₁ : IsTorusBlocks ℓ₁ β₁)
    (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁) (hs₂ : Surjective β₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂))
    (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x))) (hN : 4 * (L * ℓ₁) < N)
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (M' : ℝ) (u₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    weightedRowNorm (expWeight (θ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf -
        blockedChamberDirac γ w ρ (ZMod.torusCast (J * N)) M'
          ((fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
            gaugeLinkField (ZMod.torusCast (J * N)) (fermionSignCircle (J := J) (N := N)))
          (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₂ v.1) fun v ↦
            φ₁' (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1)
          (blockMean (fun v ↦ (π₂ ∘ β₂) v.1) fun v ↦
            φL₁ (siteProj J N v.1, v.2) * fermionSignCircle (J := J) (N := N) v.1) c) ≤
      weightedRowNorm (expWeight (θ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf -
          blockedChamberDirac γ w ρ (ZMod.torusCast N) M' u₁ (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ (π₁ ∘ β₁) v.1) φL₁) c) := by
  have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  rw [penalizedOperatorC_signedPullback_eq_conj, blockedChamberDirac_signedPullback_eq_conj,
    ← Matrix.sub_mul, ← Matrix.mul_sub]
  refine (weightedRowNorm_conj_diagonal
    (d := fun a : ((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s ↦
      ((fermionSignCircle (J := J) (N := N) a.1.1 : Circle) : ℂ))
    (fun a ↦ Circle.norm_coe _) _ _).trans_le ?_
  have hsupp : ∀ a t, (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
        (fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2)) cf -
      blockedChamberDirac γ w ρ (ZMod.torusCast (J * N)) M'
        (fun c ↦ u₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2)))
        (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₂ v.1) fun v ↦ φ₁' (siteProj J N v.1, v.2))
        (blockMean (fun v ↦ (π₂ ∘ β₂) v.1) fun v ↦ φL₁ (siteProj J N v.1, v.2)) c) a t ≠ 0 →
      ZMod.torusSupDist a.1.1 t.1.1 ≤ L * ℓ₁ := fun a t h ↦
    le_of_sub_apply_ne_zero (d := fun a t ↦ ZMod.torusSupDist a.1.1 t.1.1)
      (fun a t h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero (L := L) (ℓ₁ := ℓ₁) γ w ρ M Γ
        hπ₂ ψL₂ _ _ cf h)
      (fun a t h ↦ torusSupDist_le_of_blockedChamberDirac_ne_zero
        (ZMod.torusCast_single (J * N)) γ w ρ M' _ hLℓ
        (fun x ↦ hπ₂.exists_photonCube hLℓ (ZMod.torusCast_single (J * N)) x)
        (fun _ _ h ↦ congrArg π₂ h) Γ _ _ c h) h
  refine ((isWeightedImage_penalizedOperatorC_pullback γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL z₁
    ψ₁ cf).sub (isWeightedImage_blockedChamberDirac_pullback γ w ρ Γ hβ₁ hβ₂ hπ₁ hπ₂ M' u₁ φ₁'
      φL₁ c)).weightedRowNorm_le_of_injOn_support (fun _ ↦ by simp) (fun a t t' ht ht' htt' ↦ ?_)
    fun a t ht ↦ ?_
  · have h1 := hsupp a t ht
    have h2 := hsupp a t' ht'
    have h3 : ZMod.torusSupDist t.1.1 t'.1.1 < N := by
      have := ZMod.torusSupDist_triangle t.1.1 a.1.1 t'.1.1
      rw [ZMod.torusSupDist_comm t.1.1 a.1.1] at this
      omega
    have hq1 := congrArg
      (fun b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ b.1.1) htt'
    have hq2 := congrArg
      (fun b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ b.1.2) htt'
    have hq3 := congrArg
      (fun b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ b.2) htt'
    have he := eq_of_siteProj_eq_of_torusSupDist_lt (x := t.1.1) (y := t'.1.1) hq1 h3
    exact Prod.ext (Prod.ext he hq2) hq3
  · rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (div_nonneg hθ (Nat.cast_nonneg _)))
    have h1 := hsupp a t ht
    exact torusDist_le_torusDist_siteProj (by omega)

end Operators

end AbelianGauge.OddCover
