/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverPenalizedPolymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.PolymerImageLeft

/-!
# Theorem F for the left and the symmetrized polymer kernels at the operators of the chain

ROUTE NOTE: theorem F (the fermion expansion on the odd cover is the `σ`-weighted image of the
expansion on the smaller torus) is NOT in the print; it is the lane's route to the fermion half of
prop:rgcov-projected-system (QED3.tex 31a47c5 l.12941–13054), whose polymer families include the
symmetrized propagators `S^{sy}` (FBM1 §4.3). At the chain's operators, under the deeper window
`3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c`:

* the left local operators are the right ones (`perturbedLocalOperatorLeft_chartPenalizedOperatorC`,
  `perturbedLocalOperator_chartPenalizedOperatorC`), so the left pieces are the right pieces
  (`AffineSignedPerm.perturbedParametrixPieceLeft_penalizedOperatorC`) and their single factor is
  the one of the pieces;
* the left defects `h_k S_k ⁅F, h_k⁆` are the transposes of the right defects of the transposed
  operators (`transpose_perturbedParametrixDefect`); their single factor is the transposed single
  factor of the defects (`OddCover.isWeightedImage_transpose_sum_perturbedParametrixDefect`, with
  `hR`, `hF` transposed through the real sign gauge);
* the left walk level, the left polymer level and the symmetrized polymer level follow
  (`IsWeightedImage.sum_walkProdLeft`, `IsWeightedImage.sum_polymerPart_image`, linearity). The two
  polymer levels are REDUCTIONS on the summability of the walk series (premises named first).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **At the chain's operators the left pieces are the right pieces**: under the deeper window
`3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J`, both local operators of `penalizedOperatorC` with the auxiliary
operators `chartPenalizedOperatorC` are `chartPenalizedOperatorC` itself
(`perturbedLocalOperatorLeft_chartPenalizedOperatorC`,
  `perturbedLocalOperator_chartPenalizedOperatorC`
at the blocks `π ∘ β₁`), so `h_k S_{L,k} h_k = h_k S_k h_k`. -/
theorem perturbedParametrixPieceLeft_penalizedOperatorC {N K : ℕ} [NeZero N] [NeZero K]
    {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] {L ℓ₁ : ℕ} [NeZero L]
    [NeZero ℓ₁] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {π : B₁ → Bc}
    (hπ : IsTorusBlocks (L * ℓ₁) (π ∘ β₁)) (M : ℝ) {J sc : ℕ} (hNK : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    (Γ : Matrix s s ℂ) (ψL : B₁ → ℂˣ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k : Fin (n + 1) → ZMod K) :
    perturbedParametrixPieceLeft L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k =
      perturbedParametrixPiece L ℓ₁ J sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL z ψ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π ψL z ψ cf) k := by
  rw [perturbedParametrixPieceLeft, perturbedParametrixPiece,
    perturbedLocalOperatorLeft_chartPenalizedOperatorC γ w ρ (ZMod.torusCast_single N) L ℓ₁ hπ β₁
      π (fun _ _ h ↦ h) M hNK hE hwin Γ ψL z ψ cf k,
    perturbedLocalOperator_chartPenalizedOperatorC γ w ρ (ZMod.torusCast_single N) L ℓ₁ hπ β₁ π
      (fun _ _ h ↦ h) M hNK hE (by omega) Γ ψL z ψ cf k]

end AffineSignedPerm

namespace AbelianGauge.OddCover

section Generic

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K]

/-- **Theorem F, single factor for the DEFECTS, transposed** (REDUCTION, premises first: `hR`,
`hF` exactly as in `isWeightedImage_sum_perturbedParametrixDefect`; ROUTE NOTE: theorem F is not
in the print). Under the hypotheses of `isWeightedImage_sum_perturbedParametrixDefect`, the
TRANSPOSE of the sum over the lifts of `k₁` of the defects of the cover is the
`fermionSign`-weighted image of the transpose of the defect of the smaller torus: the agreement
along the charts is symmetric for the real sign (`IsWeightedImage.transpose_sum_of_charts`). At the
transposed operators this is the single factor of the left defects `h_k S_k ⁅F, h_k⁆`. -/
theorem isWeightedImage_transpose_sum_perturbedParametrixDefect {s : Type*} [DecidableEq s]
    [Fintype s]
    {L ℓ₁ Jc sc : ℕ} [NeZero L] [NeZero ℓ₁] {r : ℕ} (hN : sc * K = N) (ha : L * ℓ₁ ∣ N)
    (hside : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N) (hwin : 3 * sc + 4 * r + 3 ≤ 4 * (L * ℓ₁ * Jc))
    {R₁ : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod (J * K)) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hr₁ : ∀ a d, F₁ a d ≠ 0 → ZMod.torusSupDist a.1.1 d.1.1 ≤ r)
    (hr₂ : ∀ a d, F₂ a d ≠ 0 → ZMod.torusSupDist a.1.1 d.1.1 ≤ r)
    (k₁ : Fin (n + 1) → ZMod K)
    (hR : ∀ k, siteProj J K k = k₁ → R₂ k = (gaugeDiag (n := n) (s := s)
        (fermionSignCircle ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
          R₁ k₁ * gaugeDiag (n := n) (s := s)
        (fermionSignCircle ∘
          (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))
    (hF : ∀ k, siteProj J K k = k₁ → ∀ x z, x.1.1 ∈ chartWindow N (L * ℓ₁) Jc →
      z.1.1 ∈ chartWindow N (L * ℓ₁) Jc →
      (cosCubePartition sc k₁ (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁ x.1.1) ≠ 0 ∨
        cosCubePartition sc k₁ (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁ z.1.1) ≠ 0) →
      F₂ (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
          (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) z) =
        star (fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) :
            ℂ) *
          F₁ (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) x)
            (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc k₁) z) *
          fermionSignCircle (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k z.1.1)) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixDefect L ℓ₁ Jc sc R₂ F₂ k)ᵀ
      (perturbedParametrixDefect L ℓ₁ Jc sc R₁ F₁ k₁)ᵀ := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hN, h, zero_mul])
  have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N :=
    hside.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
  have hW : ∀ y : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc),
      y ∈ chartWindow N (L * ℓ₁) Jc ↔ y ∈ chartWindow (J * N) (L * ℓ₁) Jc :=
    fun y ↦ mem_chartWindow_iff_of_le (n := n) (J := Jc) hside hJN y
  have hproj : ∀ k : Fin (n + 1) → ZMod (J * K),
      ∀ z : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s,
      chamberProj J N (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) z) =
        chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) z :=
    fun k z ↦ by simp only [chartIndex, chamberProj, siteProj_chartSite Jc sc hN ha]
  refine IsWeightedImage.transpose_sum_of_charts _
    (fun k ↦ cornerChart (s := s) (N := J * N) (L * ℓ₁) Jc sc k)
    (cornerChart (s := s) (N := N) (L * ℓ₁) Jc sc k₁) (fun a ↦ fermionSign_mul_self a.1.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k hk x a hx
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
    rw [hproj, (Finset.mem_filter.1 hk).2]
    exact chartPEquiv_apply_of_mem ((hW _).2 hxW)
  · intro k _ x i hx
    obtain ⟨hxW, -⟩ := chartPEquiv_eq_some_iff.1 hx
    exact ⟨_, chartPEquiv_apply_of_mem ((hW _).1 hxW)⟩
  · intro x a hx
    obtain ⟨hxW, hxa⟩ := chartPEquiv_eq_some_iff.1 hx
    simp only [chartIndex, chamberProj, Prod.mk.injEq] at hxa
    obtain ⟨⟨h1, h2⟩, h3⟩ := hxa
    obtain ⟨k, hk, hkz⟩ := exists_siteProj_eq_chartSite_eq Jc sc hN ha k₁ x.1.1 h1.symm
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩,
      chartPEquiv_eq_some_iff.2 ⟨(hW _).1 hxW, ?_⟩⟩
    simp only [chartIndex, hkz, h2, h3, Prod.mk.eta]
  · intro k hk k' hk' x a hx hx'
    obtain ⟨-, hxa⟩ := chartPEquiv_eq_some_iff.1 hx
    obtain ⟨-, hxa'⟩ := chartPEquiv_eq_some_iff.1 hx'
    have h := congrArg (fun i ↦ i.1.1) (hxa.trans hxa'.symm)
    simp only [chartIndex] at h
    exact eq_of_chartSite_eq Jc sc hN ha
      (((Finset.mem_filter.1 hk).2).trans ((Finset.mem_filter.1 hk').2).symm) h
  · intro k _ a b h
    exact exists_eq_some_of_perturbedParametrixDefect_apply_ne_zero L ℓ₁ Jc sc R₂ F₂ hsc hJN
      hwin hr₂ k h
  · intro i j h
    exact exists_eq_some_of_perturbedParametrixDefect_apply_ne_zero L ℓ₁ Jc sc R₁ F₁ hsc hside
      hwin hr₁ k₁ h
  · intro k hk x y a b hx hy
    have hk' := (Finset.mem_filter.1 hk).2
    subst hk'
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hx
    obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hy
    rw [hproj, hproj, perturbedParametrixDefect_apply_eq_of_chart_gauge_of_cutoff hside hJN
      (fun ν ↦ chartResidue_siteProj hN ha k ν) fermionSignCircle (hR k rfl) (hF k rfl)
      ((hW _).2 hxW) ((hW _).2 hyW)]
    simp only [chartIndex, coe_fermionSignCircle, star_fermionSign]
    have key : ∀ u v P : ℂ, v * v = 1 → u * P * v * v = u * P := fun u v P hv ↦ by
      rw [mul_assoc (u * P), hv, mul_one]
    exact key _ _ _ (fermionSign_mul_self _)

omit [NeZero J] [NeZero N] [NeZero K] in
/-- **Transposition through the real sign gauge**: for the gauge `D = diag(σ ∘ g)` of the
antiperiodic sign (real, so `Dᴴ = D = Dᵀ`), `(Dᴴ A D)ᵀ = Dᴴ Aᵀ D`. -/
theorem transpose_conjTranspose_gaugeDiag_fermionSignCircle_mul_mul {s : Type*} [DecidableEq s]
    [Fintype s] {m : ℕ} [NeZero m] (g : (Fin (n + 1) → ZMod m) → (Fin (n + 1) → ZMod (J * N)))
    (A : Matrix (((Fin (n + 1) → ZMod m) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod m) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    ((gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g))ᴴ * A *
        gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g))ᵀ =
      (gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g))ᴴ * Aᵀ *
        gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g) := by
  have hD : (gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g))ᴴ =
      gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g) := by
    simp only [gaugeDiag, diagonal_conjTranspose]
    congr 1
    funext a
    simp only [Pi.star_apply, Function.comp_apply, coe_fermionSignCircle, star_fermionSign]
  have hT : (gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g))ᵀ =
      gaugeDiag (n := n) (s := s) (fermionSignCircle ∘ g) := diagonal_transpose _
  rw [hD, Matrix.transpose_mul, Matrix.transpose_mul, hT, Matrix.mul_assoc]

end Generic

section Chain

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁] {Jc sc : ℕ} (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (Γ : Matrix s s ℂ) {B₁ Bc B₂ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq Bc] [Finite Bc] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₂]
  [Finite Bc₂] {β₁ : (Fin (n + 1) → ZMod N) → B₁} {β₂ : (Fin (n + 1) → ZMod (J * N)) → B₂}
  {π₁ : B₁ → Bc} {π₂ : B₂ → Bc₂} {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}

/-- **Theorem F, single factor of the LEFT PIECES, at the chain's operators** (ROUTE NOTE: theorem
F is not in the print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system,
narrower than the print). Under the deeper window `3 s_c + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J_c` and the data of
`isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC`, the sum over the lifts of `k₁`
of the left pieces `h_k S_{L,k} h_k` of the cover is the `fermionSign`-weighted image of the left
piece of the smaller torus: on both tori they are the right pieces
(`perturbedParametrixPieceLeft_penalizedOperatorC`). -/
theorem isWeightedImage_sum_perturbedParametrixPieceLeft_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod K) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixPieceLeft L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) k)
      (perturbedParametrixPieceLeft L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) k₁) := by
  have hJN : 2 * (L * ℓ₁ * (Jc + 1)) ≤ J * N := hE.trans (Nat.le_mul_of_pos_left N (NeZero.pos J))
  have hN₂ : sc * (J * K) = J * N := by rw [← hN]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ perturbedParametrixPieceLeft_penalizedOperatorC γ w ρ hπ₂ M hN₂
      hJN hwin Γ ψL₂
      ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
          (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf k,
    perturbedParametrixPieceLeft_penalizedOperatorC γ w ρ hπ₁ M hN hE hwin Γ ψL₁ z₁ ψ₁ cf k₁]
  exact isWeightedImage_sum_perturbedParametrixPiece_penalizedOperatorC γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
    hπ₁ hπ₂ hψL hN hE (by omega) z₁ ψ₁ cf k₁

/-- **Theorem F, single factor of the LEFT DEFECTS, at the chain's operators** (ROUTE NOTE: the
lane's theorem F is not in the print; ALTERNATIVE PROOF of the fermion half of
prop:rgcov-projected-system, narrower than the print). At the data of
`isWeightedImage_sum_perturbedParametrixDefect_penalizedOperatorC` (the deeper window included),
the sum over the lifts of `k₁` of the left defects `h_k S_{L,k} ⁅F, h_k⁆` of the cover is the
`fermionSign`-weighted image of the left defect of the smaller torus. Proof: the left defects are
the transposes of the right defects of the transposed operators
(`transpose_perturbedParametrixDefect`); `isWeightedImage_transpose_sum_perturbedParametrixDefect`
at the transposes, with `hR` and `hF` of the chain transposed through the real sign gauge
(`transpose_conjTranspose_gaugeDiag_fermionSignCircle_mul_mul`, `σ̄ = σ`). -/
theorem isWeightedImage_sum_perturbedParametrixDefectLeft_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (k₁ : Fin (n + 1) → ZMod K) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ k ∈ univ.filter (fun k ↦ siteProj J K k = k₁),
        perturbedParametrixDefectLeft L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
            ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
              fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                (fermionSignCircle (J := J) (N := N)) l : ℂ))
            (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
              Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) k)
      (perturbedParametrixDefectLeft L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) k₁) := by
  have key := isWeightedImage_transpose_sum_perturbedParametrixDefect hN hπ₁.1 hE hwin
    (R₁ := fun k ↦ (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf k)ᵀ)
    (R₂ := fun k ↦ (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
      ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
          (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf k)ᵀ)
    (F₁ := (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)ᵀ)
    (F₂ := (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
      ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
        fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
          (fermionSignCircle (J := J) (N := N)) l : ℂ))
      (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
        Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)ᵀ)
    (fun a d h ↦ (ZMod.torusSupDist_comm _ _).trans_le
      (torusSupDist_le_of_penalizedOperatorC_ne_zero L ℓ₁ γ w ρ M Γ hπ₁ ψL₁ z₁ ψ₁ cf (d := d)
        (e := a) (by rwa [Matrix.transpose_apply] at h)))
    (fun a d h ↦ (ZMod.torusSupDist_comm _ _).trans_le
      (torusSupDist_le_of_penalizedOperatorC_ne_zero L ℓ₁ γ w ρ M Γ hπ₂ ψL₂
        ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1, (linkEquiv.symm c).2))) *
          fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
            (fermionSignCircle (J := J) (N := N)) l : ℂ))
        (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
          Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf (d := d)
        (e := a) (by rwa [Matrix.transpose_apply] at h)))
    k₁
    (fun k hk ↦ by
      subst hk
      exact (congrArg Matrix.transpose
        (chartPenalizedOperatorC_signedPullback_eq_of_isTorusBlocks γ w ρ M Γ hβ₁ hβ₂ hs₁ hs₂
          hπ₁ hπ₂ hψL hN hE z₁ ψ₁ cf k)).trans
        (transpose_conjTranspose_gaugeDiag_fermionSignCircle_mul_mul _ _))
    (fun k hk x z hx hz hc ↦ by
      have h := penalizedOperatorC_signedPullback_chartIndex_eq_of_cutoff γ w ρ M Γ hβ₁ hβ₂ hs₁
        hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf k₁ k hk hz hx hc.symm
      simp only [Matrix.transpose_apply]
      rw [h]
      simp only [coe_fermionSignCircle, star_fermionSign]
      ring)
  rw [Matrix.transpose_sum] at key
  simpa only [transpose_perturbedParametrixDefect, Matrix.transpose_transpose] using key

/-- **Theorem F at the LEFT walk level, at the chain's operators** (ROUTE NOTE: theorem F is not
in the print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system, narrower than
the print). At the data of `isWeightedImage_sum_walkProd_penalizedOperatorC`, for every walk `ω`
of corners of the smaller torus, the sum over its lifts of the left walk terms
`T_{ω'ₘ} ⋯ T_{ω'₁} P_{ω'₀}` of the left pieces and defects of the cover is the
`fermionSign`-weighted image of the left walk term of the smaller torus
(`IsWeightedImage.sum_walkProdLeft`). -/
theorem isWeightedImage_sum_walkProdLeft_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    (m : ℕ) (ω : Fin (m + 1) → Fin (n + 1) → ZMod K) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ ω' ∈ univ.filter (fun ω' : Fin (m + 1) → Fin (n + 1) → ZMod (J * K) ↦
          siteProj J K ∘ ω' = ω),
        walkProdLeft
          (perturbedParametrixPieceLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf))
          (perturbedParametrixDefectLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)) ω')
      (walkProdLeft
        (perturbedParametrixPieceLeft L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf))
        (perturbedParametrixDefectLeft L ℓ₁ Jc sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)) ω) :=
  IsWeightedImage.sum_walkProdLeft (siteProj J K)
    (fun k₁ ↦ isWeightedImage_sum_perturbedParametrixPieceLeft_penalizedOperatorC γ w ρ M Γ
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf k₁)
    (fun k₁ ↦ isWeightedImage_sum_perturbedParametrixDefectLeft_penalizedOperatorC γ w ρ M Γ
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf k₁) m ω

/-- **Theorem F at the LEFT polymer level, at the chain's operators** (REDUCTION, premises first:
`hS`, `hS₁`, the summability of the left walk series of the cover at every support and of the
smaller torus at `Z₁`; ROUTE NOTE: theorem F is not in the print; ALTERNATIVE PROOF of the fermion
half of prop:rgcov-projected-system, narrower than the print). For cube supports with
`X₁ (p k) = q '' X₂ k`, the sum of the left polymer kernels `S'_L(Z)` of the cover over the
supports with `q '' Z = Z₁` is the `fermionSign`-weighted image of the left polymer kernel of the
smaller torus at `Z₁` (`IsWeightedImage.sum_polymerPart_image` at the left walk terms). -/
theorem isWeightedImage_sum_perturbedPolymerKernelLeft_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    {κ₂ κ₁ : Type*} [Fintype κ₂] [DecidableEq κ₂] [DecidableEq κ₁]
    (X₂ : (Fin (n + 1) → ZMod (J * K)) → Finset κ₂) (X₁ : (Fin (n + 1) → ZMod K) → Finset κ₁)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (Z₁ : Finset κ₁)
    (hS : ∀ Z, Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod (J * K)) ↦
      if X₂ (ω.2 0) ∪ walkSupport X₂ ω.2 = Z then
        walkProdLeft
          (perturbedParametrixPieceLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf))
          (perturbedParametrixDefectLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)) ω.2
      else 0)
    (hS₁ : Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod K) ↦
      if X₁ (ω.2 0) ∪ walkSupport X₁ ω.2 = Z₁ then
        walkProdLeft
          (perturbedParametrixPieceLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf))
          (perturbedParametrixDefectLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)) ω.2
      else 0) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        perturbedPolymerKernelLeft L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
          ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
              (linkEquiv.symm c).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
              (linkEquiv.symm c).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) X₂ Z)
      (perturbedPolymerKernelLeft L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) := by
  unfold perturbedPolymerKernelLeft Matrix.polymerKernelLeft
  refine IsWeightedImage.sum_polymerPart_image (siteProj J K) q _ _
    (fun m ω ↦ image_union_walkSupport (siteProj J K) q hX ω) (fun m ω₁ ↦ ?_) Z₁
    (fun Z ↦ by exact hS Z) (by exact hS₁)
  simpa only using isWeightedImage_sum_walkProdLeft_penalizedOperatorC γ w ρ M Γ
    hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf m ω₁

/-- **Theorem F at the SYMMETRIZED polymer level, at the chain's operators** (REDUCTION, premises
first: `hS`, `hS₁` of the right and `hSL`, `hSL₁` of the left walk series; ROUTE NOTE: theorem F
is not in the print; ALTERNATIVE PROOF of the fermion half of prop:rgcov-projected-system,
narrower than the print). The sum of the symmetrized polymer kernels
`S'^{sy}(Z) = (S'(Z) + S'_L(Z)) / 2` of the cover over the supports with `q '' Z = Z₁` is the
`fermionSign`-weighted image of the symmetrized kernel of the smaller torus at `Z₁` (the right
and the left polymer levels, `IsWeightedImage.add`, `IsWeightedImage.smul`). -/
theorem isWeightedImage_sum_perturbedPolymerKernelSym_penalizedOperatorC
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁))
    (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (hψL : ∀ x, ψL₂ (β₂ x) = ψL₁ (β₁ (siteProj J N x)))
    (hN : sc * K = N) (hE : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * Jc))
    (z₁ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (cf : Bool × Bool → ℂ)
    {κ₂ κ₁ : Type*} [Fintype κ₂] [DecidableEq κ₂] [DecidableEq κ₁]
    (X₂ : (Fin (n + 1) → ZMod (J * K)) → Finset κ₂) (X₁ : (Fin (n + 1) → ZMod K) → Finset κ₁)
    (q : κ₂ → κ₁) (hX : ∀ k, X₁ (siteProj J K k) = (X₂ k).image q) (Z₁ : Finset κ₁)
    (hS : ∀ Z, Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod (J * K)) ↦
      if X₂ (ω.2 0) ∪ walkSupport X₂ ω.2 = Z then
        walkProd
          (perturbedParametrixPiece L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf))
          (perturbedParametrixDefect L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)) ω.2
      else 0)
    (hS₁ : Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod K) ↦
      if X₁ (ω.2 0) ∪ walkSupport X₁ ω.2 = Z₁ then
        walkProd
          (perturbedParametrixPiece L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf))
          (perturbedParametrixDefect L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)) ω.2
      else 0)
    (hSL : ∀ Z, Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod (J * K)) ↦
      if X₂ (ω.2 0) ∪ walkSupport X₂ ω.2 = Z then
        walkProdLeft
          (perturbedParametrixPieceLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf))
          (perturbedParametrixDefectLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
              ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
                  (linkEquiv.symm c).2))) *
                fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
                  (fermionSignCircle (J := J) (N := N)) l : ℂ))
              (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
                Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)) ω.2
      else 0)
    (hSL₁ : Summable fun ω : (m : ℕ) × (Fin (m + 1) → Fin (n + 1) → ZMod K) ↦
      if X₁ (ω.2 0) ∪ walkSupport X₁ ω.2 = Z₁ then
        walkProdLeft
          (perturbedParametrixPieceLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf))
          (perturbedParametrixDefectLeft L ℓ₁ Jc sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)) ω.2
      else 0) :
    IsWeightedImage (chamberProj J N) (fun a ↦ fermionSign J N a.1.1)
      (∑ Z ∈ univ.filter (fun Z : Finset κ₂ ↦ Z.image q = Z₁),
        perturbedPolymerKernelSym L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M Jc sc Γ π₂ ψL₂
          ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
              (linkEquiv.symm c).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast (J * N)) β₂ M Γ π₂ ψL₂
          ((fun c ↦ z₁ (linkEquiv (siteProj J N (linkEquiv.symm c).1,
              (linkEquiv.symm c).2))) *
            fun l ↦ (gaugeLinkField (ZMod.torusCast (J * N))
              (fermionSignCircle (J := J) (N := N)) l : ℂ))
          (fun v ↦ ψ₁ (siteProj J N v.1, v.2) *
            Circle.toUnits (fermionSignCircle (J := J) (N := N) v.1)) cf) X₂ Z)
      (perturbedPolymerKernelSym L ℓ₁ Jc sc
        (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M Jc sc Γ π₁ ψL₁ z₁ ψ₁ cf)
        (penalizedOperatorC γ w ρ (ZMod.torusCast N) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf) X₁ Z₁) := by
  have hR := isWeightedImage_sum_perturbedPolymerKernel_penalizedOperatorC γ w ρ M Γ
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf X₂ X₁ q hX Z₁ hS
    hS₁
  have hL := isWeightedImage_sum_perturbedPolymerKernelLeft_penalizedOperatorC γ w ρ M Γ
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ hψL hN hE hwin z₁ ψ₁ cf X₂ X₁ q hX Z₁
    hSL hSL₁
  simp only [perturbedPolymerKernelSym, ← Finset.smul_sum, Finset.sum_add_distrib]
  exact (hR.add hL).smul _

end Chain

end AbelianGauge.OddCover
