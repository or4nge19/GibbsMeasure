/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedLocality

/-!
# Connection-locality of the weakened fermion families

FBM1 Proposition 4.1, last sentence ("on such a component the operator depends only on its
parameters and its connection"), and NLM1 prop:rgnl-finite-locality ("the row of `H_k(s'', B)`
… reads `B` only on bonds meeting it"): at the parameter cubes `X'_k = □_k^{~1}`, a row of the
weakened walk expansions attached to a union `Y` of components of the active cubes reads the
penalized operator only on the rows within its sup range of the cutoffs of the corners `k` with
`□_k^{~1} ⊆ Y`, and the block lift only under these cutoffs.

* `perturbedPolymerKernel_congr_of_rows`, `perturbedPolymerKernelLeft_congr_of_rows`: two operators
  of sup range `R` agreeing on the rows within `R` of the support of `h_k`, with the same auxiliary
  operators, for the corners `k` of `Z` (`X'_k ⊆ Z`) have the same right and left polymer
  propagators `S(Z)`.
* `weakenedSum_perturbedPolymerKernel_apply_congr_operator`: hence the attached rows of the
  weakened right and left expansions agree (the component argument of
  `weakenedSum_perturbedPolymerKernel_apply_congr`, now with the operator varying).
* `chartPenalizedOperatorC_congr`: the local operators `F_y` of the penalized operator read the
  connection only on the enlarged cube `W_k` of their corner.
* `penalizedOperatorC_row_congr`: a row of the penalized operator `F` at a complex connection reads
  the link field on the bonds at its site (`bondPhaseC`), the phases `ψ` on its block of side
  `L ℓ₁` and the coarse phases `ψ_L` there.
* `weakenedMeanField_apply_congr_connection`: **a row of `H(t, z, ψ)` attached to `Y` reads the
  link field and the phases only near `Y`**: within the sup range `R` of the support of the cutoffs
  of
  the corners `k` with `□_k^{~1} ⊆ Y` (and the blocks of side `L ℓ₁` of those sites), and on the
  enlarged cubes `W_k` of those corners (through their local operators).

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1 (Proposition 4.1) and §4.3.
* NLM1: *The exact nonlinear renormalization step for lattice QED in three dimensions*, §5.3
  (prop:rgnl-finite-locality).
-/

@[expose] public section

noncomputable section

open Finset Matrix Parametrix LatticeGauge
open scoped Kronecker

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*}
  [DecidableEq B₁] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {J sc : ℕ} (Γ : Matrix s s ℂ) (cf : Bool × Bool → ℂ)

/-! ### The polymer propagators of two operators -/

section Kernels

variable {κ' : Type*} [DecidableEq κ']
  {F₁ F₂ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {R : ℕ}
  {R₁ R₂ : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}

omit [DecidableEq s] [Fintype s] [NeZero N] [NeZero K] in
/-- Two operators of sup range `R` agreeing on the rows within `R` of the support of the cutoff
`h_k` agree on every entry with an end in that support. -/
theorem apply_congr_of_rows (hA₁ : ∀ d e, F₁ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, F₂ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (k : Fin (n + 1) → ZMod K)
    (hrows : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k b.1.1 ≠ 0 ∧ ZMod.torusSupDist a.1.1 b.1.1 ≤ R) → ∀ b, F₁ a b = F₂ a b)
    (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hab : cosCubePartition sc k a.1.1 ≠ 0 ∨ cosCubePartition sc k b.1.1 ≠ 0) :
    F₁ a b = F₂ a b := by
  by_cases hnear : ∃ b' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      cosCubePartition sc k b'.1.1 ≠ 0 ∧ ZMod.torusSupDist a.1.1 b'.1.1 ≤ R
  · exact hrows a hnear b
  · push Not at hnear
    rcases hab with ha | hb
    · exact absurd (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _) (not_le.2 (hnear a ha))
    · have hlt := hnear b hb
      have h1 : F₁ a b = 0 := by
        by_contra h
        exact absurd (hA₁ a b h) (not_le.2 hlt)
      have h2 : F₂ a b = 0 := by
        by_contra h
        exact absurd (hA₂ a b h) (not_le.2 hlt)
      rw [h1, h2]

omit [NeZero K] in
/-- Two operators of sup range `R` agreeing on the rows within `R` of the support of the cutoff
`h_k` have the same commutators `⁅h_k, F⁆` and `⁅F, h_k⁆`. -/
theorem lie_cutoffMatrix_congr_of_rows (hA₁ : ∀ d e, F₁ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, F₂ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (k : Fin (n + 1) → ZMod K)
    (hrows : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k b.1.1 ≠ 0 ∧ ZMod.torusSupDist a.1.1 b.1.1 ≤ R) →
          ∀ b, F₁ a b = F₂ a b) :
    ⁅cutoffMatrix (s := s) (N := N) sc k, F₁⁆ = ⁅cutoffMatrix (s := s) (N := N) sc k, F₂⁆ ∧
      ⁅F₁, cutoffMatrix (s := s) (N := N) sc k⁆ = ⁅F₂, cutoffMatrix (s := s) (N := N) sc k⁆ := by
  have key := apply_congr_of_rows hA₁ hA₂ k hrows
  refine ⟨?_, ?_⟩
  · ext a b
    simp only [Ring.lie_def, Matrix.sub_apply, cutoffMatrix, mul_diagonal, diagonal_mul]
    by_cases hab : cosCubePartition sc k a.1.1 ≠ 0 ∨ cosCubePartition sc k b.1.1 ≠ 0
    · rw [key a b hab]
    · push Not at hab
      simp [hab.1, hab.2]
  · ext a b
    simp only [Ring.lie_def, Matrix.sub_apply, cutoffMatrix, mul_diagonal, diagonal_mul]
    by_cases hab : cosCubePartition sc k a.1.1 ≠ 0 ∨ cosCubePartition sc k b.1.1 ≠ 0
    · rw [key a b hab]
    · push Not at hab
      simp [hab.1, hab.2]

/-- **The right polymer propagators of two operators agreeing near the corners of `Z`**: if `F₁`,
`F₂` have sup range `R` and agree on the rows within `R` of the support of `h_k`, and the auxiliary
operators agree (`R₁ k = R₂ k`), for every corner `k` with `X'_k ⊆ Z`, then `S(Z)` is the same for
both. -/
theorem perturbedPolymerKernel_congr_of_rows
    (hA₁ : ∀ d e, F₁ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, F₂ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (hrows : ∀ k, X' k ⊆ Z → ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k b.1.1 ≠ 0 ∧ ZMod.torusSupDist a.1.1 b.1.1 ≤ R) → ∀ b, F₁ a b = F₂ a b)
    (hRk : ∀ k, X' k ⊆ Z → R₁ k = R₂ k) :
    perturbedPolymerKernel L ℓ₁ J sc R₁ F₁ X' Z =
      perturbedPolymerKernel L ℓ₁ J sc R₂ F₂ X' Z := by
  refine polymerKernel_cutoff_congr (s := s) (N := N) (sc := sc)
    (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperator L ℓ₁ J sc R₁ F₁ k))
    (G' := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperator L ℓ₁ J sc R₂ F₂ k))
    (A := F₁) (A' := F₂) X' Z fun k hk ↦ ⟨?_, (lie_cutoffMatrix_congr_of_rows hA₁ hA₂ k
      (hrows k hk)).1⟩
  -- the rows of the transports on the chart rows are rows of `F₁`, `F₂` under the cutoff
  congr 1
  rw [perturbedLocalOperator, perturbedLocalOperator, hRk k hk]
  ext x y
  simp only [localOfRef, Matrix.add_apply, rowRestrict_apply,
    Matrix.sub_apply]
  split_ifs with hx
  · obtain ⟨hxW, hxc⟩ := mem_chartRows.1 hx
    have hxa : cornerChart (s := s) (N := N) (L * ℓ₁) J sc k x =
        some (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x) :=
      chartPEquiv_apply_of_mem hxW
    rw [PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some _ _ hxa,
      PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some _ _ hxa,
      PEquiv.mul_toMatrix_symm_apply, PEquiv.mul_toMatrix_symm_apply]
    rcases (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k) y with - | b
    · rfl
    · dsimp only
      rw [apply_congr_of_rows hA₁ hA₂ k (hrows k hk)
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x) b (Or.inl hxc)]
  · rfl

/-- **The left polymer propagators of two operators agreeing near the corners of `Z`.** -/
theorem perturbedPolymerKernelLeft_congr_of_rows
    (hA₁ : ∀ d e, F₁ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, F₂ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (hrows : ∀ k, X' k ⊆ Z → ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k b.1.1 ≠ 0 ∧ ZMod.torusSupDist a.1.1 b.1.1 ≤ R) → ∀ b, F₁ a b = F₂ a b)
    (hRk : ∀ k, X' k ⊆ Z → R₁ k = R₂ k) :
    perturbedPolymerKernelLeft L ℓ₁ J sc R₁ F₁ X' Z =
      perturbedPolymerKernelLeft L ℓ₁ J sc R₂ F₂ X' Z := by
  refine polymerKernelLeft_cutoff_congr (s := s) (N := N) (sc := sc)
    (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperatorLeft L ℓ₁ J sc R₁ F₁ k))
    (G' := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperatorLeft L ℓ₁ J sc R₂ F₂ k))
    (A := F₁) (A' := F₂) X' Z fun k hk ↦ ⟨?_, (lie_cutoffMatrix_congr_of_rows hA₁ hA₂ k
      (hrows k hk)).2⟩
  -- the columns of the transports on the chart rows are columns of `F₁`, `F₂` under the cutoff
  congr 1
  rw [perturbedLocalOperatorLeft, perturbedLocalOperatorLeft, hRk k hk]
  ext x y
  simp only [localOfRefCol, Matrix.add_apply, colRestrict_apply,
    Matrix.sub_apply]
  split_ifs with hy
  · obtain ⟨hyW, hyc⟩ := mem_chartRows.1 hy
    have hya : cornerChart (s := s) (N := N) (L * ℓ₁) J sc k y =
        some (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) :=
      chartPEquiv_apply_of_mem hyW
    rw [PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right _ _ _ hya,
      PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right _ _ _ hya,
      PEquiv.toMatrix_mul_apply, PEquiv.toMatrix_mul_apply]
    rcases (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k) x with - | a
    · rfl
    · dsimp only
      rw [apply_congr_of_rows hA₁ hA₂ k (hrows k hk) a
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) (Or.inr hyc)]
  · rfl

/-- **The attached rows of the weakened expansions of two operators agree** (FBM1 Proposition
4.1, connection-locality) at `X'_k = □_k^{~1}`: let `Y` contain every cube face-adjacent to it with
a nonzero parameter, let the row `x` be attached to `Y`, and let `F₁`, `F₂` of sup range `R`,
`2 R ≤ s`, agree on the rows within `R` of the support of `h_k`, with the same auxiliary
operators, for the corners `k` with `□_k^{~1} ⊆ Y`. Then the rows `x` of the weakened right and
left expansions agree. -/
theorem weakenedSum_perturbedPolymerKernel_apply_congr_operator (hn : sc * K = N)
    (hsc : 0 < sc) (hA₁ : ∀ d e, F₁ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, F₂ d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    (hrows : ∀ k, cubeNeighbours k ⊆ Y →
      ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k b.1.1 ≠ 0 ∧ ZMod.torusSupDist a.1.1 b.1.1 ≤ R) → ∀ b, F₁ a b = F₂ a b)
    (hRk : ∀ k, cubeNeighbours k ⊆ Y → R₁ k = R₂ k)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty)
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    weakenedSum (perturbedPolymerKernel L ℓ₁ J sc R₁ F₁ cubeNeighbours)
        t x x' =
      weakenedSum (perturbedPolymerKernel L ℓ₁ J sc R₂ F₂ cubeNeighbours)
        t x x' ∧
    weakenedSum
        (perturbedPolymerKernelLeft L ℓ₁ J sc R₁ F₁ cubeNeighbours)
        t x x' =
      weakenedSum
        (perturbedPolymerKernelLeft L ℓ₁ J sc R₂ F₂ cubeNeighbours)
        t x x' := by
  -- a piece with a nonzero entry at the row `x` and nonvanishing parameters lies in `Y`
  have hsub : ∀ Z : Finset (Fin (n + 1) → ZMod K),
      ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
        (Z : Set (Fin (n + 1) → ZMod K))).Preconnected →
      (∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x.1.1 ≠ 0) →
      (∀ c ∈ Z, t c ≠ 0) → Z ⊆ Y := by
    rintro Z hZc ⟨k, hkZ, hk⟩ ht
    obtain ⟨c, hc⟩ := hx k hk
    have h := SimpleGraph.subset_of_preconnected_induce hZc (Y := (Y : Set _))
      (fun a ha b hb hab ↦ hY a ha b hab (ht b hb)) (hkZ (mem_inter.1 hc).1) (mem_inter.1 hc).2
    exact fun c hc ↦ h hc
  refine ⟨weakenedSum_apply_congr_kernel _ _ t x x' fun Z hZ ht ↦ ?_,
    weakenedSum_apply_congr_kernel _ _ t x x' fun Z hZ ht ↦ ?_⟩
  · have hZY : Z ⊆ Y := by
      rcases hZ with hZ | hZ
      · exact hsub Z (preconnected_of_polymerKernel_apply_ne_zero (G := fun k ↦
          chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
            (perturbedLocalOperator L ℓ₁ J sc R₁ F₁ k)) hn hsc hA₁ hR Z hZ)
          (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (G := fun k ↦
            chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
              (perturbedLocalOperator L ℓ₁ J sc R₁ F₁ k))
            (A := F₁) cubeNeighbours Z hZ).1 ht
      · exact hsub Z (preconnected_of_polymerKernel_apply_ne_zero (G := fun k ↦
          chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
            (perturbedLocalOperator L ℓ₁ J sc R₂ F₂ k)) hn hsc hA₂ hR Z hZ)
          (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (G := fun k ↦
            chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
              (perturbedLocalOperator L ℓ₁ J sc R₂ F₂ k))
            (A := F₂) cubeNeighbours Z hZ).1 ht
    rw [perturbedPolymerKernel_congr_of_rows L ℓ₁ hA₁ hA₂ _ Z
      (fun k hk ↦ hrows k (hk.trans hZY)) fun k hk ↦ hRk k (hk.trans hZY)]
  · have hZY : Z ⊆ Y := by
      rcases hZ with hZ | hZ
      · exact hsub Z (preconnected_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
          chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
            (perturbedLocalOperatorLeft L ℓ₁ J sc R₁ F₁ k))
          hn hsc hA₁ hR Z hZ)
          (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
            chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
              (perturbedLocalOperatorLeft L ℓ₁ J sc R₁ F₁ k))
            (A := F₁) cubeNeighbours Z hZ).1 ht
      · exact hsub Z (preconnected_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
          chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
            (perturbedLocalOperatorLeft L ℓ₁ J sc R₂ F₂ k))
          hn hsc hA₂ hR Z hZ)
          (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
            chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
              (perturbedLocalOperatorLeft L ℓ₁ J sc R₂ F₂ k))
            (A := F₂) cubeNeighbours Z hZ).1 ht
    rw [perturbedPolymerKernelLeft_congr_of_rows L ℓ₁ hA₁ hA₂ _ Z
      (fun k hk ↦ hrows k (hk.trans hZY)) fun k hk ↦ hRk k (hk.trans hZY)]

end Kernels

/-! ### The connection -/

section Connection

variable {Bc : Type*} [Fintype B₁] [DecidableEq Bc] (π : B₁ → Bc)

/-- **A row of the penalized operator at a complex connection is local**: it reads the link
field on the bonds at its site (`bondPhaseC`), the phases `ψ` on the sites whose unit block lies
in its block of side `L ℓ₁` (`π ∘ β₁`), and the coarse phases `ψ_L` there. -/
theorem penalizedOperatorC_row_congr {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hz : ∀ i, bondPhaseC p z₁ x.1 i = bondPhaseC p z₂ x.1 i)
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      π (β₁ v.1) = π (β₁ x.1.1) → ψ₁ v = ψ₂ v)
    (hψL : ∀ e, π e = π (β₁ x.1.1) → ψL₁ e = ψL₂ e)
    (y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ cf x y =
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ cf x y := by
  -- the rows of the block lift over the site of `x`
  have hQs : ∀ (σ : s) (e : B₁ × s),
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ (x.1, σ) e =
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₂ (x.1, σ) e := fun σ e ↦ by
    rw [blockLiftUnits_apply, blockLiftUnits_apply, hψ x.1 rfl]
  have hQs0 : ∀ (σ : s) (e : B₁ × s),
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ (x.1, σ) e ≠ 0 → e.1 = β₁ x.1.1 := fun σ e he ↦ by
    rw [blockLiftUnits_apply] at he
    split_ifs at he with h
    · exact h.1.symm
    · exact absurd rfl he
  -- the rows of the block average over a block of the `L ℓ₁` block of `x`
  have hQ : ∀ e : B₁ × s, π e.1 = π (β₁ x.1.1) → ∀ y',
      blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ e y' =
      blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₂ e y' := fun e he y' ↦ by
    rw [blockAverageUnits_apply, blockAverageUnits_apply]
    split_ifs with h
    · rw [hψ y'.1 (by rw [h.1]; exact he)]
    · rfl
  have h₁ : ∀ σ y', ((blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ :
        Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)) (x.1, σ) y' =
      ((blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂ *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂ :
        Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)) (x.1, σ) y' :=
    fun σ y' ↦ Matrix.mul_apply_congr_of_row (hQs σ) (fun e he ↦ hQ e (by rw [hQs0 σ e he])) y'
  have hPL : ∀ e : B₁ × s, π e.1 = π (β₁ x.1.1) → ∀ e',
      blockMeanUnits (s := s) π ψL₁ e e' = blockMeanUnits (s := s) π ψL₂ e e' := by
    intro e he e'
    rw [blockMeanUnits_apply, blockMeanUnits_apply]
    split_ifs with h
    · rw [hψL e.1 he, hψL e'.1 (h.1 ▸ he)]
    · rfl
  have hL₀ : ∀ σ e', ((blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
      blockMeanUnits (s := s) π ψL₁ :
        Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ))
        (x.1, σ) e' =
      ((blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂ *
      blockMeanUnits (s := s) π ψL₂ :
        Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ))
        (x.1, σ) e' :=
    fun σ e' ↦ Matrix.mul_apply_congr_of_row (hQs σ) (fun e he ↦ hPL e (by rw [hQs0 σ e he])) e'
  have hL : ∀ σ y', ((blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
      blockMeanUnits (s := s) π ψL₁ *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ :
        Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)) (x.1, σ) y' =
      ((blockLiftUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂ *
      blockMeanUnits (s := s) π ψL₂ *
      blockAverageUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂ :
        Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)) (x.1, σ) y' := by
    intro σ y'
    refine Matrix.mul_apply_congr_of_row (hL₀ σ) (fun e' he' ↦ ?_) y'
    rw [Matrix.mul_apply] at he'
    obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero he'
    have h1 := hQs0 σ e (left_ne_zero_of_mul he)
    have h2 := right_ne_zero_of_mul he
    rw [blockMeanUnits_apply] at h2
    split_ifs at h2 with h3
    · exact hQ e' (by rw [← h3.1, h1])
    · exact absurd rfl h2
  rw [penalizedOperatorC, penalizedOperatorC, blockedChamberDiracC, blockedChamberDiracC,
    Matrix.add_apply, Matrix.add_apply, chamberDiracC_apply, chamberDiracC_apply]
  simp_rw [hz]
  congr 1
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, penaltyPiece_row_congr Γ x h₁ hL k y]

omit [NeZero K] in
/-- **The local operators of the penalized operator read the connection only on the enlarged
cube** `W_k` (FBM1 §3.3, the fold): link fields agreeing on the links based in `W_k`, phases `ψ`
agreeing on `W_k` and coarse phases `ψ_L` agreeing on the unit blocks of `W_k` give the same
`F_y` (`chartSite_chartFold_mem_cubeSites`). -/
theorem chartPenalizedOperatorC_congr (hNK : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    (hJ₁ : L * ℓ₁ * J ≤ sc + L * ℓ₁ * (sc / 2 / (L * ℓ₁)))
    (hJ₂ : L * ℓ₁ * (sc / 2 / (L * ℓ₁)) + L * ℓ₁ * (J + 1) ≤ 2 * sc)
    (k : Fin (n + 1) → ZMod K)
    {ψL₁ ψL₂ : B₁ → ℂˣ} {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      z₁ (CubicalCell.linkEquiv (x, μ)) = z₂ (CubicalCell.linkEquiv (x, μ)))
    (hψ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), v.1 ∈ cubeSites sc K
        (cubeNeighbours k) →
      ψ₁ v = ψ₂ v)
    (hψL : ∀ x, x ∈ cubeSites sc K (cubeNeighbours k) → ψL₁ (β₁ x) = ψL₂ (β₁ x)) :
    chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL₁ z₁ ψ₁ cf k =
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π ψL₂ z₂ ψ₂ cf k := by
  have hW : ∀ i : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s,
      (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘
        chartFold (L * ℓ₁) J) i).1.1 ∈ cubeSites sc K (cubeNeighbours k) := fun i ↦
            chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ i.1.1
  -- the entries of the block maps between sites of `W_k`
  have hQs : ∀ (i : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (f : B₁ × s),
      i.1.1 ∈ cubeSites sc K (cubeNeighbours k) →
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ i f =
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₂ i f := fun i f hi ↦ by
    rw [blockLiftUnits_apply, blockLiftUnits_apply, hψ i.1 hi]
  have hQ : ∀ (f : B₁ × s) (j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s),
      j.1.1 ∈ cubeSites sc K (cubeNeighbours k) →
      blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ f j =
      blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₂ f j := fun f j hj ↦ by
    rw [blockAverageUnits_apply, blockAverageUnits_apply, hψ j.1 hj]
  have h₁ : ∀ i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      i.1.1 ∈ cubeSites sc K (cubeNeighbours k) → j.1.1 ∈ cubeSites sc K (cubeNeighbours k) →
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ * blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) i j =
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₂ * blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂) i j :=
    fun i j hi hj ↦ by
      simp only [Matrix.mul_apply]
      exact sum_congr rfl fun f _ ↦ by rw [hQs i f hi, hQ f j hj]
  have hL : ∀ i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      i.1.1 ∈ cubeSites sc K (cubeNeighbours k) → j.1.1 ∈ cubeSites sc K (cubeNeighbours k) →
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ * blockMeanUnits (s := s) π ψL₁ * blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁) i j =
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₂ * blockMeanUnits (s := s) π ψL₂ * blockAverageUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₂) i j :=
    fun i j hi hj ↦ by
      simp only [Matrix.mul_apply, sum_mul]
      refine sum_congr rfl fun f' _ ↦ sum_congr rfl fun f _ ↦ ?_
      rw [hQs i f hi, hQ f' j hj]
      simp only [blockLiftUnits_apply, blockAverageUnits_apply]
      split_ifs with h1 h2 <;> try simp only [zero_mul, mul_zero]
      simp only [blockMeanUnits_apply, ← h1.1, ← h2.1, hψL _ hi, hψL _ hj]
  simp only [chartPenalizedOperatorC, chartBlockedChamberDiracC]
  rw [chartFoldLinkField_congr fun y μ ↦ hz _ μ
    (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ y)]
  congr 1 <;> ext i j <;> simp only [blockPullback_apply] <;> split_ifs
  · exact h₁ _ _ (hW i) (hW j)
  · rfl
  · exact hL _ _ (hW i) (hW j)
  · rfl

/-- **A row of the weakened mean field attached to `Y` reads the connection only near `Y`** (FBM1
Proposition 4.1, last sentence; NLM1 prop:rgnl-finite-locality: "the row of `H_k(s'', B)` …
reads `B` only on bonds meeting it"). At `X'_k = □_k^{~1}`, `n = s K`, let both penalized
operators `F_∞(z_i, ψ_i, ψ_{L,i})` have sup range `R`, `2 R ≤ s`, let `Y` contain every cube
face-adjacent to it with a nonzero parameter, and let the row `x` be attached to `Y`. If, for the
corners `k` with `□_k^{~1} ⊆ Y`, the bond phases, the phases `ψ` on the block of side `L ℓ₁` and
the coarse phases `ψ_L` there agree at every site within `R` of the support of `h_k` (the rows of
`F_∞`), and the link fields, the phases and the coarse phases agree on the enlarged cube `W_k`
(the local operators `F_y`, `chartPenalizedOperatorC_congr`), the rows `x` of `H(t)` at the two
connections agree. -/
theorem weakenedMeanField_apply_congr_connection (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hR : 2 * R ≤ sc) (a b : ℝ) {ψL₁ ψL₂ : B₁ → ℂˣ}
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ ψ₂ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hA₁ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hA₂ : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠
      0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    {t : (Fin (n + 1) → ZMod K) → ℂ} {Y : Finset (Fin (n + 1) → ZMod K)}
    (hY : ∀ c ∈ Y, ∀ c', (SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).Adj c c' →
      t c' ≠ 0 → c' ∈ Y)
    (hdata : ∀ k, cubeNeighbours k ⊆ Y →
      ∀ y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ y' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k y'.1.1 ≠ 0 ∧ ZMod.torusSupDist y.1.1 y'.1.1 ≤ R) →
      (∀ i, bondPhaseC p z₁ y.1 i = bondPhaseC p z₂ y.1 i) ∧
        (∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
          π (β₁ v.1) = π (β₁ y.1.1) → ψ₁ v = ψ₂ v) ∧
        ∀ e, π e = π (β₁ y.1.1) → ψL₁ e = ψL₂ e)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hwin : ∀ k, cubeNeighbours k ⊆ Y →
      (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        z₁ (CubicalCell.linkEquiv (x, μ)) = z₂ (CubicalCell.linkEquiv (x, μ))) ∧
        (∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), v.1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ψ₁ v = ψ₂ v) ∧ ∀ x, x ∈ cubeSites sc K (cubeNeighbours k) → ψL₁ (β₁ x) = ψL₂ (β₁ x))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hx : ∀ k, cosCubePartition sc k x.1.1 ≠ 0 → (cubeNeighbours k ∩ Y).Nonempty) (e : B₁ × s) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₁ a b z₁ ψ₁ t x e =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL₂ a b z₂ ψ₂ t x e := by
  have hrows : ∀ k, cubeNeighbours k ⊆ Y →
      ∀ y : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (∃ y' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
        cosCubePartition sc k y'.1.1 ≠ 0 ∧ ZMod.torusSupDist y.1.1 y'.1.1 ≤ R) → ∀ y'',
      penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ)) y y'' =
        penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ)) y y'' :=
    fun k hk y hy y'' ↦ by
      obtain ⟨hz, hψ, hψL⟩ := hdata k hk y hy
      exact penalizedOperatorC_row_congr γ w ρ p β₁ M Γ _ π y hz hψ hψL y''
  have hRk : ∀ k, cubeNeighbours k ⊆ Y →
      chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁
          (fun _ ↦ ((a * b : ℝ) : ℂ)) k =
        chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂
            (fun _ ↦ ((a * b : ℝ) : ℂ)) k :=
    fun k hk ↦ chartPenalizedOperatorC_congr γ w ρ L ℓ₁ β₁ M Γ _ π hn hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2 k
      (hwin k hk).1 (hwin k hk).2.1 (hwin k hk).2.2
  have hW : ∀ d, weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁ fun _ ↦
          ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ))) cubeNeighbours)
        t x d =
      weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₂ z₂ ψ₂ fun _ ↦
          ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₂ z₂ ψ₂ (fun _ ↦ ((a * b : ℝ) : ℂ))) cubeNeighbours)
        t x d := fun d ↦
    (weakenedSum_perturbedPolymerKernel_apply_congr_operator L ℓ₁ hn hsc hA₁ hA₂ hR hY hrows
      hRk hx d).1
  have hQd : ∀ d, weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
      (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M (3 * (sc / (L * ℓ₁)) / 2) sc Γ π ψL₁ z₁ ψ₁ fun _ ↦
          ((a * b : ℝ) : ℂ))
      (penalizedOperatorC γ w ρ p β₁ M Γ π ψL₁ z₁ ψ₁ (fun _ ↦ ((a * b : ℝ) : ℂ))) cubeNeighbours)
        t x d ≠ 0 → ∀ e',
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₁ d e' =
      blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) ψ₂ d e' := by
    intro d hd e'
    obtain ⟨k, hkY, hk⟩ := exists_cubeNeighbours_subset_of_weakenedSum_apply_ne_zero L ℓ₁
      _ _ hn hsc hA₁ hR hY hx (Or.inl hd)
    have hψd := (hdata k hkY d ⟨d, hk, by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _⟩).2.1
      d.1 rfl
    rw [blockLiftUnits_apply, blockLiftUnits_apply, hψd]
  rw [weakenedMeanField, weakenedMeanField, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.mul_apply_congr_of_row hW hQd e]

end Connection

end AffineSignedPerm
