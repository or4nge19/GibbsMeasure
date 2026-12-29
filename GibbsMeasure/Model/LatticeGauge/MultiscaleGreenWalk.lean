/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocality
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.CosCubePartition
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Dirichlet

/-!
# The parametrix of `G'` from Dirichlet local propagators, and the locality of its walk terms

T. Bałaban, CMP 99 (1985), 389, Sect. C, (3.87)–(3.90) and Corollary 3.8: the propagator
`G' = (Δ_U + Q'* a Q')⁻¹` of the torus is approximated by `G'_0 = ∑_□ h_□ G'_□ h_□`, `G'_□` the
propagator of a domain of `□` with Dirichlet conditions outside it, and `Δ'_a G'_0 = I - R'`,
`R' = ∑_□ K(h_□) G'_□ h_□` (p. 409); the walk terms of `G' = G'_0 ∑ R'ⁿ` (3.90) depend on `U`
restricted to the domains of their cubes (Corollary 3.8). Here `Δ'_a` is the torus operator
`multiscaleOperator` (`Dᴴ D + Q'ᴴ W Q'`), the cutoffs are the quadratic partition of unity of the
cubes of side `s` (`cosCubePartition`), the domain of the cube `c` is any `S c` containing the
support of its cutoff, `G'_□` is the inverse of `multiscaleOperatorOn (S c)` extended by zero
(`Matrix.chartInverse` along `PEquiv.ofInjOn Subtype.val univ _`), and
`K(h) = -⁅Δ'_a, h⁆ = ⁅h, Δ'_a⁆`.

* `torusDiffMatrix_apply_congr_link`: the covariant difference on a bond reads `U` only on its
  link.
* `multiscaleOperator_apply_congr_of_mem`: the columns over `S` of the torus operator read `U`
  only on the links touching `S`, at a fixed averaging.
* `mul_sum_chartInverse_multiscaleOperatorOn_eq_one_sub`: the parametrix identity
  `Δ'_a G'_0 = I - R'` (CMP 99, p. 409), at every averaging of the cells with a lower bound.
* `walkProd_multiscaleOperator_congr`: **CMP 99, Corollary 3.8, the locality clause**: the walk
  term of a walk `ω` is the same at two fields agreeing on the links touching the domains of the
  cubes of `ω`, for any cutoffs.
* `exists_cosCubePartition_ne_zero_mem`: the domains can be taken inside the enlarged cubes
  `□^{~1}` (the sites of the neighbouring cubes), the support of the cutoffs being within `3s/4`
  of the centres.
* `exists_card_le_cutoffDiagonal_mul_chartInverse_mul_eq_zero`: every row meets at most `2^d` of
  the pieces `h_□ G'_□ h_□` (the count `Nₚ` of
  `Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix`).

SAID FIRST: the bounds of the pieces in the print's weighted norm (CMP 99 (3.42) for `G'_□` and
(3.89) for `K(h_□) G'_□ h_□`, p. 409) and the count of the defects are not proved here; with them
`Matrix.isUnit_and_hasSum_walkProd_chartInverse_submatrix` gives the expansion (3.90). The print
takes the domains `Ω₀(□) ⊂ □̃⁵`; the enlarged cubes `□^{~1}` are smaller. The averaging `Q'` is
fixed here; at the print's `Q'(U)` its own locality enters.
-/

@[expose] public section

open Finset Matrix Parametrix PEquiv

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [NeZero n] in
/-- **The covariant difference on a bond reads `U` only on its link.** -/
theorem torusDiffMatrix_apply_congr_link
    {U U' : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} (b : ((ι → ZMod n) × ι) × κ)
    (h : U ⟨b.1.1, b.1.2⟩ = U' ⟨b.1.1, b.1.2⟩) (x : (ι → ZMod n) × κ) :
    torusDiffMatrix U b x = torusDiffMatrix U' b x := by
  simp only [torusDiffMatrix, covariantDiffMatrix, of_apply, h]

/-- **The columns over `S` of the torus operator read `U` only on the links touching `S`**: at a
fixed averaging `Q`, if `U` and `U'` agree on the links with an end in `S`, the entries
`(x, y)` of `Dᴴ D + Qᴴ W Q` with `y` over `S` are the same at `U` and at `U'`, for every `x`. -/
theorem multiscaleOperator_apply_congr_of_mem {S : Finset (ι → ZMod n)}
    {U U' : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) (x : (ι → ZMod n) × κ)
    {y : (ι → ZMod n) × κ} (hy : y.1 ∈ S) :
    multiscaleOperator L k Ω U Q a x y = multiscaleOperator L k Ω U' Q a x y := by
  rw [multiscaleOperator, multiscaleOperator, multiscaleOperatorW, multiscaleOperatorW,
    Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine sum_congr rfl fun b _ ↦ ?_
  simp only [conjTranspose_apply]
  by_cases hl : b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S
  · have e := hU ⟨b.1.1, b.1.2⟩ hl
    rw [torusDiffMatrix_apply_congr_link b e x, torusDiffMatrix_apply_congr_link b e y]
  · have h0 : y.1 ≠ b.1.1 := fun h ↦ hl (Or.inl (h ▸ hy))
    have h1 : y.1 ≠ b.1.1 + Pi.single b.1.2 1 := fun h ↦ hl (Or.inr (h ▸ hy))
    rw [torusDiffMatrix_apply_eq_zero U h0 h1, torusDiffMatrix_apply_eq_zero U' h0 h1, mul_zero,
      mul_zero]

/-- **The parametrix of the Dirichlet local propagators** (T. Bałaban, CMP 99 (1985), 389,
p. 409, `Δ'_a G'_0 = I - ∑_□ K(h_□) G'_□ h_□`): on the torus `(ℤ/n)^ι`, `n = s N'`, `N' ≥ 2`,
with the cutoffs `h_c` of the cubes of side `s` and domains `S c` containing their supports, at
every averaging `Q` of the cells with a lower bound `γ > 0` and every field `U`,
`B ∑_c h_c G_c h_c = 1 - ∑_c ⁅h_c, B⁆ G_c h_c`, `B = Dᴴ D + Qᴴ W Q` and `G_c` the inverse of
`multiscaleOperatorOn (S c)` extended by zero. -/
theorem mul_sum_chartInverse_multiscaleOperatorOn_eq_one_sub (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} (ha : 0 ≤ a) {γ : ℝ}
    (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ) {s N' : ℕ} [NeZero N'] (hn : s * N' = n)
    (hs : 0 < s) (hN' : 2 ≤ N') (S : (ι → ZMod N') → Finset (ι → ZMod n))
    (hS : ∀ c x, cosCubePartition s c x ≠ 0 → x ∈ S c) :
    multiscaleOperator L k Ω U Q a *
      ∑ c, cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1) *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1) =
      1 - ∑ c, ⁅cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1),
          multiscaleOperator L k Ω U Q a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1) :=
  mul_sum_chartInverse_submatrix_eq_one_sub (p := fun c (x : (ι → ZMod n) × κ) ↦ x.1 ∈ S c)
    (multiscaleOperator L k Ω U Q a) (fun c ↦ by
      have h := isUnit_multiscaleOperatorOn hgeom ha hγ hQ (S c)
      unfold multiscaleOperatorOn at h
      exact h)
    (fun c (x : (ι → ZMod n) × κ) ↦ cosCubePartition s c x.1)
    (fun x ↦ sum_cosCubePartition_sq_eq_one hn hs hN' x.1)
    fun c x hx ↦ hS c x.1 hx

/-- **The walk terms of `G'` read `U` only near the domains of their cubes** (T. Bałaban, CMP 99
(1985), 389, Corollary 3.8, the locality clause; the domains `S c` in place of `□̃⁵`): for every
family of cutoffs `f`, domains `S`, averaging `Q`, coupling `a` and walk `ω`, if `U` and `U'`
agree on the links with an end in a domain `S (ω j)` of a cube of `ω`, the walk terms
`h G h ⁅h, B⁆ G h ⋯` at `U` and at `U'` are equal. -/
theorem walkProd_multiscaleOperator_congr {N' : ℕ} (S : (ι → ZMod N') → Finset (ι → ZMod n))
    (f : (ι → ZMod N') → (ι → ZMod n) × κ → ℝ)
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {U U' : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {m : ℕ}
    (ω : Fin (m + 1) → (ι → ZMod N'))
    (hU : ∀ j, ∀ l : LatticeLink (ι → ZMod n) ι,
      l.site ∈ S (ω j) ∨ l.site + Pi.single l.dir 1 ∈ S (ω j) → U l = U' l) :
    walkProd (fun c ↦ cutoffDiagonal (f c) *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f c))
      (fun c ↦ ⁅cutoffDiagonal (f c), multiscaleOperator L k Ω U Q a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f c)) ω =
    walkProd (fun c ↦ cutoffDiagonal (f c) *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U' Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f c))
      (fun c ↦ ⁅cutoffDiagonal (f c), multiscaleOperator L k Ω U' Q a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U' Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f c)) ω :=
  walkProd_chartInverse_submatrix_congr (p := fun c (x : (ι → ZMod n) × κ) ↦ x.1 ∈ S c)
    (A := multiscaleOperator L k Ω U Q a) (A' := multiscaleOperator L k Ω U' Q a) f ω
    fun j x _ hy ↦ multiscaleOperator_apply_congr_of_mem (hU j) Q a x hy

/-- **Witness**: changing the field on one link with no end in a domain of a cube of `ω` leaves the
walk term of `ω` unchanged, at every field `U` and every new value `u`. -/
theorem walkProd_multiscaleOperator_update {N' : ℕ} (S : (ι → ZMod N') → Finset (ι → ZMod n))
    (f : (ι → ZMod N') → (ι → ZMod n) × κ → ℝ)
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {m : ℕ}
    (ω : Fin (m + 1) → (ι → ZMod N')) (l : LatticeLink (ι → ZMod n) ι) (u : unitary (𝔼 →L[ℂ] 𝔼))
    (hl : ∀ j, l.site ∉ S (ω j) ∧ l.site + Pi.single l.dir 1 ∉ S (ω j)) :
    walkProd (fun c ↦ cutoffDiagonal (f c) *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f c))
      (fun c ↦ ⁅cutoffDiagonal (f c), multiscaleOperator L k Ω U Q a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val) *
          cutoffDiagonal (f c)) ω =
    walkProd (fun c ↦ cutoffDiagonal (f c) *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω (Function.update U l u) Q a).submatrix Subtype.val
            Subtype.val) *
          cutoffDiagonal (f c))
      (fun c ↦ ⁅cutoffDiagonal (f c), multiscaleOperator L k Ω (Function.update U l u) Q a⁆ *
        chartInverse (ofInjOn (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S c} → _) univ
            Subtype.val_injective.injOn)
          ((multiscaleOperator L k Ω (Function.update U l u) Q a).submatrix Subtype.val
            Subtype.val) *
          cutoffDiagonal (f c)) ω :=
  walkProd_multiscaleOperator_congr S f Q a ω fun j l' hl' ↦ by
    have hne : l' ≠ l := by
      rintro rfl
      rcases hl' with h' | h'
      exacts [(hl j).1 h', (hl j).2 h']
    exact (Function.update_of_ne hne u U).symm

/-- **The domains inside the enlarged cubes** (the hypothesis `hS` of
`mul_sum_chartInverse_multiscaleOperatorOn_eq_one_sub` is satisfiable by proper domains): on
`(ℤ/n)^ι`, `n = s N'`, the cutoff of the cube `c` vanishes off the sites of its neighbouring cubes
`□^{~1}`, so there are domains `S c` inside `cubeSites s N' □^{~1}` containing the supports. -/
theorem exists_cosCubePartition_ne_zero_mem {s N' : ℕ} (hn : s * N' = n) (hs : 0 < s) :
    ∃ S : (ι → ZMod N') → Finset (ι → ZMod n),
      (∀ c x, cosCubePartition s c x ≠ 0 → x ∈ S c) ∧
        ∀ c, (S c : Set (ι → ZMod n)) ⊆ cubeSites s N' (cubeNeighbours c) := by
  classical
  refine ⟨fun c ↦ univ.filter (· ∈ cubeSites s N' (cubeNeighbours c)), fun c x hx ↦ ?_,
    fun c x hx ↦ (mem_filter.1 hx).2⟩
  refine mem_filter.2 ⟨mem_univ x, mem_cubeSites_cubeNeighbours_of_circleDist_lt hn fun μ ↦ ?_⟩
  have h1 := lt_of_cosCubePartition_ne_zero s hs c hx μ
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast
  linarith

/-- **Finite overlap of the pieces** `h_□ G'_□ h_□`: on `(ℤ/n)^ι`, `n = s N'`, `N' ≥ 2`, every row
meets at most `2^d` of them, `d = #ι`, for every family of local inverses `G`. -/
theorem exists_card_le_cutoffDiagonal_mul_chartInverse_mul_eq_zero {s N' : ℕ} [NeZero N']
    (hn : s * N' = n) (hs : 0 < s) (hN' : 2 ≤ N')
    (G : (ι → ZMod N') → Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (x : (ι → ZMod n) × κ) :
    ∃ T : Finset (ι → ZMod N'), T.card ≤ 2 ^ Fintype.card ι ∧ ∀ c ∉ T, ∀ y,
      (cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1) * G c *
        cutoffDiagonal (fun x : (ι → ZMod n) × κ ↦ cosCubePartition s c x.1)) x y = 0 := by
  obtain ⟨T, hT, h0⟩ := exists_card_le_cosCubePartition_eq_zero hn hs hN' x.1 (R := 0)
    (by simp)
  refine ⟨T, hT, fun c hc y ↦ ?_⟩
  have hx : cosCubePartition s c x.1 = 0 := h0 c hc x.1 fun μ ↦ by simp [circleDist]
  simp [cutoffDiagonal, diagonal_mul, mul_diagonal, hx]

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.torusDiffMatrix_apply_congr_link' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.torusDiffMatrix_apply_congr_link

/-- info:
'LatticeGauge.Multiscale.multiscaleOperator_apply_congr_of_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOperator_apply_congr_of_mem

/-- info:
'LatticeGauge.Multiscale.mul_sum_chartInverse_multiscaleOperatorOn_eq_one_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_sum_chartInverse_multiscaleOperatorOn_eq_one_sub

/-- info:
'LatticeGauge.Multiscale.walkProd_multiscaleOperator_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.walkProd_multiscaleOperator_congr

/-- info:
'LatticeGauge.Multiscale.walkProd_multiscaleOperator_update' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.walkProd_multiscaleOperator_update

/-- info:
'LatticeGauge.Multiscale.exists_cosCubePartition_ne_zero_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_cosCubePartition_ne_zero_mem

/-- info:
'LatticeGauge.Multiscale.exists_card_le_cutoffDiagonal_mul_chartInverse_mul_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_card_le_cutoffDiagonal_mul_chartInverse_mul_eq_zero
