/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.InducedCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverSignedImage

/-!
# The polymer rows of the supported-rows lemma on the cover

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13121–13124), proof l.13163–13171: "For polymer
kernels, a connected `X'` projecting onto the image of `X̃` lies in one period copy: adjacent cubes
cannot cross the separated copies, and connectedness propagates that copy choice. Surjectivity
onto the image makes it the entire copy. In the polymer sum and column image sum, row support
selects that copy". The polymer families of the cover are `Õ(X) = ∑_{p X' = X} O₂(X')`
(l.12954–12958), for `M_k(X, A)` (eq:local-coarse-families l.7753–7754) and the unprimed walk
kernels `S_{k,y}(X, A)` (l.7755–7756).

* `AbelianGauge.OddCover.eq_image_latticeProj_of_preconnected`: copy propagation on the cubes of
  a torus over a smaller one (`SimpleGraph.eq_of_preconnected_induce_of_image_eq` at the cube
  wall graph, with the separation of the period copies);
* `AbelianGauge.OddCover.sum_filter_image_eq_of_preconnected`: a family of polymers whose
  non-zero values sit on preconnected polymers meeting the copy has one term in the polymer sum;
* `AffineSignedPerm.preconnected_and_rowCorner_of_perturbedPolymerKernel_apply_ne_zero`,
  `AffineSignedPerm.preconnected_and_rowCorner_of_perturbedPolymerKernelSym_apply_ne_zero`: a
  non-zero entry of a right or symmetrized walk kernel sits on a preconnected polymer containing
  the parameter cubes of a corner active at the row;
* `AbelianGauge.OddCover.sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport`: the rows
  of `S_{k,y}` in the polymer sum;
* `AbelianGauge.OddCover.sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport`: the rows
  of `M_k` in the polymer sum.
-/

@[expose] public section

open Finset Function LatticeGauge AffineSignedPerm

namespace AbelianGauge.OddCover

section Copy

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Copy propagation on the cubes of a cover** (QED3.tex 31a47c5 l.13163–13166, "a connected
`X'` projecting onto the image of `X̃` lies in one period copy … Surjectivity onto the image makes
it the entire copy"): let `X̃ ⊆ ℤ^ι` span with margin one in the smaller torus of cubes
`(ℤ/K₁)^ι`, `y_μ - y'_μ + 2 ≤ K₁`. A set `X'` of cubes of the top torus `(ℤ/K)^ι`, `K₁ ∣ K`, on
which the cube wall graph is preconnected, reducing onto the reduction of `X̃` and meeting the
copy of `X̃`, is the copy. -/
theorem eq_image_latticeProj_of_preconnected {K₁ K : ℕ} (hK : K₁ ∣ K) {Xt : Finset (ι → ℤ)}
    (hadm : ∀ y ∈ Xt, ∀ y' ∈ Xt, ∀ μ, y μ - y' μ + 2 ≤ K₁) {X' : Finset (ι → ZMod K)}
    (hconn : ((SimpleGraph.cubeWallGraph ι (ZMod K)).induce
      (X' : Set (ι → ZMod K))).Preconnected)
    (himg : X'.image (LatticeGauge.Abelian.torusReduce ι hK) = Xt.image (latticeProj K₁))
    (hmeet : (X' ∩ Xt.image (latticeProj K)).Nonempty) :
    X' = Xt.image (latticeProj K) := by
  have hadm1 : ∀ y ∈ Xt, ∀ y' ∈ Xt, ∀ μ, y μ - y' μ + 1 + ((0 + 1 : ℕ) : ℤ) ≤ K₁ :=
    fun y hy y' hy' μ ↦ by
      have h := hadm y hy y' hy' μ
      push_cast
      linarith
  have hadm2 : ∀ y ∈ Xt, ∀ y' ∈ Xt, ∀ μ, y μ - y' μ + 1 + ((2 * 0 + 1 : ℕ) : ℤ) ≤ K₁ :=
    fun y hy y' hy' μ ↦ by
      have h := hadm y hy y' hy' μ
      push_cast
      linarith
  have hcopy : ∀ c ∈ Xt.image (latticeProj K), ∃ y : ι → ℤ,
      (∃ y' ∈ Xt, ∀ μ, |y μ - y' μ| ≤ ((0 : ℕ) : ℤ)) ∧ latticeProj K y = c := fun c hc ↦ by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨y, ⟨y, hy, fun μ ↦ by simp⟩, rfl⟩
  have himgC : (LatticeGauge.Abelian.torusReduce ι hK) ''
      (Xt.image (latticeProj K) : Set (ι → ZMod K)) =
        (Xt.image (latticeProj K₁) : Set (ι → ZMod K₁)) := by
    rw [Finset.coe_image, Finset.coe_image, Set.image_image]
    congr 1
    funext y
    exact torusReduce_latticeProj hK y
  have hsep : ∀ c ∈ (Xt.image (latticeProj K) : Set (ι → ZMod K)), ∀ c',
      (SimpleGraph.cubeWallGraph ι (ZMod K)).Adj c c' →
        LatticeGauge.Abelian.torusReduce ι hK c' ∈ (LatticeGauge.Abelian.torusReduce ι hK) ''
          (Xt.image (latticeProj K) : Set (ι → ZMod K)) →
        c' ∈ (Xt.image (latticeProj K) : Set (ι → ZMod K)) := by
    intro c hc c' hadj hred
    rw [himgC] at hred
    exact mem_image_latticeProj_of_cubeWallGraph_adj hK (j := 0) hadm1
      (t := fun c'' : ι → ZMod K₁ ↦ if c'' ∈ Xt.image (latticeProj K₁) then (1 : ℕ) else 0)
      (t₁ := fun _ : ι → ZMod K ↦ (0 : ℕ))
      (fun c'' h ↦ by
        by_contra hc''
        exact h (by simp [hc'']))
      (fun _ h ↦ (h rfl).elim) (hcopy c hc) hadj
      (Or.inl (by simp [Finset.mem_coe.1 hred]))
  have hinj : Set.InjOn (LatticeGauge.Abelian.torusReduce ι hK)
      (Xt.image (latticeProj K) : Set (ι → ZMod K)) := fun c hc c' hc' h ↦
    eq_of_torusReduce_eq_of_mem_enlargedCopy hK hadm2 (hcopy c hc) (hcopy c' hc') h
  obtain ⟨u, hu⟩ := hmeet
  rw [Finset.mem_inter] at hu
  exact Finset.coe_injective (SimpleGraph.eq_of_preconnected_induce_of_image_eq
    (G := SimpleGraph.cubeWallGraph ι (ZMod K)) _ hsep hinj hconn
    (by rw [himgC, ← Finset.coe_image, himg]) hu.1 hu.2)

/-- **A polymer sum on the cover at a family supported on preconnected polymers meeting the copy
has one term** (QED3.tex 31a47c5 l.13163–13168, the polymer sum `∑_{p X' = X̃}` of
l.12954–12958): for `X̃` spanning with margin one in the smaller torus of cubes and any family `O`
of polymers of the top torus whose non-zero values sit on preconnected polymers meeting the copy
of `X̃`, the sum of `O` over the polymers `X'` reducing onto the reduction of `X̃` is the value at
the copy. -/
theorem sum_filter_image_eq_of_preconnected {K₁ K : ℕ} [NeZero K] (hK : K₁ ∣ K)
    {Xt : Finset (ι → ℤ)} (hadm : ∀ y ∈ Xt, ∀ y' ∈ Xt, ∀ μ, y μ - y' μ + 2 ≤ K₁) {A : Type*}
    [AddCommMonoid A] (O : Finset (ι → ZMod K) → A)
    (hO : ∀ X', O X' ≠ 0 → ((SimpleGraph.cubeWallGraph ι (ZMod K)).induce
      (X' : Set (ι → ZMod K))).Preconnected ∧ (X' ∩ Xt.image (latticeProj K)).Nonempty) :
    ∑ X' : Finset (ι → ZMod K) with
        X'.image (LatticeGauge.Abelian.torusReduce ι hK) = Xt.image (latticeProj K₁), O X' =
      O (Xt.image (latticeProj K)) := by
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    fun X' hX' hne ↦ ?_
  · rw [Finset.image_image]
    congr 1
    funext y
    exact torusReduce_latticeProj hK y
  · by_contra h
    obtain ⟨hconn, hmeet⟩ := hO X' h
    exact hne (eq_image_latticeProj_of_preconnected hK hadm hconn (Finset.mem_filter.1 hX').2
      hmeet)

end Copy

end AbelianGauge.OddCover

namespace AffineSignedPerm

section Walks

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] [NeZero K]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] {J sc : ℕ}
  (Fy : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- **A non-zero entry of a walk kernel sits on a preconnected polymer over its row** (FBM1
Proposition 4.1, at `X'_k = □_k^{~1}`): for `N = sc K` and `F'` of sup range `R`, `2 R ≤ sc`, a
non-zero entry `S'(Z)(x, x')` of the right walk kernel has a preconnected support `Z` containing
`□_k^{~1}` for a corner `k` whose cutoff is non-zero at `x`. -/
theorem preconnected_and_rowCorner_of_perturbedPolymerKernel_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hA : ∀ d e, F' d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hR : 2 * R ≤ sc) {Z : Finset (Fin (n + 1) → ZMod K)}
    {x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours Z x x' ≠ 0) :
    ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Preconnected ∧
      ∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x.1.1 ≠ 0 :=
  ⟨preconnected_of_polymerKernel_apply_ne_zero (G := fun k ↦
      Matrix.chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) hn hsc hA hR Z h,
    (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero (G := fun k ↦
      Matrix.chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
        (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) (A := F') cubeNeighbours Z h).1⟩

/-- **A non-zero entry of a symmetrized walk kernel sits on a preconnected polymer over its
row**: as `preconnected_and_rowCorner_of_perturbedPolymerKernel_apply_ne_zero`, for
`S'^{sy}(Z) = (S'(Z) + S'_L(Z)) / 2`; the left walks end at a corner whose cutoff is non-zero at
the row. -/
theorem preconnected_and_rowCorner_of_perturbedPolymerKernelSym_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hA : ∀ d e, F' d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hR : 2 * R ≤ sc) {Z : Finset (Fin (n + 1) → ZMod K)}
    {x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedPolymerKernelSym L ℓ₁ J sc Fy F' cubeNeighbours Z x x' ≠ 0) :
    ((SimpleGraph.cubeWallGraph (Fin (n + 1)) (ZMod K)).induce
      (Z : Set (Fin (n + 1) → ZMod K))).Preconnected ∧
      ∃ k, cubeNeighbours k ⊆ Z ∧ cosCubePartition sc k x.1.1 ≠ 0 := by
  rw [perturbedPolymerKernelSym, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h
  have h' := right_ne_zero_of_mul h
  by_cases hR0 : perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours Z x x' = 0
  · rw [hR0, zero_add] at h'
    exact ⟨preconnected_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
        Matrix.chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
          (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k)) hn hsc hA hR Z h',
      (exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero (G := fun k ↦
        Matrix.chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
          (perturbedLocalOperatorLeft L ℓ₁ J sc Fy F' k)) (A := F') cubeNeighbours Z h').1⟩
  · exact preconnected_and_rowCorner_of_perturbedPolymerKernel_apply_ne_zero L ℓ₁ Fy F' hn hsc hA
      hR hR0

end Walks

end AffineSignedPerm

namespace AbelianGauge.OddCover

section PolymerRows

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] [NeZero K]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] {J sc : ℕ}

/-- **prop:rgcov-supported-rows for `S_{k,y}(X̃, ·)`: the rows of the copy in the polymer sum**
(QED3.tex 31a47c5 l.13121–13124, proof l.13163–13168; the polymer family `Õ(X̃) = ∑_{p X' = X̃}
O₂(X')` of l.12954–12958 for the unprimed walk kernels of eq:local-coarse-families l.7755–7756).
WHAT OF THE PRINT IT IS (first): NOT WITNESSED, no entry is shown non-zero. The step "In the
polymer sum … row support selects that copy" on the top torus, for the right walk kernels of any
local operators `F_y` and any `F'` of sup range `R` (the kernels `S_{k,y}` at every `y`), at ONE
connection. NOT STATED: the column image sum ("column support selects the original image",
l.13168–13169) and the replacement of the pulled-back connection (l.13169–13171). HYPOTHESES OF
THE CARRIER, NOT OF THE PRINT: `hA`, `hR` (the locality of `F'`). THE PRINT'S HYPOTHESES:
`X̃ ⊆ Ỹ` with `Ỹ` admissible (l.13060–13067, as `sc (y_μ - y'_μ + 1) ≤ N₁ - 14 (2L+1) sc`,
`N₁ = sc K₁`); the row `x` has support in `X̃`: its cube is in the copy of `X̃`. NOT USED: that
`X̃` is connected (each summand with a non-zero entry has a preconnected support). CONCLUSION: the
sum over the polymers `X'` of the top torus reducing onto the reduction of `X̃` of the entries
`S(X')(x, x')` is the entry `S(copy of X̃)(x, x')`. -/
theorem sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport
    (Fy : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hA : ∀ d e, F' d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K) (hN₁ : sc * K₁ = N₁)
    {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hrow : cubeIndex sc K x.1.1 ∈ Xt.image (latticeProj K))
    (x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    ∑ X' : Finset (Fin (n + 1) → ZMod K) with
        X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) = Xt.image (latticeProj K₁),
        perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours X' x x' =
      perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours (Xt.image (latticeProj K)) x x' := by
  have hm := add_add_le_of_admissible hsc hN₁ (Nat.zero_le (5 * (2 * L + 1))) hadm
  refine sum_filter_image_eq_of_preconnected hK (fun y hy y' hy' μ ↦ by
    have h := hm y (hXt hy) y' (hXt hy') μ
    push_cast at h
    linarith) _ fun X' h ↦ ?_
  obtain ⟨hconn, k, hkZ, hk⟩ :=
    preconnected_and_rowCorner_of_perturbedPolymerKernel_apply_ne_zero L ℓ₁ Fy F' hn hsc hA hR h
  exact ⟨hconn, cubeIndex sc K x.1.1, Finset.mem_inter.2
    ⟨hkZ (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk), hrow⟩⟩

end PolymerRows

section DiracPrimitive

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **prop:rgcov-supported-rows for `M_k(X̃, ·)`: the rows of the copy in the polymer sum**
(QED3.tex 31a47c5 l.13121–13124, proof l.13163–13168; the polymer family `Õ(X̃) = ∑_{p X' = X̃}
M₂(X')` of l.12954–12958 for `M_k(X, A) = b² 𝒬 S_∞^{sy}(X, A) 𝒬♯`, eq:local-coarse-families
l.7753–7754, `k ≥ 1`). WHAT OF THE PRINT IT IS (first): NOT WITNESSED, no entry is shown non-zero.
The step "In the polymer sum … row support selects that copy" on the top torus for the rows of
`M_k` (`weakenedDiracPrimitive`), at ONE connection. NOT STATED: the column image sum ("column
support selects the original image", l.13168–13169) and the replacement of the pulled-back
connection (l.13169–13171). HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: `hA`, `hR` (the locality
of `F_∞`). THE PRINT'S HYPOTHESES: `X̃ ⊆ Ỹ` with `Ỹ` admissible (l.13060–13067); the row `y₀` (a
unit block with a spin) has support in `X̃`: every site of its unit block lies in a cube of the copy
of `X̃`. NOT USED: that `X̃` is connected. CONCLUSION: the sum over the polymers `X'` of the top
torus reducing onto the reduction of `X̃` of the entries `M(X')(y₀, y')` is the entry
`M(copy of X̃)(y₀, y')`. -/
theorem sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt) {y₀ : B₁ × s}
    (hrow : ∀ v, β₁ v = y₀.1 → cubeIndex sc K v ∈ Xt.image (latticeProj K)) (y' : B₁ × s) :
    ∑ X' : Finset (Fin (n + 1) → ZMod K) with
        X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) = Xt.image (latticeProj K₁),
        weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ X' y₀ y' =
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
        (Xt.image (latticeProj K)) y₀ y' := by
  have hm := add_add_le_of_admissible hsc hN₁ (Nat.zero_le (5 * (2 * L + 1))) hadm
  refine sum_filter_image_eq_of_preconnected hK (fun y hy y' hy' μ ↦ by
    have h := hm y (hXt hy) y' (hXt hy') μ
    push_cast at h
    linarith) _ fun X' h ↦ ?_
  rw [weakenedDiracPrimitive, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at h
  obtain ⟨x', -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have h2 := left_ne_zero_of_mul h1
  rw [Matrix.mul_apply] at h2
  obtain ⟨x, -, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have hx : β₁ x.1.1 = y₀.1 := by
    by_contra hne
    refine left_ne_zero_of_mul h3 ?_
    rw [blockAverageUnits_apply]
    exact ite_eq_right_iff.2 fun h' ↦ absurd h'.1 hne
  obtain ⟨hconn, k, hkZ, hk⟩ :=
    preconnected_and_rowCorner_of_perturbedPolymerKernelSym_apply_ne_zero L ℓ₁ _ _ hn hsc hA hR
      (right_ne_zero_of_mul h3)
  exact ⟨hconn, cubeIndex sc K x.1.1, Finset.mem_inter.2
    ⟨hkZ (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk), hrow _ hx⟩⟩

end DiracPrimitive

end AbelianGauge.OddCover
