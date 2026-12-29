/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverPolymerRows
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge

/-!
# The column image of the polymer rows on the cover

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13121–13124), proof l.13167–13169: "In the polymer
sum and column image sum, row support selects that copy and column support selects the original
image." The column image sum is the projected kernel eq:rgcov-signed-image-kernel
(l.12963–12966), here `Matrix.periodize` with a row lift `σ`, a column projection and a column
weight, of the polymer family `Õ(X̃) = ∑_{p X' = X̃} O₂(X')` (l.12954–12958), for `M_k(X̃, ·)`
(eq:local-coarse-families l.7753–7754) and the unprimed walk kernels `S_{k,y}(X̃, ·)`
(l.7755–7756).

* `AbelianGauge.OddCover.injOn_siteColumn_of_mem_enlargedCopy`: the site projection is injective
  on the sites of the copy (eq:rgcov-lift-separation, l.13081–13084);
* `AbelianGauge.OddCover.periodize_sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport`,
  `periodize_sum_weakenedDiracPrimitive_apply_eq_zero_of_rowSupport`: `M_k`;
* `AbelianGauge.OddCover.periodize_sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport`,
  `periodize_sum_perturbedPolymerKernel_apply_eq_zero_of_rowSupport`: `S_{k,y}`.
-/

@[expose] public section

open Finset Function LatticeGauge AffineSignedPerm

namespace AbelianGauge.OddCover

section Sites

/-- **The site projection is injective on the sites of the copy of `Ỹ^{~j}`** (QED3.tex 31a47c5
eq:rgcov-lift-separation l.13081–13084, "Thus projection is injective"): for the top torus
`(ℤ/N)^{n+1}`, `N = sc K`, over the smaller torus `(ℤ/N₁)^{n+1}`, `N₁ = sc K₁`, `K₁ ∣ K`, and `Ỹ`
spanning with margin `2 j + 1` in the cubes of the smaller torus, the projection
`((x, g), σ) ↦ ((p x, g), σ)` of chamber sites with a spin is injective on the sites in a cube of
the copy of `Ỹ^{~j}` (`injOn_blockMap_of_mem_enlargedCopy` at the unit blocks of side one). -/
theorem injOn_siteColumn_of_mem_enlargedCopy {n N K sc : ℕ} [NeZero N] {s : Type*} {K₁ N₁ : ℕ}
    [NeZero N₁] (hn : sc * K = N) (hN₁ : sc * K₁ = N₁) (hK : K₁ ∣ K) (hdvd : N₁ ∣ N)
    {Yt : Finset (Fin (n + 1) → ℤ)} {j : ℕ}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * j + 1 : ℕ) : ℤ) ≤ K₁) :
    Set.InjOn (fun e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd e.1.1, e.1.2), e.2))
      {e | ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
        latticeProj K y = cubeIndex sc K e.1.1} := by
  have hid : ∀ (M : ℕ) [NeZero M],
      IsTorusBlocks 1 (id : (Fin (n + 1) → ZMod M) → Fin (n + 1) → ZMod M) := fun M _ ↦
    ⟨one_dvd M, fun x x' ↦ ⟨fun h ν ↦ by rw [show x = x' from h], fun h ↦ funext fun ν ↦
      ZMod.val_injective M (by have h' := h ν; rwa [Nat.div_one, Nat.div_one] at h')⟩⟩
  intro e he e' he' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
  exact Prod.ext (Prod.ext (injOn_blockMap_of_mem_enlargedCopy (β₁ := id) hn hN₁ hK hdvd
    (one_dvd sc) (hid N) (hid N₁) (bp := LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd)
    (fun _ ↦ rfl) hadm ⟨e.1.1, rfl, he⟩ ⟨e'.1.1, rfl, he'⟩ h3) h4) h2

end Sites

section DiracPrimitive

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **prop:rgcov-supported-rows for `M_k(X̃, ·)`: the column image of the polymer sum is the
copy's row at the original column** (QED3.tex 31a47c5 l.13121–13124, proof l.13167–13169; the
polymer family `Õ(X̃) = ∑_{p X' = X̃} M₂(X')` of l.12954–12958 projected by
eq:rgcov-signed-image-kernel l.12963–12966). WHAT OF THE PRINT IT IS (first): NOT WITNESSED, no
entry of either side is shown non-zero (at a single-cube `X̃` both sides are zero). The sentence
"In the polymer sum and column image sum, row support selects that copy and column support
selects the original image" for `M_k` (`weakenedDiracPrimitive`), at ONE connection (the data
`z`, `ψ`, `ψ_L` of the top torus on both sides) and at a general column weight `wt`. HYPOTHESES
OF THE CARRIER, NOT OF THE PRINT: `hA`, `hR` (the locality of `F_∞`); aligned unit blocks `β₁`,
`β₁'` of side `ℓ₁ ∣ sc` on the two tori with a block map `bp`, `β₁' ∘ p = bp ∘ β₁`. THE PRINT'S
HYPOTHESES: `X̃ ⊆ Ỹ` with `Ỹ` admissible (l.13060–13067); the lifted row `σ i` has support in
`X̃` (every site of its unit block lies in a cube of the copy of `X̃`); the column `e` has a site of
its unit block in a cube of the copy (every non-zero column of the copy's row is one:
`exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero`). NOT USED: that `X̃` is
connected. CONCLUSION: the entry of the column image of the polymer sum at `(i, (bp e.1, e.2))`
is `wt e M(copy of X̃)(σ i, e)`. -/
theorem periodize_sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport
    (hn : sc * K = N) (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} [NeZero N₁]
    (hK : K₁ ∣ K) (hN₁ : sc * K₁ = N₁) (hdvd : N₁ ∣ N) (hℓ : ℓ₁ ∣ sc)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) {B₁' : Type*} [DecidableEq B₁']
    {β₁' : (Fin (n + 1) → ZMod N₁) → B₁'} (hβ₁' : IsTorusBlocks ℓ₁ β₁') {bp : B₁ → B₁'}
    (hbp : ∀ x, β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd x) = bp (β₁ x))
    {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt) {ι₁ : Type*} (σ : ι₁ → B₁ × s) {i : ι₁}
    (hrow : ∀ v, β₁ v = (σ i).1 → cubeIndex sc K v ∈ Xt.image (latticeProj K))
    (wt : B₁ × s → ℂ) {e : B₁ × s}
    (he : ∃ d, β₁ d = e.1 ∧ cubeIndex sc K d ∈ Xt.image (latticeProj K)) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (∑ X' : Finset (Fin (n + 1) → ZMod K) with
          X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) =
            Xt.image (latticeProj K₁),
          weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ X') i
        (bp e.1, e.2) =
      wt e * weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
        (Xt.image (latticeProj K)) (σ i) e := by
  have hm := add_two_mul_add_le_of_admissible hsc hN₁ (Nat.zero_le (5 * (2 * L + 1))) hadm
  have hcopy : ∀ d : Fin (n + 1) → ZMod N, cubeIndex sc K d ∈ Xt.image (latticeProj K) →
      ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Xt, ∀ μ, |y μ - y' μ| ≤ ((0 : ℕ) : ℤ)) ∧
        latticeProj K y = cubeIndex sc K d :=
    fun d hd ↦ by
      obtain ⟨y, hy, hyd⟩ := Finset.mem_image.1 hd
      exact ⟨y, ⟨y, hy, fun μ ↦ by simp⟩, hyd⟩
  have hrow' : ∀ e', (∑ X' : Finset (Fin (n + 1) → ZMod K) with
        X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) = Xt.image (latticeProj K₁),
        weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ X') (σ i) e' =
      weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
        (Xt.image (latticeProj K)) (σ i) e' := fun e' ↦ by
    rw [Matrix.sum_apply]
    exact sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁ β₁ M Γ π ψL a
      b z ψ hn hsc hA hR hK hN₁ hadm hXt hrow e'
  refine Matrix.periodize_apply_eq_of_injOn σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt hrow'
    (S := {e' | ∃ d, β₁ d = e'.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Xt, ∀ μ, |y μ - y' μ| ≤ ((0 : ℕ) : ℤ)) ∧ latticeProj K y = cubeIndex sc K d})
    (fun e' h ↦ ?_)
    (injOn_blockColumn_of_mem_enlargedCopy hn hN₁ hK hdvd hℓ hβ₁ hβ₁' hbp
      fun y hy y' hy' μ ↦ hm y (hXt hy) y' (hXt hy') μ) (t := e)
    (by obtain ⟨d, hd, hdc⟩ := he; exact ⟨d, hd, hcopy d hdc⟩)
  obtain ⟨-, x, hx, k, hk, hpart⟩ :=
    exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁ β₁ M sc
      Γ cubeNeighbours π ψL a b z ψ h
  exact ⟨x, hx, hcopy x (hk (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc
    hpart))⟩

/-- **prop:rgcov-supported-rows for `M_k(X̃, ·)`: the column image of the polymer sum vanishes
at the other columns** (QED3.tex 31a47c5 l.13167–13169, "column support selects the original
image"). WHAT OF THE PRINT IT IS (first): NOT WITNESSED (no entry is shown non-zero); at one
connection, a general column projection `πc` and a general weight. Under the hypotheses of
`sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport` at the lifted row `σ i`, the entry
of the column image of the polymer sum at a column `f` that is not the image `πc e` of a column
`e` with a site of its unit block in a cube of the copy of `X̃` is zero. No block hypothesis
enters. -/
theorem periodize_sum_weakenedDiracPrimitive_apply_eq_zero_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt) {ι₁ : Type*} (σ : ι₁ → B₁ × s) {i : ι₁}
    (hrow : ∀ v, β₁ v = (σ i).1 → cubeIndex sc K v ∈ Xt.image (latticeProj K)) {κ : Type*}
    [DecidableEq κ] (πc : B₁ × s → κ) (wt : B₁ × s → ℂ) {f : κ}
    (hf : ∀ e : B₁ × s, (∃ d, β₁ d = e.1 ∧ cubeIndex sc K d ∈ Xt.image (latticeProj K)) →
      πc e ≠ f) :
    Matrix.periodize σ πc wt
        (∑ X' : Finset (Fin (n + 1) → ZMod K) with
          X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) =
            Xt.image (latticeProj K₁),
          weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ X') i f =
      0 := by
  rw [Matrix.periodize_apply]
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  rw [Matrix.sum_apply, sum_weakenedDiracPrimitive_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁
    β₁ M Γ π ψL a b z ψ hn hsc hA hR hK hN₁ hadm hXt hrow e']
  by_cases h : weakenedDiracPrimitive γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
      (Xt.image (latticeProj K)) (σ i) e' = 0
  · rw [h, mul_zero]
  exfalso
  obtain ⟨-, x, hx, k, hk, hpart⟩ :=
    exists_cosCubePartition_ne_zero_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁ β₁ M sc
      Γ cubeNeighbours π ψL a b z ψ h
  exact hf e' ⟨x, hx, hk (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hpart)⟩
    (Finset.mem_filter.1 he').2

end DiracPrimitive

section PolymerKernel

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] [NeZero K]
  (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] {J sc : ℕ}

/-- **prop:rgcov-supported-rows for `S_{k,y}(X̃, ·)`: the column image of the polymer sum is the
copy's row at the original column** (QED3.tex 31a47c5 l.13121–13124, proof l.13167–13169; the
polymer family `Õ(X̃) = ∑_{p X' = X̃} S₂(X')` of l.12954–12958 for the unprimed walk kernels of
l.7755–7756, projected by eq:rgcov-signed-image-kernel l.12963–12966). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED, no entry of either side is shown non-zero (at a single-cube `X̃` both sides
are zero). The sentence "In the polymer sum and column image sum, row support selects that copy
and column support selects the original image" for the right walk kernels of any local operators
`F_y` and any `F'` of sup range `R`, at ONE pair `(F_y, F')` on both sides and at a general column
weight `wt`; the columns are chamber sites with a spin, projected by `((x, g), σ) ↦ ((p x, g), σ)`.
HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: `hA`, `hR`. THE PRINT'S HYPOTHESES: `X̃ ⊆ Ỹ` with
`Ỹ` admissible (l.13060–13067); the cube of the lifted row `σ i` is in the copy of `X̃`; the cube
of the column `e` is in the copy (every non-zero column of the copy's row is one:
`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`). NOT USED: that `X̃` is
connected. CONCLUSION: the entry of the column image of the polymer sum at the image of `e` is
`wt e S(copy of X̃)(σ i, e)`. -/
theorem periodize_sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport
    (Fy : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ} (hA : ∀ d e, F' d e ≠ 0 → ZMod.torusSupDist d.1.1 e.1.1 ≤ R)
    (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} [NeZero N₁] (hK : K₁ ∣ K) (hN₁ : sc * K₁ = N₁)
    (hdvd : N₁ ∣ N) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt) {ι₁ : Type*}
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : cubeIndex sc K (σ i).1.1 ∈ Xt.image (latticeProj K))
    (wt : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ)
    {e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (he : cubeIndex sc K e.1.1 ∈ Xt.image (latticeProj K)) :
    Matrix.periodize σ (fun e' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd e'.1.1, e'.1.2), e'.2)) wt
        (∑ X' : Finset (Fin (n + 1) → ZMod K) with
          X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) =
            Xt.image (latticeProj K₁),
          perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours X') i
        ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd e.1.1, e.1.2), e.2) =
      wt e * perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours (Xt.image (latticeProj K))
        (σ i) e := by
  have hm := add_two_mul_add_le_of_admissible hsc hN₁ (Nat.zero_le (5 * (2 * L + 1))) hadm
  have hcopy : ∀ d : Fin (n + 1) → ZMod N, cubeIndex sc K d ∈ Xt.image (latticeProj K) →
      ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Xt, ∀ μ, |y μ - y' μ| ≤ ((0 : ℕ) : ℤ)) ∧
        latticeProj K y = cubeIndex sc K d :=
    fun d hd ↦ by
      obtain ⟨y, hy, hyd⟩ := Finset.mem_image.1 hd
      exact ⟨y, ⟨y, hy, fun μ ↦ by simp⟩, hyd⟩
  have hrow' : ∀ e', (∑ X' : Finset (Fin (n + 1) → ZMod K) with
        X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) = Xt.image (latticeProj K₁),
        perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours X') (σ i) e' =
      perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours (Xt.image (latticeProj K)) (σ i)
        e' := fun e' ↦ by
    rw [Matrix.sum_apply]
    exact sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport L ℓ₁ Fy F' hn hsc hA hR hK
      hN₁ hadm hXt hrow e'
  refine Matrix.periodize_apply_eq_of_injOn σ
    (fun e' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      ((LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd e'.1.1, e'.1.2), e'.2)) wt hrow'
    (S := {e' | ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Xt, ∀ μ, |y μ - y' μ| ≤ ((0 : ℕ) : ℤ)) ∧
      latticeProj K y = cubeIndex sc K e'.1.1}) (fun e' h ↦ ?_)
    (injOn_siteColumn_of_mem_enlargedCopy hn hN₁ hK hdvd
      fun y hy y' hy' μ ↦ hm y (hXt hy) y' (hXt hy') μ) (t := e) (hcopy _ he)
  obtain ⟨-, k, hk, hpart⟩ := exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (G := fun k ↦ Matrix.chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) (A := F') cubeNeighbours
    (Xt.image (latticeProj K)) h
  exact hcopy _ (hk (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hpart))

/-- **prop:rgcov-supported-rows for `S_{k,y}(X̃, ·)`: the column image of the polymer sum
vanishes at the other columns** (QED3.tex 31a47c5 l.13167–13169). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED (no entry is shown non-zero); at one pair `(F_y, F')`, a general column
projection `πc` and a general weight. Under the hypotheses of
`sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport` at the lifted row `σ i`, the entry
of the column image of the polymer sum at a column `f` that is not the image `πc e` of a column
`e` with its cube in the copy of `X̃` is zero. -/
theorem periodize_sum_perturbedPolymerKernel_apply_eq_zero_of_rowSupport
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
    {Xt : Finset (Fin (n + 1) → ℤ)} (hXt : Xt ⊆ Yt) {ι₁ : Type*}
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : cubeIndex sc K (σ i).1.1 ∈ Xt.image (latticeProj K)) {κ : Type*} [DecidableEq κ]
    (πc : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → κ)
    (wt : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) {f : κ}
    (hf : ∀ e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      cubeIndex sc K e.1.1 ∈ Xt.image (latticeProj K) → πc e ≠ f) :
    Matrix.periodize σ πc wt
        (∑ X' : Finset (Fin (n + 1) → ZMod K) with
          X'.image (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK) =
            Xt.image (latticeProj K₁),
          perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours X') i f = 0 := by
  rw [Matrix.periodize_apply]
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  rw [Matrix.sum_apply, sum_perturbedPolymerKernel_apply_eq_singleCopy_of_rowSupport L ℓ₁ Fy F' hn
    hsc hA hR hK hN₁ hadm hXt hrow e']
  by_cases h : perturbedPolymerKernel L ℓ₁ J sc Fy F' cubeNeighbours (Xt.image (latticeProj K))
      (σ i) e' = 0
  · rw [h, mul_zero]
  exfalso
  obtain ⟨-, k, hk, hpart⟩ := exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (G := fun k ↦ Matrix.chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperator L ℓ₁ J sc Fy F' k)) (A := F') cubeNeighbours
    (Xt.image (latticeProj K)) h
  exact hf e' (hk (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hpart))
    (Finset.mem_filter.1 he').2

end PolymerKernel

end AbelianGauge.OddCover
