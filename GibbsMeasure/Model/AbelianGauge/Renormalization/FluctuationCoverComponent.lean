/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSeparation

/-!
# The row's component in the copy of an admissible union of cubes

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13124): "Give parameter cubes in an admissible
`Ỹ` common values and set the other parameters to zero on each torus." In its proof
(l.13146–13158) the component of the row lies in one period copy of `Ỹ`: by the separation
eq:rgcov-lift-separation (l.13080–13084) "an extra adjacent cube would have a lift in this
enlargement and hence could not belong to another period copy" (l.13150–13153), and the linked
parameter cubes lie within `4LM < 2dM` (l.13087–13090, `d = 2L + 1`).

* `AbelianGauge.OddCover.cubeIndex_mem_image_of_inParamCube_of_active`: a site of the parameter
  cube of an active cube, within `2 d_U M'` of a lift of a point of `N(Ỹ)`, lies in a cube of the
  copy of `Ỹ` — at every half-side, on every cover of the base torus;
* `AbelianGauge.OddCover.forall_cubeIndex_mem_of_paramLinkGraph_adj_of_le`: a parameter cube of
  half-side `s ≤ d_U M'` linked to one in the copy, and active, is in the copy;
* `LatticeGauge.Abelian.forall_fine_cubeIndex_mem_of_paramLinkGraph_adj`: the minimiser side — on
  the fine tori `(ℤ/n L P)^ι` over `(ℤ/n L N)^ι` with the fine cubes of side `n M'`, a minimiser
  parameter cube linked to one in the fine copy of `Ỹ`, and active at `p^* s` or `s₁`, is in it;
* `AbelianGauge.OddCover.mem_image_comparisonNeighborhood_of_abs_sub_le`: a site in a cube of the
  copy of the `j`-layer enlargement `Ỹ^{~j}`, `j ≤ 6 d_U`, is lifted into `N(Ỹ)`;
* `LatticeGauge.Abelian.forall_fine_cubeIndex_mem_of_linkCutoff_ne_zero`: the active corners of a
  row with its site in the fine copy of `Ỹ^{~j}` have their parameter cubes in the fine copy;
* `LatticeGauge.Abelian.forall_cubeIndex_mem_of_inParamCube_torusBlockCenter`: the bridge — an
  active root cube at a site of a block whose centre lies in the fine copy is in the copy;
* `LatticeGauge.Abelian.periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport`: the
  photon rows of prop:rgcov-supported-rows at the pullback parameters with no component hypothesis.
-/

@[expose] public section

open Finset Function

namespace AbelianGauge.OddCover

variable {ι : Type*}

/-- **An active parameter cube near the copy of `Ỹ` lies in the copy** (QED3.tex 31a47c5
l.13150–13153, the separation eq:rgcov-lift-separation l.13080–13084): let `Ỹ` be a nonempty set
of `M'`-cubes of `ℤ^ι`, admissible at the side `T_b = M' n_b` of the base torus,
`M' (y_μ - y'_μ + 1) ≤ T_b - 14 d_U M'` (l.13060–13067), and let the parameters vanish off `Ỹ` on
each torus (l.13115–13116): `σ₀` on the base cubes of half-side `s` (`s K_b = T_b`) except where
the parameter cube lies in the cubes of the reduction of `Ỹ`, `σ` on the cover `(ℤ/T)^ι`
(`T_b ∣ T`, `K_b ∣ K`) except where it lies in the cubes of the copy of `Ỹ`. If `c` is active at
the pullback `p^* σ₀` or at `σ`, every site of its parameter cube within `2 d_U M'` of the
reduction of a point of `N(Ỹ)` lies in a cube of the copy. -/
theorem cubeIndex_mem_image_of_inParamCube_of_active [Fintype ι] {T Tb s M' K Kb nc nb dU : ℕ}
    [NeZero Tb] [NeZero K] [NeZero nc] [NeZero nb] (hdvd : Tb ∣ T) (hK : Kb ∣ K)
    (hs : s * Kb = Tb) (hT : M' * nc = T) (hTb : M' * nb = Tb) (hM' : 0 < M')
    {Y : Finset (ι → ℤ)} (hne : Y.Nonempty)
    (hadm : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ μ, (M' : ℤ) * (y μ - y' μ + 1) ≤ Tb - 14 * dU * M')
    {σ₀ : (ι → ZMod Kb) → ℂ} {σ : (ι → ZMod K) → ℂ}
    (hzero₀ : ∀ c, σ₀ c ≠ 0 → ∀ x : ι → ZMod Tb, LatticeGauge.InParamCube s c x →
      LatticeGauge.cubeIndex M' nb x ∈ Y.image (latticeProj nb))
    (hzero : ∀ c, σ c ≠ 0 → ∀ x : ι → ZMod T, LatticeGauge.InParamCube s c x →
      LatticeGauge.cubeIndex M' nc x ∈ Y.image (latticeProj nc))
    {x₀ : ι → ZMod T}
    (hx₀ : x₀ ∈ latticeProj T '' comparisonNeighborhood (fun μ ↦ (M' : ℤ) * Y.inf' hne (· μ))
      (fun μ ↦ (M' : ℤ) * (Y.sup' hne (· μ) + 1)) dU M')
    {c : ι → ZMod K} (hact : σ₀ (LatticeGauge.Abelian.torusReduce ι hK c) ≠ 0 ∨ σ c ≠ 0)
    {x : ι → ZMod T} (hx : LatticeGauge.InParamCube s c x)
    (hd : ∀ μ, LatticeGauge.circleDist (x μ - x₀ μ) ≤ 2 * dU * M') :
    LatticeGauge.cubeIndex M' nc x ∈ Y.image (latticeProj nc) := by
  rcases hact with hact | hact
  · exact cubeIndex_mem_image_of_circleDist_le hdvd hT hTb hM' hne hadm hx₀ hd
      (hzero₀ _ hact _ (LatticeGauge.inParamCube_torusReduce hdvd hK hs hx))
  · exact hzero c hact x hx

/-- **A parameter cube linked to the copy of `Ỹ` lies in the copy** (QED3.tex 31a47c5
l.13150–13153 with the radius of linked parameter cubes, l.13087–13090): under the hypotheses of
`cubeIndex_mem_image_of_inParamCube_of_active`, if the half-side is at most `d_U M'`, a parameter
cube `c'` linked to a parameter cube `c` of the copy of `Ỹ` and active at `p^* σ₀` or at `σ` has
its parameter cube in the cubes of the copy. -/
theorem forall_cubeIndex_mem_of_paramLinkGraph_adj_of_le [Fintype ι]
    {T Tb s M' K Kb nc nb dU : ℕ} [NeZero Tb] [NeZero K] [NeZero nc] [NeZero nb] (hdvd : Tb ∣ T)
    (hK : Kb ∣ K) (hs : s * Kb = Tb) (hT : M' * nc = T) (hTb : M' * nb = Tb) (hM' : 0 < M')
    (hsd : s ≤ dU * M') {Y : Finset (ι → ℤ)} (hne : Y.Nonempty)
    (hadm : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ μ, (M' : ℤ) * (y μ - y' μ + 1) ≤ Tb - 14 * dU * M')
    {σ₀ : (ι → ZMod Kb) → ℂ} {σ : (ι → ZMod K) → ℂ}
    (hzero₀ : ∀ c, σ₀ c ≠ 0 → ∀ x : ι → ZMod Tb, LatticeGauge.InParamCube s c x →
      LatticeGauge.cubeIndex M' nb x ∈ Y.image (latticeProj nb))
    (hzero : ∀ c, σ c ≠ 0 → ∀ x : ι → ZMod T, LatticeGauge.InParamCube s c x →
      LatticeGauge.cubeIndex M' nc x ∈ Y.image (latticeProj nc))
    {c c' : ι → ZMod K}
    (hc : ∀ x : ι → ZMod T, LatticeGauge.InParamCube s c x →
      LatticeGauge.cubeIndex M' nc x ∈ Y.image (latticeProj nc))
    (hadj : (LatticeGauge.paramLinkGraph ι T s K).Adj c c')
    (hact : σ₀ (LatticeGauge.Abelian.torusReduce ι hK c') ≠ 0 ∨ σ c' ≠ 0) :
    ∀ x : ι → ZMod T, LatticeGauge.InParamCube s c' x →
      LatticeGauge.cubeIndex M' nc x ∈ Y.image (latticeProj nc) := by
  intro x hx
  obtain ⟨-, x₀, hcx₀, hc'x₀⟩ := hadj
  refine cubeIndex_mem_image_of_inParamCube_of_active hdvd hK hs hT hTb hM' hne hadm hzero₀ hzero
    (mem_image_comparisonNeighborhood_of_cubeIndex_mem hT hM' hne
      (Finset.mem_image.1 (hc x₀ hcx₀))) hact hx fun μ ↦ ?_
  have h1 := LatticeGauge.circleDist_sub_le_two_mul_of_inParamCube hc'x₀ hx μ
  have h2 : 2 * s ≤ 2 * dU * M' := by
    rw [mul_assoc]
    exact Nat.mul_le_mul le_rfl hsd
  exact h1.trans h2

end AbelianGauge.OddCover

namespace LatticeGauge.Abelian

variable {ι : Type*}

/-- **The minimiser side of the row's component** (QED3.tex 31a47c5 l.13150–13153, separation
eq:rgcov-lift-separation l.13080–13084, linked parameter cubes l.13087–13090): let `Ỹ` be a
nonempty admissible set of `M'`-cubes of `ℤ^ι`, `M' (y_μ - y'_μ + 1) ≤ L N - 14 (2L+1) M'`
(l.13060–13067 at `ℓ₁ = L N`), and let the minimiser parameters vanish off `Ỹ` on each torus
(l.13115–13116): `s` on the fine base torus `(ℤ/n L N)^ι` (parameter cubes of half-side `n M`,
`M K₁ = L N`) except on cubes whose parameter cube lies in the fine cubes of side `n M'` of the
reduction of `Ỹ`, and `s₁` on the fine cover `(ℤ/n L P)^ι` except on cubes whose parameter cube
lies in the fine cubes of the copy of `Ỹ`. If `M ≤ (2L+1) M'` (the print has one partition,
`M = M'`), a minimiser cube `c'` linked to a minimiser cube `c` of the fine copy and active at
`p^* s` or at `s₁` has its parameter cube in the fine cubes of the copy. -/
theorem forall_fine_cubeIndex_mem_of_paramLinkGraph_adj [Fintype ι]
    {n L N P M M' K₁ K₁' nc nb : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K₁'] [NeZero nc]
    [NeZero nb] (h : N ∣ P) (hK₁ : K₁ ∣ K₁') (hN₁ : M * K₁ = L * N) (hnc : M' * nc = L * P)
    (hnb : M' * nb = L * N) (hM' : 0 < M') (hMM' : M ≤ (2 * L + 1) * M')
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    {s : (ι → ZMod K₁) → ℂ} {s₁ : (ι → ZMod K₁') → ℂ}
    (hzeroM₀ : ∀ c, s c ≠ 0 → ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb))
    (hzeroM : ∀ c, s₁ c ≠ 0 → ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {c c' : ι → ZMod K₁'}
    (hc : ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    (hadj : (paramLinkGraph ι (n * (L * P)) (n * M) K₁').Adj c c')
    (hact : s (torusReduce ι hK₁ c') ≠ 0 ∨ s₁ c' ≠ 0) :
    ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c' x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) :=
  AbelianGauge.OddCover.forall_cubeIndex_mem_of_paramLinkGraph_adj_of_le (dU := 2 * L + 1)
    (mul_dvd_mul_left n (mul_dvd_mul_left L h)) hK₁ (by rw [mul_assoc, hN₁])
    (by rw [mul_assoc, hnc]) (by rw [mul_assoc, hnb]) (Nat.mul_pos (NeZero.pos n) hM')
    (by rw [mul_left_comm]; exact Nat.mul_le_mul le_rfl hMM') hne
    (fun y hy y' hy' μ ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hadm y hy y' hy' μ) (Nat.cast_nonneg (α := ℤ) n)
      push_cast
      linarith)
    hzeroM₀ hzeroM hc hadj hact

end LatticeGauge.Abelian

namespace AbelianGauge.OddCover

variable {ι : Type*}

/-- **A site of the `j`-layer enlargement of `Ỹ` is lifted into `N(Ỹ)`** (QED3.tex 31a47c5
l.13116–13117 and l.13149; `N(Ỹ) = box(Ỹ)^{~6d}`, l.13064; the enlargement `□^{~1}` by the cubes
within sup distance one cube, l.7476): on the torus `(ℤ/T)^ι`, `T = M' n`, a site whose `M'`-cube
is the reduction of a cube `y` of `ℤ^ι` within sup distance `j ≤ 6 d_U` (in cubes) of a cube of
`Ỹ` is the reduction of a point of the comparison neighbourhood of the smallest box of `Ỹ`. -/
theorem mem_image_comparisonNeighborhood_of_abs_sub_le {T M' nc dU j : ℕ} [NeZero nc]
    (hT : M' * nc = T) (hM' : 0 < M') (hj : j ≤ 6 * dU) {Y : Finset (ι → ℤ)} (hne : Y.Nonempty)
    {x : ι → ZMod T}
    (hx : ∃ y : ι → ℤ, (∃ y' ∈ Y, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj nc y = LatticeGauge.cubeIndex M' nc x) :
    x ∈ latticeProj T '' comparisonNeighborhood (fun μ ↦ (M' : ℤ) * Y.inf' hne (· μ))
      (fun μ ↦ (M' : ℤ) * (Y.sup' hne (· μ) + 1)) dU M' := by
  obtain ⟨y, ⟨y', hy', hyy'⟩, hyx⟩ := hx
  obtain ⟨u, hu, hux⟩ := exists_latticeProj_eq_of_cubeIndex_eq hT hM' hyx.symm
  refine ⟨u, ?_, hux⟩
  intro μ
  have hi : Y.inf' hne (· μ) ≤ y' μ := Finset.inf'_le (fun y : ι → ℤ ↦ y μ) hy'
  have hs : y' μ ≤ Y.sup' hne (· μ) := Finset.le_sup' (fun y : ι → ℤ ↦ y μ) hy'
  have hM : (0 : ℤ) ≤ M' := by positivity
  obtain ⟨h1, h2⟩ := hu μ
  obtain ⟨h3, h4⟩ := abs_le.1 (hyy' μ)
  have hj' : (j : ℤ) ≤ 6 * dU := by exact_mod_cast hj
  have e1 := mul_le_mul_of_nonneg_left hi hM
  have e2 := mul_le_mul_of_nonneg_left hs hM
  have e3 := mul_le_mul_of_nonneg_left h3 hM
  have e4 := mul_le_mul_of_nonneg_left h4 hM
  have e5 := mul_le_mul_of_nonneg_left hj' hM
  have hr : ((6 * dU * M' : ℕ) : ℤ) = 6 * (dU : ℤ) * M' := by push_cast; ring
  dsimp only
  constructor <;> linarith

end AbelianGauge.OddCover

namespace LatticeGauge.Abelian

section Corners

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The active corners of a row in `Ỹ^{~j}` lie in the fine copy** (QED3.tex 31a47c5
l.13116–13117, "a row … with support in `Ỹ^{~j}`", `0 ≤ j ≤ 5d`; l.13149–13153, the separation
eq:rgcov-lift-separation l.13080–13084): under the hypotheses of
`forall_fine_cubeIndex_mem_of_paramLinkGraph_adj`, let the site of the fine link `t` of the cover
`(ℤ/n L P)^ι` lie in a fine cube (side `n M'`) of the copy of `Ỹ^{~j}`, the cubes within sup
distance `j ≤ 6 (2L+1)` of `Ỹ` (l.7476). Then a minimiser cube `c` whose row cutoff at `t` does
not vanish and which is active at `p^* s` or at `s₁` has its parameter cube in the fine cubes of
the copy of `Ỹ`. -/
theorem forall_fine_cubeIndex_mem_of_linkCutoff_ne_zero {n L N P M M' K₁ K₁' nc nb j : ℕ}
    [NeZero n] [NeZero L] [NeZero N] [NeZero P] [NeZero K₁'] [NeZero nc] [NeZero nb] (h : N ∣ P)
    (hK₁ : K₁ ∣ K₁') (hN₁ : M * K₁ = L * N) (hnc : M' * nc = L * P) (hnb : M' * nb = L * N)
    (hM : 0 < M) (hM' : 0 < M') (hMM' : M ≤ (2 * L + 1) * M') (hj : j ≤ 6 * (2 * L + 1))
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    {s : (ι → ZMod K₁) → ℂ} {s₁ : (ι → ZMod K₁') → ℂ}
    (hzeroM₀ : ∀ c, s c ≠ 0 → ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb))
    (hzeroM : ∀ c, s₁ c ≠ 0 → ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {t : LatticeLink (ι → ZMod (n * (L * P))) ι}
    (ht : ∃ y : ι → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      AbelianGauge.OddCover.latticeProj nc y = cubeIndex (n * M') nc t.site)
    {c : ι → ZMod K₁'} (hc : linkCutoff n M c t ≠ 0)
    (hact : s (torusReduce ι hK₁ c) ≠ 0 ∨ s₁ c ≠ 0) :
    ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
  intro x hx
  have ht₀ := (inParamCube_of_linkCutoff_ne_zero hM hc).1
  have hle : n * M ≤ (2 * L + 1) * (n * M') := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul le_rfl hMM'
  refine AbelianGauge.OddCover.cubeIndex_mem_image_of_inParamCube_of_active (dU := 2 * L + 1)
    (mul_dvd_mul_left n (mul_dvd_mul_left L h)) hK₁ (by rw [mul_assoc, hN₁])
    (by rw [mul_assoc, hnc]) (by rw [mul_assoc, hnb]) (Nat.mul_pos (NeZero.pos n) hM') hne
    (fun y hy y' hy' μ ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hadm y hy y' hy' μ) (Nat.cast_nonneg (α := ℤ) n)
      push_cast
      linarith)
    hzeroM₀ hzeroM
    (AbelianGauge.OddCover.mem_image_comparisonNeighborhood_of_abs_sub_le
      (by rw [mul_assoc, hnc]) (Nat.mul_pos (NeZero.pos n) hM') hj hne ht) hact hx fun μ ↦ ?_
  have h1 := circleDist_sub_le_two_mul_of_inParamCube ht₀ hx μ
  have h2 : 2 * (n * M) ≤ 2 * (2 * L + 1) * (n * M') := by
    rw [mul_assoc]
    exact Nat.mul_le_mul le_rfl hle
  exact h1.trans h2

end Corners

section Bridge

variable {ι : Type*} [Fintype ι]

/-- **The bridge from the minimiser side to the root side** (QED3.tex 31a47c5 l.13150–13158, the
separation eq:rgcov-lift-separation l.13080–13084, block membership and linked parameter cubes
within `4LM < 2dM`, l.13087–13090): under the hypotheses of
`forall_cubeIndex_mem_of_paramLinkGraph_adj` (the root parameters vanish off `Ỹ` on each torus),
let the centre of the block `y` of the cover `(ℤ/L P)^ι` lie in a fine cube (side `n M'`) of the
copy of `Ỹ`. Then a root cube `c` whose parameter cube contains a site `x` of the block `y` and
which is active at `p^* s'` or at `s₁'` has its parameter cube in the cubes of the copy. -/
theorem forall_cubeIndex_mem_of_inParamCube_torusBlockCenter {n L N P M' K₂ K₂' nc nb : ℕ}
    [NeZero n] [NeZero L] [NeZero N] [NeZero P] [NeZero K₂'] [NeZero nc] [NeZero nb] (h : N ∣ P)
    (hK₂ : K₂ ∣ K₂') (hN₂ : M' * K₂ = N) (hnc : M' * nc = L * P) (hnb : M' * nb = L * N)
    (hM' : 0 < M') {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    {s' : (ι → ZMod K₂) → ℂ} {s₁' : (ι → ZMod K₂') → ℂ}
    (hzero₀ : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb))
    (hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {y : ι → ZMod (L * P)}
    (hy : cubeIndex (n * M') nc (torusBlockCenter n (L * P) y) ∈
      Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {x : ι → ZMod (L * P)} (hxy : torusBlockIndex L P x = torusBlockIndex L P y)
    {c : ι → ZMod K₂'} (hcx : InParamCube (L * M') c x)
    (hact : s' (torusReduce ι hK₂ c) ≠ 0 ∨ s₁' c ≠ 0) :
    ∀ x' : ι → ZMod (L * P), InParamCube (L * M') c x' →
      cubeIndex M' nc x' ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
  intro x' hx'
  have hcy : cubeIndex (n * M') nc (torusBlockCenter n (L * P) y) = cubeIndex M' nc y := by
    funext μ
    simp only [cubeIndex]
    rw [val_torusBlockCenter, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (NeZero.pos n),
      Nat.div_eq_of_lt (Nat.div_lt_self (NeZero.pos n) one_lt_two), add_zero]
  rw [hcy] at hy
  refine AbelianGauge.OddCover.cubeIndex_mem_image_of_inParamCube_of_active (dU := 2 * L + 1)
    (mul_dvd_mul_left L h) hK₂ (by rw [mul_assoc, hN₂]) hnc hnb hM' hne
    (fun y hy y' hy' μ ↦ by have := hadm y hy y' hy' μ; push_cast; linarith) hzero₀ hzero
    (AbelianGauge.OddCover.mem_image_comparisonNeighborhood_of_cubeIndex_mem hnc hM' hne
      (Finset.mem_image.1 hy)) hact hx' fun μ ↦ ?_
  have h1 := circleDist_sub_le_two_mul_of_inParamCube hcx hx' μ
  have h2 : circleDist (x μ - y μ) ≤ L - 1 := by
    have := natAbs_valMinAbs_sub_le_mul_torusBlockIndex x y μ
    rw [hxy, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, mul_zero, zero_add] at this
    exact this
  have h3 := circleDist_sub_le (x' μ) (x μ) (y μ)
  have h4 : L ≤ L * M' := le_mul_of_one_le_right (Nat.zero_le L) hM'
  have h5 : 2 * (2 * L + 1) * M' = 4 * (L * M') + 2 * M' := by ring
  rw [h5]
  generalize L * M' = A at h1 h4 ⊢
  omega

end Bridge

section Rows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

/-- **prop:rgcov-supported-rows, the photon rows, at the pullback parameters with no component
hypothesis** (QED3.tex 31a47c5 l.13114–13121, proof l.13127–13158; odd `n ≠ 1`). WHAT OF THE PRINT
IT IS (first): the rows of the photon fluctuation field only. NOT STATED: the fermion rows; the
polymer rows `M_k(X̃, ·)`, `k ≥ 1`, and `S_{k,y}(X̃, ·)` (l.13121–13124); the column range
`Ỹ^{~(j+2L)}` of the projected row (the equality is stated at the columns `Υ` in the copy of `Ỹ`;
every nonzero column of the covering row is one,
`cubeIndex_mem_image_of_weakenedFluctuation_ne_zero_of_vanishing`); the photon field does not depend
on the connections. SIZES USED: the admissibility `diam Ỹ ≤ ℓ₁ - 14 d M`, `d = 2L+1` (l.13066–13067,
as `M' (y_μ - y'_μ + 1) ≤ L N - 14 (2L+1) M'` at `ℓ₁ = L N`), on the coarse and on the fine tori;
`j ≤ 5d` (l.13116), used as `j ≤ 6d`. NOT USED: `ℓ₁ > (31L+16)M` (l.13059). HYPOTHESES THE PRINT
DOES NOT HAVE: `M = M'` is the print's single partition `M` written for the two letters of the
carrier (the proof uses `M ≤ (2L+1) M'` only); the sections `σ₁`, `σ₂` (the print's corresponding
covering row and column). THE PRINT'S HYPOTHESES: `Ỹ` (the binder `Yt`) a nonempty admissible set of
`M'`-cubes of `ℤ^ι`; the parameters vanish off `Ỹ` on each torus (l.13115–13116): `s` and `s₁` off
the minimiser cubes whose fine parameter cube lies in the fine cubes (side `n M'`) of the reduction
and of the copy of `Ỹ`, `s'` and `s₁'` off the root cubes whose parameter cube lies in the cubes of
the reduction and of the copy; common values `s(p c) = s₁(c)` and `s'(p c) = s₁'(c)` on the cubes of
the copy (l.13114–13115); the row `σ₁ l` with support in `Ỹ^{~j}`, `0 ≤ j ≤ 5d` (l.13116–13117; only
its site is assumed in a fine cube of the copy of `Ỹ^{~j}`, the cubes within sup distance `j` of
`Ỹ`, l.7476). DERIVED (l.13146–13158): the minimiser side of the row's component, its common values,
the active corners of the row and the bridge, by the separation of the period copies. CONCLUSION:
for every column `Υ` with its sites in cubes of the copy of `Ỹ`, the entry `(l, ρ Υ)` of the
projected composite `H̃(s) (C E)_N C̃(s')` is the covering row `𝒵(s₁, s₁')(σ₁ l, Υ)`. Label RV140-n:
THE PRINT'S STANDING DATA: `L` odd (l.1010), `M` a power of `L` (l.13358–13359), `ℓ/(LM)` odd
(l.10243); hence the odd sizes. A RESTRICTION: `n ≠ 1`, the levels `k ≥ 1` (the print treats `k = 0`
at l.13075). NOT STATED also: the projected row at the base columns that are not images of columns
in the copy of `Ỹ`. NOT WITNESSED: no statement shows every hypothesis as a conjunct at a displayed
datum. APPLIED with a non-zero value on a cover with `J ≥ 3` period copies in
`exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_witness` (the row is bound
existentially there and the sizes are hypotheses). Since compiled alongside, in files that import
this one: the projected row at those other base columns
(`periodize_weakenedLineMinimizer_mul_apply_eq_zero_of_rowSupport`) and a nonzero entry at row
parameters that vanish off `Ỹ` (`exists_weakenedFluctuation_apply_ne_zero_of_forall_eq_one`). -/
theorem periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport [Nonempty ι]
    (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n) (hM : Odd M)
    (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L)
    (hM' : Odd M') (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') (hMM' : M = M') {nc nb : ℕ} [NeZero nc]
    [NeZero nb] (hnc : M' * nc = L * P) (hnb : M' * nb = L * N) (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K₁) → ℂ)
    (s' : (ι → ZMod K₂) → ℂ) {s₁ : (ι → ZMod K₁') → ℂ} {s₁' : (ι → ZMod K₂') → ℂ}
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    (hzeroM₀ : ∀ c, s c ≠ 0 → ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb))
    (hzeroM : ∀ c, s₁ c ≠ 0 → ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    (hsM : ∀ c, (∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s (torusReduce ι hK₁ c) = s₁ c)
    (hzero₀ : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb))
    (hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    (hs : ∀ c, (∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s' (torusReduce ι hK₂ c) = s₁' c)
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1))
    (hrow : ∃ y : ι → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      AbelianGauge.OddCover.latticeProj nc y = cubeIndex (n * M') nc (σ₁ l).site)
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (hΥ : ∀ x ∈ sliceBasisSites L P Υ,
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) :
    (Matrix.periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        Matrix.periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  classical
  have hMd : M ≤ (2 * L + 1) * M' := by
    rw [← hMM']
    exact le_mul_of_one_le_left (Nat.zero_le M) (by omega)
  exact periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_vanishing hn1 hN₁ hP₁ hn hM
    hK₁' hK₁ hN₂ hP₂ hL hM' hK₂' hK₂ hnc hnb h k b s s'
    (Y₀ := univ.filter fun c ↦ ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    (fun c hc c' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      forall_fine_cubeIndex_mem_of_paramLinkGraph_adj h hK₁ hN₁ hnc hnb hM'.pos hMd hne hadm
        hzeroM₀ hzeroM (Finset.mem_filter.1 hc).2 hadj hact⟩)
    (fun c hc ↦ hsM c (Finset.mem_filter.1 hc).2) hne hadm hzero₀ hzero hs
    (fun c₀ hc₀ y hy x hx c hcx hact ↦
      forall_cubeIndex_mem_of_inParamCube_torusBlockCenter h hK₂ hN₂ hnc hnb hM'.pos hne hadm
        hzero₀ hzero ((Finset.mem_filter.1 hc₀).2 _ hy) hx hcx hact)
    σ₁ hσ₁ σ₂ hσ₂ l
    (fun c hc hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      forall_fine_cubeIndex_mem_of_linkCutoff_ne_zero h hK₁ hN₁ hnc hnb hM.pos hM'.pos hMd
        (by omega) hne hadm hzeroM₀ hzeroM hrow hc hact⟩) hΥ

end Rows

end LatticeGauge.Abelian
