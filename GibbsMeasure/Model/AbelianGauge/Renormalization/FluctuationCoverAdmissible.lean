/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSupported

/-!
# The supported photon rows on an admissible union of cubes

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13125): "Give parameter cubes in an
admissible `Ỹ` common values and set the other parameters to zero on each torus. … At
corresponding connections it is the same covering row." Admissibility is printed at l.13060–13067:
for a nonempty covering union `X̃` of partition `M`-cubes, `diam X̃` is the largest side of its
smallest rectangular cube union, `N(X̃) = box(X̃)^{~6d}`, `d = 2L + 1` (l.13059), and `X̃` is
admissible if `diam X̃ ≤ ℓ₁ - 14 d M`.

The supported rows of the photon fluctuation field `𝒵(s, s')` were stated with the chart as
hypotheses (`periodize_weakenedFluctuation_apply_eq_singleCopy`: the cells `Yc` of the active
root cubes, an admissible box and the lift of every site of `Yc` into its neighbourhood). Here
they are derived from the print's two hypotheses on the column side: `Ỹ` is a nonempty admissible
set of `M'`-cubes of the covering lattice `ℤ^ι` (the cube `y` has the sites `M' y + [0, M')^ι`),
and the single-copy root parameters vanish off the parameter cubes lying in the copy of `Ỹ`.

* `OddCover.exists_latticeProj_eq_of_cubeIndex_eq`: a site of the torus `(ℤ/M' n)^ι` whose cube is
  the reduction of a cube `y` of `ℤ^ι` is the reduction of a site of `y`;
* `OddCover.isAdmissibleComparisonBox_inf'_sup'`: the smallest box of an admissible `Ỹ` is an
  admissible comparison box;
* `OddCover.mem_comparisonNeighborhood_inf'_sup'`: the sites of the cubes of `Ỹ` lie in `N(Ỹ)`;
* `OddCover.mem_image_comparisonNeighborhood_of_cubeIndex_mem`: every site of the torus in a cube of
  the copy of `Ỹ` is lifted into `N(Ỹ)` (the chart hypothesis, derived);
* `LatticeGauge.mem_of_inParamCube_of_forall_cubeIndex_mem`: a root cube whose parameter cube lies
  in the cubes `Yc` has its cells in `Yc` (the cell hypothesis, derived);
* `cubeIndex_mem_image_of_weakenedFluctuation_ne_zero_of_vanishing`: a nonzero entry of the cover's
  field has the cubes of its column in the copy of `Ỹ` (the columns lie in `Ỹ`, which is inside
  `Ỹ^{~(j+2L)}`);
* `periodize_weakenedFluctuation_apply_eq_singleCopy_of_admissible`,
  `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_admissible`: the supported rows with
  the print's hypotheses in place of the chart.

The derivation uses neither `ℓ₁ > (31L+16)M` (l.13059) nor `j ≤ 5d` (l.13116): the columns of a
nonzero entry lie in `Ỹ` itself. The row's component (the minimiser cubes, the root cubes and the
bridge between them) stays a hypothesis.
-/

@[expose] public section

open Finset Function Matrix

namespace AbelianGauge.OddCover

variable {ι : Type*}

/-- **A site in a reduced cube is the reduction of a site of the cube**: on the torus
`(ℤ/T)^ι`, `T = M' n`, if the `M'`-cube of `x` is the reduction of the cube `y` of `ℤ^ι`, then
`x` is the reduction of a site `u` with `M' y_μ ≤ u_μ < M' y_μ + M'`. -/
theorem exists_latticeProj_eq_of_cubeIndex_eq {T M' nc : ℕ} [NeZero nc] (hT : M' * nc = T)
    (hM' : 0 < M') {x : ι → ZMod T} {y : ι → ℤ}
    (h : LatticeGauge.cubeIndex M' nc x = latticeProj nc y) :
    ∃ u : ι → ℤ, (∀ μ, (M' : ℤ) * y μ ≤ u μ ∧ u μ < M' * y μ + M') ∧ latticeProj T u = x := by
  subst hT
  have : NeZero M' := ⟨hM'.ne'⟩
  obtain ⟨u, hu, hux⟩ := exists_latticeCoarse_eq (L := M') (N' := nc) (x := x) (y := y) h
  refine ⟨u, fun μ ↦ ?_, hux⟩
  have hM : (0 : ℤ) < M' := by exact_mod_cast hM'
  have h1 : u μ / (M' : ℤ) = y μ := congrFun hu μ
  have h2 := Int.ediv_mul_le (u μ) hM.ne'
  have h3 := Int.lt_ediv_add_one_mul_self (u μ) hM
  rw [h1] at h2 h3
  constructor <;> nlinarith

/-- **The smallest box of an admissible union of cubes is admissible** (QED3.tex 31a47c5
l.13060–13067): for a nonempty finite set `Ỹ` of `M'`-cubes of `ℤ^ι` with
`M' (y_μ - y'_μ + 1) ≤ ℓ - 14 d_U M'` for all its cubes (`diam Ỹ ≤ ℓ - 14 d_U M'`), the box with
corners `M' min_Ỹ y_μ` and `M' (max_Ỹ y_μ + 1)` is admissible at the side `ℓ`. -/
theorem isAdmissibleComparisonBox_inf'_sup' {ℓ dU M' : ℕ} {Y : Finset (ι → ℤ)}
    (hne : Y.Nonempty)
    (hY : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ μ, (M' : ℤ) * (y μ - y' μ + 1) ≤ ℓ - 14 * dU * M') :
    IsAdmissibleComparisonBox ℓ dU M' (fun μ ↦ (M' : ℤ) * Y.inf' hne (· μ))
      (fun μ ↦ (M' : ℤ) * (Y.sup' hne (· μ) + 1)) := by
  intro μ
  obtain ⟨y, hy, hys⟩ := Finset.exists_mem_eq_sup' hne fun y : ι → ℤ ↦ y μ
  obtain ⟨y', hy', hyi⟩ := Finset.exists_mem_eq_inf' hne fun y : ι → ℤ ↦ y μ
  have h := hY y hy y' hy' μ
  dsimp only
  rw [hys, hyi]
  linarith

/-- **The sites of the cubes of `Ỹ` lie in its neighbourhood** `N(Ỹ) = box(Ỹ)^{~6d}` (QED3.tex
31a47c5 l.13063–13065): a site `u` of a cube `y ∈ Ỹ` lies in the comparison neighbourhood of the
smallest box of `Ỹ`. -/
theorem mem_comparisonNeighborhood_inf'_sup' {dU M' : ℕ} {Y : Finset (ι → ℤ)}
    (hne : Y.Nonempty) {y : ι → ℤ} (hy : y ∈ Y) {u : ι → ℤ}
    (hu : ∀ μ, (M' : ℤ) * y μ ≤ u μ ∧ u μ < M' * y μ + M') :
    u ∈ AbelianGauge.comparisonNeighborhood (fun μ ↦ (M' : ℤ) * Y.inf' hne (· μ))
      (fun μ ↦ (M' : ℤ) * (Y.sup' hne (· μ) + 1)) dU M' := by
  intro μ
  have hi : Y.inf' hne (· μ) ≤ y μ := Finset.inf'_le (fun y : ι → ℤ ↦ y μ) hy
  have hs : y μ ≤ Y.sup' hne (· μ) := Finset.le_sup' (fun y : ι → ℤ ↦ y μ) hy
  have hM : (0 : ℤ) ≤ M' := by positivity
  have hr1 : (0 : ℤ) ≤ 6 * (dU : ℤ) * M' := by positivity
  have hr2 : (0 : ℤ) ≤ ((6 * dU * M' : ℕ) : ℤ) := by positivity
  obtain ⟨h1, h2⟩ := hu μ
  have e1 := mul_le_mul_of_nonneg_left hi hM
  have e2 := mul_le_mul_of_nonneg_left hs hM
  dsimp only
  constructor <;> linarith

/-- **The chart of the cubes of `Ỹ`** (QED3.tex 31a47c5 l.13149, "Its one-layer enlargement lies
in `N(Ỹ)`", for the cubes of `Ỹ` themselves): on the torus `(ℤ/T)^ι`, `T = M' n`, every site whose
`M'`-cube is the reduction of a cube of `Ỹ` is the reduction of a point of `N(Ỹ)`, the comparison
neighbourhood of the smallest box of `Ỹ`. -/
theorem mem_image_comparisonNeighborhood_of_cubeIndex_mem {T M' nc dU : ℕ} [NeZero nc]
    (hT : M' * nc = T) (hM' : 0 < M') {Y : Finset (ι → ℤ)} (hne : Y.Nonempty)
    {x : ι → ZMod T} (hx : ∃ y ∈ Y, latticeProj nc y = LatticeGauge.cubeIndex M' nc x) :
    x ∈ latticeProj T '' AbelianGauge.comparisonNeighborhood
      (fun μ ↦ (M' : ℤ) * Y.inf' hne (· μ)) (fun μ ↦ (M' : ℤ) * (Y.sup' hne (· μ) + 1)) dU M' := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨u, hu, hux⟩ := exists_latticeProj_eq_of_cubeIndex_eq hT hM' hyx.symm
  exact ⟨u, mem_comparisonNeighborhood_inf'_sup' hne hy hu, hux⟩

end AbelianGauge.OddCover

namespace LatticeGauge

/-- **The cells of a parameter cube lying in a set of cubes**: on `(ℤ/T)^ι`, `T = M' n`, `L` odd,
if every site of the parameter cube of half-side `L M'` of `c` lies in an `M'`-cube of `Yc`, then
every cube of the parameter cube of half-side `L` of `c` on the torus of cubes is in `Yc` (it
contains the site at its centre). -/
theorem mem_of_inParamCube_of_forall_cubeIndex_mem {ι : Type*} {T M' nc K L : ℕ} [NeZero T]
    [NeZero nc] (hT : M' * nc = T) (hM' : 0 < M') (hL : Odd L) {Yc : Finset (ι → ZMod nc)}
    {c : ι → ZMod K} (hc : ∀ x : ι → ZMod T, InParamCube (L * M') c x → cubeIndex M' nc x ∈ Yc)
    {y : ι → ZMod nc} (hy : InParamCube L c y) : y ∈ Yc := by
  have h := hc _ (inParamCube_cubeCorner_add_of_inParamCube hT hL hy)
  rwa [cubeIndex_cubeCorner_add hT hM' y] at h

end LatticeGauge

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

omit [DecidableEq κ] in
/-- **The columns of a nonzero entry lie in the copy of `Ỹ`** (QED3.tex 31a47c5 l.13116–13119,
"has columns in `Ỹ^{~(j+2L)}`", for the cover's photon fluctuation field, sharper): if the root
parameters `s'` vanish except on root cubes whose parameter cube lies in the `M'`-cubes of the copy
of `Ỹ` ("set the other parameters to zero", l.13115–13116), a nonzero entry `(l, Υ)` of
`𝒵(s, s')` has every site of `Υ` in a cube of that copy, at every row. -/
theorem cubeIndex_mem_image_of_weakenedFluctuation_ne_zero_of_vanishing (hL : Odd L)
    (hP₂ : M' * K₂' = P) (hM' : 0 < M') {nc : ℕ} [NeZero nc] (hnc : M' * nc = L * P) {k : ℕ}
    {b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)} {s : (ι → ZMod K₁') → ℂ}
    {s' : (ι → ZMod K₂') → ℂ} {Yt : Finset (ι → ℤ)}
    (hzero : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {l : LatticeLink (ι → ZMod (n * (L * P))) ι} {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (h : weakenedFluctuation n L M K₁' M' K₂' k b s s' l Υ ≠ 0) {x : ι → ZMod (L * P)}
    (hx : x ∈ sliceBasisSites L P Υ) :
    cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) :=
  cubeIndex_mem_of_weakenedFluctuation_ne_zero hL hP₂ hnc hM'
    (fun c hc _ hy ↦ mem_of_inParamCube_of_forall_cubeIndex_mem hnc hM' hL (hzero c hc) hy) h hx

/-- **prop:rgcov-supported-rows for the photon fluctuation field, with the print's column
hypotheses** (QED3.tex 31a47c5 l.13114–13121, proof l.13146–13161; odd `L`, `n ≠ 1`). WEAKER THAN
THE PRINT (first): the row's component stays a hypothesis — `Y₀` closed under linked minimiser
cubes active at `s₀` or `s₁`, `s₀ = s₁` on `Y₀`, the active corners of `σ₁ l` in `Y₀`; `Y` closed
under linked root cubes active at `s₀'` or `s₁'`, `s₀' = s₁'` on `Y`; the bridge `hbr` (the print
obtains these from the separation of the period copies, l.13150–13158, for a row with support in
`Ỹ^{~j}`, `j ≤ 5d`, l.13116); the photon fluctuation field only. THE PRINT'S HYPOTHESES IN PLACE
OF THE CHART: `Ỹ` (the binder `Yt`) a nonempty finite set of `M'`-cubes of `ℤ^ι`, admissible:
`M' (y_μ - y'_μ + 1) ≤ L N - 14 (2L+1) M'` for its cubes (`diam Ỹ ≤ ℓ₁ - 14 d M`, l.13060–13067,
at `ℓ₁ = L N`, `M = M'`); the single-copy root parameters `s₁'` vanish except on root cubes whose
parameter cube lies in the cubes of the copy of `Ỹ` (l.13115–13116). The cells, the admissible box
and the chart of `periodize_weakenedFluctuation_apply_eq_singleCopy` are derived from these. NOT
USED: `ℓ₁ > (31L+16)M` (l.13059) and `j ≤ 5d` (l.13116). CONCLUSION: for every column `Υ` whose
sites lie in cubes of the copy of `Ỹ` (every nonzero column of the covering row does,
`cubeIndex_mem_image_of_weakenedFluctuation_ne_zero_of_vanishing`), the projected row of
`𝒵(s₀, s₀')` at `(l, ρ Υ)` is the covering row `𝒵(s₁, s₁')(σ₁ l, Υ)`. GENERALISATION: any `s₀`,
`s₀'` and any section `σ₁`. -/
theorem periodize_weakenedFluctuation_apply_eq_singleCopy_of_admissible [Nonempty ι]
    (hn1 : n ≠ 1) (hL : Odd L) (hP₁ : M * K₁' = L * P) (hM : 0 < M) (hP₂ : M' * K₂' = P)
    (hM' : 0 < M') {nc : ℕ} [NeZero nc] (hnc : M' * nc = L * P) (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {s₀ s₁ : (ι → ZMod K₁') → ℂ}
    {s₀' s₁' : (ι → ZMod K₂') → ℂ} {Y₀ : Finset (ι → ZMod K₁')} {Y : Finset (ι → ZMod K₂')}
    (hY₀ : ∀ c ∈ Y₀, ∀ c', (paramLinkGraph ι (n * (L * P)) (n * M) K₁').Adj c c' →
      s₀ c' ≠ 0 ∨ s₁ c' ≠ 0 → c' ∈ Y₀) (hs₀ : ∀ c ∈ Y₀, s₀ c = s₁ c)
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * P) (L * M') K₂').Adj c c' →
      s₀' c' ≠ 0 ∨ s₁' c' ≠ 0 → c' ∈ Y) (hs : ∀ c ∈ Y, s₀' c = s₁' c)
    (hbr : ∀ c₀ ∈ Y₀, ∀ y : ι → ZMod (L * P),
      InParamCube (n * M) c₀ (torusBlockCenter n (L * P) y) → ∀ x : ι → ZMod (L * P),
        torusBlockIndex L P x = torusBlockIndex L P y → ∀ c, InParamCube (L * M') c x →
          s₀' c ≠ 0 ∨ s₁' c ≠ 0 → c ∈ Y)
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    (hl : ∀ c, linkCutoff n M c (σ₁ l) ≠ 0 → s₀ c ≠ 0 ∨ s₁ c ≠ 0 → c ∈ Y₀)
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    (hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (hΥ : ∀ x ∈ sliceBasisSites L P Υ,
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) :
    periodize σ₁ (sliceIndexReduce κ hL h) 1 (weakenedFluctuation n L M K₁' M' K₂' k b s₀ s₀') l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  have hYc : ∀ c, s₁' c ≠ 0 → ∀ y, InParamCube L c y →
      y ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := fun c hc _ hy ↦
    mem_of_inParamCube_of_forall_cubeIndex_mem hnc hM' hL (hzero c hc) hy
  have hdU : 0 < 2 * L + 1 := Nat.succ_pos _
  have hadm' := AbelianGauge.OddCover.isAdmissibleComparisonBox_inf'_sup' (ℓ := L * N)
    (dU := 2 * L + 1) (M' := M') hne fun y hy y' hy' μ ↦ by
      have := hadm y hy y' hy' μ
      push_cast
      linarith
  exact periodize_weakenedFluctuation_apply_eq_singleCopy hn1 hL hP₁ hM hP₂ hM' hnc h k b hY₀
    hs₀ hY hs hbr σ₁ l hl hYc hdU hM' hadm' (fun x hx ↦
      AbelianGauge.OddCover.mem_image_comparisonNeighborhood_of_cubeIndex_mem hnc hM' hne
        (Finset.mem_image.1 hx)) hΥ

/-- **prop:rgcov-supported-rows for the photon fluctuation field at the pullback parameters, with
the print's column hypotheses** (QED3.tex 31a47c5 l.13114–13121, proof l.13146–13161; the projected
kernel eq:rgcov-signed-image-kernel l.12963–12967 at `χ = 1`, with l.12946; odd `n ≠ 1`). WEAKER
THAN THE PRINT (first): the row's component stays a hypothesis, as in
`periodize_weakenedFluctuation_apply_eq_singleCopy_of_admissible` at `s₀ = p^* s`, `s₀' = p^* s'`
(`Y₀`, `Y`, the bridge; l.13150–13158); the photon fluctuation field only. THE PRINT'S HYPOTHESES
IN PLACE OF THE CHART: `Ỹ` (the binder `Yt`) nonempty and admissible,
`M' (y_μ - y'_μ + 1) ≤ L N - 14 (2L+1) M'`
(l.13060–13067), and `s₁'` vanishing off the root cubes whose parameter cube lies in the copy of
`Ỹ` (l.13115–13116). NOT USED: `ℓ₁ > (31L+16)M` (l.13059) and `j ≤ 5d` (l.13116). CONCLUSION: for
every column `Υ` with its sites in cubes of the copy of `Ỹ`, the entry `(l, ρ Υ)` of the projected
composite `H̃(s) (C E)_N C̃(s')` is the covering row `𝒵(s₁, s₁')(σ₁ l, Υ)`. STRONGER: every
`K₁ ∣ K₁'`, `K₂ ∣ K₂'`; any sections `σ₁`, `σ₂`. -/
theorem periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_admissible [Nonempty ι]
    (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n) (hM : Odd M)
    (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L)
    (hM' : Odd M') (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') {nc : ℕ} [NeZero nc]
    (hnc : M' * nc = L * P) (h : N ∣ P) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K₁) → ℂ) (s' : (ι → ZMod K₂) → ℂ) {s₁ : (ι → ZMod K₁') → ℂ}
    {s₁' : (ι → ZMod K₂') → ℂ} {Y₀ : Finset (ι → ZMod K₁')} {Y : Finset (ι → ZMod K₂')}
    (hY₀ : ∀ c ∈ Y₀, ∀ c', (paramLinkGraph ι (n * (L * P)) (n * M) K₁').Adj c c' →
      s (torusReduce ι hK₁ c') ≠ 0 ∨ s₁ c' ≠ 0 → c' ∈ Y₀)
    (hs₀ : ∀ c ∈ Y₀, s (torusReduce ι hK₁ c) = s₁ c)
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * P) (L * M') K₂').Adj c c' →
      s' (torusReduce ι hK₂ c') ≠ 0 ∨ s₁' c' ≠ 0 → c' ∈ Y)
    (hs : ∀ c ∈ Y, s' (torusReduce ι hK₂ c) = s₁' c)
    (hbr : ∀ c₀ ∈ Y₀, ∀ y : ι → ZMod (L * P),
      InParamCube (n * M) c₀ (torusBlockCenter n (L * P) y) → ∀ x : ι → ZMod (L * P),
        torusBlockIndex L P x = torusBlockIndex L P y → ∀ c, InParamCube (L * M') c x →
          s' (torusReduce ι hK₂ c) ≠ 0 ∨ s₁' c ≠ 0 → c ∈ Y)
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    (hl : ∀ c, linkCutoff n M c (σ₁ l) ≠ 0 → s (torusReduce ι hK₁ c) ≠ 0 ∨ s₁ c ≠ 0 → c ∈ Y₀)
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    (hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (hΥ : ∀ x ∈ sliceBasisSites L P Υ,
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) :
    (periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  rw [← periodize_weakenedFluctuation_comp_torusReduce hn1 hN₁ hP₁ hn hM hK₁' hK₁ hN₂ hP₂ hL hM'
    hK₂' hK₂ h k b s s' σ₁ hσ₁ σ₂ hσ₂]
  exact periodize_weakenedFluctuation_apply_eq_singleCopy_of_admissible hn1 hL hP₁ hM.pos hP₂
    hM'.pos hnc h k b (s₀ := fun x ↦ s (torusReduce ι hK₁ x))
    (s₀' := fun x ↦ s' (torusReduce ι hK₂ x)) hY₀ hs₀ hY hs hbr σ₁ l hl hne hadm hzero hΥ

/-- **Witness: the supported rows apply at a datum with the print's column hypotheses** (QED3.tex
31a47c5 l.13114–13121, l.13060–13067). It does NOT show (first): that the row is nonzero (an entry
of `𝒵` is a sum of products of the line minimiser, the coordinate map and the inverse square root
of the slice Laplacian; no nonzero entry is decided here); the print's parameters on the row side
(here `s₀ = s₁ = 1` and `s₀' = s₁'`: the pullback is not the periodic one, the copies of `Ỹ` are
not separated, `Y₀` and `Y` are all cubes); that `κ` is nonempty (`κ` indexes a basis of
`ker τ_0`, `finrank_blockAxialKernel`). It SHOWS, at every size with `15 (2L+1) M' ≤ L N` (implied
by the print's `ℓ₁ > (31L+16)M` at `ℓ₁ = L N`, `M = M'`): the cell box
`Ỹ = [⌊L/2⌋ - L, ⌊L/2⌋ + L]^ι` of `ℤ^ι` (the cells of the parameter cube of the root cube `0`) is
nonempty and admissible; the print's recipe `s'` (the common value `1` on the root cubes whose
parameter cube lies in the cubes of the copy of `Ỹ`, `0` elsewhere) satisfies the vanishing
hypothesis and is `1` at the root cube `0`; every site of the block column `inl (0, i)` lies in a
cube of that copy; and `periodize_weakenedFluctuation_apply_eq_singleCopy_of_admissible` applies to
that column. -/
theorem exists_singleCopy_of_admissible_witness [Nonempty ι] (hn1 : n ≠ 1) (hL : Odd L)
    (hP₁ : M * K₁' = L * P) (hM : 0 < M) (hP₂ : M' * K₂' = P) (hM' : 0 < M') {nc : ℕ}
    [NeZero nc] (hnc : M' * nc = L * P) (h : N ∣ P) (hsize : 15 * (2 * L + 1) * M' ≤ L * N)
    (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (l : LatticeLink (ι → ZMod (n * (L * N))) ι) (i : κ) :
    ∃ (Yt : Finset (ι → ℤ)) (s' : (ι → ZMod K₂') → ℂ), Yt.Nonempty ∧
      (∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
        (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M') ∧
      (∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) ∧
      s' 0 = 1 ∧
      (∀ x ∈ sliceBasisSites L P (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) ∧
      periodize σ₁ (sliceIndexReduce κ hL h) 1 (weakenedFluctuation n L M K₁' M' K₂' k b 1 s') l
          (sliceIndexReduce κ hL h (Sum.inl (0, i))) =
        weakenedFluctuation n L M K₁' M' K₂' k b 1 s' (σ₁ l) (Sum.inl (0, i)) := by
  classical
  obtain ⟨Yt, hYt⟩ : ∃ Yt : Finset (ι → ℤ), Yt = Fintype.piFinset fun _ ↦
      Finset.Icc (((L / 2 : ℕ) : ℤ) - L) (((L / 2 : ℕ) : ℤ) + L) := ⟨_, rfl⟩
  have hmem : ∀ z : ι → ℤ, z ∈ Yt ↔
      ∀ μ, ((L / 2 : ℕ) : ℤ) - L ≤ z μ ∧ z μ ≤ ((L / 2 : ℕ) : ℤ) + L := fun z ↦ by
    rw [hYt, Fintype.mem_piFinset]
    exact forall_congr' fun μ ↦ Finset.mem_Icc
  obtain ⟨s', hs'⟩ : ∃ s' : (ι → ZMod K₂') → ℂ, s' = fun c ↦
      if ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) then 1 else 0 :=
    ⟨_, rfl⟩
  have hne : Yt.Nonempty :=
    ⟨fun _ ↦ ((L / 2 : ℕ) : ℤ), (hmem _).2 fun _ ↦ ⟨by omega, by omega⟩⟩
  have hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M' := by
    intro y hy y' hy' μ
    have h1 := (hmem y).1 hy μ
    have h2 := (hmem y').1 hy' μ
    have hs : (15 * (2 * L + 1) * M' : ℤ) ≤ L * N := by exact_mod_cast hsize
    have h3 := mul_le_mul_of_nonneg_left (show y μ - y' μ + 1 ≤ 2 * L + 1 by omega)
      (show (0 : ℤ) ≤ M' by positivity)
    linarith
  have hzero : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro c hc
    simp only [hs'] at hc
    split_ifs at hc with hcond
    · exact hcond
    · exact absurd rfl hc
  have h0 : s' 0 = 1 := by
    simp only [hs']
    split_ifs with hcond
    · rfl
    · refine absurd (fun x hx ↦ ?_) hcond
      have hy := inParamCube_cubeIndex hnc hM' hL hx
      refine Finset.mem_image.2 ⟨fun μ ↦ ((L / 2 : ℕ) : ℤ) +
        (cubeIndex M' nc x μ - ((L / 2 : ℕ) : ZMod nc)).valMinAbs, (hmem _).2 fun μ ↦ ?_, ?_⟩
      · have hμ := hy μ
        have hc0 : cubeCorner L nc ((0 : ι → ZMod K₂') μ) = 0 := by simp [cubeCorner]
        rw [hc0, zero_add, circleDist] at hμ
        have ht : |(cubeIndex M' nc x μ - ((L / 2 : ℕ) : ZMod nc)).valMinAbs| ≤ L := by
          rw [← Int.natCast_natAbs]
          exact_mod_cast hμ
        obtain ⟨ht1, ht2⟩ := abs_le.1 ht
        try dsimp only
        constructor <;> linarith
      · funext μ
        simp only [AbelianGauge.OddCover.latticeProj]
        rw [Int.cast_add, Int.cast_natCast, ZMod.coe_valMinAbs]
        ring
  have hcol : ∀ x ∈ sliceBasisSites L P
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro x hx
    simp only [sliceBasisSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_image.2 ⟨fun μ ↦ (((x μ).val / M' : ℕ) : ℤ), (hmem _).2 fun μ ↦ ?_, ?_⟩
    · have hb : (((x μ).val / L : ℕ) : ZMod P) = 0 := congrFun hx μ
      rw [ZMod.natCast_eq_zero_iff] at hb
      have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
      have hlt : (x μ).val / L < P :=
        (Nat.div_lt_iff_lt_mul hLpos).2 ((ZMod.val_lt (x μ)).trans_eq (mul_comm L P))
      have h0 : (x μ).val / L = 0 := Nat.eq_zero_of_dvd_of_lt hb hlt
      have hdm := Nat.div_add_mod (x μ).val L
      rw [h0, mul_zero, zero_add] at hdm
      have hmod := Nat.mod_lt (x μ).val hLpos
      have hd : (x μ).val / M' ≤ (x μ).val := Nat.div_le_self _ _
      try dsimp only
      generalize (x μ).val / M' = q at hd ⊢
      constructor <;> omega
    · funext μ
      simp only [AbelianGauge.OddCover.latticeProj, cubeIndex, Int.cast_natCast]
  refine ⟨Yt, s', hne, hadm, hzero, h0, hcol, ?_⟩
  exact periodize_weakenedFluctuation_apply_eq_singleCopy_of_admissible hn1 hL hP₁ hM hP₂ hM' hnc
    h k b (s₀ := 1) (s₁ := 1) (s₀' := s') (s₁' := s') (Y₀ := Finset.univ) (Y := Finset.univ)
    (fun _ _ c' _ _ ↦ Finset.mem_univ c') (fun _ _ ↦ rfl) (fun _ _ c' _ _ ↦ Finset.mem_univ c')
    (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ c _ _ ↦ Finset.mem_univ c) σ₁ l
    (fun c _ _ ↦ Finset.mem_univ c) hne hadm hzero hcol

end LatticeGauge.Abelian
