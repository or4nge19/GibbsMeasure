/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverLift
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedRows
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceIndexInjective

/-!
# The supported rows of the projected photon fluctuation field

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13125): "Give parameter cubes in an
admissible `Ỹ` common values and set the other parameters to zero on each torus. … a row of one
of these kernels with support in `Ỹ^{~j}` has columns in `Ỹ^{~(j+2L)}` … At corresponding
connections it is the same covering row." Its proof (l.13146–13161) compares the projected row
(eq:rgcov-signed-image-kernel, l.12963–12967, `χ = 1` for the photon field) at the global
pullback parameters with the row of the cover at the single-copy parameters: the two parameter
families agree in the row's component, "so their top rows coincide", and "separation leaves only
the original column, with sign one". For the weakened fluctuation field `𝒵(s, s')` at an odd row
side `n ≠ 1`:

* `OddCover.torusReduce_latticeProj`: the reduction of the tori after the reduction of the
  covering lattice is the reduction of the covering lattice;
* `OddCover.injOn_torusReduce_of_subset_image_latticeProj`: the reduction `(ℤ/L P)^ι → (ℤ/L N)^ι`
  is injective on the sites lifted into an admissible comparison neighbourhood of the side `L N`
  (eq:rgcov-lift-separation, l.13080–13084);
* `periodize_weakenedFluctuation_apply_eq_singleCopy`: the projected row is the covering row at
  the single-copy parameters, with the three premises of
  `periodize_weakenedFluctuation_apply_eq_of_supported` discharged — the row congruence by
  `weakenedFluctuation_apply_congr_of_params`, the columns by
  `cubeIndex_mem_of_weakenedFluctuation_ne_zero`, the injectivity on the columns by the chart;
* `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy`: the same at the pullback parameters
  `p^* s`, `p^* s'`, for the projected composite `H̃(s) (C E)_N C̃(s')`.

What stays a hypothesis is the geometry of the lift: the components of the row in the parameter
cubes, the cells of the active root cubes, and the chart; the printed size conditions
(l.13059, l.13065–13067, l.13116) from which the print obtains the chart are not used. The fermion
rows, the polymer rows and the side `n = 1` are not stated here.
-/

@[expose] public section

open Finset Function Matrix

namespace AbelianGauge.OddCover

variable {ι : Type*}

/-- **The reduction of the tori after the reduction of the covering lattice** is the reduction of
the covering lattice: `(u mod n) mod m = u mod m` for `m ∣ n`. -/
theorem torusReduce_latticeProj {m n : ℕ} (h : m ∣ n) (u : ι → ℤ) :
    LatticeGauge.Abelian.torusReduce ι h (latticeProj n u) = latticeProj m u := by
  funext μ
  simp only [LatticeGauge.Abelian.torusReduce_apply, latticeProj, map_intCast]

/-- **The reduction of the tori is injective on the lifted sites of a comparison neighbourhood**
(QED3.tex 31a47c5 eq:rgcov-lift-separation l.13080–13084, "Thus projection is injective"): if
the box `[a, e)` is admissible at the side `L N` (`IsAdmissibleComparisonBox`, l.13063–13067),
the reduction `(ℤ/L P)^ι → (ℤ/L N)^ι` is injective on every set of sites of `(ℤ/L P)^ι` that are
reductions of points of `N(X̃)`. -/
theorem injOn_torusReduce_of_subset_image_latticeProj {L N P : ℕ} (h : N ∣ P) {dU Mc : ℕ}
    (hdU : 0 < dU) (hMc : 0 < Mc) {a e : ι → ℤ}
    (hadm : IsAdmissibleComparisonBox (L * N) dU Mc a e) {T : Set (ι → ZMod (L * P))}
    (hT : T ⊆ latticeProj (L * P) '' comparisonNeighborhood a e dU Mc) :
    Set.InjOn (LatticeGauge.Abelian.torusReduce ι (mul_dvd_mul_left L h)) T := by
  intro x hx y hy hxy
  obtain ⟨u, hu, rfl⟩ := hT hx
  obtain ⟨v, hv, rfl⟩ := hT hy
  rw [torusReduce_latticeProj, torusReduce_latticeProj] at hxy
  rw [intCast_injOn_comparisonNeighborhood hdU hMc hadm hu hv hxy]

end AbelianGauge.OddCover

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

/-- **prop:rgcov-supported-rows for the photon fluctuation field** (QED3.tex 31a47c5
l.13114–13121, proof l.13146–13161; odd row side `n ≠ 1`). HYPOTHESES THAT STAY, the geometry of
the lift (first): the row's component in the parameter cubes — `Y₀` closed under linked
minimiser cubes active at `s₀` or `s₁`, `s₀ = s₁` on `Y₀`, the active corners of the lifted row
`σ₁ l` in `Y₀`; `Y` closed under linked root cubes active at `s₀'` or `s₁'`, `s₀' = s₁'` on `Y`,
and the bridge `hbr` ("the global pullback parameters and the single-copy parameters agree in
this component", l.13155–13158; the component restriction l.11620–11633); the cells `Yc` of the
active root cubes at `s₁'` ("has columns in `Ỹ^{~(j+2L)}`", l.13117–13119); the chart — a box
admissible at the side `L N` (l.13063–13067) whose neighbourhood lifts every site with its
`M'`-cube in `Yc` ("its one-layer enlargement lies in `N(Ỹ)`", l.13149; separation
l.13080–13084). NOT USED: the printed size conditions `ℓ₁ > (31L+16)M` (l.13059), `j ≤ 5d`
(l.13116) and the admissibility of `Ỹ` (l.13065–13067), from which the print obtains the chart.
CONCLUSION: for every column `Υ` of the cover whose sites have their `M'`-cubes in `Yc`, the
projected row (eq:rgcov-signed-image-kernel, `χ = 1`) of `𝒵(s₀, s₀')` at `(l, ρ Υ)` is the
covering row `𝒵(s₁, s₁')(σ₁ l, Υ)`, `ρ` the reduction of the fluctuation indices. WEAKER THAN THE
PRINT: the photon fluctuation field only, at `n ≠ 1`; the columns are those of the cells `Yc`.
GENERALISATION: any `s₀`, `s₀'` (the print's are `p^* s`, `p^* s'`) and any section `σ₁`. The
photon kernels do not depend on the connections. -/
theorem periodize_weakenedFluctuation_apply_eq_singleCopy [Nonempty ι] (hn1 : n ≠ 1)
    (hL : Odd L) (hP₁ : M * K₁' = L * P) (hM : 0 < M) (hP₂ : M' * K₂' = P) (hM' : 0 < M')
    {nc : ℕ} [NeZero nc] (hnc : M' * nc = L * P) (h : N ∣ P) (k : ℕ)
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
    {Yc : Finset (ι → ZMod nc)} (hYc : ∀ c, s₁' c ≠ 0 → ∀ y, InParamCube L c y → y ∈ Yc)
    {dU Mc : ℕ} (hdU : 0 < dU) (hMc : 0 < Mc) {a e : ι → ℤ}
    (hadm : AbelianGauge.IsAdmissibleComparisonBox (L * N) dU Mc a e)
    (hchart : ∀ x : ι → ZMod (L * P), cubeIndex M' nc x ∈ Yc → x ∈
      AbelianGauge.OddCover.latticeProj (L * P) '' AbelianGauge.comparisonNeighborhood a e dU Mc)
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (hΥ : ∀ x ∈ sliceBasisSites L P Υ, cubeIndex M' nc x ∈ Yc) :
    periodize σ₁ (sliceIndexReduce κ hL h) 1 (weakenedFluctuation n L M K₁' M' K₂' k b s₀ s₀') l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  have hinj : Set.InjOn (torusReduce ι (mul_dvd_mul_left L h))
      {x : ι → ZMod (L * P) | cubeIndex M' nc x ∈ Yc} :=
    AbelianGauge.OddCover.injOn_torusReduce_of_subset_image_latticeProj h hdU hMc hadm
      fun x hx ↦ hchart x hx
  refine periodize_weakenedFluctuation_apply_eq_of_supported hL h k b σ₁ l
    (S := {Υ' | ∀ x ∈ sliceBasisSites L P Υ', cubeIndex M' nc x ∈ Yc})
    (weakenedFluctuation_apply_congr_of_params hL hP₁ hM hP₂ hM' hn1 k b hY₀ hs₀ hY hs hbr
      (σ₁ l) hl) (fun Υ' hne ↦ ?_) ((injOn_sliceIndexReduce_of_injOn hL h hinj).mono ?_) hΥ
  · rw [Set.mem_ofPred_eq]
    exact fun x hx ↦ cubeIndex_mem_of_weakenedFluctuation_ne_zero hL hP₂ hnc hM' hYc hne hx
  · intro Υ' hΥ'
    rw [Set.mem_ofPred_eq] at hΥ' ⊢
    exact fun x hx ↦ hΥ' x (sliceBasisPoints_subset_sliceBasisSites Υ' hx)

/-- **prop:rgcov-supported-rows for the photon fluctuation field at the pullback parameters**
(QED3.tex 31a47c5 l.13114–13121, proof l.13146–13161; the projected kernel
eq:rgcov-signed-image-kernel l.12963–12967 at `χ = 1`, with l.12946; odd `n ≠ 1`). HYPOTHESES
THAT STAY (first): those of `periodize_weakenedFluctuation_apply_eq_singleCopy` at
`s₀ = p^* s`, `s₀' = p^* s'` — the row's component `Y₀`, `Y` with the bridge, on which the
pullback and the single-copy parameters `s₁`, `s₁'` agree (l.13155–13158); the cells `Yc` of the
active single-copy root cubes (l.13117–13119); the chart at an admissible box of the side `L N`
(l.13063–13067, l.13080–13084, l.13149); the printed size conditions (l.13059, l.13065–13067,
l.13116) are not used. CONCLUSION: for every column `Υ` with its sites in `Yc`, the entry
`(l, ρ Υ)` of the projected composite `H̃(s) (C E)_N C̃(s')` (the projected kernel of
`𝒵(p^* s, p^* s')`) is the covering row `𝒵(s₁, s₁')(σ₁ l, Υ)`. WEAKER THAN THE PRINT: the photon
fluctuation field only, at `n ≠ 1`; the columns are those of the cells `Yc`. STRONGER: every
`K₁ ∣ K₁'`, `K₂ ∣ K₂'`; any sections `σ₁`, `σ₂`. -/
theorem periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy [Nonempty ι] (hn1 : n ≠ 1)
    (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n) (hM : Odd M) (hK₁' : Odd K₁')
    (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M')
    (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') {nc : ℕ} [NeZero nc] (hnc : M' * nc = L * P) (h : N ∣ P)
    (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K₁) → ℂ)
    (s' : (ι → ZMod K₂) → ℂ) {s₁ : (ι → ZMod K₁') → ℂ} {s₁' : (ι → ZMod K₂') → ℂ}
    {Y₀ : Finset (ι → ZMod K₁')} {Y : Finset (ι → ZMod K₂')}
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
    {Yc : Finset (ι → ZMod nc)} (hYc : ∀ c, s₁' c ≠ 0 → ∀ y, InParamCube L c y → y ∈ Yc)
    {dU Mc : ℕ} (hdU : 0 < dU) (hMc : 0 < Mc) {a e : ι → ℤ}
    (hadm : AbelianGauge.IsAdmissibleComparisonBox (L * N) dU Mc a e)
    (hchart : ∀ x : ι → ZMod (L * P), cubeIndex M' nc x ∈ Yc → x ∈
      AbelianGauge.OddCover.latticeProj (L * P) '' AbelianGauge.comparisonNeighborhood a e dU Mc)
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (hΥ : ∀ x ∈ sliceBasisSites L P Υ, cubeIndex M' nc x ∈ Yc) :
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
  exact periodize_weakenedFluctuation_apply_eq_singleCopy hn1 hL hP₁ hM.pos hP₂ hM'.pos hnc h k b
    (s₀ := fun x ↦ s (torusReduce ι hK₁ x)) (s₀' := fun x ↦ s' (torusReduce ι hK₂ x)) hY₀ hs₀ hY
    hs hbr σ₁ l hl hYc hdU hMc hadm hchart hΥ

end LatticeGauge.Abelian
