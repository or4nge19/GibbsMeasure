/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverComponent

/-!
# The column range of the supported photon rows

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13121): "a row of one of these kernels with
support in `Ỹ^{~j}` has columns in `Ỹ^{~(j+2L)}` … At corresponding connections it is the same
covering row", and in its proof (l.13158–13161) "any surviving column image must belong to the
same copy; separation leaves only the original column, with sign one". For the photon fluctuation
field at the pullback parameters:

* `periodize_weakenedLineMinimizer_mul_apply_eq_zero_of_rowSupport`: the projected row vanishes at
  every base column that is not the reduction of a column with its sites in the cubes of the copy
  of `Ỹ`;
* `exists_sliceIndexReduce_eq_of_periodize_weakenedLineMinimizer_mul_apply_ne_zero`: every
  nonzero column of the projected row is the reduction of such a column, and there the projected
  row is the covering row at the single-copy parameters.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

/-- **The projected photon row vanishes at the base columns that are not images of columns of the
copy of `Ỹ`** (QED3.tex 31a47c5 l.13116–13119, proof l.13158–13161; odd `n ≠ 1`). WHAT OF THE PRINT
IT IS (first): the photon rows only (the fermion rows and the polymer rows `M_k(X̃, ·)`,
`S_{k,y}(X̃, ·)` of l.13121–13124 are not stated). Label RV145-q: It states the column range and the
row identity for the composite `𝒵(s, s') = H^{ph}(s) C C^{1/2}(s')` (l.11271–11272), not for a row
of one of the two families `H_k^{ph}(s)`, `C_k^{1/2}(s)` (l.6052–6061), which is what 'a row of one
of these kernels' (l.13117; the families of l.12896–12897) says. With
`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport` it gives the projected row
at every base column. The column set is SMALLER than the print's `Ỹ^{~(j+2L)}`: the reductions of
the columns `Υ` whose sites lie in the cubes of the copy of `Ỹ`. Not witnessed separately. The
hypotheses are those of `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport` (the
print's, with `M = M'` and the sections `σ₁`, `σ₂`; `n ≠ 1` the one restriction). PROOF: the
projected composite is the projection of the cover field at the pullback parameters
(`periodize_weakenedFluctuation_comp_torusReduce`); its lifted row is the covering row at the
single-copy parameters at every column (`weakenedFluctuation_apply_congr_of_params`, with the row's
component derived by the separation of the period copies, l.13146–13158), whose nonzero columns lie
in the copy (`cubeIndex_mem_image_of_weakenedFluctuation_ne_zero_of_vanishing`). -/
theorem periodize_weakenedLineMinimizer_mul_apply_eq_zero_of_rowSupport [Nonempty ι]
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
    {Υ₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (hΥ₀ : ∀ Υ, sliceIndexReduce κ hL h Υ = Υ₀ → ¬ ∀ x ∈ sliceBasisSites L P Υ,
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) :
    (Matrix.periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        Matrix.periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        Υ₀ = 0 := by
  classical
  have hMd : M ≤ (2 * L + 1) * M' := by
    rw [← hMM']
    exact le_mul_of_one_le_left (Nat.zero_le M) (by omega)
  have hcong : ∀ Υ, weakenedFluctuation n L M K₁' M' K₂' k b (fun x ↦ s (torusReduce ι hK₁ x))
      (fun x ↦ s' (torusReduce ι hK₂ x)) (σ₁ l) Υ =
        weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ :=
    weakenedFluctuation_apply_congr_of_params hL hP₁ hM.pos hP₂ hM'.pos hn1 k b
      (Y₀ := univ.filter fun c ↦ ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
        cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
      (Y := univ.filter fun c ↦ ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
      (fun c hc c' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        forall_fine_cubeIndex_mem_of_paramLinkGraph_adj h hK₁ hN₁ hnc hnb hM'.pos hMd hne hadm
          hzeroM₀ hzeroM (Finset.mem_filter.1 hc).2 hadj hact⟩)
      (fun c hc ↦ hsM c (Finset.mem_filter.1 hc).2)
      (fun c hc c' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        forall_cubeIndex_mem_of_paramLinkGraph_adj h hK₂ hN₂ hnc hnb hM'.pos hne hadm hzero₀
          hzero (Finset.mem_filter.1 hc).2 hadj hact⟩)
      (fun c hc ↦ hs c (Finset.mem_filter.1 hc).2)
      (fun c₀ hc₀ y hy x hx c hcx hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        forall_cubeIndex_mem_of_inParamCube_torusBlockCenter h hK₂ hN₂ hnc hnb hM'.pos hne hadm
          hzero₀ hzero ((Finset.mem_filter.1 hc₀).2 _ hy) hx hcx hact⟩)
      (σ₁ l)
      (fun c hc hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
        forall_fine_cubeIndex_mem_of_linkCutoff_ne_zero h hK₁ hN₁ hnc hnb hM.pos hM'.pos hMd
          (by omega) hne hadm hzeroM₀ hzeroM hrow hc hact⟩)
  rw [← periodize_weakenedFluctuation_comp_torusReduce hn1 hN₁ hP₁ hn hM hK₁' hK₁ hN₂ hP₂ hL hM'
    hK₂' hK₂ h k b s s' σ₁ hσ₁ σ₂ hσ₂, Matrix.periodize_apply]
  refine Finset.sum_eq_zero fun Υ hΥ ↦ ?_
  rw [Pi.one_apply, one_mul, hcong Υ]
  by_contra hne0
  exact hΥ₀ Υ (Finset.mem_filter.1 hΥ).2 fun x hx ↦
    cubeIndex_mem_image_of_weakenedFluctuation_ne_zero_of_vanishing hL hP₂ hM'.pos hnc hzero
      hne0 hx

/-- **prop:rgcov-supported-rows, the photon rows: the column range and the covering row** (QED3.tex
31a47c5 l.13114–13121, proof l.13127–13161; odd `n ≠ 1`). WHAT OF THE PRINT IT IS (first): the
photon rows only; NOT STATED: the fermion rows and the polymer rows `M_k(X̃, ·)`, `S_{k,y}(X̃, ·)`
(l.13121–13124); the photon field does not depend on the connections, so the connection clause
(l.13119–13120) is empty. Label RV145-q: It states the column range and the row identity for the
composite `𝒵(s, s') = H^{ph}(s) C C^{1/2}(s')` (l.11271–11272), not for a row of one of the two
families `H_k^{ph}(s)`, `C_k^{1/2}(s)` (l.6052–6061), which is what 'a row of one of these kernels'
(l.13117; the families of l.12896–12897) says. The column set does not depend on `j` and is
contained in the print's `Ỹ^{~(j+2L)}`: a nonzero column `Υ₀` of the projected row
`(H̃(s) (C E)_N C̃(s'))(l, ·)` is the reduction `ρ Υ` of a column `Υ` whose sites lie in the cubes
of the copy of `Ỹ` (the column range, l.13116–13119, in a set SMALLER than the print's
`Ỹ^{~(j+2L)}`), and there the projected row is the covering row `𝒵(s₁, s₁')(σ₁ l, Υ)` (l.13120). The
hypotheses are those of `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport`. -/
theorem exists_sliceIndexReduce_eq_of_periodize_weakenedLineMinimizer_mul_apply_ne_zero
    [Nonempty ι] (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n)
    (hM : Odd M) (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P)
    (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') (hMM' : M = M') {nc nb : ℕ}
    [NeZero nc] [NeZero nb] (hnc : M' * nc = L * P) (hnb : M' * nb = L * N) (h : N ∣ P) (k : ℕ)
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
    {Υ₀ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (h0 : (Matrix.periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        Matrix.periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        Υ₀ ≠ 0) :
    ∃ Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P, sliceIndexReduce κ hL h Υ = Υ₀ ∧
      (∀ x ∈ sliceBasisSites L P Υ,
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) ∧
      (Matrix.periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        Matrix.periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        Υ₀ = weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  by_cases hex : ∃ Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P, sliceIndexReduce κ hL h Υ = Υ₀ ∧
      ∀ x ∈ sliceBasisSites L P Υ,
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)
  · obtain ⟨Υ, hρ, hΥ⟩ := hex
    refine ⟨Υ, hρ, hΥ, ?_⟩
    rw [← hρ]
    exact periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport hn1 hN₁ hP₁ hn hM
      hK₁' hK₁ hN₂ hP₂ hL hM' hK₂' hK₂ hMM' hnc hnb h k b s s' hne hadm hzeroM₀ hzeroM hsM hzero₀
      hzero hs σ₁ hσ₁ σ₂ hσ₂ l hj hrow hΥ
  · exact absurd (periodize_weakenedLineMinimizer_mul_apply_eq_zero_of_rowSupport hn1 hN₁ hP₁ hn
      hM hK₁' hK₁ hN₂ hP₂ hL hM' hK₂' hK₂ hMM' hnc hnb h k b s s' hne hadm hzeroM₀ hzeroM hsM
      hzero₀ hzero hs σ₁ hσ₁ σ₂ hσ₂ l hj hrow fun Υ hρ hΥ ↦ hex ⟨Υ, hρ, hΥ⟩) h0

end LatticeGauge.Abelian
