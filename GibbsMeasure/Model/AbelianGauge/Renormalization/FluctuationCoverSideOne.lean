/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverAdmissible
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedSideOneRows

/-!
# The supported photon rows at side one

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13125) at level zero: "At `k = 0` use the
diagonal families" (l.12919–12921) and, in the proof, "At zero … the same argument uses the full
chamber covariance and resolvent, without an `M_0` family" (l.13172–13174). At side `n = 1` the
weakened fluctuation field is `H_0(s) T (C E) C^{1/2}(s')` with the diagonal family `H_0`
(`weakenedFluctuation_one_side`): its row reads only the parameter cubes containing its link.

* `periodize_weakenedFluctuation_one_apply_eq_singleCopy_of_admissible`: the projected row of the
  side-one field is the covering row, with the print's column hypotheses (an admissible union of
  cubes `Ỹ` and root parameters vanishing off its copy) in place of the chart; the row congruence
  is `weakenedFluctuation_one_apply_congr_of_params`;
* `periodize_weakenedDiagonal_mul_apply_eq_singleCopy_of_admissible`: the same for the projected
  composite `H̃_0(s) (C E)_N C̃(s')` at the pullback parameters.

The root component (the root cubes and the bridge from the blocks of the ends of the lifted link)
stays a hypothesis.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero K₁'] [NeZero K₂']

/-- **prop:rgcov-supported-rows at side one for the photon fluctuation field, with the print's
column hypotheses** (QED3.tex 31a47c5 l.13114–13121, proof l.13146–13161, at level zero
l.12919–12921 and l.13172–13174). WEAKER THAN THE PRINT (first): the root component stays a
hypothesis — `Y` closed under linked root cubes active at `s₀'` or `s₁'`, `s₀' = s₁'` on `Y`, and
the bridge `hbr`: every active root cube through a site of the `L`-block of an end of the
relabelled lifted link lies in `Y` (the print obtains these from the separation of the period
copies, l.13150–13158); the photon fluctuation field only. At side one the minimiser side reads
only the parameter cubes containing the lifted link `σ₁ l`, on which `s₀ = s₁` (`hl`). THE PRINT'S
HYPOTHESES IN PLACE OF THE CHART: `Ỹ` (the binder `Yt`) a nonempty finite set of `M'`-cubes of
`ℤ^ι` with `M' (y_μ - y'_μ + 1) ≤ L N - 14 (2L+1) M'` (l.13060–13067), and `s₁'` vanishing except
on root cubes whose parameter cube lies in the cubes of the copy of `Ỹ` (l.13115–13116). NOT
USED: `ℓ₁ > (31L+16)M` (l.13059) and `j ≤ 5d` (l.13116). CONCLUSION: for every column `Υ` whose
sites lie in cubes of the copy of `Ỹ`, the projected row of `𝒵(s₀, s₀')` at `(l, ρ Υ)` is the
covering row `𝒵(s₁, s₁')(σ₁ l, Υ)`. GENERALISATION: any `s₀`, `s₀'` and any section `σ₁`. -/
theorem periodize_weakenedFluctuation_one_apply_eq_singleCopy_of_admissible [Nonempty ι]
    (hL : Odd L) (hP₂ : M' * K₂' = P) (hM' : 0 < M') {nc : ℕ} [NeZero nc]
    (hnc : M' * nc = L * P) (h : N ∣ P) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {s₀ s₁ : (ι → ZMod K₁') → ℂ} {s₀' s₁' : (ι → ZMod K₂') → ℂ} {Y : Finset (ι → ZMod K₂')}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * P) (L * M') K₂').Adj c c' →
      s₀' c' ≠ 0 ∨ s₁' c' ≠ 0 → c' ∈ Y) (hs : ∀ c ∈ Y, s₀' c = s₁' c)
    (σ₁ : LatticeLink (ι → ZMod (1 * (L * N))) ι → LatticeLink (ι → ZMod (1 * (L * P))) ι)
    (l : LatticeLink (ι → ZMod (1 * (L * N))) ι)
    (hl : ∀ c ∈ linkParams (1 * M) K₁' (σ₁ l), s₀ c = s₁ c)
    (hbr : ∀ x : ι → ZMod (L * P),
      (torusBlockIndex L P x = torusBlockIndex L P
          (fun σ ↦ ZMod.ringEquivCongr (one_mul (L * P)) ((σ₁ l).site σ)) ∨
        torusBlockIndex L P x = torusBlockIndex L P
          ((fun σ ↦ ZMod.ringEquivCongr (one_mul (L * P)) ((σ₁ l).site σ)) +
            Pi.single (σ₁ l).dir 1)) →
      ∀ c, InParamCube (L * M') c x → s₀' c ≠ 0 ∨ s₁' c ≠ 0 → c ∈ Y)
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    (hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (hΥ : ∀ x ∈ sliceBasisSites L P Υ,
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) :
    periodize σ₁ (sliceIndexReduce κ hL h) 1 (weakenedFluctuation 1 L M K₁' M' K₂' k b s₀ s₀') l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation 1 L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  have hdU : 0 < 2 * L + 1 := Nat.succ_pos _
  have hadm' := AbelianGauge.OddCover.isAdmissibleComparisonBox_inf'_sup' (ℓ := L * N)
    (dU := 2 * L + 1) (M' := M') hne fun y hy y' hy' μ ↦ by
      have := hadm y hy y' hy' μ
      push_cast
      linarith
  have hinj : Set.InjOn (torusReduce ι (mul_dvd_mul_left L h))
      {x : ι → ZMod (L * P) |
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)} :=
    AbelianGauge.OddCover.injOn_torusReduce_of_subset_image_latticeProj h hdU hM' hadm'
      fun x hx ↦ AbelianGauge.OddCover.mem_image_comparisonNeighborhood_of_cubeIndex_mem hnc hM'
        hne (Finset.mem_image.1
          (show cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) from hx))
  refine periodize_weakenedFluctuation_apply_eq_of_supported hL h k b σ₁ l
    (S := {Υ' | ∀ x ∈ sliceBasisSites L P Υ',
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)})
    (weakenedFluctuation_one_apply_congr_of_params hL hP₂ hM' k b hY hs (σ₁ l) hl hbr)
    (fun Υ' hne' ↦ ?_) ((injOn_sliceIndexReduce_of_injOn hL h hinj).mono ?_) hΥ
  · rw [Set.mem_ofPred_eq]
    exact fun x hx ↦ cubeIndex_mem_image_of_weakenedFluctuation_ne_zero_of_vanishing hL hP₂ hM'
      hnc hzero hne' hx
  · intro Υ' hΥ'
    rw [Set.mem_ofPred_eq] at hΥ' ⊢
    exact fun x hx ↦ hΥ' x (sliceBasisPoints_subset_sliceBasisSites Υ' hx)

/-- **prop:rgcov-supported-rows at side one for the projected composite at the pullback
parameters, with the print's column hypotheses** (QED3.tex 31a47c5 l.13114–13121, proof
l.13146–13161; the projected kernel eq:rgcov-signed-image-kernel l.12963–12967 at `χ = 1`; level
zero l.12919–12921, l.13172–13174). WEAKER THAN THE PRINT (first): the root component stays a
hypothesis, as in `periodize_weakenedFluctuation_one_apply_eq_singleCopy_of_admissible` at
`s₀ = p^* s`, `s₀' = p^* s'` (`Y`, the bridge; l.13150–13158); the photon fluctuation field only.
THE PRINT'S HYPOTHESES IN PLACE OF THE CHART: `Ỹ` (the binder `Yt`) nonempty and admissible
(l.13060–13067) and `s₁'` vanishing off the root cubes whose parameter cube lies in the copy of `Ỹ`
(l.13115–13116); not used: `ℓ₁ > (31L+16)M` (l.13059), `j ≤ 5d` (l.13116). CONCLUSION: for every
column `Υ` with its sites in cubes of the copy of `Ỹ`, the entry `(l, ρ Υ)` of the projected
composite `H̃_0(s) (C E)_N C̃(s')`, `H̃_0(s)` the projection of `H_0(p^* s) H_1`, is the covering
row `𝒵(s₁, s₁')(σ₁ l, Υ)`. STRONGER: every `K₁ ∣ K₁'`, `K₂ ∣ K₂'`; any sections `σ₁`, `σ₂`. -/
theorem periodize_weakenedDiagonal_mul_apply_eq_singleCopy_of_admissible [Nonempty ι]
    (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hM : Odd M) (hK₁ : K₁ ∣ K₁')
    (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂')
    (hK₂ : K₂ ∣ K₂') {nc : ℕ} [NeZero nc] (hnc : M' * nc = L * P) (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K₁) → ℂ)
    (s' : (ι → ZMod K₂) → ℂ) {s₁ : (ι → ZMod K₁') → ℂ} {s₁' : (ι → ZMod K₂') → ℂ}
    {Y : Finset (ι → ZMod K₂')}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * P) (L * M') K₂').Adj c c' →
      s' (torusReduce ι hK₂ c') ≠ 0 ∨ s₁' c' ≠ 0 → c' ∈ Y)
    (hs : ∀ c ∈ Y, s' (torusReduce ι hK₂ c) = s₁' c)
    (σ₁ : LatticeLink (ι → ZMod (1 * (L * N))) ι → LatticeLink (ι → ZMod (1 * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left 1 (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (1 * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) (l : LatticeLink (ι → ZMod (1 * (L * N))) ι)
    (hl : ∀ c ∈ linkParams (1 * M) K₁' (σ₁ l), s (torusReduce ι hK₁ c) = s₁ c)
    (hbr : ∀ x : ι → ZMod (L * P),
      (torusBlockIndex L P x = torusBlockIndex L P
          (fun σ ↦ ZMod.ringEquivCongr (one_mul (L * P)) ((σ₁ l).site σ)) ∨
        torusBlockIndex L P x = torusBlockIndex L P
          ((fun σ ↦ ZMod.ringEquivCongr (one_mul (L * P)) ((σ₁ l).site σ)) +
            Pi.single (σ₁ l).dir 1)) →
      ∀ c, InParamCube (L * M') c x → s' (torusReduce ι hK₂ c) ≠ 0 ∨ s₁' c ≠ 0 → c ∈ Y)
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
          (weakenedDiagonal (N := 1 * (L * P)) (1 * M) K₁' (fun x ↦ s (torusReduce ι hK₁ x)) *
            (LinearMap.toMatrix' (lineLandauMinimizer 1 (L * P) 1) :
              Matrix (LatticeLink (ι → ZMod (1 * (L * P))) ι) (LatticeLink (ι → ZMod (L * P)) ι)
                ℝ).map ((↑) : ℝ → ℂ) :
            Matrix (LatticeLink (ι → ZMod (1 * (L * P))) ι) (LatticeLink (ι → ZMod (L * P)) ι)
              ℂ) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation 1 L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  rw [← periodize_weakenedFluctuation_comp_torusReduce_of_eq_one rfl hN₁ hP₁ hM hK₁ hN₂ hP₂ hL
    hM' hK₂' hK₂ h k b s s' σ₁ hσ₁ σ₂ hσ₂]
  exact periodize_weakenedFluctuation_one_apply_eq_singleCopy_of_admissible hL hP₂ hM'.pos hnc h
    k b (s₀ := fun x ↦ s (torusReduce ι hK₁ x)) (s₀' := fun x ↦ s' (torusReduce ι hK₂ x)) hY hs
    σ₁ l hl hbr hne hadm hzero hΥ

end LatticeGauge.Abelian
