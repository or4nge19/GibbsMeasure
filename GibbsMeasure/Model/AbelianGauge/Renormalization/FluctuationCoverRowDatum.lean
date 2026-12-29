/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverRowWitnessCover
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension

/-!
# The supported photon rows at displayed sizes

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13121), the photon rows for the composite
`𝒵(s, s') = H^{ph}(s) C C^{1/2}(s')` (l.11271–11273) on a cover with `J ≥ 3` period copies: every
hypothesis of `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport` as a
conjunct of the statement, then at two sets of sizes given by numerals.

* `exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_of_datum`: at the datum
  of `exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_witness`, the eleven
  hypotheses of the photon rows theorem at `j = 0` and the column `e_i^0` as conjuncts, with its
  conclusion, a non-zero covering entry and the separation (an application: the sizes are
  hypotheses);
* `exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_minimalDatum`: the same
  at `ι = Fin 3`, `L = n = 3`, `M = M' = 1`, `N = 71`, `J = 3`, every size a numeral and every size
  relation a conjunct, the basis `stdOrthonormalBasis` of `ker τ_0`, of dimension `28`;
* `exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_standingDatum`: the same
  at the print's standing data `L = n = 5`, `M = M' = 25`, `N = 1575`, `J = 3` (l.10242–10243,
  l.12925–12926, l.13059), dimension `176`.
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

section Datum

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

/-- **The photon rows of prop:rgcov-supported-rows for the composite `𝒵` on a cover with `J ≥ 3`
period copies, every hypothesis of the photon rows theorem a conjunct** (QED3.tex 31a47c5
l.13114–13121, l.13060–13067). APPLICATION at a datum given by equations, with a non-zero value;
not a witness (first): the sizes, the basis `b` and the index `i : κ` are hypotheses and the class
of sizes is not shown non-empty here (closed instances:
`exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_minimalDatum`,
`exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_standingDatum`); the
row `l` and the sections `σ₁`, `σ₂` are bound existentially and the row is not given by an
equation. It states the composite `𝒵(s, s') = H^{ph}(s) C C^{1/2}(s')` (l.11271–11273), not a row
of one of the two families `H_k^{ph}(s)`, `C_k^{1/2}(s)` (l.13117). The datum and the proof are
those of `exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_witness`:
`Ỹ = [-(12L+19), 12L+19]^ι`, `Ỹ' = [-3L, 3L]^ι`, `s`, `s₁` the indicators of the minimiser cubes
whose fine parameter cube lies in the fine cubes of the reduction or of the copy of `Ỹ`, `s'`, `s₁'`
the indicators of the root cubes whose parameter cube lies in the cubes of the reduction or of the
copy of `Ỹ'`. THE STATEMENT STATES the hypotheses of
`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport` in its order, at `j = 0`
and the column `e_i^0 = Sum.inl (0, i)`: `Ỹ` nonempty; `Ỹ` admissible; `s`, `s₁` vanish off the
fine cubes of the reduction and of the copy of `Ỹ`; their common values on the copy; `s'`, `s₁'`
vanish off the cubes of the reduction and of the copy of `Ỹ`; their common values on the copy; at
the row `l` and the sections: the two section properties, `0 ≤ 5 (2L+1)`, the site of `σ₁ l` in a
fine cube of the copy of `Ỹ`, the sites of `e_i^0` in cubes of the copy of `Ỹ`. Then the
conclusion of that theorem at `(l, e_i^0)`; that the covering entry `𝒵(s₁, s₁')(σ₁ l, e_i^0)` is
non-zero; that the root cube `(K₂, …, K₂)` of another period copy has pulled-back root parameter
`1` and single-copy root parameter `0`. -/
theorem exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_of_datum
    [Nonempty ι] (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n)
    (hM : Odd M) (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P)
    (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') (hMM' : M = M') {nc nb : ℕ}
    [NeZero nc] [NeZero nb] (hnc : M' * nc = L * P) (hnb : M' * nb = L * N) (h : N ∣ P)
    {J : ℕ} (hJ : P = J * N) (hJ3 : 3 ≤ J) (hsize : (52 * L + 53) * M' ≤ L * N) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (i : κ) {Yt Yi : Finset (ι → ℤ)}
    (hYt : Yt = Fintype.piFinset fun _ ↦ Finset.Icc (-(12 * L + 19 : ℤ)) (12 * L + 19))
    (hYi : Yi = Fintype.piFinset fun _ ↦ Finset.Icc (-(3 * L : ℤ)) (3 * L))
    {s : (ι → ZMod K₁) → ℂ} {s₁ : (ι → ZMod K₁') → ℂ} {s' : (ι → ZMod K₂) → ℂ}
    {s₁' : (ι → ZMod K₂') → ℂ}
    (hs : s = fun c ↦ if ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) then 1 else 0)
    (hs₁ : s₁ = fun c ↦ if ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) then 1 else 0)
    (hs' : s' = fun c ↦ if ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nb) then 1 else 0)
    (hs₁' : s₁' = fun c ↦ if ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc) then 1 else 0) :
    Yt.Nonempty ∧
    (∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M') ∧
    (∀ c, s c ≠ 0 → ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb)) ∧
    (∀ c, s₁ c ≠ 0 → ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) ∧
    (∀ c, (∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s (torusReduce ι hK₁ c) = s₁ c) ∧
    (∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb)) ∧
    (∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) ∧
    (∀ c, (∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s' (torusReduce ι hK₂ c) = s₁' c) ∧
    ∃ (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
      (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
      (l : LatticeLink (ι → ZMod (n * (L * N))) ι),
      (∀ l', (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l').site,
        (σ₁ l').dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l') ∧
      (∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) ∧
      0 ≤ 5 * (2 * L + 1) ∧
      (∃ y : ι → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ 0) ∧
        AbelianGauge.OddCover.latticeProj nc y = cubeIndex (n * M') nc (σ₁ l).site) ∧
      (∀ x ∈ sliceBasisSites L P (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
        cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) ∧
      (Matrix.periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
            (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
              LatticeLink (ι → ZMod (L * N)) ι)) 1
            (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
          (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
          Matrix.periodize σ₂ (sliceIndexReduce κ hL h) 1
            (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
          (sliceIndexReduce κ hL h (Sum.inl (0, i))) =
        weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) (Sum.inl (0, i)) ∧
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) (Sum.inl (0, i)) ≠ 0 ∧
      s' (torusReduce ι hK₂ fun _ ↦ (K₂ : ZMod K₂')) = 1 ∧ s₁' (fun _ ↦ (K₂ : ZMod K₂')) = 0 := by
  classical
  have hM'0 : 0 < M' := hM'.pos
  have hn0 : 0 < n := hn.pos
  have h2 : 2 ≤ n * M := le_trans (by omega) (Nat.le_mul_of_pos_right n hM.pos)
  have hLP : L * N ≤ L * P := Nat.mul_le_mul_left L (Nat.le_of_dvd (NeZero.pos P) h)
  have hK : 2 ≤ K₁' := by
    by_contra hcon
    have h1 : M * K₁' ≤ M * 1 := Nat.mul_le_mul_left M (by omega)
    rw [hP₁, hMM', mul_one] at h1
    have h4 : 53 * M' ≤ (52 * L + 53) * M' := Nat.mul_le_mul_right M' (by omega)
    linarith
  have hnbR : 52 * L + 53 ≤ nb :=
    Nat.le_of_mul_le_mul_right (by rw [mul_comm nb, hnb]; exact hsize) hM'0
  have hncb : nc = J * nb := by
    refine Nat.eq_of_mul_eq_mul_left hM'0 ?_
    rw [hnc, hJ, show M' * (J * nb) = J * (M' * nb) by ring, hnb]
    ring
  have hdn : nb ∣ nc := ⟨J, by rw [hncb, mul_comm]⟩
  have hmemt : ∀ z : ι → ℤ, z ∈ Yt ↔ ∀ μ, |z μ| ≤ 12 * L + 19 := fun z ↦ by
    rw [hYt, Fintype.mem_piFinset]
    exact forall_congr' fun μ ↦ by rw [Finset.mem_Icc, abs_le]
  have hmemi : ∀ z : ι → ℤ, z ∈ Yi ↔ ∀ μ, |z μ| ≤ 3 * L := fun z ↦ by
    rw [hYi, Fintype.mem_piFinset]
    exact forall_congr' fun μ ↦ by rw [Finset.mem_Icc, abs_le]
  have hsub : Yi ⊆ Yt := fun z hz ↦
    (hmemt z).2 fun μ ↦ ((hmemi z).1 hz μ).trans (by omega)
  have hne : Yt.Nonempty := ⟨0, (hmemt 0).2 fun μ ↦ by rw [Pi.zero_apply, abs_zero]; omega⟩
  have hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M' := by
    intro y hy y' hy' μ
    obtain ⟨h1, h2⟩ := abs_le.1 ((hmemt y).1 hy μ)
    obtain ⟨h3, h4⟩ := abs_le.1 ((hmemt y').1 hy' μ)
    have hs0 : ((52 * L + 53) * M' : ℤ) ≤ L * N := by exact_mod_cast hsize
    have hM0 : (0 : ℤ) ≤ M' := by positivity
    have h5 := mul_le_mul_of_nonneg_left (show y μ - y' μ + 1 ≤ 24 * L + 39 by linarith) hM0
    linarith
  have hinj : ∀ y ∈ Yt, ∀ y' ∈ Yi, AbelianGauge.OddCover.latticeProj nb y =
      AbelianGauge.OddCover.latticeProj nb y' → y = y' := fun y hy y' hy' ↦
    AbelianGauge.OddCover.eq_of_latticeProj_eq_of_abs_le (R := 12 * L + 19) (R' := 12 * L + 19)
      (fun μ ↦ by exact_mod_cast (hmemt y).1 hy μ)
      (fun μ ↦ by exact_mod_cast (hmemt y').1 (hsub hy') μ) (by omega)
  have hdM : n * (L * N) ∣ n * (L * P) := mul_dvd_mul_left n (mul_dvd_mul_left L h)
  have hdR : L * N ∣ L * P := mul_dvd_mul_left L h
  have hTbM : n * M * K₁ = n * (L * N) := by rw [mul_assoc, hN₁]
  have hTbR : L * M' * K₂ = L * N := by rw [mul_assoc, hN₂]
  have hbM : n * M' * nb = n * (L * N) := by rw [mul_assoc, hnb]
  have hcM : n * M' * nc = n * (L * P) := by rw [mul_assoc, hnc]
  have hzeroM₀ : ∀ c, s c ≠ 0 → ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) := by
    intro c hc
    simp only [hs] at hc
    split_ifs at hc with hcond
    · exact hcond
    · exact absurd rfl hc
  have hzeroM : ∀ c, s₁ c ≠ 0 → ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro c hc
    simp only [hs₁] at hc
    split_ifs at hc with hcond
    · exact hcond
    · exact absurd rfl hc
  have hsM : ∀ c, (∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s (torusReduce ι hK₁ c) = s₁ c := by
    intro c hc
    simp only [hs, hs₁]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true
      (AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce hdM hK₁ hTbM hdn hbM hc))]
  have hzero₀ : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) := by
    intro c hc x hx
    simp only [hs'] at hc
    split_ifs at hc with hcond
    · exact Finset.image_subset_image hsub (hcond x hx)
    · exact absurd rfl hc
  have hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro c hc x hx
    simp only [hs₁'] at hc
    split_ifs at hc with hcond
    · exact Finset.image_subset_image hsub (hcond x hx)
    · exact absurd rfl hc
  have hsR : ∀ c, (∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s' (torusReduce ι hK₂ c) = s₁' c := by
    intro c hc
    by_cases hci : ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
        cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc)
    · simp only [hs', hs₁']
      rw [ite_eq_left_of_eq_true _ _ (eq_true hci), ite_eq_left_of_eq_true _ _ (eq_true
        (AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce hdR hK₂ hTbR hdn hnb hci))]
    · have hbi : ¬ ∀ x : ι → ZMod (L * N), InParamCube (L * M') (torusReduce ι hK₂ c) x →
          cubeIndex M' nb x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nb) := fun hb ↦
        hci (AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce_of_injOn hdR hK₂ hTbR
          hdn hnb hinj hc hb)
      simp only [hs', hs₁']
      rw [ite_eq_right_of_eq_false _ _ (eq_false hci), ite_eq_right_of_eq_false _ _ (eq_false hbi)]
  have hroot1 : ∀ a ∈ rootParams L M' K₂'
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) (Sum.inl (0, i)),
      s₁' a = 1 := by
    intro a ha
    have hca : ∀ x : ι → ZMod (L * P), InParamCube (L * M') a x →
        cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc) := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ :=
        exists_abs_le_latticeProj_eq_cubeIndex_of_mem_rootParams_inl_zero hL hnc hM'0 i ha hx
      exact Finset.mem_image.2 ⟨y, (hmemi y).2 fun μ ↦ abs_le.2 (hy μ), hyx⟩
    simp only [hs₁']
    exact ite_eq_left_of_eq_true _ _ (eq_true hca)
  have hΥprod : ∏ a ∈ rootParams L M' K₂'
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) (Sum.inl (0, i)),
      s₁' a ≠ 0 := by
    rw [Finset.prod_eq_one hroot1]
    exact one_ne_zero
  have hΥcol : ∀ x ∈ sliceBasisSites L P
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro x hx
    refine Finset.mem_image.2 ⟨fun μ ↦ (((x μ).val / M' : ℕ) : ℤ), (hmemt _).2 fun μ ↦ ?_, ?_⟩
    · have hv := val_lt_of_mem_sliceBasisSites_inl_zero i hx μ
      have hd : (x μ).val / M' ≤ (x μ).val := Nat.div_le_self _ _
      rw [abs_le]
      generalize (x μ).val / M' = q at hd ⊢
      constructor <;> omega
    · funext μ
      simp only [AbelianGauge.OddCover.latticeProj, cubeIndex, Int.cast_natCast]
  obtain ⟨G, hGdef⟩ : ∃ G : Set (LatticeLink (ι → ZMod (L * P)) ι),
      G = {b' | ∀ μ, circleDist (b'.site μ) ≤ (3 * L + 1) * M' + L + 1} := ⟨_, rfl⟩
  have hD0 : ∀ b' ∈ G, ∀ μ, circleDist (b'.site μ) ≤ (3 * L + 1) * M' + L + 1 := by
    intro b' hb'
    rw [hGdef] at hb'
    exact hb'
  have hG : ∀ (b' : LatticeLink (ι → ZMod (L * P)) ι)
      (Υ' : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
      (sliceCoordinate ι L P * sliceBasis P b) b' Υ' ≠ 0 →
        (∀ a ∈ rootParams L M' K₂' Υ' (Sum.inl (0, i)), s₁' a ≠ 0) → b' ∈ G := by
    intro b' Υ' hC hR
    obtain ⟨x, hx, a, hxa, ha⟩ := exists_mem_rootParams_inParamCube (L := L) hP₂ hM'0 Υ'
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    have hcond : ∀ x : ι → ZMod (L * P), InParamCube (L * M') a x →
        cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc) := by
      have h0 := hR a ha
      simp only [hs₁'] at h0
      split_ifs at h0 with hc
      · exact hc
      · exact absurd rfl h0
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hcond x hxa)
    rw [hGdef]
    intro μ
    have h3 := AbelianGauge.OddCover.circleDist_le_of_cubeIndex_eq_latticeProj (r := 3 * L) hnc
      hM'0 hyx.symm (fun μ ↦ by exact_mod_cast (hmemi y).1 hy μ) μ
    have h4 := circleDist_site_le_of_sliceCoordinate_mul_sliceBasis_ne_zero hL b hC hx μ
    linarith
  have hX : n * L ≤ n * L * M' := Nat.le_mul_of_pos_right _ hM'0
  have hY : n ≤ n * M' := Nat.le_mul_of_pos_right _ hM'0
  have hn2 := Nat.div_le_self n 2
  have hRb : 4 * (n * M) + 2 * (n * ((3 * L + 1) * M' + L + 1) + 3 * n) +
      (n * ((3 * L + 1) * M' + L + 1 + 1) + n / 2) ≤ (12 * L + 19) * (n * M') := by
    rw [hMM']
    linarith
  have hDb : n * ((3 * L + 1) * M' + L + 1) + 3 * n ≤ (12 * L + 19) * (n * M') := by
    linarith [Nat.zero_le (n * L * M'), Nat.zero_le (n * M'), Nat.zero_le (n * L)]
  have hYt' : ∀ y : ι → ℤ, (∀ μ, |y μ| ≤ ((12 * L + 19 : ℕ) : ℤ)) → y ∈ Yt := fun y hy ↦
    (hmemt y).2 fun μ ↦ by exact_mod_cast hy μ
  have hsG : ∀ b' ∈ G, ∀ l : LatticeLink (ι → ZMod (n * (L * P))) ι,
      LinearMap.toMatrix' (torusLineAverage (ι := ι) n (L * P)) b' l ≠ 0 →
        ∀ c, linkCutoff n M c l ≠ 0 → ∀ b'' ∈ G, ∀ a ∈ minimizerParams n M K₁' c b'',
          s₁ a = 1 := by
    intro b' hb' l hl c hc b'' hb'' a ha
    have hz' := cubeIndex_mem_image_of_mem_minimizerParams hM.pos (Nat.mul_pos hn0 hM'0) hcM
      hYt' hRb hc (circleDist_site_le_of_toMatrix'_torusLineAverage_apply_ne_zero hl
        (hD0 b' hb')) (hD0 b'' hb'') ha
    simp only [hs₁]
    exact ite_eq_left_of_eq_true _ _ (eq_true hz')
  obtain ⟨b', hb'G, l₁, hQl, hl₁ne⟩ := exists_weakenedFluctuation_apply_ne_zero_of_forall_eq_one
    (M' := M') hL hn1 hP₁ h2 hK k b s₁ s₁' (Sum.inl (0, i)) hΥprod G hG hsG
  obtain ⟨y₁, hy₁, hy₁x⟩ :=
    AbelianGauge.OddCover.exists_abs_le_latticeProj_eq_cubeIndex_of_circleDist_le
      (R := 12 * L + 19) hcM (Nat.mul_pos hn0 hM'0) (z := l₁.site) fun ν ↦
        (circleDist_site_le_of_toMatrix'_torusLineAverage_apply_ne_zero hQl (hD0 b' hb'G)
          ν).trans hDb
  have hsurj := torusReduce_surjective (ι := ι) hdM
  obtain ⟨lb, hlb⟩ : ∃ lb : LatticeLink (ι → ZMod (n * (L * N))) ι,
      lb = ⟨torusReduce ι hdM l₁.site, l₁.dir⟩ := ⟨_, rfl⟩
  obtain ⟨σ₁, hσ₁l, hσ₁⟩ : ∃ σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι →
      LatticeLink (ι → ZMod (n * (L * P))) ι, σ₁ lb = l₁ ∧
        ∀ l', (⟨torusReduce ι hdM (σ₁ l').site, (σ₁ l').dir⟩ :
          LatticeLink (ι → ZMod (n * (L * N))) ι) = l' := by
    refine ⟨fun l' ↦ if l' = lb then l₁ else ⟨surjInv hsurj l'.site, l'.dir⟩, by simp,
      fun l' ↦ ?_⟩
    by_cases hl' : l' = lb
    · simp only [hl', ↓reduceIte]
      exact hlb.symm
    · simp only [hl', ↓reduceIte]
      rw [surjInv_eq hsurj]
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N →
      (ι → ZMod P) × κ ⊕ NoncentralFace ι L P, ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ :=
    ⟨surjInv (sliceIndexReduce_surjective (κ := κ) hL h),
      surjInv_eq (sliceIndexReduce_surjective (κ := κ) hL h)⟩
  have hPJ : P = J * (M' * K₂) := by rw [hJ, hN₂]
  refine ⟨hne, hadm, hzeroM₀, hzeroM, hsM, hzero₀, hzero, hsR, σ₁, σ₂, lb, hσ₁, hσ₂,
    Nat.zero_le _, ⟨y₁, ⟨y₁, hYt' y₁ hy₁, fun μ ↦ by simp⟩, by rw [hσ₁l]; exact hy₁x⟩, hΥcol, ?_,
    by rw [hσ₁l]; exact hl₁ne, ?_, ?_⟩
  · exact periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport hn1 hN₁ hP₁ hn
      hM hK₁' hK₁ hN₂ hP₂ hL hM' hK₂' hK₂ hMM' hnc hnb h k b s s' hne hadm hzeroM₀ hzeroM hsM
      hzero₀ hzero hsR σ₁ hσ₁ σ₂ hσ₂ lb (j := 0) (Nat.zero_le _)
      ⟨y₁, ⟨y₁, hYt' y₁ hy₁, fun μ ↦ by simp⟩, by rw [hσ₁l]; exact hy₁x⟩ hΥcol
  · have h0 : torusReduce ι hK₂ (fun _ : ι ↦ (K₂ : ZMod K₂')) = 0 := funext fun μ ↦ by
      rw [torusReduce_apply, map_natCast, ZMod.natCast_self, Pi.zero_apply]
    have hc0 : ∀ x : ι → ZMod (L * N), InParamCube (L * M')
        (torusReduce ι hK₂ (fun _ : ι ↦ (K₂ : ZMod K₂'))) x →
          cubeIndex M' nb x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nb) := by
      rw [h0]
      exact fun x hx ↦ cubeIndex_mem_image_of_inParamCube_zero hnb hM'0
        (fun y hy ↦ (hmemi y).2 fun μ ↦ by exact_mod_cast hy μ) hx
    simp only [hs']
    exact ite_eq_left_of_eq_true _ _ (eq_true hc0)
  · have hK₂'J : K₂' = J * K₂ := by
      refine Nat.eq_of_mul_eq_mul_left hM'0 ?_
      rw [hP₂, hPJ]
      ring
    have hLK : 52 * L + 53 ≤ L * K₂ := by
      refine Nat.le_of_mul_le_mul_right (?_ : (52 * L + 53) * M' ≤ L * K₂ * M') hM'0
      calc (52 * L + 53) * M' ≤ L * N := hsize
        _ = L * K₂ * M' := by rw [← hN₂]; ring
    have hK4 : 4 ≤ K₂ := by
      by_contra hc
      have : L * K₂ ≤ L * 3 := Nat.mul_le_mul_left L (by omega)
      linarith
    simp only [hs₁']
    exact ite_eq_right_of_eq_false _ _ (eq_false
      (not_forall_cubeIndex_mem_of_inParamCube_natCast hM'0 hK₂'J hPJ hnc hJ3 hK4
        (fun y hy μ ↦ (hmemi y).1 hy μ)))

end Datum

section Displayed

/-- **The photon rows of prop:rgcov-supported-rows for the composite `𝒵` at displayed sizes:
`d = 3`, `L = 3`, three period copies** (QED3.tex 31a47c5 l.13114–13121). It does NOT show (first):
a row given by an equation (the row `l` and the sections `σ₁`, `σ₂` are bound existentially; the
support of the row at `j = 0` and the two section properties are conjuncts); a row of one of the two
families `H_k^{ph}(s)`, `C_k^{1/2}(s)` (l.13117): it states the composite
`𝒵(s, s') = H^{ph}(s) C C^{1/2}(s')` (l.11271–11273); a row support `j > 0`; the print's standing
data (`L ≥ 5`, `M = L^m ≥ L²`, l.10242–10243: here `L = 3`, `M = 1`; at those data see
`exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_standingDatum`); the root
parameters are `1` only on the root cubes in the cubes of `Ỹ' = [-9, 9]^3 ⊂ Ỹ` (common values on
`Ỹ`, which the print leaves free). NO SIZE IS A BINDER: `ι = Fin 3`, `L = n = 3`, `M = M' = 1`,
`N = 71`, `P = 213 = 3 N`, `K₁ = 213`, `K₁' = 639`, `K₂ = 71`, `K₂' = 213`, `nb = 213`, `nc = 639`.
FIRST CONJUNCT: `ker τ_0` of a block has dimension `28` (`finrank_blockAxialKernel_fin_three`), so
the index type of the basis `stdOrthonormalBasis` of the statement is non-empty. SECOND CONJUNCT:
the twenty size relations of
`exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_witness` at these sizes, the
first seventeen those of the photon rows theorem
`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport`;
`(52 L + 53) M' = 209 ≤ 213 = L N`. THE DATUM, by equations: `Ỹ = [-55, 55]^3` (`55 = 12 L + 19`),
`Ỹ' = [-9, 9]^3`, `s`, `s₁` the indicators of the minimiser cubes whose fine parameter cube lies in
the fine cubes of the reduction or of the copy of `Ỹ`, `s'`, `s₁'` the indicators of the root cubes
whose parameter cube lies in the cubes of the reduction or of the copy of `Ỹ'`. THIRD CONJUNCT, at
every level `k` and every index `i`: the eleven hypotheses of the photon rows theorem at `j = 0` and
the column `e_i^0` as conjuncts in its order; its conclusion at the row `l`; the covering entry is
non-zero; the root cube `(71, 71, 71)` of another period copy has pulled-back root parameter `1` and
single-copy root parameter `0`. -/
theorem exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_minimalDatum :
    Module.finrank ℝ (blockAxialKernel (Fin 3) 3) = 28 ∧
    ((3 : ℕ) ≠ 1 ∧ (1 : ℕ) * 213 = 3 * 71 ∧ (1 : ℕ) * 639 = 3 * 213 ∧
      Odd (3 : ℕ) ∧ Odd (1 : ℕ) ∧ Odd (639 : ℕ) ∧ (213 : ℕ) ∣ 639 ∧
      (1 : ℕ) * 71 = 71 ∧ (1 : ℕ) * 213 = 213 ∧ Odd (3 : ℕ) ∧ Odd (1 : ℕ) ∧
      Odd (213 : ℕ) ∧ (71 : ℕ) ∣ 213 ∧ (1 : ℕ) = 1 ∧ (1 : ℕ) * 639 = 3 * 213 ∧
      (1 : ℕ) * 213 = 3 * 71 ∧ (71 : ℕ) ∣ 213 ∧ (213 : ℕ) = 3 * 71 ∧ (3 : ℕ) ≤ 3 ∧
      (52 * 3 + 53) * (1 : ℕ) ≤ 3 * 71) ∧
    ∀ (k : ℕ) (i : Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 3)))
      (Yt Yi : Finset (Fin 3 → ℤ)) (s : (Fin 3 → ZMod 213) → ℂ) (s₁ : (Fin 3 → ZMod 639) → ℂ)
      (s' : (Fin 3 → ZMod 71) → ℂ) (s₁' : (Fin 3 → ZMod 213) → ℂ),
      Yt = Fintype.piFinset (fun _ ↦ Finset.Icc (-55) 55) →
      Yi = Fintype.piFinset (fun _ ↦ Finset.Icc (-9) 9) →
      s = (fun c ↦ if ∀ x : Fin 3 → ZMod (3 * (3 * 71)), InParamCube (3 * 1) c x →
        cubeIndex (3 * 1) 213 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 213)
          then 1 else 0) →
      s₁ = (fun c ↦ if ∀ x : Fin 3 → ZMod (3 * (3 * 213)), InParamCube (3 * 1) c x →
        cubeIndex (3 * 1) 639 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 639)
          then 1 else 0) →
      s' = (fun c ↦ if ∀ x : Fin 3 → ZMod (3 * 71), InParamCube (3 * 1) c x →
        cubeIndex 1 213 x ∈ Yi.image (AbelianGauge.OddCover.latticeProj 213) then 1 else 0) →
      s₁' = (fun c ↦ if ∀ x : Fin 3 → ZMod (3 * 213), InParamCube (3 * 1) c x →
        cubeIndex 1 639 x ∈ Yi.image (AbelianGauge.OddCover.latticeProj 639) then 1 else 0) →
      Yt.Nonempty ∧
      (∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, ((1 : ℕ) : ℤ) * (y μ - y' μ + 1) ≤
        (3 : ℕ) * (71 : ℕ) - 14 * (2 * (3 : ℕ) + 1) * (1 : ℕ)) ∧
      (∀ c, s c ≠ 0 → ∀ x : Fin 3 → ZMod (3 * (3 * 71)), InParamCube (3 * 1) c x →
        cubeIndex (3 * 1) 213 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 213)) ∧
      (∀ c, s₁ c ≠ 0 → ∀ x : Fin 3 → ZMod (3 * (3 * 213)), InParamCube (3 * 1) c x →
        cubeIndex (3 * 1) 639 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 639)) ∧
      (∀ c, (∀ x : Fin 3 → ZMod (3 * (3 * 213)), InParamCube (3 * 1) c x →
        cubeIndex (3 * 1) 639 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 639)) →
          s (torusReduce (Fin 3) (⟨3, rfl⟩ : (213 : ℕ) ∣ 639) c) = s₁ c) ∧
      (∀ c, s' c ≠ 0 → ∀ x : Fin 3 → ZMod (3 * 71), InParamCube (3 * 1) c x →
        cubeIndex 1 213 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 213)) ∧
      (∀ c, s₁' c ≠ 0 → ∀ x : Fin 3 → ZMod (3 * 213), InParamCube (3 * 1) c x →
        cubeIndex 1 639 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 639)) ∧
      (∀ c, (∀ x : Fin 3 → ZMod (3 * 213), InParamCube (3 * 1) c x →
        cubeIndex 1 639 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 639)) →
          s' (torusReduce (Fin 3) (⟨3, rfl⟩ : (71 : ℕ) ∣ 213) c) = s₁' c) ∧
      ∃ (σ₁ : LatticeLink (Fin 3 → ZMod (3 * (3 * 71))) (Fin 3) →
          LatticeLink (Fin 3 → ZMod (3 * (3 * 213))) (Fin 3))
        (σ₂ : (Fin 3 → ZMod 71) × Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 3)) ⊕
            NoncentralFace (Fin 3) 3 71 →
          (Fin 3 → ZMod 213) × Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 3)) ⊕
            NoncentralFace (Fin 3) 3 213)
        (l : LatticeLink (Fin 3 → ZMod (3 * (3 * 71))) (Fin 3)),
        (∀ l', (⟨torusReduce (Fin 3)
          (⟨3, rfl⟩ : (3 * (3 * 71) : ℕ) ∣ 3 * (3 * 213)) (σ₁ l').site, (σ₁ l').dir⟩ :
            LatticeLink (Fin 3 → ZMod (3 * (3 * 71))) (Fin 3)) = l') ∧
        (∀ Υ, sliceIndexReduce (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 3)))
          (⟨1, rfl⟩ : Odd (3 : ℕ)) (⟨3, rfl⟩ : (71 : ℕ) ∣ 213) (σ₂ Υ) = Υ) ∧
        (0 : ℕ) ≤ 5 * (2 * 3 + 1) ∧
        (∃ y : Fin 3 → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ 0) ∧
          AbelianGauge.OddCover.latticeProj 639 y = cubeIndex (3 * 1) 639 (σ₁ l).site) ∧
        (∀ x ∈ sliceBasisSites 3 213 (Sum.inl (0, i) : (Fin 3 → ZMod 213) ×
            Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 3)) ⊕ NoncentralFace (Fin 3) 3 213),
          cubeIndex 1 639 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 639)) ∧
        (Matrix.periodize σ₁ (fun t : LatticeLink (Fin 3 → ZMod (3 * 213)) (Fin 3) ↦
              (⟨torusReduce (Fin 3) (⟨3, rfl⟩ : (3 * 71 : ℕ) ∣ 3 * 213) t.site, t.dir⟩ :
                LatticeLink (Fin 3 → ZMod (3 * 71)) (Fin 3))) 1
              (weakenedLineMinimizer 3 1 639
                (fun x ↦ s (torusReduce (Fin 3) (⟨3, rfl⟩ : (213 : ℕ) ∣ 639) x))) *
            (sliceCoordinate (Fin 3) 3 71 *
              sliceBasis 71 (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))).map
                ((↑) : ℝ → ℂ) *
            Matrix.periodize σ₂
              (sliceIndexReduce (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 3)))
                (⟨1, rfl⟩ : Odd (3 : ℕ)) (⟨3, rfl⟩ : (71 : ℕ) ∣ 213)) 1
              (weakenedSliceCovarianceRoot 3 1 213 k
                (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
                (fun x ↦ s' (torusReduce (Fin 3) (⟨3, rfl⟩ : (71 : ℕ) ∣ 213) x)))) l
            (sliceIndexReduce (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 3)))
              (⟨1, rfl⟩ : Odd (3 : ℕ)) (⟨3, rfl⟩ : (71 : ℕ) ∣ 213) (Sum.inl (0, i))) =
          weakenedFluctuation 3 3 1 639 1 213 k
            (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3)) s₁ s₁' (σ₁ l)
            (Sum.inl (0, i)) ∧
        weakenedFluctuation 3 3 1 639 1 213 k
          (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3)) s₁ s₁' (σ₁ l)
          (Sum.inl (0, i)) ≠ 0 ∧
        s' (torusReduce (Fin 3) (⟨3, rfl⟩ : (71 : ℕ) ∣ 213)
          fun _ ↦ ((71 : ℕ) : ZMod 213)) = 1 ∧
        s₁' (fun _ ↦ ((71 : ℕ) : ZMod 213)) = 0 := by
  refine ⟨?_, ⟨by decide, rfl, rfl, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨319, rfl⟩, ⟨3, rfl⟩, rfl,
    rfl, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨106, rfl⟩, ⟨3, rfl⟩, rfl, rfl, rfl, ⟨3, rfl⟩, rfl, le_rfl,
    by norm_num⟩, fun k i Yt Yi s s₁ s' s₁' hYt hYi hs hs₁ hs' hs₁' ↦ ?_⟩
  · have h := finrank_blockAxialKernel_fin_three (L := 3) ⟨1, rfl⟩
    norm_num at h
    omega
  · exact exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_of_datum
      (ι := Fin 3) (L := 3) (N := 71) (P := 213) (n := 3) (M := 1) (K₁ := 213)
      (K₁' := 639) (M' := 1) (K₂ := 71) (K₂' := 213) (nc := 639) (nb := 213) (J := 3)
      (by decide) rfl rfl ⟨1, rfl⟩ ⟨0, rfl⟩ ⟨319, rfl⟩ ⟨3, rfl⟩ rfl rfl ⟨1, rfl⟩
      ⟨0, rfl⟩ ⟨106, rfl⟩ ⟨3, rfl⟩ rfl rfl rfl ⟨3, rfl⟩ rfl le_rfl (by norm_num) k
      (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3)) i (hYt.trans rfl) (hYi.trans rfl)
      hs hs₁ hs' hs₁'

/-- **The photon rows of prop:rgcov-supported-rows for the composite `𝒵` at displayed sizes: the
print's standing data, `d = 3`, `L = 5`, three period copies** (QED3.tex 31a47c5 l.13114–13121). It
does NOT show (first): a row given by an equation (the row `l` and the sections `σ₁`, `σ₂` are bound
existentially; the support of the row at `j = 0` and the two section properties are conjuncts); a
row of one of the two families `H_k^{ph}(s)`, `C_k^{1/2}(s)` (l.13117): it states the composite
`𝒵(s, s') = H^{ph}(s) C C^{1/2}(s')` (l.11271–11273); a row support `j > 0`; the print's range
`(31L+16)M < ℓ₁ < (52L+53)M` of sizes (the statement of the photon rows used here needs
`(52 L + 53) M' ≤ L N`); the root parameters are `1` only on the root cubes in the cubes of
`Ỹ' = [-15, 15]^3 ⊂ Ỹ` (common values on `Ỹ`, which the print leaves free). NO SIZE IS A BINDER:
`ι = Fin 3`, `L = n = 5`, `M = M' = 25`, `N = 1575`, `P = 4725 = 3 N`, `K₁ = 315`, `K₁' = 945`,
`K₂ = 63`, `K₂' = 189`, `nb = 315`, `nc = 945`. THE PRINT'S STANDING DATA hold: `L = 5` odd,
`M = L² = 25`, `ℓ₁ = L N = 7875`, `ℓ₂ = L P = 23625`, `ℓ₁/(LM) = 63` and `ℓ₂/(LM) = 189` odd and at
least `13`, `J_c = 3` odd (l.10242–10243, l.12925–12926), `ℓ₁ = 7875 > (31 L + 16) M = 4275`
(l.13059). FIRST CONJUNCT: `ker τ_0` of a block has dimension `176`
(`finrank_blockAxialKernel_fin_three`), so the index type of the basis `stdOrthonormalBasis` of the
statement is non-empty. SECOND CONJUNCT: the twenty size relations of
`exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_witness` at these sizes, the
first seventeen those of the photon rows theorem
`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport`;
`(52 L + 53) M' = 7825 ≤ 7875 = L N`. THE DATUM, by equations: `Ỹ = [-79, 79]^3` (`79 = 12 L + 19`),
`Ỹ' = [-15, 15]^3`, `s`, `s₁` the indicators of the minimiser cubes whose fine parameter cube lies
in the fine cubes of the reduction or of the copy of `Ỹ`, `s'`, `s₁'` the indicators of the root
cubes whose parameter cube lies in the cubes of the reduction or of the copy of `Ỹ'`. THIRD
CONJUNCT, at every level `k` and every index `i`: the eleven hypotheses of the photon rows theorem
at `j = 0` and the column `e_i^0` as conjuncts in its order; its conclusion at the row `l`; the
covering entry is non-zero; the root cube `(63, 63, 63)` of another period copy has pulled-back root
parameter `1` and single-copy root parameter `0`. -/
theorem exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_standingDatum :
    Module.finrank ℝ (blockAxialKernel (Fin 3) 5) = 176 ∧
    ((5 : ℕ) ≠ 1 ∧ (25 : ℕ) * 315 = 5 * 1575 ∧ (25 : ℕ) * 945 = 5 * 4725 ∧
      Odd (5 : ℕ) ∧ Odd (25 : ℕ) ∧ Odd (945 : ℕ) ∧ (315 : ℕ) ∣ 945 ∧
      (25 : ℕ) * 63 = 1575 ∧ (25 : ℕ) * 189 = 4725 ∧ Odd (5 : ℕ) ∧ Odd (25 : ℕ) ∧
      Odd (189 : ℕ) ∧ (63 : ℕ) ∣ 189 ∧ (25 : ℕ) = 25 ∧ (25 : ℕ) * 945 = 5 * 4725 ∧
      (25 : ℕ) * 315 = 5 * 1575 ∧ (1575 : ℕ) ∣ 4725 ∧ (4725 : ℕ) = 3 * 1575 ∧ (3 : ℕ) ≤ 3 ∧
      (52 * 5 + 53) * (25 : ℕ) ≤ 5 * 1575) ∧
    ∀ (k : ℕ) (i : Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5)))
      (Yt Yi : Finset (Fin 3 → ℤ)) (s : (Fin 3 → ZMod 315) → ℂ) (s₁ : (Fin 3 → ZMod 945) → ℂ)
      (s' : (Fin 3 → ZMod 63) → ℂ) (s₁' : (Fin 3 → ZMod 189) → ℂ),
      Yt = Fintype.piFinset (fun _ ↦ Finset.Icc (-79) 79) →
      Yi = Fintype.piFinset (fun _ ↦ Finset.Icc (-15) 15) →
      s = (fun c ↦ if ∀ x : Fin 3 → ZMod (5 * (5 * 1575)), InParamCube (5 * 25) c x →
        cubeIndex (5 * 25) 315 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 315)
          then 1 else 0) →
      s₁ = (fun c ↦ if ∀ x : Fin 3 → ZMod (5 * (5 * 4725)), InParamCube (5 * 25) c x →
        cubeIndex (5 * 25) 945 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 945)
          then 1 else 0) →
      s' = (fun c ↦ if ∀ x : Fin 3 → ZMod (5 * 1575), InParamCube (5 * 25) c x →
        cubeIndex 25 315 x ∈ Yi.image (AbelianGauge.OddCover.latticeProj 315) then 1 else 0) →
      s₁' = (fun c ↦ if ∀ x : Fin 3 → ZMod (5 * 4725), InParamCube (5 * 25) c x →
        cubeIndex 25 945 x ∈ Yi.image (AbelianGauge.OddCover.latticeProj 945) then 1 else 0) →
      Yt.Nonempty ∧
      (∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, ((25 : ℕ) : ℤ) * (y μ - y' μ + 1) ≤
        (5 : ℕ) * (1575 : ℕ) - 14 * (2 * (5 : ℕ) + 1) * (25 : ℕ)) ∧
      (∀ c, s c ≠ 0 → ∀ x : Fin 3 → ZMod (5 * (5 * 1575)), InParamCube (5 * 25) c x →
        cubeIndex (5 * 25) 315 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 315)) ∧
      (∀ c, s₁ c ≠ 0 → ∀ x : Fin 3 → ZMod (5 * (5 * 4725)), InParamCube (5 * 25) c x →
        cubeIndex (5 * 25) 945 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 945)) ∧
      (∀ c, (∀ x : Fin 3 → ZMod (5 * (5 * 4725)), InParamCube (5 * 25) c x →
        cubeIndex (5 * 25) 945 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 945)) →
          s (torusReduce (Fin 3) (⟨3, rfl⟩ : (315 : ℕ) ∣ 945) c) = s₁ c) ∧
      (∀ c, s' c ≠ 0 → ∀ x : Fin 3 → ZMod (5 * 1575), InParamCube (5 * 25) c x →
        cubeIndex 25 315 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 315)) ∧
      (∀ c, s₁' c ≠ 0 → ∀ x : Fin 3 → ZMod (5 * 4725), InParamCube (5 * 25) c x →
        cubeIndex 25 945 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 945)) ∧
      (∀ c, (∀ x : Fin 3 → ZMod (5 * 4725), InParamCube (5 * 25) c x →
        cubeIndex 25 945 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 945)) →
          s' (torusReduce (Fin 3) (⟨3, rfl⟩ : (63 : ℕ) ∣ 189) c) = s₁' c) ∧
      ∃ (σ₁ : LatticeLink (Fin 3 → ZMod (5 * (5 * 1575))) (Fin 3) →
          LatticeLink (Fin 3 → ZMod (5 * (5 * 4725))) (Fin 3))
        (σ₂ : (Fin 3 → ZMod 1575) × Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5)) ⊕
            NoncentralFace (Fin 3) 5 1575 →
          (Fin 3 → ZMod 4725) × Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5)) ⊕
            NoncentralFace (Fin 3) 5 4725)
        (l : LatticeLink (Fin 3 → ZMod (5 * (5 * 1575))) (Fin 3)),
        (∀ l', (⟨torusReduce (Fin 3)
          (⟨3, rfl⟩ : (5 * (5 * 1575) : ℕ) ∣ 5 * (5 * 4725)) (σ₁ l').site, (σ₁ l').dir⟩ :
            LatticeLink (Fin 3 → ZMod (5 * (5 * 1575))) (Fin 3)) = l') ∧
        (∀ Υ, sliceIndexReduce (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5)))
          (⟨2, rfl⟩ : Odd (5 : ℕ)) (⟨3, rfl⟩ : (1575 : ℕ) ∣ 4725) (σ₂ Υ) = Υ) ∧
        (0 : ℕ) ≤ 5 * (2 * 5 + 1) ∧
        (∃ y : Fin 3 → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ 0) ∧
          AbelianGauge.OddCover.latticeProj 945 y = cubeIndex (5 * 25) 945 (σ₁ l).site) ∧
        (∀ x ∈ sliceBasisSites 5 4725 (Sum.inl (0, i) : (Fin 3 → ZMod 4725) ×
            Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5)) ⊕ NoncentralFace (Fin 3) 5 4725),
          cubeIndex 25 945 x ∈ Yt.image (AbelianGauge.OddCover.latticeProj 945)) ∧
        (Matrix.periodize σ₁ (fun t : LatticeLink (Fin 3 → ZMod (5 * 4725)) (Fin 3) ↦
              (⟨torusReduce (Fin 3) (⟨3, rfl⟩ : (5 * 1575 : ℕ) ∣ 5 * 4725) t.site, t.dir⟩ :
                LatticeLink (Fin 3 → ZMod (5 * 1575)) (Fin 3))) 1
              (weakenedLineMinimizer 5 25 945
                (fun x ↦ s (torusReduce (Fin 3) (⟨3, rfl⟩ : (315 : ℕ) ∣ 945) x))) *
            (sliceCoordinate (Fin 3) 5 1575 *
              sliceBasis 1575 (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 5))).map
                ((↑) : ℝ → ℂ) *
            Matrix.periodize σ₂
              (sliceIndexReduce (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5)))
                (⟨2, rfl⟩ : Odd (5 : ℕ)) (⟨3, rfl⟩ : (1575 : ℕ) ∣ 4725)) 1
              (weakenedSliceCovarianceRoot 5 25 189 k
                (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 5))
                (fun x ↦ s' (torusReduce (Fin 3) (⟨3, rfl⟩ : (63 : ℕ) ∣ 189) x)))) l
            (sliceIndexReduce (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5)))
              (⟨2, rfl⟩ : Odd (5 : ℕ)) (⟨3, rfl⟩ : (1575 : ℕ) ∣ 4725) (Sum.inl (0, i))) =
          weakenedFluctuation 5 5 25 945 25 189 k
            (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 5)) s₁ s₁' (σ₁ l)
            (Sum.inl (0, i)) ∧
        weakenedFluctuation 5 5 25 945 25 189 k
          (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 5)) s₁ s₁' (σ₁ l)
          (Sum.inl (0, i)) ≠ 0 ∧
        s' (torusReduce (Fin 3) (⟨3, rfl⟩ : (63 : ℕ) ∣ 189)
          fun _ ↦ ((63 : ℕ) : ZMod 189)) = 1 ∧
        s₁' (fun _ ↦ ((63 : ℕ) : ZMod 189)) = 0 := by
  refine ⟨?_, ⟨by decide, rfl, rfl, ⟨2, rfl⟩, ⟨12, rfl⟩, ⟨472, rfl⟩, ⟨3, rfl⟩, rfl,
    rfl, ⟨2, rfl⟩, ⟨12, rfl⟩, ⟨94, rfl⟩, ⟨3, rfl⟩, rfl, rfl, rfl, ⟨3, rfl⟩, rfl, le_rfl,
    by norm_num⟩, fun k i Yt Yi s s₁ s' s₁' hYt hYi hs hs₁ hs' hs₁' ↦ ?_⟩
  · have h := finrank_blockAxialKernel_fin_three (L := 5) ⟨2, rfl⟩
    norm_num at h
    omega
  · exact exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_of_datum
      (ι := Fin 3) (L := 5) (N := 1575) (P := 4725) (n := 5) (M := 25) (K₁ := 315)
      (K₁' := 945) (M' := 25) (K₂ := 63) (K₂' := 189) (nc := 945) (nb := 315) (J := 3)
      (by decide) rfl rfl ⟨2, rfl⟩ ⟨12, rfl⟩ ⟨472, rfl⟩ ⟨3, rfl⟩ rfl rfl ⟨2, rfl⟩
      ⟨12, rfl⟩ ⟨94, rfl⟩ ⟨3, rfl⟩ rfl rfl rfl ⟨3, rfl⟩ rfl le_rfl (by norm_num) k
      (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 5)) i (hYt.trans rfl) (hYi.trans rfl)
      hs hs₁ hs' hs₁'

end Displayed

end LatticeGauge.Abelian
