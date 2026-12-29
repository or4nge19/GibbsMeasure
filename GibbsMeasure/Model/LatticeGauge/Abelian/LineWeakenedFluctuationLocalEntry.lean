/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuationEntry

/-!
# A nonzero entry of the weakened fluctuation field at row parameters that vanish elsewhere

The weakened photon fluctuation field `𝒵(s, s') = H(s) C E C^{1/2}(s')` (MBM1
(photon-domain-preservation), NLM1 eq:rgnl-weakened-photon) has a nonzero entry in the column `Υ`
at row parameters `s` that are only required to be `1` on the parameters `P'(c, b'')` of the
columns `b''` that the column `Υ` reaches, at the corners `c` active on the straight lines of one
coarse link. The parameters `s` may vanish everywhere else. The left inverse `Q` of `H`
(`Q H = 1`) is the straight-line average, which is local: if the column
`v = C E C^{1/2}(s') e_Υ` is nonzero at `b'`, then `Q (H v) (b') = v(b') ≠ 0`, so `H v` is nonzero
on a straight line of `b'`, and on those rows `H(s) v = H v`.

* `weakenedLineMinimizer_apply_eq_of_forall_eq_one`: the entry `H(s)(l, b'')` is `H(l, b'')` when
  `s = 1` on the parameters `P'(c, b'')` of every corner `c` active at `l`;
* `exists_weakenedFluctuation_apply_ne_zero_of_forall_eq_one`: a nonzero entry on a straight line
  of a coarse link of the column's support.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Kernel

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

/-- **The weakened kernel where its parameters are `1`**: if `s = 1` on the parameters
`P'(c, b'')` of every corner `c` with `χ_c(l) ≠ 0`, then `H(s)(l, b'') = H(l, b'')`, under
`M K = N`, `2 ≤ n M`, `2 ≤ K` (the cutoffs then sum to `1`, `sum_linkCutoff_eq_one`). -/
theorem weakenedLineMinimizer_apply_eq_of_forall_eq_one (hN : M * K = N) (h2 : 2 ≤ n * M)
    (hK : 2 ≤ K) {s : (ι → ZMod K) → ℂ} {l : LatticeLink (ι → ZMod (n * N)) ι}
    {b'' : LatticeLink (ι → ZMod N) ι}
    (hs : ∀ c, linkCutoff n M c l ≠ 0 → ∀ a ∈ minimizerParams n M K c b'', s a = 1) :
    weakenedLineMinimizer n M K s l b'' = ((lineLandauMinimizer n N 1 (Pi.single b'' 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) l : ℂ) := by
  have hw : minimizerWeight n M K s l b'' = minimizerWeight n M K 1 l b'' := by
    simp only [minimizerWeight]
    refine sum_congr rfl fun c _ ↦ ?_
    by_cases hc : linkCutoff n M c l = 0
    · rw [hc, Complex.ofReal_zero, zero_mul, zero_mul]
    · congr 1
      exact prod_congr rfl fun a ha ↦ (hs c hc a ha).trans rfl
  rw [weakenedLineMinimizer, hw, minimizerWeight_one hN h2 hK, mul_one]

end Kernel

section Entry

variable {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K] [NeZero K']
  {κ : Type*} [Fintype κ]

/-- **A nonzero entry of the weakened fluctuation field at row parameters that vanish elsewhere**
(odd `L`, `n ≠ 1`; MBM1 (photon-domain-preservation), NLM1 eq:rgnl-weakened-photon). Let
`∏_{a ∈ P''(Υ, Υ)} s'_a ≠ 0`; let `G` contain every coarse link `b'` with `(C E)(b', Υ') ≠ 0` for a
basis vector `Υ'` whose root parameters `P''(Υ', Υ)` are all nonzero under `s'`; and let `s = 1` on
`P'(c, b'')` for every `b'' ∈ G` and every corner `c` active at a link `l` on a straight line of a
link `b' ∈ G` (`Q(b', l) ≠ 0`, `Q` the straight-line average). Then some entry `𝒵(s, s')(l, Υ)`
with `l` on a straight line of some `b' ∈ G` is nonzero, under `M K = L N`, `2 ≤ n M`, `2 ≤ K`.
The parameters `s` are free off those `P'(c, b'')`; it does not say which row carries the entry. -/
theorem exists_weakenedFluctuation_apply_ne_zero_of_forall_eq_one (hL : Odd L) (hn1 : n ≠ 1)
    (hN : M * K = L * N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K) → ℂ)
    (s' : (ι → ZMod K') → ℂ) (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
    (hΥ : ∏ a ∈ rootParams L M' K' Υ Υ, s' a ≠ 0) (G : Set (LatticeLink (ι → ZMod (L * N)) ι))
    (hG : ∀ b' Υ', (sliceCoordinate ι L N * sliceBasis N b) b' Υ' ≠ 0 →
      (∀ a ∈ rootParams L M' K' Υ' Υ, s' a ≠ 0) → b' ∈ G)
    (hs : ∀ b' ∈ G, ∀ l, LinearMap.toMatrix' (torusLineAverage (ι := ι) n (L * N)) b' l ≠ 0 →
      ∀ c, linkCutoff n M c l ≠ 0 → ∀ b'' ∈ G, ∀ a ∈ minimizerParams n M K c b'', s a = 1) :
    ∃ b' ∈ G, ∃ l, LinearMap.toMatrix' (torusLineAverage (ι := ι) n (L * N)) b' l ≠ 0 ∧
      weakenedFluctuation n L M K M' K' k b s s' l Υ ≠ 0 := by
  classical
  obtain ⟨E, hE⟩ : ∃ E : Matrix (LatticeLink (ι → ZMod (L * N)) ι)
      ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ℝ, E = sliceCoordinate ι L N * sliceBasis N b :=
    ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Matrix ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
      ((ι → ZMod N) × κ ⊕ NoncentralFace ι L N) ℂ,
      R = weakenedSliceCovarianceRoot L M' K' k b s' := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Matrix (LatticeLink (ι → ZMod (L * N)) ι)
      (LatticeLink (ι → ZMod (n * (L * N))) ι) ℝ,
      Q = LinearMap.toMatrix' (torusLineAverage (ι := ι) n (L * N)) := ⟨_, rfl⟩
  rw [← hE] at hG
  rw [← hQ] at hs ⊢
  have hRΥ : R Υ Υ ≠ 0 := by
    rw [hR]
    simp only [weakenedSliceCovarianceRoot]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2
      ((sliceCovarianceRoot_conj_sliceBasis_eq_sqrt_inv hL k b).2.1.diag_pos (i := Υ)).ne') hΥ
  have hEinj : ∀ w, E *ᵥ w = 0 → w = 0 := fun w hw ↦
    eq_zero_of_lineLandauMinimizer_mul_sliceCoordinate_mulVec_eq_zero (n := n) hL b
      (by rw [← Matrix.mulVec_mulVec, ← hE, hw, Matrix.mulVec_zero])
  obtain ⟨b', hb'⟩ : ∃ b', ∑ j, (E b' j : ℂ) * R j Υ ≠ 0 := by
    by_contra hcon
    have hcon' : ∀ b', ∑ j, (E b' j : ℂ) * R j Υ = 0 := fun b' ↦
      not_not.1 fun h ↦ hcon ⟨b', h⟩
    have hre := hEinj (fun j ↦ (R j Υ).re) (funext fun b' ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.re_sum,
        Complex.re_ofReal_mul, Complex.zero_re] using congrArg Complex.re (hcon' b'))
    have him := hEinj (fun j ↦ (R j Υ).im) (funext fun b' ↦ by
      simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, Complex.im_sum,
        Complex.im_ofReal_mul, Complex.zero_im] using congrArg Complex.im (hcon' b'))
    exact hRΥ (Complex.ext (by rw [congrFun hre Υ, Pi.zero_apply, Complex.zero_re])
      (by rw [congrFun him Υ, Pi.zero_apply, Complex.zero_im]))
  obtain ⟨v, hv⟩ : ∃ v : LatticeLink (ι → ZMod (L * N)) ι → ℂ,
      v = fun b'' ↦ ∑ j, (E b'' j : ℂ) * R j Υ := ⟨_, rfl⟩
  have hb'v : v b' ≠ 0 := by
    rw [hv]
    exact hb'
  have hmemG : ∀ b'', v b'' ≠ 0 → b'' ∈ G := by
    intro b'' h
    rw [hv] at h
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero h
    refine hG b'' j (fun h0 ↦ left_ne_zero_of_mul hj (by rw [h0, Complex.ofReal_zero])) ?_
    have hRj := right_ne_zero_of_mul hj
    rw [hR] at hRj
    simp only [weakenedSliceCovarianceRoot] at hRj
    exact prod_ne_zero_iff.1 (right_ne_zero_of_mul hRj)
  have hb'G := hmemG b' hb'v
  have hexp : ∀ l, weakenedFluctuation n L M K M' K' k b s s' l Υ =
      ∑ b'', weakenedLineMinimizer n M K s l b'' * v b'' := by
    intro l
    rw [hv]
    simp only [weakenedFluctuation, hn1, ↓reduceIte]
    rw [← hE, ← hR]
    simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_comm.trans (sum_congr rfl fun b'' _ ↦ sum_congr rfl fun j _ ↦ ?_)
    ring
  have hrow : ∀ l, Q b' l ≠ 0 → weakenedFluctuation n L M K M' K' k b s s' l Υ =
      ∑ b'', ((lineLandauMinimizer n (L * N) 1 (Pi.single b'' 1) :
        LatticeLink (ι → ZMod (n * (L * N))) ι → ℝ) l : ℂ) * v b'' := by
    intro l hl
    rw [hexp l]
    refine sum_congr rfl fun b'' _ ↦ ?_
    by_cases h0 : v b'' = 0
    · rw [h0, mul_zero, mul_zero]
    · rw [weakenedLineMinimizer_apply_eq_of_forall_eq_one hN h2 hK
        fun c hc a ha ↦ hs b' hb'G l hl c hc b'' (hmemG b'' h0) a ha]
  have hQv : ∀ F : LatticeLink (ι → ZMod (n * (L * N))) ι → ℝ,
      Q *ᵥ F = torusLineAverage (ι := ι) n (L * N) F := fun F ↦ by
    rw [hQ, LinearMap.toMatrix'_mulVec]
  have hQH : ∀ b'', ∑ l, Q b' l * (lineLandauMinimizer n (L * N) 1 (Pi.single b'' 1) :
      LatticeLink (ι → ZMod (n * (L * N))) ι → ℝ) l =
      (Pi.single b'' (1 : ℝ) : LatticeLink (ι → ZMod (L * N)) ι → ℝ) b' := fun b'' ↦
    (congrFun (hQv _) b').trans (congrFun (iterLineAverage_lineLandauMinimizer (L := n)
      (N := L * N) (ι := ι) 1 (Pi.single b'' 1)) b')
  have h1 : ∀ l, (Q b' l : ℂ) * weakenedFluctuation n L M K M' K' k b s s' l Υ =
      (Q b' l : ℂ) * ∑ b'', ((lineLandauMinimizer n (L * N) 1 (Pi.single b'' 1) :
        LatticeLink (ι → ZMod (n * (L * N))) ι → ℝ) l : ℂ) * v b'' := by
    intro l
    by_cases hl : Q b' l = 0
    · rw [hl, Complex.ofReal_zero, zero_mul, zero_mul]
    · rw [hrow l hl]
  have hval : ∑ l, (Q b' l : ℂ) * weakenedFluctuation n L M K M' K' k b s s' l Υ = v b' := by
    rw [sum_congr rfl fun l _ ↦ h1 l]
    calc ∑ l, (Q b' l : ℂ) * ∑ b'', ((lineLandauMinimizer n (L * N) 1 (Pi.single b'' 1) :
            LatticeLink (ι → ZMod (n * (L * N))) ι → ℝ) l : ℂ) * v b''
        = ∑ b'', ((∑ l, Q b' l * (lineLandauMinimizer n (L * N) 1 (Pi.single b'' 1) :
            LatticeLink (ι → ZMod (n * (L * N))) ι → ℝ) l : ℝ) : ℂ) * v b'' := by
          simp only [Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
          refine Finset.sum_comm.trans (sum_congr rfl fun b'' _ ↦ sum_congr rfl fun l _ ↦ ?_)
          ring
      _ = ∑ b'', (((Pi.single b'' (1 : ℝ) : LatticeLink (ι → ZMod (L * N)) ι → ℝ) b' : ℝ) :
            ℂ) * v b'' := by
          simp only [hQH]
      _ = v b' := by
          rw [Finset.sum_eq_single b' (fun b'' _ hb ↦ by simp [Ne.symm hb])
            (fun h ↦ absurd (mem_univ _) h)]
          rw [Pi.single_eq_same, Complex.ofReal_one, one_mul]
  by_contra hcon
  have hcon' : ∀ l, Q b' l ≠ 0 → weakenedFluctuation n L M K M' K' k b s s' l Υ = 0 :=
    fun l hl ↦ not_not.1 fun h ↦ hcon ⟨b', hb'G, l, hl, h⟩
  refine hb'v ?_
  rw [← hval]
  refine sum_eq_zero fun l _ ↦ ?_
  by_cases hl : Q b' l = 0
  · rw [hl, Complex.ofReal_zero, zero_mul]
  · rw [hcon' l hl, mul_zero]

end Entry

end LatticeGauge.Abelian
