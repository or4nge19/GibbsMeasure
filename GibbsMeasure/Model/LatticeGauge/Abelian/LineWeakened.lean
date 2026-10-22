/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceForm
public import GibbsMeasure.Model.LatticeGauge.ParameterCube
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerLinear

/-!
# Weakened straight-line minimiser kernels

The weakened photon kernels of MBM1 §5, for one straight-line step of odd side `n` from the coarse
torus `(ℤ/N)^ι` to the fine torus `(ℤ/n N)^ι`, with parameter cubes of half-side `n M` (fine
units; `M` coarse units) about the corners `n M c`, `c ∈ (ℤ/K)^ι`, `N = M K`, `K ≥ 2`.

* **The row cutoff** `linkCutoff c b`: the partition function `ζ_c` of the cube corners
  (`cubePartition`, CMP 109 (3.3)) averaged over the two ends of the fine link `b`; the cutoffs
  are nonnegative and sum to `1` (`sum_linkCutoff_eq_one`), and a cutoff that does not vanish
  puts the corner within `d n M + 1` of the link (`torusDist_le_of_linkCutoff_ne_zero`).
* **The parameters of a column** `minimizerParams c b'`: the parameter cubes met by the
  rectilinear paths from the corner `c` to the block centres of the two ends of the coarse link
  `b'`; when the cutoff of `c` does not vanish at `b`, there are at most
  `n_P (1 + d(b, b') / M)` of them (`card_minimizerParams_le`).
* **The weight** `w(b, b'; s) = ∑_c ζ_c(b) ∏_{a ∈ P'(c, b')} s_a` (`minimizerWeight`): `1` at
  `s = 1`, and at most `exp (n_P log R (1 + d(z, z') / M))` on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`
  (`norm_minimizerWeight_le`).
* **The weakened kernel** `H(s)(b, b') = H(b, b') w(b, b'; s)` (`weakenedLineMinimizer`): at
  `s = 1` it is `H` (`weakenedLineMinimizer_one`), and on the polydisc with
  `n_P log R ≤ γ M / 2` it decays at half the rate `γ`, with the loss `R^{n_P}`, uniformly in the
  odd side and the torus (`exists_norm_weakenedLineMinimizer_le`; MBM1
  (photon-weakened-regularity), zeroth kernel).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Cutoff

variable {n N M K : ℕ}

variable (n M) in
/-- The corner `n M c` of the cube `c` on the fine torus. -/
def fineCorner (c : ι → ZMod K) : ι → ZMod (n * N) :=
  fun ν ↦ cubeCorner (n * M) (n * N) (c ν)

variable (n M) in
/-- **The row cutoff** `ζ_c(b)`: the partition function of the corner `c` averaged over the two
ends of the fine link `b`. -/
noncomputable def linkCutoff (c : ι → ZMod K) (b : LatticeLink (ι → ZMod (n * N)) ι) : ℝ :=
  (cubePartition (n * M) c b.site + cubePartition (n * M) c (b.site + Pi.single b.dir 1)) / 2

theorem linkCutoff_nonneg (c : ι → ZMod K) (b : LatticeLink (ι → ZMod (n * N)) ι) :
    0 ≤ linkCutoff n M c b := by
  have := cubePartition_nonneg (n := n * N) (n * M) c b.site
  have := cubePartition_nonneg (n := n * N) (n * M) c (b.site + Pi.single b.dir 1)
  unfold linkCutoff
  positivity

/-- **The row cutoffs sum to `1`.** -/
theorem sum_linkCutoff_eq_one [NeZero n] [NeZero N] [NeZero K] (hN : M * K = N) (hM : 0 < M)
    (hK : 2 ≤ K) (b : LatticeLink (ι → ZMod (n * N)) ι) :
    ∑ c : ι → ZMod K, linkCutoff n M c b = 1 := by
  have hn : (n * M) * K = n * N := by rw [mul_assoc, hN]
  have hs : 0 < n * M := Nat.mul_pos (NeZero.pos n) hM
  have h1 := sum_cubePartition_eq_one hn hs hK b.site
  have h2 := sum_cubePartition_eq_one hn hs hK (b.site + Pi.single b.dir 1)
  simp only [linkCutoff, ← sum_div, sum_add_distrib, h1, h2]
  norm_num

omit [LinearOrder ι] in
/-- A site where `ζ_c` does not vanish is within `d (2 n M / 3)` of the corner. -/
theorem torusDist_le_of_cubePartition_ne_zero [NeZero n] [NeZero N] (hM : 0 < M)
    {c : ι → ZMod K} {x : ι → ZMod (n * N)} (h : cubePartition (n * M) c x ≠ 0) :
    torusDist x (fineCorner n M c) ≤ Fintype.card ι * (n * M) := by
  rw [torusDist, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun ν _ ↦ ?_
  by_contra hlt
  push Not at hlt
  have hs : 0 < n * M := Nat.mul_pos (NeZero.pos n) hM
  apply h
  refine cubePartition_eq_zero_of_le (n * M) hs c (μ := ν) ?_
  have : (2 * ((n * M : ℕ) : ℝ) / 3) ≤ (((x ν - fineCorner n M c ν).valMinAbs.natAbs : ℕ) : ℝ) := by
    push_cast at hlt ⊢
    have hpos : (0 : ℝ) ≤ (n : ℝ) * M := by positivity
    linarith
  simpa [circleDist, fineCorner] using this

/-- **The cutoff localises**: if `ζ_c(b) ≠ 0`, the corner is within `d n M + 1` of the link. -/
theorem torusDist_le_of_linkCutoff_ne_zero [NeZero n] [NeZero N] (hM : 0 < M)
    {c : ι → ZMod K} {b : LatticeLink (ι → ZMod (n * N)) ι} (h : linkCutoff n M c b ≠ 0) :
    torusDist b.site (fineCorner n M c) ≤ Fintype.card ι * (n * M) + 1 := by
  by_cases h1 : cubePartition (n * M) c b.site = 0
  · have h2 : cubePartition (n * M) c (b.site + Pi.single b.dir 1) ≠ 0 := by
      intro h2; apply h; simp [linkCutoff, h1, h2]
    have hd := torusDist_le_of_cubePartition_ne_zero hM h2
    have hstep : torusDist b.site (b.site + Pi.single b.dir 1) ≤ 1 := by
      rw [torusDist_comm]
      have := torusDist_add_intCast_le (M := n * N) b.site (Pi.single b.dir 1)
      have e : (b.site + fun ν ↦ ((Pi.single b.dir (1 : ℤ) : ι → ℤ) ν : ZMod (n * N))) =
          b.site + Pi.single b.dir 1 := by
        funext ν
        by_cases hν : ν = b.dir
        · subst hν; simp
        · simp [Pi.single_eq_of_ne hν]
      rw [e] at this
      refine this.trans (le_of_eq ?_)
      rw [Fintype.sum_eq_single b.dir fun ν hν ↦ by simp [Pi.single_eq_of_ne hν]]
      simp
    linarith [torusDist_triangle b.site (b.site + Pi.single b.dir 1) (fineCorner n M c)]
  · have := torusDist_le_of_cubePartition_ne_zero hM h1
    linarith

end Cutoff

section Params

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

variable (n M K) in
/-- **The parameters of a column** `P'(c, b')`: the parameter cubes met by the rectilinear paths
from the corner `c` to the block centres of the two ends of the coarse link `b'`. -/
noncomputable def minimizerParams (c : ι → ZMod K) (b' : LatticeLink (ι → ZMod N) ι) :
    Finset (ι → ZMod K) :=
  paramCubesMeeting (n * M) K
    (rectilinearPath (fineCorner (N := N) n M c)
        (fun ν ↦ (torusBlockCenter n N b'.site ν - fineCorner (N := N) n M c ν).valMinAbs) ∪
      rectilinearPath (fineCorner (N := N) n M c)
        (fun ν ↦ (torusBlockCenter n N (b'.site + Pi.single b'.dir 1) ν -
          fineCorner (N := N) n M c ν).valMinAbs))

variable (ι) in
/-- The parameter count `n_P = 2 · 4^{d-1} (6 d + 2)`. -/
def minimizerParamCount : ℕ := 2 * 4 ^ (Fintype.card ι - 1) * (6 * Fintype.card ι + 2)

omit [LinearOrder ι] in
/-- The fine distance from a fine site to the centre of a coarse block. -/
theorem torusDist_torusBlockCenter_le_mul (x : ι → ZMod (n * N)) (z' : ι → ZMod N) :
    torusDist x (torusBlockCenter n N z') ≤
      Fintype.card ι * n + n * torusDist (torusBlockIndex n N x) z' := by
  have h1 := torusDist_torusBlockCenter_le (L := n) (N := N) x
  have h2 := LatticeGauge.torusDist_torusBlockCenter_le (L := n) (N := N) (ι := ι)
    (torusBlockIndex n N x) z'
  linarith [torusDist_triangle x (torusBlockCenter n N (torusBlockIndex n N x))
    (torusBlockCenter n N z')]

/-- **Few parameters per column**: if the cutoff of `c` does not vanish at the fine link `b`, the
parameters of the column `b'` are at most `n_P (1 + d(z, z') / M)`, `z` the block of `b`,
`z'` the initial site of `b'`. -/
theorem card_minimizerParams_le (hN : M * K = N) (hM : 0 < M)
    {c : ι → ZMod K} {b : LatticeLink (ι → ZMod (n * N)) ι} (h : linkCutoff n M c b ≠ 0)
    (b' : LatticeLink (ι → ZMod N) ι) :
    ((minimizerParams n M K c b').card : ℝ) ≤ minimizerParamCount ι *
      (1 + torusDist (torusBlockIndex n N b.site) b'.site / M) := by
  have hn' : (n * M) * K = n * N := by rw [mul_assoc, hN]
  have hs : 0 < n * M := Nat.mul_pos (NeZero.pos n) hM
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set d := Fintype.card ι
  set δ := torusDist (torusBlockIndex n N b.site) b'.site
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  set corner := fineCorner (N := N) n M c
  have hcorner := torusDist_le_of_linkCutoff_ne_zero hM h
  -- the two path lengths
  have hD1 : torusDist (torusBlockCenter n N b'.site) corner ≤
      d * n + n * δ + d * (n * M) + 1 := by
    have := torusDist_torusBlockCenter_le_mul (n := n) b.site b'.site
    rw [torusDist_comm] at this
    linarith [torusDist_triangle (torusBlockCenter n N b'.site) b.site corner]
  have hD2 : torusDist (torusBlockCenter n N (b'.site + Pi.single b'.dir 1)) corner ≤
      d * n + n * δ + d * (n * M) + 1 + n := by
    have := LatticeGauge.torusDist_torusBlockCenter_add_single_le (L := n) b'.site b'.dir
    linarith [torusDist_triangle (torusBlockCenter n N (b'.site + Pi.single b'.dir 1))
      (torusBlockCenter n N b'.site) corner]
  have hcount : ∀ z : ι → ZMod N, ((paramCubesMeeting (n * M) K (rectilinearPath corner
      (fun ν ↦ (torusBlockCenter n N z ν - corner ν).valMinAbs))).card : ℝ) ≤
      4 ^ (d - 1) * (torusDist (torusBlockCenter n N z) corner / (n * M) + 4 * d) := fun z ↦ by
    have h := card_paramCubesMeeting_rectilinearPath_le hn' hs corner
      (fun ν ↦ (torusBlockCenter n N z ν - corner ν).valMinAbs)
    rw [sum_abs_valMinAbs_eq_torusDist] at h
    push_cast at h
    exact h
  have hsplit := card_union_le
    (paramCubesMeeting (n * M) K (rectilinearPath corner
      (fun ν ↦ (torusBlockCenter n N b'.site ν - corner ν).valMinAbs)))
    (paramCubesMeeting (n * M) K (rectilinearPath corner
      (fun ν ↦ (torusBlockCenter n N (b'.site + Pi.single b'.dir 1) ν - corner ν).valMinAbs)))
  rw [← paramCubesMeeting_union] at hsplit
  have hsplit' : ((minimizerParams n M K c b').card : ℝ) ≤
      4 ^ (d - 1) * (torusDist (torusBlockCenter n N b'.site) corner / (n * M) + 4 * d) +
      4 ^ (d - 1) * (torusDist (torusBlockCenter n N (b'.site + Pi.single b'.dir 1)) corner /
        (n * M) + 4 * d) := by
    have := (Nat.cast_le (α := ℝ)).2 hsplit
    push_cast at this
    exact this.trans (add_le_add (hcount b'.site) (hcount (b'.site + Pi.single b'.dir 1)))
  have hnM : (1 : ℝ) ≤ n * M := by nlinarith
  have hpos : (0 : ℝ) < n * M := by linarith
  have hnnM : (n : ℝ) ≤ n * M := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ n) (sub_nonneg.2 hMR)]
  have hq1 : torusDist (torusBlockCenter n N b'.site) corner / (n * M) ≤ 2 * d + 2 + δ / M := by
    rw [div_le_iff₀ hpos]
    have e1 : (d : ℝ) * n ≤ d * (n * M) := mul_le_mul_of_nonneg_left hnnM (Nat.cast_nonneg _)
    have e2 : (n : ℝ) * δ = δ / M * (n * M) := by field_simp
    nlinarith
  have hq2 : torusDist (torusBlockCenter n N (b'.site + Pi.single b'.dir 1)) corner / (n * M) ≤
      2 * d + 2 + δ / M := by
    rw [div_le_iff₀ hpos]
    have e1 : (d : ℝ) * n ≤ d * (n * M) := mul_le_mul_of_nonneg_left hnnM (Nat.cast_nonneg _)
    have e2 : (n : ℝ) * δ = δ / M * (n * M) := by field_simp
    nlinarith
  have h4 : (0 : ℝ) ≤ 4 ^ (d - 1) := by positivity
  calc ((minimizerParams n M K c b').card : ℝ)
      ≤ 4 ^ (d - 1) * ((2 * d + 2 + δ / M) + 4 * d) +
          4 ^ (d - 1) * ((2 * d + 2 + δ / M) + 4 * d) :=
        hsplit'.trans (add_le_add (by gcongr) (by gcongr))
    _ ≤ minimizerParamCount ι * (1 + δ / M) := by
        simp only [minimizerParamCount]
        push_cast
        have hδM : 0 ≤ δ / M := by positivity
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
        nlinarith [mul_nonneg (mul_nonneg h4 hδM) hd0]

end Params

section Weight

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

variable (n M K) in
/-- **The weight of the row smoothing** `w(b, b'; s) = ∑_c ζ_c(b) ∏_{a ∈ P'(c, b')} s_a`. -/
noncomputable def minimizerWeight (s : (ι → ZMod K) → ℂ) (b : LatticeLink (ι → ZMod (n * N)) ι)
    (b' : LatticeLink (ι → ZMod N) ι) : ℂ :=
  ∑ c, (linkCutoff n M c b : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a

theorem minimizerWeight_one (hN : M * K = N) (hM : 0 < M) (hK : 2 ≤ K)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerWeight n M K 1 b b' = 1 := by
  simp only [minimizerWeight, Pi.one_apply, prod_const_one, mul_one]
  rw [← Complex.ofReal_sum, sum_linkCutoff_eq_one hN hM hK, Complex.ofReal_one]

/-- **The weight on the polydisc**: for `‖s_a‖ ≤ R`, `R ≥ 1`,
`‖w(b, b'; s)‖ ≤ exp (n_P log R (1 + d(z, z') / M))`. -/
theorem norm_minimizerWeight_le (hN : M * K = N) (hM : 0 < M) (hK : 2 ≤ K) {R : ℝ}
    (hR : 1 ≤ R) {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    ‖minimizerWeight n M K s b b'‖ ≤ Real.exp (minimizerParamCount ι * Real.log R *
      (1 + torusDist (torusBlockIndex n N b.site) b'.site / M)) := by
  set E := Real.exp (minimizerParamCount ι * Real.log R *
    (1 + torusDist (torusBlockIndex n N b.site) b'.site / M))
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hterm : ∀ c, ‖(linkCutoff n M c b : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a‖ ≤
      linkCutoff n M c b * E := fun c ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (linkCutoff_nonneg c b)]
    by_cases h0 : linkCutoff n M c b = 0
    · rw [h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (linkCutoff_nonneg c b)
    calc ‖∏ a ∈ minimizerParams n M K c b', s a‖
        ≤ R ^ (minimizerParams n M K c b').card := by
          rw [norm_prod]
          exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hs a).trans
            (le_of_eq (prod_const R))
      _ = Real.exp ((minimizerParams n M K c b').card * Real.log R) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
      _ ≤ E := by
          refine Real.exp_le_exp.2 ?_
          have hc := card_minimizerParams_le hN hM h0 b'
          calc ((minimizerParams n M K c b').card : ℝ) * Real.log R
              ≤ (minimizerParamCount ι * (1 + torusDist (torusBlockIndex n N b.site) b'.site / M))
                  * Real.log R := mul_le_mul_of_nonneg_right hc hlogR
            _ = _ := by ring
  calc ‖minimizerWeight n M K s b b'‖
      ≤ ∑ c, ‖(linkCutoff n M c b : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a‖ :=
        norm_sum_le _ _
    _ ≤ ∑ c, linkCutoff n M c b * E := sum_le_sum fun c _ ↦ hterm c
    _ = E := by rw [← sum_mul, sum_linkCutoff_eq_one hN hM hK, one_mul]

end Weight

section Kernel

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

variable (n M K) in
/-- **The weakened straight-line minimiser** `H(s)(b, b') = H(b, b') w(b, b'; s)`: the kernel of
`H = lineLandauMinimizer n N 1` from the coarse link `b'` to the fine link `b`, weakened in the row
variable (MBM1 (photon-weakened-definitions)). -/
noncomputable def weakenedLineMinimizer (s : (ι → ZMod K) → ℂ) :
    Matrix (LatticeLink (ι → ZMod (n * N)) ι) (LatticeLink (ι → ZMod N) ι) ℂ :=
  fun b b' ↦ ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
    LatticeLink (ι → ZMod (n * N)) ι → ℝ) b : ℂ) * minimizerWeight n M K s b b'

/-- At `s = 1` the weakened kernel is the kernel of `H`. -/
theorem weakenedLineMinimizer_one (hN : M * K = N) (hM : 0 < M) (hK : 2 ≤ K)
    (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι) :
    weakenedLineMinimizer n M K 1 b b' = ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) b : ℂ) := by
  rw [weakenedLineMinimizer, minimizerWeight_one hN hM hK, mul_one]

/-- **The weakened kernel decays, uniformly in the odd block side and the torus**: there are
`C` and `γ > 0` such that on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, `n_P log R ≤ γ M`,
`|H(s)(b, b')| ≤ C n⁻¹ R^{n_P} e^{-γ d(z, z') / 2}`, `z` the block of `b`, `z'` the initial site
of `b'`. -/
theorem exists_norm_weakenedLineMinimizer_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], Odd n → M * K = N →
      0 < M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (b : LatticeLink (ι → ZMod (n * N)) ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖weakenedLineMinimizer n M K s b b'‖ ≤ C * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
          Real.exp (-(γ / 2 * torusDist (torusBlockIndex n N b.site) b'.site)) := by
  obtain ⟨C, γ₀, hγ₀, hH⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  refine ⟨max C 0, γ₀ / (Fintype.card ι + 1), by positivity,
    fun n N M K _ _ _ hn hN hM hK R hR hRγ s hs b b' ↦ ?_⟩
  set γ := γ₀ / (Fintype.card ι + 1)
  set δ := torusDist (torusBlockIndex n N b.site) b'.site
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hd1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  -- the kernel of `H` in the torus distance
  have hker : |(lineLandauMinimizer n N 1 (Pi.single b' 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) b| ≤ max C 0 * (n : ℝ)⁻¹ * Real.exp (-(γ * δ)) := by
    have h := hH n N hn b'.site b'.dir b.site b.dir
    have hdist : γ * δ ≤ γ₀ * ‖fun σ ↦ (torusBlockIndex n N b.site σ - b'.site σ).valMinAbs‖ := by
      have h1 := torusDist_le_card_mul_norm (torusBlockIndex n N b.site) b'.site
      have h2 : 0 ≤ ‖fun σ ↦ (torusBlockIndex n N b.site σ - b'.site σ).valMinAbs‖ := norm_nonneg _
      simp only [γ]
      rw [div_mul_eq_mul_div, div_le_iff₀ hd1]
      nlinarith
    calc _ ≤ C * (n : ℝ)⁻¹ * Real.exp (-(γ₀ *
          ‖fun σ ↦ (torusBlockIndex n N b.site σ - b'.site σ).valMinAbs‖)) := h
      _ ≤ max C 0 * (n : ℝ)⁻¹ * Real.exp (-(γ * δ)) := by
          gcongr
          · exact le_max_left _ _
  have hw := norm_minimizerWeight_le hN hM hK hR hs b b'
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hexp : Real.exp (minimizerParamCount ι * Real.log R * (1 + δ / M)) *
      Real.exp (-(γ * δ)) ≤ R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ)) := by
    rw [← Real.exp_add]
    have hRp : R ^ minimizerParamCount ι = Real.exp (minimizerParamCount ι * Real.log R) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith), mul_comm]
    rw [hRp, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : minimizerParamCount ι * Real.log R * (δ / M) ≤ γ / 2 * δ := by
      have := mul_le_mul_of_nonneg_right hRγ (div_nonneg hδ hMR.le)
      calc minimizerParamCount ι * Real.log R * (δ / M) ≤ γ / 2 * M * (δ / M) := this
        _ = γ / 2 * δ := by field_simp
    nlinarith
  rw [weakenedLineMinimizer, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |(lineLandauMinimizer n N 1 (Pi.single b' 1) : LatticeLink (ι → ZMod (n * N)) ι → ℝ) b| *
        ‖minimizerWeight n M K s b b'‖
      ≤ (max C 0 * (n : ℝ)⁻¹ * Real.exp (-(γ * δ))) *
          Real.exp (minimizerParamCount ι * Real.log R * (1 + δ / M)) :=
        mul_le_mul hker hw (norm_nonneg _) (by positivity)
    _ = max C 0 * (n : ℝ)⁻¹ * (Real.exp (minimizerParamCount ι * Real.log R * (1 + δ / M)) *
          Real.exp (-(γ * δ))) := by ring
    _ ≤ max C 0 * (n : ℝ)⁻¹ * (R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by ring

end Kernel

end LatticeGauge.Abelian
