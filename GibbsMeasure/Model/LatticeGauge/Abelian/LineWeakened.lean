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
* **Regularity** (MBM1 (photon-cutoff-differences), (photon-weakened-regularity)): for `n M ≥ 9`
  only the at most `2^d` corners near a site contribute (`card_nearCorners_le`); each column
  product is at most `R^{n_P} e^{γ d(z, z') / 2}` (`norm_prod_le_pow_mul_exp`,
  `norm_prod_minimizerParams_le`); the weight has first differences `O(1 / (n M))` and mixed
  second differences `O(1 / (n M)²)` times that loss
  (`exists_norm_minimizerWeight_add_single_sub_le`, `exists_norm_minimizerWeight_second_le`).
  With the discrete product rule (`mul_sub_weakenedLineMinimizer_eq`) and telescoping along unit
  steps (`norm_add_intCast_sub_le`), the first differences
  (`exists_norm_mul_sub_weakenedLineMinimizer_le`) and the `θ`-Hölder differences over one coarse
  unit (`exists_norm_sub_mul_sub_weakenedLineMinimizer_le`) of `H(s)` obey the bounds of `H`,
  with the loss `R^{n_P}` and half the rate.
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

/-- **Few parameters per column**: if the corner `c` is within `d n M + 1` of the fine site `x`,
the parameters of the column `b'` are at most `n_P (1 + d(z, z') / M)`, `z` the block of `x`,
`z'` the initial site of `b'`. -/
theorem card_minimizerParams_le_of_torusDist_le (hN : M * K = N) (hM : 0 < M)
    {c : ι → ZMod K} {x : ι → ZMod (n * N)}
    (hcorner : torusDist x (fineCorner n M c) ≤ Fintype.card ι * (n * M) + 1)
    (b' : LatticeLink (ι → ZMod N) ι) :
    ((minimizerParams n M K c b').card : ℝ) ≤ minimizerParamCount ι *
      (1 + torusDist (torusBlockIndex n N x) b'.site / M) := by
  have hn' : (n * M) * K = n * N := by rw [mul_assoc, hN]
  have hs : 0 < n * M := Nat.mul_pos (NeZero.pos n) hM
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set d := Fintype.card ι
  set δ := torusDist (torusBlockIndex n N x) b'.site
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  set corner := fineCorner (N := N) n M c
  -- the two path lengths
  have hD1 : torusDist (torusBlockCenter n N b'.site) corner ≤
      d * n + n * δ + d * (n * M) + 1 := by
    have := torusDist_torusBlockCenter_le_mul (n := n) x b'.site
    rw [torusDist_comm] at this
    linarith [torusDist_triangle (torusBlockCenter n N b'.site) x corner]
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

/-- **Few parameters per column**: if the cutoff of `c` does not vanish at the fine link `b`, the
parameters of the column `b'` are at most `n_P (1 + d(z, z') / M)`, `z` the block of `b`,
`z'` the initial site of `b'`. -/
theorem card_minimizerParams_le (hN : M * K = N) (hM : 0 < M)
    {c : ι → ZMod K} {b : LatticeLink (ι → ZMod (n * N)) ι} (h : linkCutoff n M c b ≠ 0)
    (b' : LatticeLink (ι → ZMod N) ι) :
    ((minimizerParams n M K c b').card : ℝ) ≤ minimizerParamCount ι *
      (1 + torusDist (torusBlockIndex n N b.site) b'.site / M) :=
  card_minimizerParams_le_of_torusDist_le hN hM (torusDist_le_of_linkCutoff_ne_zero hM h) b'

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

section Telescope

/-- **Telescoping along unit steps**: if every unit step from a site within `∑ |r_σ|` of `x`
changes `f` by at most `B`, then `‖f (x + r) - f x‖ ≤ (∑ |r_σ|) B`. -/
theorem norm_add_intCast_sub_le {E : Type*} [SeminormedAddCommGroup E] {m : ℕ} [NeZero m]
    (f : (ι → ZMod m) → E) (x : ι → ZMod m) (r : ι → ℤ) {B : ℝ}
    (hB : ∀ y ν, torusDist y x ≤ ∑ σ, ((r σ).natAbs : ℝ) → ‖f (y + Pi.single ν 1) - f y‖ ≤ B) :
    ‖f (x + fun σ ↦ (r σ : ZMod m)) - f x‖ ≤ (∑ σ, ((r σ).natAbs : ℝ)) * B := by
  induction hk : ∑ σ, (r σ).natAbs generalizing r with
  | zero =>
    have hr : ∀ σ, r σ = 0 := fun σ ↦ by
      have := (Finset.sum_eq_zero_iff.1 hk) σ (mem_univ σ)
      omega
    have h0 : (fun σ ↦ (r σ : ZMod m)) = 0 := funext fun σ ↦ by simp [hr σ]
    have h1 : ∑ σ, ((r σ).natAbs : ℝ) = 0 := by simp [hr]
    rw [h0, add_zero, sub_self, norm_zero, h1, zero_mul]
  | succ k ih =>
    obtain ⟨ν, hν⟩ : ∃ ν, r ν ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hk
    have hcast : ∑ σ, ((r σ).natAbs : ℝ) = k + 1 := by exact_mod_cast hk
    -- the step `r ↦ r'` changes the length by one
    have hstep : ∀ r' : ι → ℤ, (∀ σ, σ ≠ ν → r' σ = r σ) → (r' ν).natAbs + 1 = (r ν).natAbs →
        ∑ σ, (r' σ).natAbs = k := fun r' hr' hν' ↦ by
      have h1 := Fintype.sum_eq_add_sum_compl ν (fun σ ↦ (r' σ).natAbs)
      have h2 := Fintype.sum_eq_add_sum_compl ν (fun σ ↦ (r σ).natAbs)
      have h3 : ∑ σ ∈ ({ν}ᶜ : Finset ι), (r' σ).natAbs = ∑ σ ∈ ({ν}ᶜ : Finset ι), (r σ).natAbs :=
        sum_congr rfl fun σ hσ ↦ by
          rw [mem_compl, mem_singleton] at hσ
          rw [hr' σ hσ]
      omega
    have hcast' : ∀ r' : ι → ℤ, ∑ σ, (r' σ).natAbs = k → ∑ σ, ((r' σ).natAbs : ℝ) = k :=
      fun r' h ↦ by exact_mod_cast h
    have hB' : ∀ r' : ι → ℤ, ∑ σ, (r' σ).natAbs = k → ∀ y ν,
        torusDist y x ≤ ∑ σ, ((r' σ).natAbs : ℝ) → ‖f (y + Pi.single ν 1) - f y‖ ≤ B :=
      fun r' h y ν hy ↦ hB y ν (by rw [hcast' r' h] at hy; rw [hcast]; linarith)
    have hBnn : 0 ≤ B := (norm_nonneg _).trans (hB x ν (by
      rw [torusDist_self, hcast]; positivity))
    rcases lt_or_gt_of_ne hν with hneg | hpos
    · set r' : ι → ℤ := r + Pi.single ν 1
      have hk' := hstep r' (fun σ hσ ↦ by simp [r', Pi.single_eq_of_ne hσ])
        (by simp only [r', Pi.add_apply, Pi.single_eq_same]; omega)
      have hx : (x + fun σ ↦ (r' σ : ZMod m)) = (x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1 := by
        funext σ
        by_cases hσ : σ = ν
        · subst hσ; simp [r', add_assoc]
        · simp [r', Pi.single_eq_of_ne hσ]
      have h1 := hB (x + fun σ ↦ (r σ : ZMod m)) ν (torusDist_add_intCast_le x r)
      have h2 := ih r' (hB' r' hk') hk'
      rw [hcast' r' hk', hx] at h2
      calc ‖f (x + fun σ ↦ (r σ : ZMod m)) - f x‖
          ≤ ‖f (x + fun σ ↦ (r σ : ZMod m)) - f ((x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1)‖ +
            ‖f ((x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1) - f x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + k * B := by rw [norm_sub_rev]; exact add_le_add h1 h2
        _ = (∑ σ, ((r σ).natAbs : ℝ)) * B := by rw [hcast]; ring
    · set r' : ι → ℤ := r - Pi.single ν 1
      have hk' := hstep r' (fun σ hσ ↦ by simp [r', Pi.single_eq_of_ne hσ])
        (by simp only [r', Pi.sub_apply, Pi.single_eq_same]; omega)
      have hx : (x + fun σ ↦ (r σ : ZMod m)) = (x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1 := by
        funext σ
        by_cases hσ : σ = ν
        · subst hσ; simp [r', add_assoc]
        · simp [r', Pi.single_eq_of_ne hσ]
      have h1 := hB (x + fun σ ↦ (r' σ : ZMod m)) ν ((torusDist_add_intCast_le x r').trans
        (by rw [hcast' r' hk', hcast]; linarith))
      have h2 := ih r' (hB' r' hk') hk'
      rw [hcast' r' hk'] at h2
      rw [hx]
      calc ‖f ((x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1) - f x‖
          ≤ ‖f ((x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1) - f (x + fun σ ↦ (r' σ : ZMod m))‖ +
            ‖f (x + fun σ ↦ (r' σ : ZMod m)) - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + k * B := add_le_add h1 h2
        _ = (∑ σ, ((r σ).natAbs : ℝ)) * B := by rw [hcast]; ring

omit [LinearOrder ι] in
/-- **Blocking contracts distances**: `n d(⌊x⌋, ⌊y⌋) ≤ d(x, y) + d (n - 1)`. -/
theorem mul_torusDist_torusBlockIndex_le {n N : ℕ} [NeZero n] [NeZero N]
    (x y : ι → ZMod (n * N)) :
    n * torusDist (torusBlockIndex n N x) (torusBlockIndex n N y) ≤
      torusDist x y + Fintype.card ι * (n - 1) := by
  rw [torusDist, torusDist, mul_sum, ← nsmul_eq_mul (Fintype.card ι), ← card_univ, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  have h := mul_natAbs_valMinAbs_torusBlockIndex_sub_le (L := n) (N := N) x y μ
  have hn : 1 ≤ n := NeZero.pos n
  have h' : ((n * (torusBlockIndex n N x μ - torusBlockIndex n N y μ).valMinAbs.natAbs : ℕ) : ℝ) ≤
      (((x μ - y μ).valMinAbs.natAbs + (n - 1) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast [Nat.cast_sub hn] at h'
  exact h'

end Telescope

omit [LinearOrder ι] in
/-- The sup-norm decay dominates the `ℓ¹` decay at the rate divided by `d + 1`. -/
theorem exp_neg_mul_norm_le_exp_neg_mul_torusDist {M : ℕ} {γ γ' : ℝ} (hγ : 0 ≤ γ)
    (hγγ' : γ * (Fintype.card ι + 1) ≤ γ') (x y : ι → ZMod M) :
    Real.exp (-(γ' * ‖fun σ ↦ (x σ - y σ).valMinAbs‖)) ≤ Real.exp (-(γ * torusDist x y)) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  have h1 := torusDist_le_card_mul_norm x y
  have h2 : 0 ≤ ‖fun σ ↦ (x σ - y σ).valMinAbs‖ := norm_nonneg _
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc γ * torusDist x y ≤ γ * (Fintype.card ι * ‖fun σ ↦ (x σ - y σ).valMinAbs‖) :=
        mul_le_mul_of_nonneg_left h1 hγ
    _ ≤ γ' * ‖fun σ ↦ (x σ - y σ).valMinAbs‖ := by nlinarith

omit [LinearOrder ι] in
/-- **Blocks of nearby sites are near**: `d(⌊p⌋, z') ≤ d(⌊y⌋, z') + d(p, y) / n + d`. -/
theorem torusDist_torusBlockIndex_le_add {n N : ℕ} [NeZero n] [NeZero N]
    (p y : ι → ZMod (n * N)) (z' : ι → ZMod N) :
    torusDist (torusBlockIndex n N p) z' ≤
      torusDist (torusBlockIndex n N y) z' + torusDist p y / n + Fintype.card ι := by
  have h := mul_torusDist_torusBlockIndex_le p y
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have htri := torusDist_triangle (torusBlockIndex n N p) (torusBlockIndex n N y) z'
  have hD : torusDist (torusBlockIndex n N p) (torusBlockIndex n N y) ≤
      torusDist p y / n + Fintype.card ι := by
    rw [div_add' _ _ _ hn.ne', le_div_iff₀ hn]
    nlinarith
  linarith

section WeightRegularity

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

variable (n M K) in
/-- **The corners near a fine site**: within `n M` of the site in every direction. -/
noncomputable def nearCorners (x : ι → ZMod (n * N)) : Finset (ι → ZMod K) :=
  univ.filter fun c ↦ ∀ ν, circleDist (x ν - fineCorner n M c ν) < n * M

/-- At most `2^d` corners are near a site. -/
theorem card_nearCorners_le (hN : M * K = N) (hM : 0 < M) (hK : 2 ≤ K) (x : ι → ZMod (n * N)) :
    #(nearCorners n M K x) ≤ 2 ^ Fintype.card ι := by
  have hn' : (n * M) * K = n * N := by rw [mul_assoc, hN]
  have hs : 0 < n * M := Nat.mul_pos (NeZero.pos n) hM
  set q : ι → ZMod K := fun ν ↦ (((x ν).val / (n * M) : ℕ) : ZMod K)
  have hsub : nearCorners n M K x ⊆
      Fintype.piFinset fun ν ↦ ({q ν, q ν + 1} : Finset (ZMod K)) := by
    intro c hc
    rw [nearCorners, mem_filter] at hc
    rw [Fintype.mem_piFinset]
    intro ν
    by_contra hmem
    simp only [mem_insert, mem_singleton, not_or] at hmem
    have h3 := (circleDist_sub_cubeCorner hn' hs hK (x ν)).2.2 (c ν) hmem.1 hmem.2
    have h4 := hc.2 ν
    simp only [fineCorner] at h4
    omega
  calc #(nearCorners n M K x)
      ≤ #(Fintype.piFinset fun ν ↦ ({q ν, q ν + 1} : Finset (ZMod K))) := card_le_card hsub
    _ = ∏ ν, #({q ν, q ν + 1} : Finset (ZMod K)) := Fintype.card_piFinset _
    _ ≤ ∏ _ν : ι, 2 := prod_le_prod fun ν _ ↦ (card_insert_le _ _).trans (by simp)
    _ = 2 ^ Fintype.card ι := by rw [prod_const, card_univ]

omit [NeZero n] [NeZero N] in
/-- A corner whose partition function does not vanish within `3` of `x` is near `x`
(for `n M ≥ 9`). -/
theorem mem_nearCorners_of_cubePartition_ne_zero (h9 : 9 ≤ n * M) {x y : ι → ZMod (n * N)}
    (hxy : torusDist y x ≤ 3) {c : ι → ZMod K} (h : cubePartition (n * M) c y ≠ 0) :
    c ∈ nearCorners n M K x := by
  rw [nearCorners, mem_filter]
  refine ⟨mem_univ _, fun ν ↦ ?_⟩
  have hs : 0 < n * M := by omega
  have hyν : (circleDist (y ν - fineCorner n M c ν) : ℝ) < 2 * ((n * M : ℕ) : ℝ) / 3 := by
    by_contra hle
    exact h (cubePartition_eq_zero_of_le (n * M) hs c (μ := ν) (not_lt.1 hle))
  have hxy' : (circleDist (x ν - y ν) : ℝ) ≤ 3 := by
    have : ((circleDist (y ν - x ν) : ℕ) : ℝ) ≤ torusDist y x :=
      single_le_sum (f := fun ν ↦ ((y ν - x ν).valMinAbs.natAbs : ℝ))
        (fun _ _ ↦ by positivity) (mem_univ ν)
    rw [← neg_sub, circleDist_neg]
    linarith
  have htri : circleDist (x ν - fineCorner n M c ν) ≤
      circleDist (x ν - y ν) + circleDist (y ν - fineCorner n M c ν) := by
    have h := ZMod.natAbs_valMinAbs_add_le (x ν - y ν) (y ν - fineCorner n M c ν)
    rw [sub_add_sub_cancel] at h
    exact h.trans (Int.natAbs_add_le _ _)
  have h9' : (9 : ℝ) ≤ ((n * M : ℕ) : ℝ) := by exact_mod_cast h9
  have htri' := (Nat.cast_le (α := ℝ)).2 htri
  push_cast at htri'
  have : (circleDist (x ν - fineCorner n M c ν) : ℝ) < ((n * M : ℕ) : ℝ) := by linarith
  exact_mod_cast this

/-- A corner whose row cutoff does not vanish at a link based within `2` of `x` is near `x`. -/
theorem mem_nearCorners_of_linkCutoff_ne_zero (h9 : 9 ≤ n * M) {x y : ι → ZMod (n * N)}
    (hxy : torusDist y x ≤ 2) {c : ι → ZMod K} {μ : ι} (h : linkCutoff n M c ⟨y, μ⟩ ≠ 0) :
    c ∈ nearCorners n M K x := by
  by_cases h1 : cubePartition (n * M) c y = 0
  · have h2 : cubePartition (n * M) c (y + Pi.single μ 1) ≠ 0 := by
      intro h2; apply h; simp [linkCutoff, h1, h2]
    refine mem_nearCorners_of_cubePartition_ne_zero h9 ?_ h2
    have := torusDist_add_single_le y μ
    rw [torusDist_comm] at this
    linarith [torusDist_triangle (y + Pi.single μ 1) y x]
  · exact mem_nearCorners_of_cubePartition_ne_zero h9 (by linarith) h1

/-- **The product bound** (MBM1 (photon-weakening-product-bound)): on the polydisc `‖s_a‖ ≤ R`,
`R ≥ 1`, a product over at most `m (1 + δ / M)` parameters is at most `R^m e^{γ δ / 2}` when
`m log R ≤ γ M / 2`. -/
theorem norm_prod_le_pow_mul_exp {α : Type*} {P : Finset α} {s : α → ℂ} {R γ δ : ℝ} {m : ℕ}
    (hR : 1 ≤ R) (hs : ∀ a ∈ P, ‖s a‖ ≤ R) (hM : 0 < M) (hδ : 0 ≤ δ)
    (hRγ : m * Real.log R ≤ γ / 2 * M) (hP : (#P : ℝ) ≤ m * (1 + δ / M)) :
    ‖∏ a ∈ P, s a‖ ≤ R ^ m * Real.exp (γ / 2 * δ) := by
  have hR0 : 0 < R := by linarith
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hpow : ∀ k : ℕ, R ^ k = Real.exp (k * Real.log R) := fun k ↦ by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hR0, mul_comm]
  calc ‖∏ a ∈ P, s a‖ ≤ R ^ #P := by
        rw [norm_prod]
        exact (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hs).trans (le_of_eq (prod_const R))
    _ = Real.exp (#P * Real.log R) := hpow _
    _ ≤ Real.exp (m * Real.log R + γ / 2 * δ) := by
        refine Real.exp_le_exp.2 ?_
        have h1 := mul_le_mul_of_nonneg_right hP hlogR
        have h2 : m * Real.log R * (δ / M) ≤ γ / 2 * δ := by
          calc m * Real.log R * (δ / M) ≤ γ / 2 * M * (δ / M) :=
                mul_le_mul_of_nonneg_right hRγ (div_nonneg hδ hMR.le)
            _ = γ / 2 * δ := by field_simp
        nlinarith
    _ = R ^ m * Real.exp (γ / 2 * δ) := by rw [Real.exp_add, hpow]

/-- **The column products near a site**: for a corner near `x`, the product over the parameters
of the column `b'` is at most `R^{n_P} e^{γ d(z, z') / 2}`, `z` the block of `x`. -/
theorem norm_prod_minimizerParams_le (hN : M * K = N) (hM : 0 < M) {R γ : ℝ} (hR : 1 ≤ R)
    {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : minimizerParamCount ι * Real.log R ≤ γ / 2 * M) {x : ι → ZMod (n * N)}
    {c : ι → ZMod K} (hc : c ∈ nearCorners n M K x) (b' : LatticeLink (ι → ZMod N) ι) :
    ‖∏ a ∈ minimizerParams n M K c b', s a‖ ≤ R ^ minimizerParamCount ι *
      Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site) := by
  rw [nearCorners, mem_filter] at hc
  have hcorner : torusDist x (fineCorner n M c) ≤ Fintype.card ι * (n * M) + 1 := by
    rw [torusDist]
    have : ∑ ν, (((x ν - fineCorner n M c ν).valMinAbs.natAbs : ℕ) : ℝ) ≤
        ∑ _ν : ι, ((n * M : ℕ) : ℝ) :=
      sum_le_sum fun ν _ ↦ by exact_mod_cast (hc.2 ν).le
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    push_cast at this
    linarith
  exact norm_prod_le_pow_mul_exp hR (fun a _ ↦ hs a) hM (torusDist_nonneg' _ _) hRγ
    (card_minimizerParams_le_of_torusDist_le hN hM hcorner b')

/-- Near `x`, the weight is a sum over the corners near `x`. -/
theorem minimizerWeight_eq_sum_nearCorners (h9 : 9 ≤ n * M) {x y : ι → ZMod (n * N)}
    (hxy : torusDist y x ≤ 2) (s : (ι → ZMod K) → ℂ) (μ : ι) (b' : LatticeLink (ι → ZMod N) ι) :
    minimizerWeight n M K s ⟨y, μ⟩ b' = ∑ c ∈ nearCorners n M K x,
      (linkCutoff n M c ⟨y, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a := by
  rw [minimizerWeight]
  refine (sum_subset (subset_univ _) fun c _ hc ↦ ?_).symm
  have h0 : linkCutoff n M c ⟨y, μ⟩ = 0 := by
    by_contra h0
    exact hc (mem_nearCorners_of_linkCutoff_ne_zero h9 hxy h0)
  rw [h0, Complex.ofReal_zero, zero_mul]

/-- **The weight near a site**: at links based within `2` of `x`, the weight is at most
`R^{n_P} e^{γ d(z, z') / 2}`. -/
theorem norm_minimizerWeight_le_of_torusDist_le (hN : M * K = N) (h9 : 9 ≤ n * M) (hM : 0 < M)
    (hK : 2 ≤ K) {R γ : ℝ} (hR : 1 ≤ R) {s : (ι → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : minimizerParamCount ι * Real.log R ≤ γ / 2 * M) {x y : ι → ZMod (n * N)}
    (hxy : torusDist y x ≤ 2) (μ : ι) (b' : LatticeLink (ι → ZMod N) ι) :
    ‖minimizerWeight n M K s ⟨y, μ⟩ b'‖ ≤ R ^ minimizerParamCount ι *
      Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site) := by
  set P := R ^ minimizerParamCount ι * Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)
  rw [minimizerWeight_eq_sum_nearCorners h9 hxy]
  calc ‖∑ c ∈ nearCorners n M K x,
        (linkCutoff n M c ⟨y, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a‖
      ≤ ∑ c ∈ nearCorners n M K x, linkCutoff n M c ⟨y, μ⟩ * P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (linkCutoff_nonneg c _)]
        exact mul_le_mul_of_nonneg_left (norm_prod_minimizerParams_le hN hM hR hs hRγ hc b')
          (linkCutoff_nonneg c _)
    _ ≤ ∑ c, linkCutoff n M c ⟨y, μ⟩ * P :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦
          mul_nonneg (linkCutoff_nonneg c _) (by positivity)
    _ = P := by rw [← sum_mul, sum_linkCutoff_eq_one hN hM hK, one_mul]

/-- **The row cutoffs are Lipschitz**: `|ζ_c(b + e_α) - ζ_c(b)| ≤ C / (n M)`. -/
theorem exists_abs_linkCutoff_add_single_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n N M K : ℕ} [NeZero n] [NeZero N], M * K = N → 3 ≤ n * M → 2 ≤ K →
      ∀ (c : ι → ZMod K) (x : ι → ZMod (n * N)) (μ α : ι),
        |linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ - linkCutoff n M c ⟨x, μ⟩| ≤ C / (n * M) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_cubePartition_add_single_sub_le (ι := ι)
  refine ⟨C, hC0, fun {n N M K} _ _ hN h3 hK c x μ α ↦ ?_⟩
  have h2s : 2 * (n * M) ≤ n * N := by
    rw [← hN, ← mul_assoc]
    nlinarith
  have h1 := hC h3 h2s c x α
  have h2 := hC h3 h2s c (x + Pi.single μ 1) α
  simp only [linkCutoff]
  have e : (cubePartition (n * M) c (x + Pi.single α 1) +
      cubePartition (n * M) c (x + Pi.single α 1 + Pi.single μ 1)) / 2 -
      (cubePartition (n * M) c x + cubePartition (n * M) c (x + Pi.single μ 1)) / 2 =
      ((cubePartition (n * M) c (x + Pi.single α 1) - cubePartition (n * M) c x) +
        (cubePartition (n * M) c (x + Pi.single μ 1 + Pi.single α 1) -
          cubePartition (n * M) c (x + Pi.single μ 1))) / 2 := by
    rw [add_right_comm x (Pi.single μ 1)]
    ring
  rw [e, abs_div, abs_two]
  push_cast at h1 h2
  have := abs_add_le (cubePartition (n * M) c (x + Pi.single α 1) - cubePartition (n * M) c x)
    (cubePartition (n * M) c (x + Pi.single μ 1 + Pi.single α 1) -
      cubePartition (n * M) c (x + Pi.single μ 1))
  rw [div_le_iff₀ two_pos]
  have hC' : C / (n * M) * 2 = C / (n * M) + C / (n * M) := by ring
  linarith

/-- **The mixed second differences of the row cutoffs** are at most `C / (n M)²`. -/
theorem exists_abs_linkCutoff_second_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n N M K : ℕ} [NeZero n] [NeZero N], M * K = N → 6 ≤ n * M → 2 ≤ K →
      ∀ (c : ι → ZMod K) (x : ι → ZMod (n * N)) (μ α β : ι),
        |linkCutoff n M c ⟨x + Pi.single α 1 + Pi.single β 1, μ⟩ -
            linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ - linkCutoff n M c ⟨x + Pi.single β 1, μ⟩ +
            linkCutoff n M c ⟨x, μ⟩| ≤ C / (n * M) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_cubePartition_second_le (ι := ι)
  refine ⟨C, hC0, fun {n N M K} _ _ hN h6 hK c x μ α β ↦ ?_⟩
  have h2s : 2 * (n * M) ≤ n * N := by
    rw [← hN, ← mul_assoc]
    nlinarith
  have h1 := hC h6 h2s c x α β
  have h2 := hC h6 h2s c (x + Pi.single μ 1) α β
  set f := cubePartition (n * M) c (n := n * N)
  have e1 : x + Pi.single μ 1 + Pi.single α 1 + Pi.single β 1 =
      x + Pi.single α 1 + Pi.single β 1 + Pi.single μ 1 := by abel
  have e2 : x + Pi.single μ 1 + Pi.single α 1 = x + Pi.single α 1 + Pi.single μ 1 := by abel
  have e3 : x + Pi.single μ 1 + Pi.single β 1 = x + Pi.single β 1 + Pi.single μ 1 := by abel
  rw [e1, e2, e3] at h2
  simp only [linkCutoff]
  have e : (f (x + Pi.single α 1 + Pi.single β 1) +
      f (x + Pi.single α 1 + Pi.single β 1 + Pi.single μ 1)) / 2 -
      (f (x + Pi.single α 1) + f (x + Pi.single α 1 + Pi.single μ 1)) / 2 -
      (f (x + Pi.single β 1) + f (x + Pi.single β 1 + Pi.single μ 1)) / 2 +
      (f x + f (x + Pi.single μ 1)) / 2 =
      ((f (x + Pi.single α 1 + Pi.single β 1) - f (x + Pi.single α 1) -
          f (x + Pi.single β 1) + f x) +
        (f (x + Pi.single α 1 + Pi.single β 1 + Pi.single μ 1) -
          f (x + Pi.single α 1 + Pi.single μ 1) - f (x + Pi.single β 1 + Pi.single μ 1) +
          f (x + Pi.single μ 1))) / 2 := by ring
  rw [e, abs_div, abs_two, div_le_iff₀ two_pos]
  push_cast at h1 h2
  have := abs_add_le (f (x + Pi.single α 1 + Pi.single β 1) - f (x + Pi.single α 1) -
          f (x + Pi.single β 1) + f x)
    (f (x + Pi.single α 1 + Pi.single β 1 + Pi.single μ 1) -
          f (x + Pi.single α 1 + Pi.single μ 1) - f (x + Pi.single β 1 + Pi.single μ 1) +
          f (x + Pi.single μ 1))
  have hC' : C / (n * M) ^ 2 * 2 = C / (n * M) ^ 2 + C / (n * M) ^ 2 := by ring
  linarith

omit [LinearOrder ι] in
theorem torusDist_add_single_add_single_le {m : ℕ} [NeZero m] (x : ι → ZMod m) (α β : ι)
    [DecidableEq ι] : torusDist (x + Pi.single α 1 + Pi.single β 1) x ≤ 2 := by
  have h1 := torusDist_add_single_le x α
  have h2 := torusDist_add_single_le (x + Pi.single α 1) β
  rw [torusDist_comm] at h1 h2
  linarith [torusDist_triangle (x + Pi.single α 1 + Pi.single β 1) (x + Pi.single α 1) x]

/-- **The weight is Lipschitz near a site**:
`‖w(b + e_α) - w(b)‖ ≤ C / (n M) · R^{n_P} e^{γ d(z, z') / 2}`. -/
theorem exists_norm_minimizerWeight_add_single_sub_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K], M * K = N → 9 ≤ n * M → 2 ≤ K →
      ∀ {R γ : ℝ}, 1 ≤ R → ∀ {s : (ι → ZMod K) → ℂ}, (∀ a, ‖s a‖ ≤ R) →
      minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ (x : ι → ZMod (n * N)) (μ α : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖minimizerWeight n M K s ⟨x + Pi.single α 1, μ⟩ b' - minimizerWeight n M K s ⟨x, μ⟩ b'‖ ≤
          C / (n * M) * (R ^ minimizerParamCount ι *
            Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_linkCutoff_add_single_sub_le (ι := ι)
  refine ⟨2 ^ Fintype.card ι * C, by positivity,
    fun {n N M K} _ _ _ hN h9 hK R γ hR s hs hRγ x μ α b' ↦ ?_⟩
  have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
  set P := R ^ minimizerParamCount ι *
    Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)
  have hP : 0 ≤ P := by have : (0 : ℝ) ≤ R := by linarith
                        positivity
  have hd1 : torusDist (x + Pi.single α 1) x ≤ 2 := by
    have := torusDist_add_single_le x α
    rw [torusDist_comm] at this
    linarith
  have hd0 : torusDist x x ≤ 2 := by rw [torusDist_self]; norm_num
  rw [minimizerWeight_eq_sum_nearCorners h9 hd1, minimizerWeight_eq_sum_nearCorners h9 hd0,
    ← sum_sub_distrib]
  have hnM : (0 : ℝ) < n * M := by
    have : (0 : ℝ) < ((n * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n * M)
    simpa using this
  calc ‖∑ c ∈ nearCorners n M K x, ((linkCutoff n M c ⟨x + Pi.single α 1, μ⟩ : ℂ) *
        ∏ a ∈ minimizerParams n M K c b', s a -
        (linkCutoff n M c ⟨x, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a)‖
      ≤ ∑ c ∈ nearCorners n M K x, C / (n * M) * P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hC hN (by omega) hK c x μ α)
          (norm_prod_minimizerParams_le hN hM hR hs hRγ hc b') (norm_nonneg _)
          (div_nonneg hC0 hnM.le)
    _ = #(nearCorners n M K x) * (C / (n * M) * P) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * (C / (n * M) * P) := by
        gcongr
        exact_mod_cast card_nearCorners_le hN hM hK x
    _ = 2 ^ Fintype.card ι * C / (n * M) * P := by ring

/-- **The mixed second differences of the weight** are at most
`C / (n M)² · R^{n_P} e^{γ d(z, z') / 2}`. -/
theorem exists_norm_minimizerWeight_second_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K], M * K = N → 9 ≤ n * M → 2 ≤ K →
      ∀ {R γ : ℝ}, 1 ≤ R → ∀ {s : (ι → ZMod K) → ℂ}, (∀ a, ‖s a‖ ≤ R) →
      minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ (x : ι → ZMod (n * N)) (μ α β : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖minimizerWeight n M K s ⟨x + Pi.single α 1 + Pi.single β 1, μ⟩ b' -
            minimizerWeight n M K s ⟨x + Pi.single α 1, μ⟩ b' -
            minimizerWeight n M K s ⟨x + Pi.single β 1, μ⟩ b' +
            minimizerWeight n M K s ⟨x, μ⟩ b'‖ ≤
          C / (n * M) ^ 2 * (R ^ minimizerParamCount ι *
            Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_linkCutoff_second_le (ι := ι)
  refine ⟨2 ^ Fintype.card ι * C, by positivity,
    fun {n N M K} _ _ _ hN h9 hK R γ hR s hs hRγ x μ α β b' ↦ ?_⟩
  have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
  set P := R ^ minimizerParamCount ι *
    Real.exp (γ / 2 * torusDist (torusBlockIndex n N x) b'.site)
  have hdist : ∀ γ' : ι, torusDist (x + Pi.single γ' 1) x ≤ 2 := fun γ' ↦ by
    have := torusDist_add_single_le x γ'
    rw [torusDist_comm] at this
    linarith
  have hd0 : torusDist x x ≤ 2 := by rw [torusDist_self]; norm_num
  rw [minimizerWeight_eq_sum_nearCorners h9 (torusDist_add_single_add_single_le x α β),
    minimizerWeight_eq_sum_nearCorners h9 (hdist α),
    minimizerWeight_eq_sum_nearCorners h9 (hdist β), minimizerWeight_eq_sum_nearCorners h9 hd0,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  have hnM : (0 : ℝ) < n * M := by
    have : (0 : ℝ) < ((n * M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n * M)
    simpa using this
  calc _ ≤ ∑ c ∈ nearCorners n M K x, C / (n * M) ^ 2 * P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        have e : ∀ a b c d Q : ℂ, a * Q - b * Q - c * Q + d * Q = (a - b - c + d) * Q :=
          fun _ _ _ _ _ ↦ by ring
        rw [e, norm_mul]
        have h1 := hC hN (by omega) hK c x μ α β
        refine mul_le_mul ?_ (norm_prod_minimizerParams_le hN hM hR hs hRγ hc b') (norm_nonneg _)
          (div_nonneg hC0 (by positivity))
        push_cast [← Complex.ofReal_sub, ← Complex.ofReal_add]
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact h1
    _ = #(nearCorners n M K x) * (C / (n * M) ^ 2 * P) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ Fintype.card ι * (C / (n * M) ^ 2 * P) := by
        gcongr
        exact_mod_cast card_nearCorners_le hN hM hK x
    _ = 2 ^ Fintype.card ι * C / (n * M) ^ 2 * P := by ring

end WeightRegularity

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

section KernelRegularity

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

/-- The discrete product rule for the weakened kernel:
`n (H(s)(b + e) - H(s)(b)) = n (H(b + e) - H(b)) w(b + e) + H(b) n (w(b + e) - w(b))`. -/
theorem mul_sub_weakenedLineMinimizer_eq (s : (ι → ZMod K) → ℂ) (y y' : ι → ZMod (n * N))
    (μ : ι) (b' : LatticeLink (ι → ZMod N) ι) :
    (n : ℂ) * (weakenedLineMinimizer n M K s ⟨y', μ⟩ b' - weakenedLineMinimizer n M K s ⟨y, μ⟩ b') =
      ((n * ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y', μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single b' 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩) : ℝ) : ℂ) *
        minimizerWeight n M K s ⟨y', μ⟩ b' +
      ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩ : ℂ) *
        ((n : ℂ) * (minimizerWeight n M K s ⟨y', μ⟩ b' - minimizerWeight n M K s ⟨y, μ⟩ b')) := by
  have e : ∀ x : ι → ZMod (n * N), weakenedLineMinimizer n M K s ⟨x, μ⟩ b' =
      ((lineLandauMinimizer n N 1 (Pi.single b' 1) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨x, μ⟩ : ℂ) * minimizerWeight n M K s ⟨x, μ⟩ b' :=
    fun _ ↦ rfl
  rw [e, e]
  push_cast
  ring

/-- **The first differences of the weakened kernel decay**, uniformly in the odd side and the
torus (MBM1 (photon-weakened-regularity), first kernel): on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`,
`n_P log R ≤ γ M / 2`, `n M ≥ 9`,
`‖n (H(s)(b + e_α, b') - H(s)(b, b'))‖ ≤ C n⁻¹ R^{n_P} e^{-γ d(z, z') / 2}`. -/
theorem exists_norm_mul_sub_weakenedLineMinimizer_le :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], Odd n → M * K = N →
      9 ≤ n * M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (y : ι → ZMod (n * N)) (μ α : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖(n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ b' -
            weakenedLineMinimizer n M K s ⟨y, μ⟩ b')‖ ≤
          C * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι *
            Real.exp (-(γ / 2 * torusDist (torusBlockIndex n N y) b'.site)) := by
  obtain ⟨C₀, γ₀, hγ₀, hH⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, hD⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨Cw, hCw0, hW⟩ := exists_norm_minimizerWeight_add_single_sub_le (ι := ι)
  have hd1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  set γ := min γ₀ γ₁ / (Fintype.card ι + 1)
  have hγ : 0 < γ := div_pos (lt_min hγ₀ hγ₁) hd1
  have hγ₀' : γ * (Fintype.card ι + 1) ≤ γ₀ := by
    simp only [γ]; rw [div_mul_cancel₀ _ hd1.ne']; exact min_le_left _ _
  have hγ₁' : γ * (Fintype.card ι + 1) ≤ γ₁ := by
    simp only [γ]; rw [div_mul_cancel₀ _ hd1.ne']; exact min_le_right _ _
  refine ⟨max C₁ 0 + max C₀ 0 * Cw, γ, hγ,
    fun n N M K _ _ _ hn hN h9 hK R hR hRγ s hs y μ α b' ↦ ?_⟩
  obtain ⟨z', ν⟩ := b'
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
    exact_mod_cast this
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  set δ := torusDist (torusBlockIndex n N y) z'
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  set P := R ^ minimizerParamCount ι * Real.exp (γ / 2 * δ)
  have hR0 : 0 ≤ R := by linarith
  have hP : 0 ≤ P := by positivity
  set E := Real.exp (-(γ * δ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  -- the four factors
  have hDb : |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y + Pi.single α 1, μ⟩ -
      (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤ max C₁ 0 * (n : ℝ)⁻¹ * E :=
    (hD n N hn z' ν y μ α).trans (by
      gcongr
      · exact le_max_left _ _
      · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₁' _ _)
  have hHb : |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤ max C₀ 0 * (n : ℝ)⁻¹ * E :=
    (hH n N hn z' ν y μ).trans (by
      gcongr
      · exact le_max_left _ _
      · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₀' _ _)
  have hwb : ‖minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩‖ ≤ P := by
    refine norm_minimizerWeight_le_of_torusDist_le hN h9
      (Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9) hK hR hs hRγ (x := y) ?_ μ ⟨z', ν⟩
    have := torusDist_add_single_le y α
    rw [torusDist_comm] at this
    linarith
  have hdw : ‖(n : ℂ) * (minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
      minimizerWeight n M K s ⟨y, μ⟩ ⟨z', ν⟩)‖ ≤ Cw * P := by
    rw [norm_mul, Complex.norm_natCast]
    have h := hW hN h9 hK hR hs hRγ y μ α ⟨z', ν⟩
    calc (n : ℝ) * ‖minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
          minimizerWeight n M K s ⟨y, μ⟩ ⟨z', ν⟩‖ ≤ n * (Cw / (n * M) * P) :=
          mul_le_mul_of_nonneg_left h hnR.le
      _ = Cw / M * P := by field_simp
      _ ≤ Cw * P := by
          gcongr
          exact div_le_self hCw0 hM1
  rw [mul_sub_weakenedLineMinimizer_eq]
  have hexp : E * P = R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ)) := by
    simp only [E, P]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  calc _ ≤ ‖((n * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y + Pi.single α 1, μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩) : ℝ) : ℂ) *
        minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩‖ +
      ‖((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩ : ℂ) *
        ((n : ℂ) * (minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
          minimizerWeight n M K s ⟨y, μ⟩ ⟨z', ν⟩))‖ := norm_add_le _ _
    _ ≤ (max C₁ 0 * (n : ℝ)⁻¹ * E) * P + (max C₀ 0 * (n : ℝ)⁻¹ * E) * (Cw * P) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
        exact add_le_add (mul_le_mul hDb hwb (norm_nonneg _) (by positivity))
          (mul_le_mul hHb hdw (norm_nonneg _) (by positivity))
    _ = (max C₁ 0 + max C₀ 0 * Cw) * (n : ℝ)⁻¹ * (E * P) := by ring
    _ = _ := by rw [hexp]; ring

/-- **The Hölder differences of the weakened kernel decay**, uniformly in the odd side and the
torus (MBM1 (photon-weakened-regularity), Hölder kernel): for `0 ≤ θ < 1` and a displacement `r`
of length `|r| ≤ n` (one coarse unit), on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`,
`n_P log R ≤ γ M / 2`, `n M ≥ 9`,
`‖n (H(s)(b + r + e_α) - H(s)(b + r)) - n (H(s)(b + e_α) - H(s)(b))‖ ≤
C n⁻¹ (|r| / n)^θ R^{n_P} e^{-γ d(z, z') / 2}`. -/
theorem exists_norm_sub_mul_sub_weakenedLineMinimizer_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], Odd n → M * K = N →
      9 ≤ n * M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
      ∀ (y : ι → ZMod (n * N)) (r : ι → ℤ), ∑ σ, |(r σ : ℝ)| ≤ n →
      ∀ (μ α : ι) (b' : LatticeLink (ι → ZMod N) ι),
        ‖(n : ℂ) * (weakenedLineMinimizer n M K s
              ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ b' -
            weakenedLineMinimizer n M K s ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ b') -
          (n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ b' -
            weakenedLineMinimizer n M K s ⟨y, μ⟩ b')‖ ≤
          C * (n : ℝ)⁻¹ * ((∑ σ, |(r σ : ℝ)|) / n) ^ θ * R ^ minimizerParamCount ι *
            Real.exp (-(γ / 2 * torusDist (torusBlockIndex n N y) b'.site)) := by
  obtain ⟨C₀, γ₀, hγ₀, hH⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, hD⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, hHo⟩ :=
    exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le (ι := ι) hθ0 hθ1
  obtain ⟨Cw, hCw0, hW⟩ := exists_norm_minimizerWeight_add_single_sub_le (ι := ι)
  obtain ⟨Cw2, hCw20, hW2⟩ := exists_norm_minimizerWeight_second_le (ι := ι)
  have hd1 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  set γ := min (min γ₀ γ₁) (min γ₂ 1) / (Fintype.card ι + 1)
  have hγm : 0 < min (min γ₀ γ₁) (min γ₂ 1) := lt_min (lt_min hγ₀ hγ₁) (lt_min hγ₂ one_pos)
  have hγ : 0 < γ := div_pos hγm hd1
  have hγ' : γ * (Fintype.card ι + 1) = min (min γ₀ γ₁) (min γ₂ 1) := by
    simp only [γ]; rw [div_mul_cancel₀ _ hd1.ne']
  have hγ₀' : γ * (Fintype.card ι + 1) ≤ γ₀ := by
    rw [hγ']; exact (min_le_left _ _).trans (min_le_left _ _)
  have hγ₁' : γ * (Fintype.card ι + 1) ≤ γ₁ := by
    rw [hγ']; exact (min_le_left _ _).trans (min_le_right _ _)
  have hγ₂' : γ * (Fintype.card ι + 1) ≤ γ₂ := by
    rw [hγ']; exact (min_le_right _ _).trans (min_le_left _ _)
  have hγ1 : γ ≤ 1 := by
    have : γ * (Fintype.card ι + 1) ≤ 1 := by
      rw [hγ']; exact (min_le_right _ _).trans (min_le_right _ _)
    nlinarith
  set F := Real.exp (Fintype.card ι + 2)
  have hF1 : 1 ≤ F := Real.one_le_exp (by positivity)
  refine ⟨F ^ 2 * (max C₂ 0 + max C₁ 0 * Cw + max C₁ 0 * Cw + max C₀ 0 * Cw2), γ, hγ,
    fun n N M K _ _ _ hn hN h9 hK R hR hRγ s hs y r hr μ α b' ↦ ?_⟩
  obtain ⟨z', ν⟩ := b'
  have hM0 : 0 < M := Nat.pos_of_ne_zero fun h ↦ by simp [h] at h9
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hnR : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hnM : (0 : ℝ) < n * M := by positivity
  set rZ : ι → ZMod (n * N) := fun σ ↦ (r σ : ZMod (n * N))
  set ℓ := ∑ σ, |(r σ : ℝ)|
  have hℓ0 : 0 ≤ ℓ := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hℓnat : ∑ σ, ((r σ).natAbs : ℝ) = ℓ := by
    simp only [ℓ, Nat.cast_natAbs, Int.cast_abs]
  set ρ := ℓ / n
  have hρ0 : 0 ≤ ρ := div_nonneg hℓ0 hnR.le
  have hρ1 : ρ ≤ 1 := by rw [div_le_one hnR]; exact hr
  have hρθ : ρ ≤ ρ ^ θ := Real.self_le_rpow_of_le_one hρ0 hρ1 hθ1.le
  have hρθ0 : 0 ≤ ρ ^ θ := Real.rpow_nonneg hρ0 _
  have hR0 : 0 ≤ R := by linarith
  set δ := torusDist (torusBlockIndex n N y) z'
  have hδ : 0 ≤ δ := torusDist_nonneg' _ _
  set P := R ^ minimizerParamCount ι * Real.exp (γ / 2 * δ)
  have hP : 0 ≤ P := by positivity
  set E := Real.exp (-(γ * δ))
  have hE : 0 ≤ E := (Real.exp_pos _).le
  -- shifting the base point by at most `n + 1`
  have hshift : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 →
      torusDist (torusBlockIndex n N p) z' ≤ δ + (Fintype.card ι + 2) ∧
        δ ≤ torusDist (torusBlockIndex n N p) z' + (Fintype.card ι + 2) := fun p hp ↦ by
    have h1 := torusDist_torusBlockIndex_le_add p y z'
    have h2 := torusDist_torusBlockIndex_le_add y p z'
    rw [torusDist_comm y p] at h2
    have h3 : torusDist p y / n ≤ 2 := by
      rw [div_le_iff₀ hnR]; linarith
    constructor <;> linarith
  have hPp : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 →
      R ^ minimizerParamCount ι * Real.exp (γ / 2 * torusDist (torusBlockIndex n N p) z') ≤
        F * P := fun p hp ↦ by
    have h := (hshift p hp).1
    simp only [P, F]
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    nlinarith
  have hEp : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 →
      Real.exp (-(γ * torusDist (torusBlockIndex n N p) z')) ≤ F * E := fun p hp ↦ by
    have h := (hshift p hp).2
    simp only [E, F]
    rw [← Real.exp_add]
    gcongr
    nlinarith
  -- the kernel and the weight
  set H : LatticeLink (ι → ZMod (n * N)) ι → ℝ :=
    (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) : LatticeLink (ι → ZMod (n * N)) ι → ℝ)
  set w : (ι → ZMod (n * N)) → ℂ := fun p ↦ minimizerWeight n M K s ⟨p, μ⟩ ⟨z', ν⟩
  have hHp : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 → ∀ μ' α' : ι,
      |(n : ℝ) * (H ⟨p + Pi.single α' 1, μ'⟩ - H ⟨p, μ'⟩)| ≤ max C₁ 0 * (n : ℝ)⁻¹ * (F * E) :=
    fun p hp μ' α' ↦ (hD n N hn z' ν p μ' α').trans (by
      gcongr
      · exact le_max_left _ _
      · exact (exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₁' _ _).trans (hEp p hp))
  have hy0 : torusDist y y ≤ n + 1 := by rw [torusDist_self]; positivity
  have hy'y : torusDist (y + rZ) y ≤ ℓ := by
    have := torusDist_add_intCast_le y r
    rw [hℓnat] at this
    exact this
  have hy' : torusDist (y + rZ) y ≤ n + 1 := by linarith
  have hstep1 : ∀ x : ι → ZMod (n * N), ∀ α' : ι, torusDist (x + Pi.single α' 1) x ≤ 2 :=
    fun x α' ↦ by
      have := torusDist_add_single_le x α'
      rw [torusDist_comm] at this
      linarith
  have hwP : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 → ∀ q : ι → ZMod (n * N),
      torusDist q p ≤ 2 → ‖w q‖ ≤ F * P := fun p hp q hq ↦
    (norm_minimizerWeight_le_of_torusDist_le hN h9 hM0 hK hR hs hRγ hq μ ⟨z', ν⟩).trans
      (hPp p hp)
  have hdwP : ∀ p : ι → ZMod (n * N), torusDist p y ≤ n + 1 → ∀ α' : ι,
      ‖w (p + Pi.single α' 1) - w p‖ ≤ Cw / (n * M) * (F * P) := fun p hp α' ↦
    (hW hN h9 hK hR hs hRγ p μ α' ⟨z', ν⟩).trans
      (mul_le_mul_of_nonneg_left (hPp p hp) (div_nonneg hCw0 hnM.le))
  -- the decomposition
  rw [mul_sub_weakenedLineMinimizer_eq, mul_sub_weakenedLineMinimizer_eq]
  change ‖((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) : ℝ) : ℂ) *
      w (y + rZ + Pi.single α 1) + (H ⟨y + rZ, μ⟩ : ℂ) *
      ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ))) -
    ((((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + Pi.single α 1) +
      (H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * (w (y + Pi.single α 1) - w y))))‖ ≤ _
  have e : ((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) : ℝ) : ℂ) *
      w (y + rZ + Pi.single α 1) + (H ⟨y + rZ, μ⟩ : ℂ) *
      ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ))) -
    ((((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + Pi.single α 1) +
      (H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * (w (y + Pi.single α 1) - w y)))) =
    (((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) -
        n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + rZ + Pi.single α 1) +
      ((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) *
        (w (y + rZ + Pi.single α 1) - w (y + Pi.single α 1))) +
    ((((H ⟨y + rZ, μ⟩ - H ⟨y, μ⟩ : ℝ) : ℂ) *
        ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ)))) +
      (H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * ((w (y + rZ + Pi.single α 1) - w (y + rZ)) -
        (w (y + Pi.single α 1) - w y)))) := by
    push_cast
    ring
  rw [e]
  -- the four bounds
  have hT1 : ‖((n * (H ⟨y + rZ + Pi.single α 1, μ⟩ - H ⟨y + rZ, μ⟩) -
        n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) * w (y + rZ + Pi.single α 1)‖ ≤
      (max C₂ 0 * (n : ℝ)⁻¹ * ρ ^ θ * E) * (F * P) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((hHo n N hn z' ν y r hr μ α).trans ?_) (hwP _ hy' _ (hstep1 _ _))
      (norm_nonneg _) (by positivity)
    gcongr
    · exact le_max_left _ _
    · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₂' _ _
  have hT2 : ‖((n * (H ⟨y + Pi.single α 1, μ⟩ - H ⟨y, μ⟩) : ℝ) : ℂ) *
        (w (y + rZ + Pi.single α 1) - w (y + Pi.single α 1))‖ ≤
      (max C₁ 0 * (n : ℝ)⁻¹ * (F * E)) * (ρ * (Cw * (F * P))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul (hHp y hy0 μ α) ?_ (norm_nonneg _) (by positivity)
    rw [add_right_comm y rZ]
    have h := norm_add_intCast_sub_le w (y + Pi.single α 1) r (B := Cw / (n * M) * (F * P))
      fun p ν' hp ↦ by
        refine hdwP p ?_ ν'
        rw [hℓnat] at hp
        have := torusDist_add_single_le y α
        rw [torusDist_comm] at this
        linarith [torusDist_triangle p (y + Pi.single α 1) y]
    rw [hℓnat] at h
    refine h.trans ?_
    calc ℓ * (Cw / (n * M) * (F * P)) = ρ * (Cw / M * (F * P)) := by
          simp only [ρ]; field_simp
      _ ≤ ρ * (Cw * (F * P)) := by
          gcongr
          exact div_le_self hCw0 hM1
  have hT3 : ‖((H ⟨y + rZ, μ⟩ - H ⟨y, μ⟩ : ℝ) : ℂ) *
        ((n : ℂ) * (w (y + rZ + Pi.single α 1) - w (y + rZ)))‖ ≤
      (ρ * (max C₁ 0 * (n : ℝ)⁻¹ * (F * E))) * (Cw * (F * P)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · have h := norm_add_intCast_sub_le (fun p ↦ H ⟨p, μ⟩) y r
        (B := max C₁ 0 * (n : ℝ)⁻¹ * (F * E) / n) fun p ν' hp ↦ by
          rw [hℓnat] at hp
          have h1 := hHp p (by linarith) μ ν'
          rw [abs_mul, abs_of_pos hnR] at h1
          rw [Real.norm_eq_abs, le_div_iff₀ hnR, mul_comm]
          exact h1
      rw [hℓnat, Real.norm_eq_abs] at h
      refine h.trans (le_of_eq ?_)
      simp only [ρ]
      ring
    · rw [norm_mul, Complex.norm_natCast]
      calc (n : ℝ) * ‖w (y + rZ + Pi.single α 1) - w (y + rZ)‖
          ≤ n * (Cw / (n * M) * (F * P)) :=
            mul_le_mul_of_nonneg_left (hdwP _ hy' α) hnR.le
        _ = Cw / M * (F * P) := by field_simp
        _ ≤ Cw * (F * P) := by
            gcongr
            exact div_le_self hCw0 hM1
  have hT4 : ‖(H ⟨y, μ⟩ : ℂ) * ((n : ℂ) * ((w (y + rZ + Pi.single α 1) - w (y + rZ)) -
        (w (y + Pi.single α 1) - w y)))‖ ≤
      (max C₀ 0 * (n : ℝ)⁻¹ * E) * (ρ * (Cw2 * (F * P))) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((hH n N hn z' ν y μ).trans ?_) ?_ (norm_nonneg _) (by positivity)
    · gcongr
      · exact le_max_left _ _
      · exact exp_neg_mul_norm_le_exp_neg_mul_torusDist hγ.le hγ₀' _ _
    · rw [norm_mul, Complex.norm_natCast]
      have h := norm_add_intCast_sub_le (fun p ↦ w (p + Pi.single α 1) - w p) y r
        (B := Cw2 / (n * M) ^ 2 * (F * P)) fun p ν' hp ↦ by
          rw [hℓnat] at hp
          have h2 := hW2 hN h9 hK hR hs hRγ p μ α ν' ⟨z', ν⟩
          have e2 : w (p + Pi.single ν' 1 + Pi.single α 1) - w (p + Pi.single ν' 1) -
              (w (p + Pi.single α 1) - w p) =
              w (p + Pi.single α 1 + Pi.single ν' 1) - w (p + Pi.single α 1) -
                w (p + Pi.single ν' 1) + w p := by
            rw [add_right_comm p (Pi.single ν' 1)]
            ring
          change ‖w (p + Pi.single ν' 1 + Pi.single α 1) - w (p + Pi.single ν' 1) -
              (w (p + Pi.single α 1) - w p)‖ ≤ _
          rw [e2]
          exact h2.trans (mul_le_mul_of_nonneg_left (hPp p (by linarith))
            (div_nonneg hCw20 (by positivity)))
      rw [hℓnat] at h
      calc (n : ℝ) * ‖w (y + rZ + Pi.single α 1) - w (y + rZ) - (w (y + Pi.single α 1) - w y)‖
          ≤ n * (ℓ * (Cw2 / (n * M) ^ 2 * (F * P))) := mul_le_mul_of_nonneg_left h hnR.le
        _ = ρ * (Cw2 / M ^ 2 * (F * P)) := by simp only [ρ]; field_simp
        _ ≤ ρ * (Cw2 * (F * P)) := by
            gcongr
            exact div_le_self hCw20 (one_le_pow₀ hM1)
  have hexp : E * P = R ^ minimizerParamCount ι * Real.exp (-(γ / 2 * δ)) := by
    simp only [E, P]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hC₀ : 0 ≤ max C₀ 0 := le_max_right _ _
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  have hC₂ : 0 ≤ max C₂ 0 := le_max_right _ _
  have hF : F ≤ F ^ 2 := le_self_pow₀ hF1 two_ne_zero
  set X := (n : ℝ)⁻¹ * (E * P)
  have hX : 0 ≤ X := by positivity
  calc _ ≤ ((max C₂ 0 * (n : ℝ)⁻¹ * ρ ^ θ * E) * (F * P) +
          (max C₁ 0 * (n : ℝ)⁻¹ * (F * E)) * (ρ * (Cw * (F * P)))) +
        ((ρ * (max C₁ 0 * (n : ℝ)⁻¹ * (F * E))) * (Cw * (F * P)) +
          (max C₀ 0 * (n : ℝ)⁻¹ * E) * (ρ * (Cw2 * (F * P)))) :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add hT1 hT2)) ((norm_add_le _ _).trans (add_le_add hT3 hT4)))
    _ = F * (max C₂ 0 * ρ ^ θ * X) + F ^ 2 * (max C₁ 0 * Cw * ρ * X) +
          F ^ 2 * (max C₁ 0 * Cw * ρ * X) + F * (max C₀ 0 * Cw2 * ρ * X) := by
        simp only [X]; ring
    _ ≤ F ^ 2 * (max C₂ 0 * ρ ^ θ * X) + F ^ 2 * (max C₁ 0 * Cw * ρ ^ θ * X) +
          F ^ 2 * (max C₁ 0 * Cw * ρ ^ θ * X) + F ^ 2 * (max C₀ 0 * Cw2 * ρ ^ θ * X) := by
        gcongr
    _ = _ := by simp only [X, hexp]; ring

end KernelRegularity

end LatticeGauge.Abelian
