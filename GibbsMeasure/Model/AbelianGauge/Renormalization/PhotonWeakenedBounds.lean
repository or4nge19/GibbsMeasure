/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TopSystem
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDimension
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The photon constants and the weakened photon bounds

MBM1 (`QED3/OLD/Submanuscripts/Maxwell block analysis (MB1)/MBM1.tex`) fixes, after
thm:maxwell-block, ONE pair of unweakened constants `(C_P^{ph}, γ_P)` (MBM1.tex:208–239, 882–899):
`0 < γ_P ≤ 1`, `C_P^{ph} ≥ 4 e²`, bounding the straight-line minimiser kernel `H_k^{ph}`, its
first-difference kernel, its short Hölder first-difference kernel and the coordinate square root
`C_k^{1/2}` at the rate `γ_P`. This file owns that common pair:

* `exists_photonConstants`: for `0 ≤ θ < 1` there are `C_P ≥ 4 e²` and `0 < γ_P ≤ 1` bounding
  the three kernels of `H` by `C_P n⁻¹ e^{-γ_P d}` (`d` the periodic sup distance of the block of
  the fine link from the coarse site; Hölder differences over sup displacements of one unit),
  uniformly in the odd side `n` and the torus, and making the coordinate root primitive along the
  supports with `(C_P, γ_P)` at every level;
* `exists_photonConstants_weakened_bounds`: MBM1 prop:photon-weakened-bounds at
  `C^P = 116 C_P R^{402}`, `γ^P = γ_P / 2`, levels `k ≥ 1`, the root and level zero;
* `sum_exp_neg_mul_norm_valMinAbs_site_le`, `sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le`:
  the two row sums defining `c_γ` (QED3.tex:5279–5287), uniformly in the level and the torus;
* `isLocallyRegular_mul_mul_mulVec_of_row`: the summation step of prop:photon-domain-preservation
  (three kernel bounds, row sums, coordinate rows, root ⇒ the three norms), with its instances at
  `k ≥ 1` (`isLocallyRegular_weakenedFluctuation_mulVec_of_row`) and at level zero
  (`isLocallyRegular_weakenedFluctuation_one_mulVec_of_row`).

## References

* [MB1] *Maxwell block analysis* (`MBM1.tex`), thm:maxwell-block, eq:photon-square-root-decay,
  prop:photon-weakened-bounds.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian ZMod

/-- **The common photon constants, `ℓ¹` Hölder form** (the step towards `exists_photonConstants`,
which takes MBM1's sup displacements; MBM1 thm:maxwell-block, kernel clauses and last clause, and
(photon-square-root-decay), MBM1.tex:208–239, 882–899): for `0 ≤ θ < 1` there are
`C_P ≥ 4 e²` and `0 < γ_P ≤ 1` such that, uniformly in the odd side `n` and the torus, the
straight-line minimiser kernel `H(δ_{(z', ν)})(y, μ)`, its fine difference
`n (H(y + e_α) - H(y))` and the Hölder difference of the fine difference over a displacement `s`
of physical length `|s|₁ / n ≤ 1` are bounded by `C_P n⁻¹ e^{-γ_P d}`,
`C_P n⁻¹ e^{-γ_P d}` and `C_P n⁻¹ (|s|₁ / n)^θ e^{-γ_P d}` (`d` the periodic sup distance of the
block `z` of `y` from `z'`), and at every level the coordinate root `C_k^{1/2}` is primitive along
the supports with `(C_P, γ_P)`. -/
theorem exists_photonConstants_sum_abs {ι : Type*} [Fintype ι] [LinearOrder ι] {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 4 * Real.exp 2 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (μ : ι),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (μ α : ι),
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (s : ι → ℤ),
          ∑ σ, |(s σ : ℝ)| ≤ n → ∀ μ α : ι,
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ)
                ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ)
                ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : ι → ZMod (n * N)), μ⟩) -
            (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      ∀ (k N : ℕ) [NeZero N], IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
        ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) C γ := by
  obtain ⟨C₀, γ₀, hγ₀, h₀⟩ := exists_abs_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₁, γ₁, hγ₁, h₁⟩ := exists_abs_mul_sub_lineLandauMinimizer_one_single_le (ι := ι)
  obtain ⟨C₂, γ₂, hγ₂, h₂⟩ :=
    exists_abs_sub_mul_sub_lineLandauMinimizer_one_single_le (ι := ι) hθ0 hθ1
  obtain ⟨C₃, γ₃, -, hγ₃, hγ₃1, h₃⟩ :=
    exists_isPrimitiveKernelOn_sliceCovarianceRoot_sliceBasis L hL b
  set C := max (max (max C₀ C₁) (max C₂ C₃)) (4 * Real.exp 2) with hCdef
  set γ := min (min γ₀ γ₁) (min γ₂ γ₃) with hγdef
  have hC4 : 4 * Real.exp 2 ≤ C := le_max_right _ _
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  have hC₀ : C₀ ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hC₁ : C₁ ≤ C := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hC₂ : C₂ ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hC₃ : C₃ ≤ C := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hγ₀' : γ ≤ γ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hγ₁' : γ ≤ γ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hγ₂' : γ ≤ γ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hγ₃' : γ ≤ γ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have key : ∀ {Ci γi a d : ℝ}, Ci ≤ C → γ ≤ γi → 0 ≤ a → 0 ≤ d →
      Ci * a * Real.exp (-(γi * d)) ≤ C * a * Real.exp (-(γ * d)) := fun hCi hγi ha hd ↦
    mul_le_mul (mul_le_mul_of_nonneg_right hCi ha)
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hγi hd)))
      (Real.exp_pos _).le (mul_nonneg hC0 ha)
  refine ⟨C, γ, hC4, lt_min (lt_min hγ₀ hγ₁) (lt_min hγ₂ hγ₃), hγ₃'.trans hγ₃1,
    fun n N _ _ _ z' ν y μ ↦ (h₀ n N z' ν y μ).trans
      (key hC₀ hγ₀' (inv_nonneg.2 (Nat.cast_nonneg _)) (norm_nonneg _)),
    fun n N _ _ _ z' ν y μ α ↦ (h₁ n N z' ν y μ α).trans
      (key hC₁ hγ₁' (inv_nonneg.2 (Nat.cast_nonneg _)) (norm_nonneg _)),
    fun n N _ _ _ z' ν y s hs μ α ↦ (h₂ n N z' ν y s hs μ α).trans ?_,
    fun k N _ Υ Υ' ↦ (h₃ k N Υ Υ').trans ?_⟩
  · have := key (a := (n : ℝ)⁻¹ * ((∑ σ, |(s σ : ℝ)|) / n) ^ θ) hC₂ hγ₂' (by positivity)
      (norm_nonneg (fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs))
    simpa only [mul_assoc] using this
  · exact mul_le_mul hC₃ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hγ₃')
      (Nat.cast_nonneg _))) (Real.exp_pos _).le hC0

/-- A sum of real coefficients at most `ε` times complex weights at most `P` is at most
`#S ε P`. -/
theorem norm_sum_ofReal_mul_le {α : Type*} {S : Finset α} {f : α → ℝ} {p : α → ℂ} {ε P : ℝ}
    (hε : 0 ≤ ε) (hf : ∀ c ∈ S, |f c| ≤ ε) (hp : ∀ c ∈ S, ‖p c‖ ≤ P) :
    ‖∑ c ∈ S, (f c : ℂ) * p c‖ ≤ #S * (ε * P) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun c hc ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (hf c hc) (hp c hc) (norm_nonneg _) hε

section Offset

/-- The least absolute value of an offset obeys the triangle inequality. -/
theorem natAbs_valMinAbs_sub_le_add {m : ℕ} (a b c : ZMod m) :
    (a - c).valMinAbs.natAbs ≤ (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  have h := ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)
  rw [sub_add_sub_cancel] at h
  exact h.trans (Int.natAbs_add_le _ _)

/-- The offset of `y` from `y + s` has least absolute value at most `|s_σ|`. -/
theorem natAbs_valMinAbs_sub_add_intCast_le {ι : Type*} {m : ℕ} [NeZero m] (y : ι → ZMod m)
    (s : ι → ℤ) (σ : ι) :
    (y σ - (y + fun σ ↦ (s σ : ZMod m)) σ).valMinAbs.natAbs ≤ (s σ).natAbs := by
  rw [Pi.add_apply, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
  exact ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq rfl

/-- The offset of `q` from `q + e_α` has least absolute value at most `1`. -/
theorem natAbs_valMinAbs_sub_add_single_le {ι : Type*} [DecidableEq ι] {m : ℕ} [NeZero m]
    (q : ι → ZMod m) (α σ : ι) :
    (q σ - (q + Pi.single α 1 : ι → ZMod m) σ).valMinAbs.natAbs ≤ 1 := by
  rw [Pi.add_apply, sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]
  rcases eq_or_ne σ α with rfl | h
  · rw [Pi.single_eq_same]
    exact ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := 1) Int.cast_one
  · rw [Pi.single_eq_of_ne h, ZMod.valMinAbs_zero]
    exact zero_le_one

/-- A coordinate of an integer vector of sup norm at most `n` has absolute value at most `n`. -/
theorem natAbs_le_of_norm_le {ι : Type*} [Fintype ι] {s : ι → ℤ} {n : ℕ} (hs : ‖s‖ ≤ n)
    (σ : ι) : (s σ).natAbs ≤ n := by
  have h := norm_le_pi_norm s σ
  rw [Int.norm_eq_abs] at h
  have : ((s σ).natAbs : ℝ) ≤ n := by rw [Nat.cast_natAbs, Int.cast_abs]; linarith
  exact_mod_cast this

/-- A vector of offsets of least absolute value at most `t` has sup norm at most `t`. -/
theorem norm_valMinAbs_sub_le_of_natAbs_le {ι : Type*} [Fintype ι] {m t : ℕ}
    {y q : ι → ZMod m} (h : ∀ σ, (y σ - q σ).valMinAbs.natAbs ≤ t) :
    ‖fun σ ↦ (y σ - q σ).valMinAbs‖ ≤ t := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg t)).2 fun σ ↦ ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast h σ

end Offset

section Weight

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

/-- **MBM1's printed row count in the sup distance** (MBM1.tex:1205–1210, `d = 3`): if the centre
`c` is within `3 n M + 1` of `x`, then
`#P'(c, b') ≤ 306 + 54 d(z, z') / M ≤ n_P (1 + d(z, z') / M)`, `n_P = 402`, `d(z, z')` the
periodic sup distance of the block `z` of `x` from the initial site `z'` of `b'`. -/
theorem card_minimizerParams_le_norm_fin_three (hN : M * K = N) (hM : 0 < M)
    {c : Fin 3 → ZMod K} {x : Fin 3 → ZMod (n * N)}
    (hcorner : torusDist x (fineCenter n M c) ≤ 3 * (n * M) + 1)
    (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    ((minimizerParams n M K c b').card : ℝ) ≤
      402 * (1 + ‖fun σ ↦ (torusBlockIndex n N x σ - b'.site σ).valMinAbs‖ / M) := by
  have h := card_minimizerParams_le_add_of_torusDist_le hN hM (by simpa using hcorner) b'
  have h3 := torusDist_le_card_mul_norm (torusBlockIndex n N x) b'.site
  simp only [Fintype.card_fin] at h h3
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hD : 0 ≤ ‖fun σ ↦ (torusBlockIndex n N x σ - b'.site σ).valMinAbs‖ / M :=
    div_nonneg (norm_nonneg _) hMR.le
  have h3' : torusDist (torusBlockIndex n N x) b'.site / M ≤
      3 * (‖fun σ ↦ (torusBlockIndex n N x σ - b'.site σ).valMinAbs‖ / M) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h3) hMR.le
  norm_num at h
  linarith

/-- **The column products of the cubes of `y`** (MBM1 (photon-weakening-product-bound), row
family): for a cube containing `y`, on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, `2 n_P log R ≤ γ M`,
`|∏_{a ∈ P'(c, b')} s_a| ≤ R^{n_P} e^{γ d(z, z') / 2}`, `n_P = 402`. -/
theorem norm_prod_minimizerParams_le_fin_three (hN : M * K = N) (hM : 0 < M) {R γ : ℝ}
    (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) {y : Fin 3 → ZMod (n * N)} {c : Fin 3 → ZMod K}
    (hc : c ∈ paramCubesMeeting (n * M) K {y}) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    ‖∏ a ∈ minimizerParams n M K c b', s a‖ ≤
      R ^ 402 * Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖) := by
  have hcy : InParamCube (n * M) c y := by
    obtain ⟨x, hx, hcx⟩ := mem_paramCubesMeeting.1 hc
    rwa [mem_singleton.1 hx] at hcx
  have hcorner : torusDist y (fineCenter n M c) ≤ 3 * (n * M) + 1 := by
    rw [torusDist]
    have : ∑ ν, (((y ν - fineCenter n M c ν).valMinAbs.natAbs : ℕ) : ℝ) ≤
        ∑ _ν : Fin 3, ((n * M : ℕ) : ℝ) :=
      sum_le_sum fun ν _ ↦ by exact_mod_cast hcy ν
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  exact norm_prod_le_pow_mul_exp hR (fun a _ ↦ hs a) hM (norm_nonneg _) (by push_cast; linarith)
    (by exact_mod_cast card_minimizerParams_le_norm_fin_three hN hM hcorner b')

omit [NeZero N] in
/-- **The weight near `y` is a sum over the cubes of `y`** (MBM1.tex:1205–1210): at links based
within sup distance `n + 1` of `y` (`M ≥ 9`), every cutoff that does not vanish belongs to one of
the at most `27` cubes containing `y`. -/
theorem minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le (hM : 9 ≤ M)
    {y q : Fin 3 → ZMod (n * N)} (hq : ∀ ν, (y ν - q ν).valMinAbs.natAbs ≤ n + 1)
    (s : (Fin 3 → ZMod K) → ℂ) (μ : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    minimizerWeight n M K s ⟨q, μ⟩ b' = ∑ c ∈ paramCubesMeeting (n * M) K {y},
      (linkCutoff n M c ⟨q, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a := by
  have hn := NeZero.pos n
  exact minimizerWeight_eq_sum_of_linkCutoff_ne_zero (fun c h ↦
    mem_paramCubesMeeting_of_linkCutoff_ne_zero_of_le (t := n + 1) (by nlinarith) (by omega)
      hq h) s b'

/-- **The weight near `y`** (MBM1.tex:1255–1261, `|w| ≤ Pm`): at links within sup distance
`n + 1` of `y`, `‖w(b, b'; s)‖ ≤ Pm = R^{n_P} e^{γ d(z, z') / 2}`, `z` the block of `y`. -/
theorem norm_minimizerWeight_le_fin_three (hN : M * K = N) (hM : 9 ≤ M) (hK : 2 ≤ K) {R γ : ℝ}
    (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) {y q : Fin 3 → ZMod (n * N)}
    (hq : ∀ ν, (y ν - q ν).valMinAbs.natAbs ≤ n + 1) (μ : Fin 3)
    (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    ‖minimizerWeight n M K s ⟨q, μ⟩ b'‖ ≤
      R ^ 402 * Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖) := by
  rw [minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM hq]
  set P := R ^ 402 * Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖)
  have hP : 0 ≤ P := by
    have : (0 : ℝ) ≤ R := by linarith
    positivity
  calc ‖∑ c ∈ paramCubesMeeting (n * M) K {y},
        (linkCutoff n M c ⟨q, μ⟩ : ℂ) * ∏ a ∈ minimizerParams n M K c b', s a‖
      ≤ ∑ c ∈ paramCubesMeeting (n * M) K {y}, linkCutoff n M c ⟨q, μ⟩ * P := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (linkCutoff_nonneg c _)]
        exact mul_le_mul_of_nonneg_left
          (norm_prod_minimizerParams_le_fin_three hN (by omega) hR hs hRγ hc b')
          (linkCutoff_nonneg c _)
    _ ≤ ∑ c, linkCutoff n M c ⟨q, μ⟩ * P :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦
          mul_nonneg (linkCutoff_nonneg c _) hP
    _ ≤ P := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left hP (sum_linkCutoff_le_one hN hK _)

/-- At most `27` cubes contain a site. -/
theorem card_paramCubesMeeting_singleton_le_fin_three (hN : M * K = N) (hM : 0 < M)
    (y : Fin 3 → ZMod (n * N)) : (#(paramCubesMeeting (n * M) K {y}) : ℝ) ≤ 27 := by
  have h := card_paramCubesMeeting_singleton_le (s := n * M) (by rw [mul_assoc, hN])
    (Nat.mul_pos (NeZero.pos n) hM) y
  simp only [Fintype.card_fin] at h
  exact_mod_cast h

/-- **The fine difference of the weight near `y`** (MBM1.tex:1259–1261, `|∂_ν w| ≤ 9 Pm`): for `q`
within sup distance `n` of `y`, `n ‖w(q + e_α) - w(q)‖ ≤ 9 Pm` (`27` cubes, `|∂ χ_c| ≤ 3 / M`,
`M ≥ 9`). -/
theorem mul_norm_minimizerWeight_add_single_sub_le_fin_three (hN : M * K = N) (hM : 9 ≤ M)
    (hK : 2 ≤ K) {R γ : ℝ} (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) {y q : Fin 3 → ZMod (n * N)}
    (hq : ∀ ν, (y ν - q ν).valMinAbs.natAbs ≤ n) (μ α : Fin 3)
    (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    (n : ℝ) * ‖minimizerWeight n M K s ⟨q + Pi.single α 1, μ⟩ b' -
        minimizerWeight n M K s ⟨q, μ⟩ b'‖ ≤
      9 * (R ^ 402 *
        Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖)) := by
  have hq1 : ∀ ν, (y ν - (q + Pi.single α 1 : Fin 3 → ZMod (n * N)) ν).valMinAbs.natAbs ≤
      n + 1 := fun ν ↦
    (natAbs_valMinAbs_sub_le_add _ (q ν) _).trans
      (add_le_add (hq ν) (natAbs_valMinAbs_sub_add_single_le q α ν))
  rw [minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM hq1,
    minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM (fun ν ↦ (hq ν).trans n.le_succ),
    ← sum_sub_distrib]
  simp_rw [← sub_mul, ← Complex.ofReal_sub]
  set P := R ^ 402 * Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast hM
  have hP : 0 ≤ P := by
    have : (0 : ℝ) ≤ R := by linarith
    positivity
  have h := norm_sum_ofReal_mul_le (S := paramCubesMeeting (n * M) K {y})
    (ε := 3 / (n * M : ℕ)) (by positivity)
    (fun c _ ↦ abs_linkCutoff_add_single_sub_le hN hK (by nlinarith [NeZero.pos n]) c q μ α)
    (fun c hc ↦ norm_prod_minimizerParams_le_fin_three hN (by omega) hR hs hRγ hc b')
  have h27 := card_paramCubesMeeting_singleton_le_fin_three (K := K) hN (by omega) y
  calc (n : ℝ) * ‖_‖ ≤ n * (#(paramCubesMeeting (n * M) K {y}) * (3 / (n * M : ℕ) * P)) :=
        mul_le_mul_of_nonneg_left h hn0.le
    _ ≤ n * (27 * (3 / (n * M : ℕ) * P)) := by gcongr
    _ = 81 / M * P := by push_cast; field_simp; ring
    _ ≤ 9 * P := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        linarith

/-- **The translate difference of the weight** (MBM1.tex:1259–1261,
`|w(b̃⁺) - w(b⁺)| ≤ 27 |r| Pm`): for `q` within sup distance `1` of `y` and a displacement `r` of
sup norm `‖r‖ ≤ n` (one unit), `‖w(q + r) - w(q)‖ ≤ 27 (‖r‖ / n) Pm` (`27` cubes,
`|χ_c(b̃) - χ_c(b)| ≤ 3 |r|₁ / (n M) ≤ 9 ‖r‖ / (n M)`, `M ≥ 9`). -/
theorem norm_minimizerWeight_add_intCast_sub_le_fin_three (hN : M * K = N) (hM : 9 ≤ M)
    (hK : 2 ≤ K) {R γ : ℝ} (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) {y q : Fin 3 → ZMod (n * N)}
    (hq : ∀ ν, (y ν - q ν).valMinAbs.natAbs ≤ 1) (r : Fin 3 → ℤ) (hr : ‖r‖ ≤ n) (μ : Fin 3)
    (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    ‖minimizerWeight n M K s ⟨q + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ b' -
        minimizerWeight n M K s ⟨q, μ⟩ b'‖ ≤
      27 * (‖r‖ / n) * (R ^ 402 *
        Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖)) := by
  have hqr : ∀ ν, (y ν - (q + fun σ ↦ (r σ : ZMod (n * N))) ν).valMinAbs.natAbs ≤ n + 1 :=
    fun ν ↦ by
      have h1 := natAbs_valMinAbs_sub_le_add (y ν) (q ν) ((q + fun σ ↦ (r σ : ZMod (n * N))) ν)
      have h2 := natAbs_valMinAbs_sub_add_intCast_le q r ν
      have h3 := natAbs_le_of_norm_le hr ν
      have h4 := hq ν
      omega
  rw [minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM hqr,
    minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM (fun ν ↦ (hq ν).trans (by omega)),
    ← sum_sub_distrib]
  simp_rw [← sub_mul, ← Complex.ofReal_sub]
  set ℓ := ∑ σ, |(r σ : ℝ)|
  set P := R ^ 402 * Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast hM
  have hℓ0 : 0 ≤ ℓ := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hℓ : ℓ ≤ 3 * ‖r‖ := by
    calc ℓ ≤ ∑ _σ : Fin 3, ‖r‖ := sum_le_sum fun σ _ ↦ by
          have := norm_le_pi_norm r σ
          rwa [Int.norm_eq_abs] at this
      _ = 3 * ‖r‖ := by simp
  have hP : 0 ≤ P := by
    have : (0 : ℝ) ≤ R := by linarith
    positivity
  have h := norm_sum_ofReal_mul_le (S := paramCubesMeeting (n * M) K {y})
    (ε := 3 * ℓ / (n * M : ℕ)) (by positivity)
    (fun c _ ↦ abs_linkCutoff_add_intCast_sub_le hN hK (by nlinarith [NeZero.pos n]) c q r μ)
    (fun c hc ↦ norm_prod_minimizerParams_le_fin_three hN (by omega) hR hs hRγ hc b')
  have h27 := card_paramCubesMeeting_singleton_le_fin_three (K := K) hN (by omega) y
  calc ‖_‖ ≤ #(paramCubesMeeting (n * M) K {y}) * (3 * ℓ / (n * M : ℕ) * P) := h
    _ ≤ 27 * (3 * (3 * ‖r‖) / (n * M : ℕ) * P) := by gcongr
    _ = 243 / M * (‖r‖ / n * P) := by push_cast; field_simp; ring
    _ ≤ 27 * (‖r‖ / n * P) := by
        gcongr
        rw [div_le_iff₀ (by linarith)]
        linarith
    _ = 27 * (‖r‖ / n) * P := by ring

/-- **The Hölder difference of the fine difference of the weight** (MBM1.tex:1259–1261,
`|∂_ν w(b̃) - ∂_ν w(b)| ≤ 14 |r| Pm`): for a displacement `r` of sup norm `‖r‖ ≤ n` (one unit),
`n ‖(w(y + r + e_α) - w(y + r)) - (w(y + e_α) - w(y))‖ ≤ 14 (‖r‖ / n) Pm` (`27` cubes,
`|∂ χ_c(b̃) - ∂ χ_c(b)| ≤ (24 |r_α| + 9 Σ_{σ ≠ α} |r_σ|) / (n M)² ≤ 42 ‖r‖ / (n M)²`: the
derivative factor contributes `24`, the two remaining factors `2 · 9`; `M ≥ 9`). -/
theorem mul_norm_minimizerWeight_sub_sub_le_fin_three (hN : M * K = N) (hM : 9 ≤ M)
    (hK : 2 ≤ K) {R γ : ℝ} (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) (y : Fin 3 → ZMod (n * N)) (r : Fin 3 → ℤ)
    (hr : ‖r‖ ≤ n) (μ α : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    (n : ℝ) * ‖(minimizerWeight n M K s
          ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ b' -
        minimizerWeight n M K s ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ b') -
      (minimizerWeight n M K s ⟨y + Pi.single α 1, μ⟩ b' - minimizerWeight n M K s ⟨y, μ⟩ b')‖ ≤
      14 * (‖r‖ / n) * (R ^ 402 *
        Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖)) := by
  have hr' : ∀ ν, (y ν - (y + fun σ ↦ (r σ : ZMod (n * N))) ν).valMinAbs.natAbs ≤ n := fun ν ↦
    (natAbs_valMinAbs_sub_add_intCast_le y r ν).trans (natAbs_le_of_norm_le hr ν)
  have hr1 : ∀ ν, (y ν - (y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1 :
      Fin 3 → ZMod (n * N)) ν).valMinAbs.natAbs ≤ n + 1 := fun ν ↦
    (natAbs_valMinAbs_sub_le_add _ ((y + fun σ ↦ (r σ : ZMod (n * N))) ν) _).trans
      (add_le_add (hr' ν) (natAbs_valMinAbs_sub_add_single_le _ α ν))
  have he1 : ∀ ν, (y ν - (y + Pi.single α 1 : Fin 3 → ZMod (n * N)) ν).valMinAbs.natAbs ≤
      n + 1 := fun ν ↦
    (natAbs_valMinAbs_sub_add_single_le y α ν).trans (by have := NeZero.pos n; omega)
  have hy0 : ∀ ν, (y ν - y ν).valMinAbs.natAbs ≤ n + 1 := fun ν ↦ by simp
  rw [minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM hr1,
    minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM (fun ν ↦ (hr' ν).trans n.le_succ),
    minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM he1,
    minimizerWeight_eq_sum_paramCubesMeeting_of_natAbs_le hM hy0,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [← sub_mul, ← Complex.ofReal_sub]
  set P := R ^ 402 * Real.exp (γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - b'.site σ).valMinAbs‖)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast hM
  have hr0 : 0 ≤ ‖r‖ := norm_nonneg r
  have hP : 0 ≤ P := by
    have : (0 : ℝ) ≤ R := by linarith
    positivity
  have hrσ : ∀ σ, |(r σ : ℝ)| ≤ ‖r‖ := fun σ ↦ by
    have := norm_le_pi_norm r σ
    rwa [Int.norm_eq_abs] at this
  have hE : ∑ σ ∈ univ.erase α, |(r σ : ℝ)| ≤ 2 * ‖r‖ := by
    calc _ ≤ ∑ _σ ∈ univ.erase α, ‖r‖ := sum_le_sum fun σ _ ↦ hrσ σ
      _ = 2 * ‖r‖ := by
          rw [sum_const, card_erase_of_mem (mem_univ α), card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          norm_num
  have hcut : ∀ c : Fin 3 → ZMod K,
      |linkCutoff n M c ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ -
          linkCutoff n M c ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ -
        (linkCutoff n M c ⟨y + Pi.single α 1, μ⟩ - linkCutoff n M c ⟨y, μ⟩)| ≤
        42 * ‖r‖ / (n * M : ℕ) ^ 2 := fun c ↦ by
    refine (abs_linkCutoff_add_single_sub_sub_le hN hK (by nlinarith [NeZero.pos n]) c y r μ
      α).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    linarith [hrσ α]
  have h := norm_sum_ofReal_mul_le (S := paramCubesMeeting (n * M) K {y})
    (ε := 42 * ‖r‖ / (n * M : ℕ) ^ 2) (by positivity) (fun c _ ↦ hcut c)
    (fun c hc ↦ norm_prod_minimizerParams_le_fin_three hN (by omega) hR hs hRγ hc b')
  have h27 := card_paramCubesMeeting_singleton_le_fin_three (K := K) hN (by omega) y
  calc (n : ℝ) * ‖_‖ ≤ n * (#(paramCubesMeeting (n * M) K {y}) *
        (42 * ‖r‖ / (n * M : ℕ) ^ 2 * P)) := mul_le_mul_of_nonneg_left h hn0.le
    _ ≤ n * (27 * (42 * ‖r‖ / (n * M : ℕ) ^ 2 * P)) := by gcongr
    _ = 1134 / M ^ 2 * (‖r‖ / n * P) := by push_cast; field_simp; ring
    _ ≤ 14 * (‖r‖ / n * P) := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ = 14 * (‖r‖ / n) * P := by ring

end Weight

section Path

/-- **Blocks of sites within one coarse unit in every direction are within one block**: if
`|p_σ - y_σ| ≤ n` for every `σ` (sup distance at most `n`), the sup distance of the block of `y`
from `z'` exceeds that of the block of `p` by at most `1`. -/
theorem norm_valMinAbs_torusBlockIndex_sub_le_add_one_of_natAbs_le {ι : Type*} [Fintype ι]
    {n N : ℕ} [NeZero n] [NeZero N] {p y : ι → ZMod (n * N)}
    (hp : ∀ σ, (y σ - p σ).valMinAbs.natAbs ≤ n) (z' : ι → ZMod N) :
    ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖ ≤
      ‖fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs‖ + 1 := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ ↦ ?_
  have hpy := hp σ
  have hb := mul_natAbs_valMinAbs_torusBlockIndex_sub_le (L := n) (N := N) y p σ
  have hb1 : (torusBlockIndex n N y σ - torusBlockIndex n N p σ).valMinAbs.natAbs ≤ 1 := by
    have hn := NeZero.pos n
    by_contra h
    have : n * 2 ≤ n * (torusBlockIndex n N y σ - torusBlockIndex n N p σ).valMinAbs.natAbs :=
      Nat.mul_le_mul_left n (by omega)
    omega
  have htri := ZMod.natAbs_valMinAbs_add_le (torusBlockIndex n N y σ - torusBlockIndex n N p σ)
    (torusBlockIndex n N p σ - z' σ)
  rw [sub_add_sub_cancel] at htri
  have hpz : ((torusBlockIndex n N p σ - z' σ).valMinAbs.natAbs : ℝ) ≤
      ‖fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs‖ := by
    have := norm_le_pi_norm (fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs) σ
    rwa [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at this
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have : ((torusBlockIndex n N y σ - z' σ).valMinAbs.natAbs : ℝ) ≤
      ((torusBlockIndex n N y σ - torusBlockIndex n N p σ).valMinAbs.natAbs : ℝ) +
        ((torusBlockIndex n N p σ - z' σ).valMinAbs.natAbs : ℝ) := by
    exact_mod_cast htri.trans (Int.natAbs_add_le _ _)
  have hb1' : ((torusBlockIndex n N y σ - torusBlockIndex n N p σ).valMinAbs.natAbs : ℝ) ≤ 1 := by
    exact_mod_cast hb1
  linarith

/-- **Blocks of sites within one coarse unit are within one block in every direction**: if
`d₁(p, y) ≤ n`, the sup distance of the block of `y` from `z'` exceeds that of the block of `p` by
at most `1`. -/
theorem norm_valMinAbs_torusBlockIndex_sub_le_add_one {ι : Type*} [Fintype ι] {n N : ℕ}
    [NeZero n] [NeZero N] {p y : ι → ZMod (n * N)} (hp : torusDist p y ≤ n) (z' : ι → ZMod N) :
    ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖ ≤
      ‖fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs‖ + 1 := by
  refine norm_valMinAbs_torusBlockIndex_sub_le_add_one_of_natAbs_le (fun σ ↦ ?_) z'
  have : ((p σ - y σ).valMinAbs.natAbs : ℝ) ≤ torusDist p y :=
    single_le_sum (f := fun ν ↦ ((p ν - y ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ σ)
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
  exact_mod_cast this.trans hp

/-- **Sup displacements as chains of `ℓ¹` displacements** (the rectilinear paths of
OLD MBM1.tex:1267–1270 = QED3.tex:5190–5193): if every displacement `t` of `ℓ¹` length at most
`n` from a site `y + s`, `‖s‖ ≤ ‖r‖`, changes `f` by at most `A (|t|₁ / n)^θ`, then the
displacement `r` of sup norm at most `n` changes it by at most `#ι A (‖r‖ / n)^θ`: a chain of
`#ι` coordinate displacements, each of length at most `‖r‖`. -/
theorem norm_add_intCast_sub_le_card_mul_of_sum_abs {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] {m n : ℕ} {θ A : ℝ} (hθ : 0 ≤ θ) (hA : 0 ≤ A)
    (f : (ι → ZMod m) → E) (y : ι → ZMod m) (r : ι → ℤ) (hr : ‖r‖ ≤ n)
    (h : ∀ s t : ι → ℤ, ‖s‖ ≤ ‖r‖ → ∑ σ, |(t σ : ℝ)| ≤ n →
      ‖f (y + (fun σ ↦ (s σ : ZMod m)) + fun σ ↦ (t σ : ZMod m)) -
        f (y + fun σ ↦ (s σ : ZMod m))‖ ≤ A * ((∑ σ, |(t σ : ℝ)|) / n) ^ θ) :
    ‖f (y + fun σ ↦ (r σ : ZMod m)) - f y‖ ≤ Fintype.card ι * (A * (‖r‖ / n) ^ θ) := by
  classical
  set sT : Finset ι → ι → ℤ := fun T σ ↦ if σ ∈ T then r σ else 0 with hsT
  have hrσ (τ : ι) : |(r τ : ℝ)| ≤ ‖r‖ := by
    have := norm_le_pi_norm r τ
    rwa [Int.norm_eq_abs] at this
  have hsTn (T : Finset ι) : ‖sT T‖ ≤ ‖r‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg r)).2 fun σ ↦ by
      by_cases hσ : σ ∈ T
      · simp only [sT, hσ, ite_true]
        exact norm_le_pi_norm r σ
      · simp [sT, hσ]
  have key : ∀ T : Finset ι, ‖f (y + fun σ ↦ (sT T σ : ZMod m)) - f y‖ ≤
      T.card * (A * (‖r‖ / n) ^ θ) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [sT, ← Pi.zero_def]
    | insert τ T hτ ih =>
      have hstep : (y + fun σ ↦ (sT (insert τ T) σ : ZMod m)) =
          (y + fun σ ↦ (sT T σ : ZMod m)) +
            fun σ ↦ (((Pi.single τ (r τ) : ι → ℤ) σ : ℤ) : ZMod m) := by
        funext σ
        simp only [sT, Pi.add_apply]
        by_cases hστ : σ = τ
        · subst hστ
          simp [hτ]
        · simp [hστ]
      have hs : ∑ σ, |(((Pi.single τ (r τ) : ι → ℤ) σ : ℤ) : ℝ)| = |(r τ : ℝ)| := by
        rw [sum_eq_single τ (fun σ _ hσ ↦ by simp [hσ]) (by simp)]
        simp
      have hH := h (sT T) (Pi.single τ (r τ)) (hsTn T) (by rw [hs]; exact (hrσ τ).trans hr)
      rw [hs, ← hstep] at hH
      have hmono : (|(r τ : ℝ)| / n) ^ θ ≤ (‖r‖ / n) ^ θ :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right (hrσ τ) (Nat.cast_nonneg _)) hθ
      rw [card_insert_of_notMem hτ]
      calc ‖f (y + fun σ ↦ (sT (insert τ T) σ : ZMod m)) - f y‖
          ≤ ‖f (y + fun σ ↦ (sT (insert τ T) σ : ZMod m)) -
              f (y + fun σ ↦ (sT T σ : ZMod m))‖ +
            ‖f (y + fun σ ↦ (sT T σ : ZMod m)) - f y‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ A * (‖r‖ / n) ^ θ + T.card * (A * (‖r‖ / n) ^ θ) :=
            add_le_add (hH.trans (mul_le_mul_of_nonneg_left hmono hA)) ih
        _ = ((T.card + 1 : ℕ) : ℝ) * (A * (‖r‖ / n) ^ θ) := by push_cast; ring
  have hU : (fun σ ↦ (sT univ σ : ZMod m)) = fun σ ↦ (r σ : ZMod m) := by simp [sT]
  have h' := key univ
  rwa [hU, card_univ] at h'

/-- **Sup displacements with an exponential weight**: if the `ℓ¹` displacements of length at most
`n` from every site `y'` change `f` by at most `B (|t|₁ / n)^θ e^{-γ d(y')}`, and `d` drops by at
most `1` under displacements of sup norm at most `n`, then a displacement `r` of sup norm at most
`n` changes `f` by at most `#ι B e^{γ} (‖r‖ / n)^θ e^{-γ d(y)}`. -/
theorem norm_add_intCast_sub_le_card_mul_exp_of_sum_abs {ι E : Type*} [Fintype ι]
    [SeminormedAddCommGroup E] {m n : ℕ} {θ B γ : ℝ} (hθ : 0 ≤ θ) (hB : 0 ≤ B)
    (hγ : 0 ≤ γ) (f : (ι → ZMod m) → E) (d : (ι → ZMod m) → ℝ) (y : ι → ZMod m) (r : ι → ℤ)
    (hr : ‖r‖ ≤ n) (hd : ∀ s : ι → ℤ, ‖s‖ ≤ n → d y ≤ d (y + fun σ ↦ (s σ : ZMod m)) + 1)
    (h : ∀ (y' : ι → ZMod m) (t : ι → ℤ), ∑ σ, |(t σ : ℝ)| ≤ n →
      ‖f (y' + fun σ ↦ (t σ : ZMod m)) - f y'‖ ≤
        B * ((∑ σ, |(t σ : ℝ)|) / n) ^ θ * Real.exp (-(γ * d y'))) :
    ‖f (y + fun σ ↦ (r σ : ZMod m)) - f y‖ ≤
      Fintype.card ι * (B * Real.exp γ * (‖r‖ / n) ^ θ * Real.exp (-(γ * d y))) := by
  have hA : 0 ≤ B * Real.exp γ * Real.exp (-(γ * d y)) := by positivity
  have h' := norm_add_intCast_sub_le_card_mul_of_sum_abs hθ hA f y r hr fun s t hs ht ↦ by
    refine (h _ t ht).trans ?_
    have hds := hd s (hs.trans hr)
    have he : Real.exp (-(γ * d (y + fun σ ↦ (s σ : ZMod m)))) ≤
        Real.exp γ * Real.exp (-(γ * d y)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hds hγ]
    calc B * ((∑ σ, |(t σ : ℝ)|) / n) ^ θ * Real.exp (-(γ * d (y + fun σ ↦ (s σ : ZMod m))))
        ≤ B * ((∑ σ, |(t σ : ℝ)|) / n) ^ θ * (Real.exp γ * Real.exp (-(γ * d y))) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  refine h'.trans (le_of_eq ?_)
  ring

/-- **A rectilinear path inside the displacement box** (MBM1.tex:1267–1270): if every unit step
`f (x + s + e_ν) - f (x + s)` from a base point `x + s` with `|s_σ| ≤ |r_σ|` for every `σ` is at
most `B`, then `‖f (x + r) - f x‖ ≤ |r|₁ B`. -/
theorem norm_add_intCast_sub_le_of_natAbs_le {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {m : ℕ} (f : (ι → ZMod m) → E) (x : ι → ZMod m) (r : ι → ℤ)
    {B : ℝ} (hB : ∀ s : ι → ℤ, (∀ σ, (s σ).natAbs ≤ (r σ).natAbs) → ∀ ν,
      ‖f ((x + fun σ ↦ (s σ : ZMod m)) + Pi.single ν 1) - f (x + fun σ ↦ (s σ : ZMod m))‖ ≤ B) :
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
    -- `r'` agrees with `r` off `ν` and is one shorter at `ν`
    have hstep : ∀ r' : ι → ℤ, (∀ σ, σ ≠ ν → r' σ = r σ) → (r' ν).natAbs + 1 = (r ν).natAbs →
        ∑ σ, (r' σ).natAbs = k ∧ ∀ σ, (r' σ).natAbs ≤ (r σ).natAbs := fun r' hr' hν' ↦ by
      refine ⟨?_, fun σ ↦ ?_⟩
      · have h1 := Fintype.sum_eq_add_sum_compl ν (fun σ ↦ (r' σ).natAbs)
        have h2 := Fintype.sum_eq_add_sum_compl ν (fun σ ↦ (r σ).natAbs)
        have h3 : ∑ σ ∈ ({ν}ᶜ : Finset ι), (r' σ).natAbs =
            ∑ σ ∈ ({ν}ᶜ : Finset ι), (r σ).natAbs := sum_congr rfl fun σ hσ ↦ by
          rw [mem_compl, mem_singleton] at hσ
          rw [hr' σ hσ]
        omega
      · rcases eq_or_ne σ ν with rfl | h
        · omega
        · rw [hr' σ h]
    have hk' : ∀ r' : ι → ℤ, ∑ σ, (r' σ).natAbs = k → ∑ σ, ((r' σ).natAbs : ℝ) = k :=
      fun r' h ↦ by exact_mod_cast h
    rcases lt_or_gt_of_ne hν with hneg | hpos
    · set r' : ι → ℤ := r + Pi.single ν 1
      obtain ⟨hs', hle⟩ := hstep r' (fun σ hσ ↦ by simp [r', Pi.single_eq_of_ne hσ])
        (by simp only [r', Pi.add_apply, Pi.single_eq_same]; omega)
      have hx : (x + fun σ ↦ (r' σ : ZMod m)) = (x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1 := by
        funext σ
        by_cases hσ : σ = ν
        · subst hσ; simp [r', add_assoc]
        · simp [r', Pi.single_eq_of_ne hσ]
      have h1 := hB r (fun _ ↦ le_rfl) ν
      have h2 := ih r' (fun s hs ↦ hB s fun σ ↦ (hs σ).trans (hle σ)) hs'
      rw [hk' r' hs', hx] at h2
      calc ‖f (x + fun σ ↦ (r σ : ZMod m)) - f x‖
          ≤ ‖f (x + fun σ ↦ (r σ : ZMod m)) - f ((x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1)‖ +
            ‖f ((x + fun σ ↦ (r σ : ZMod m)) + Pi.single ν 1) - f x‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + k * B := by rw [norm_sub_rev]; exact add_le_add h1 h2
        _ = (∑ σ, ((r σ).natAbs : ℝ)) * B := by rw [hcast]; ring
    · set r' : ι → ℤ := r - Pi.single ν 1
      obtain ⟨hs', hle⟩ := hstep r' (fun σ hσ ↦ by simp [r', Pi.single_eq_of_ne hσ])
        (by simp only [r', Pi.sub_apply, Pi.single_eq_same]; omega)
      have hx : (x + fun σ ↦ (r σ : ZMod m)) = (x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1 := by
        funext σ
        by_cases hσ : σ = ν
        · subst hσ; simp [r', add_assoc]
        · simp [r', Pi.single_eq_of_ne hσ]
      have h1 := hB r' hle ν
      have h2 := ih r' (fun s hs ↦ hB s fun σ ↦ (hs σ).trans (hle σ)) hs'
      rw [hk' r' hs'] at h2
      rw [hx]
      calc ‖f ((x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1) - f x‖
          ≤ ‖f ((x + fun σ ↦ (r' σ : ZMod m)) + Pi.single ν 1) - f (x + fun σ ↦ (r' σ : ZMod m))‖ +
            ‖f (x + fun σ ↦ (r' σ : ZMod m)) - f x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ B + k * B := add_le_add h1 h2
        _ = (∑ σ, ((r σ).natAbs : ℝ)) * B := by rw [hcast]; ring

/-- **The path sum** (MBM1.tex:1268–1275, `|H(b̃) - H(b)| ≤ 3 |r| C_P e^{γ_P} e^{-γ_P d}`): if the
fine differences of a row `F` are at most `C n⁻¹ e^{-γ d}` at every base point (`d` the sup
distance of its block from `z'`), then for a displacement `r` of sup norm `‖r‖ ≤ n` (one unit),
`|F(y + r) - F(y)| ≤ (|r|₁ / n) C n⁻¹ e^{γ} e^{-γ d(z, z')}` (`|r|₁ ≤ 3 ‖r‖` at `d = 3`), `z` the
block of `y`: the rectilinear path stays within sup distance `‖r‖` of `y`, hence within one
block. -/
theorem abs_add_intCast_sub_le_of_abs_mul_add_single_sub_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n N : ℕ} [NeZero n] [NeZero N] {C γ : ℝ} (hγ : 0 ≤ γ) {z' : ι → ZMod N}
    (F : (ι → ZMod (n * N)) → ℝ)
    (hD : ∀ (p : ι → ZMod (n * N)) (α : ι), |(n : ℝ) * (F (p + Pi.single α 1) - F p)| ≤
      C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs‖)))
    (y : ι → ZMod (n * N)) (r : ι → ℤ) (hr : ‖r‖ ≤ n) :
    |F (y + fun σ ↦ (r σ : ZMod (n * N))) - F y| ≤ (∑ σ, |(r σ : ℝ)|) / n *
      (C * (n : ℝ)⁻¹ * Real.exp γ *
        Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hℓ : ∑ σ, ((r σ).natAbs : ℝ) = ∑ σ, |(r σ : ℝ)| := by
    simp only [Nat.cast_natAbs, Int.cast_abs]
  set D := ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖
  have hstep : ∀ s : ι → ℤ, (∀ σ, (s σ).natAbs ≤ (r σ).natAbs) → ∀ ν,
      ‖F ((y + fun σ ↦ (s σ : ZMod (n * N))) + Pi.single ν 1) -
          F (y + fun σ ↦ (s σ : ZMod (n * N)))‖ ≤
        (n : ℝ)⁻¹ * (C * (n : ℝ)⁻¹ * Real.exp γ * Real.exp (-(γ * D))) := fun s hs ν ↦ by
    set p := y + fun σ ↦ (s σ : ZMod (n * N))
    have h1 := hD p ν
    have hDp := norm_valMinAbs_torusBlockIndex_sub_le_add_one_of_natAbs_le (p := p) (y := y)
      (fun σ ↦ (natAbs_valMinAbs_sub_add_intCast_le y s σ).trans
        ((hs σ).trans (natAbs_le_of_norm_le hr σ))) z'
    have hCn : 0 ≤ C * (n : ℝ)⁻¹ :=
      (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((abs_nonneg _).trans h1)
    have he : Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs‖)) ≤
        Real.exp γ * Real.exp (-(γ * D)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_le_mul_of_nonneg_left hDp hγ]
    have e : |F (p + Pi.single ν 1) - F p| =
        (n : ℝ)⁻¹ * |(n : ℝ) * (F (p + Pi.single ν 1) - F p)| := by
      rw [abs_mul, abs_of_pos hn, ← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul]
    rw [Real.norm_eq_abs, e]
    refine mul_le_mul_of_nonneg_left (h1.trans ?_) (inv_nonneg.2 hn.le)
    calc C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs‖))
        ≤ C * (n : ℝ)⁻¹ * (Real.exp γ * Real.exp (-(γ * D))) := mul_le_mul_of_nonneg_left he hCn
      _ = _ := by ring
  have h := norm_add_intCast_sub_le_of_natAbs_le F y r hstep
  rw [Real.norm_eq_abs, hℓ] at h
  refine h.trans (le_of_eq ?_)
  ring

end Path

/-- The discrete product rule `n (a w_a - d w_d) = n (a - d) w_a + d · n (w_a - w_d)`, in norm. -/
theorem norm_natCast_mul_sub_mul_le (n : ℕ) (a d : ℝ) (wa wd : ℂ) :
    ‖(n : ℂ) * ((a : ℂ) * wa - (d : ℂ) * wd)‖ ≤
      |(n : ℝ) * (a - d)| * ‖wa‖ + |d| * ((n : ℝ) * ‖wa - wd‖) := by
  have e : (n : ℂ) * ((a : ℂ) * wa - (d : ℂ) * wd) =
      (((n : ℝ) * (a - d) : ℝ) : ℂ) * wa + (d : ℂ) * ((n : ℂ) * (wa - wd)) := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, Real.norm_eq_abs]

/-- The Hölder product rule (MBM1.tex:1279–1291): `n (a w_a - b w_b) - n (c w_c - d w_d)` splits
into the difference of `∂H` times `w(b̃⁺)`, `∂H(b)` times the difference of `w(b⁺)`, the difference
of `H` times `∂w(b̃)`, and `H(b)` times the difference of `∂w`. -/
theorem norm_natCast_mul_sub_sub_le (n : ℕ) (a b c d : ℝ) (wa wb wc wd : ℂ) :
    ‖(n : ℂ) * ((a : ℂ) * wa - (b : ℂ) * wb) - (n : ℂ) * ((c : ℂ) * wc - (d : ℂ) * wd)‖ ≤
      |(n : ℝ) * (a - b) - (n : ℝ) * (c - d)| * ‖wa‖ + |(n : ℝ) * (c - d)| * ‖wa - wc‖ +
        |b - d| * ((n : ℝ) * ‖wa - wb‖) + |d| * ((n : ℝ) * ‖(wa - wb) - (wc - wd)‖) := by
  have e : (n : ℂ) * ((a : ℂ) * wa - (b : ℂ) * wb) - (n : ℂ) * ((c : ℂ) * wc - (d : ℂ) * wd) =
      (((n : ℝ) * (a - b) - (n : ℝ) * (c - d) : ℝ) : ℂ) * wa +
        (((n : ℝ) * (c - d) : ℝ) : ℂ) * (wa - wc) + ((b - d : ℝ) : ℂ) * ((n : ℂ) * (wa - wb)) +
        (d : ℂ) * ((n : ℂ) * ((wa - wb) - (wc - wd))) := by
    push_cast; ring
  rw [e]
  refine (norm_add₄_le ..).trans (le_of_eq ?_)
  simp only [norm_mul, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs, abs_mul,
    Nat.abs_cast]

section Kernel

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]

/-- **The zeroth weakened kernel at the printed constant** (MBM1 prop:photon-weakened-bounds, first
kernel, MBM1.tex:1230–1245, 1276–1278): if `|H(b, b')| ≤ C n⁻¹ e^{-γ d}`, then on the polydisc
`‖s_a‖ ≤ R`, `R ≥ 1`, `2 n_P log R ≤ γ M`, `M ≥ 9`,
`‖H(s)(b, b')‖ ≤ 116 C R^{n_P} n⁻¹ e^{-γ d / 2}`, `n_P = 402` (factor one). -/
theorem norm_weakenedLineMinimizer_le_fin_three (hN : M * K = N) (hM : 9 ≤ M) (hK : 2 ≤ K)
    {R γ C : ℝ} (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) (hC : 0 ≤ C) {z' : Fin 3 → ZMod N} {ν : Fin 3}
    (hH : ∀ (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
      |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (y : Fin 3 → ZMod (n * N)) (μ : Fin 3) :
    ‖weakenedLineMinimizer n M K s ⟨y, μ⟩ ⟨z', ν⟩‖ ≤ 116 * C * R ^ 402 * (n : ℝ)⁻¹ *
      Real.exp (-(γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  have hw := norm_minimizerWeight_le_fin_three hN hM hK hR hs hRγ (y := y) (q := y)
    (fun σ ↦ by simp) μ ⟨z', ν⟩
  set D := ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖
  have hR0 : 0 ≤ R ^ 402 := pow_nonneg (by linarith) _
  have hEP : Real.exp (-(γ * D)) * Real.exp (γ / 2 * D) = Real.exp (-(γ / 2 * D)) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [weakenedLineMinimizer]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| *
        ‖minimizerWeight n M K s ⟨y, μ⟩ ⟨z', ν⟩‖
      ≤ (C * (n : ℝ)⁻¹ * Real.exp (-(γ * D))) * (R ^ 402 * Real.exp (γ / 2 * D)) :=
        mul_le_mul (hH y μ) hw (norm_nonneg _) (by positivity)
    _ = 1 * C * R ^ 402 * (n : ℝ)⁻¹ * Real.exp (-(γ / 2 * D)) := by rw [← hEP]; ring
    _ ≤ 116 * C * R ^ 402 * (n : ℝ)⁻¹ * Real.exp (-(γ / 2 * D)) := by gcongr; norm_num

/-- **The first weakened kernel at the printed constant** (MBM1 prop:photon-weakened-bounds, first
difference kernel, MBM1.tex:1276–1278): the discrete product rule
`∂(H w)(b) = (∂H)(b) w(b⁺) + H(b) ∂w(b)` with `|w| ≤ Pm`, `|∂w| ≤ 9 Pm` bounds
`‖n (H(s)(y + e_α) - H(s)(y))‖` by
`10 C R^{n_P} n⁻¹ e^{-γ d / 2} ≤ 116 C R^{n_P} n⁻¹ e^{-γ d / 2}`. -/
theorem norm_mul_sub_weakenedLineMinimizer_le_fin_three (hN : M * K = N) (hM : 9 ≤ M)
    (hK : 2 ≤ K) {R γ C : ℝ} (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) (hC : 0 ≤ C) {z' : Fin 3 → ZMod N} {ν : Fin 3}
    (hH : ∀ (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
      |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (hD : ∀ (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3),
      |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3) :
    ‖(n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
        weakenedLineMinimizer n M K s ⟨y, μ⟩ ⟨z', ν⟩)‖ ≤ 116 * C * R ^ 402 * (n : ℝ)⁻¹ *
      Real.exp (-(γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  have hwa := norm_minimizerWeight_le_fin_three hN hM hK hR hs hRγ (y := y)
    (fun σ ↦ (natAbs_valMinAbs_sub_add_single_le y α σ).trans (by omega)) μ ⟨z', ν⟩
  have hdw := mul_norm_minimizerWeight_add_single_sub_le_fin_three hN hM hK hR hs hRγ (y := y)
    (q := y) (fun σ ↦ by simp) μ α ⟨z', ν⟩
  simp only [weakenedLineMinimizer]
  set D := ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖
  set P := R ^ 402 * Real.exp (γ / 2 * D)
  set E := Real.exp (-(γ * D))
  have hR0 : 0 ≤ R ^ 402 := pow_nonneg (by linarith) _
  have hP : 0 ≤ P := by positivity
  have hX : 0 ≤ C * (n : ℝ)⁻¹ * E := by positivity
  have hEP : E * P = R ^ 402 * Real.exp (-(γ / 2 * D)) := by
    simp only [E, P]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  refine (norm_natCast_mul_sub_mul_le n _ _ _ _).trans ?_
  calc _ ≤ (C * (n : ℝ)⁻¹ * E) * P + (C * (n : ℝ)⁻¹ * E) * (9 * P) :=
        add_le_add (mul_le_mul (hD y μ α) hwa (norm_nonneg _) hX)
          (mul_le_mul (hH y μ) hdw (by positivity) hX)
    _ = 10 * C * (n : ℝ)⁻¹ * (E * P) := by ring
    _ ≤ 116 * C * (n : ℝ)⁻¹ * (E * P) := by gcongr; norm_num
    _ = _ := by rw [hEP]; ring

/-- **The Hölder weakened kernel at the printed constant** (MBM1 prop:photon-weakened-bounds, short
Hölder first-difference kernel, MBM1.tex:1279–1291): for a displacement `r` of sup norm
`‖r‖ ≤ n` (one unit), with `|w| ≤ Pm`, `|w(b̃⁺) - w(b⁺)| ≤ 27 ρ Pm`, `|∂w| ≤ 9 Pm`,
`|∂w(b̃) - ∂w(b)| ≤ 14 ρ Pm` and the path sum `|H(b̃) - H(b)| ≤ 3 ρ C n⁻¹ e^γ e^{-γ d}`
(`ρ = ‖r‖ / n ≤ ρ^θ`), the four terms of the product rule have MBM1's printed factors
`1, 27, 27 e^γ, 14`, whose sum is at most `116` (`γ ≤ 1`); so the Hölder difference is at most
`116 C R^{n_P} n⁻¹ ρ^θ e^{-γ d / 2}`. -/
theorem norm_sub_mul_sub_weakenedLineMinimizer_le_fin_three (hN : M * K = N) (hM : 9 ≤ M)
    (hK : 2 ≤ K) {R γ C θ : ℝ} (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R)
    (hRγ : 2 * 402 * Real.log R ≤ γ * M) (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hθ1 : θ ≤ 1) {z' : Fin 3 → ZMod N} {ν : Fin 3}
    (hH : ∀ (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
      |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (hD : ∀ (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3),
      |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
        C * (n : ℝ)⁻¹ * Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (hHo : ∀ (y : Fin 3 → ZMod (n * N)) (r : Fin 3 → ℤ), ‖r‖ ≤ n → ∀ μ α : Fin 3,
      |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + fun σ ↦ (r σ : ZMod (n * N)) : Fin 3 → ZMod (n * N)), μ⟩) -
        (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
            ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
        (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
          LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
        C * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ *
          Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))
    (y : Fin 3 → ZMod (n * N)) (r : Fin 3 → ℤ) (hr : ‖r‖ ≤ n) (μ α : Fin 3) :
    ‖(n : ℂ) * (weakenedLineMinimizer n M K s
          ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
        weakenedLineMinimizer n M K s ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ ⟨z', ν⟩) -
      (n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
        weakenedLineMinimizer n M K s ⟨y, μ⟩ ⟨z', ν⟩)‖ ≤
      116 * C * R ^ 402 * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ *
        Real.exp (-(γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hr' : ∀ σ, (y σ - (y + fun σ ↦ (r σ : ZMod (n * N))) σ).valMinAbs.natAbs ≤ n := fun σ ↦
    (natAbs_valMinAbs_sub_add_intCast_le y r σ).trans (natAbs_le_of_norm_le hr σ)
  have hr1 : ∀ σ, (y σ - (y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1 :
      Fin 3 → ZMod (n * N)) σ).valMinAbs.natAbs ≤ n + 1 := fun σ ↦
    (natAbs_valMinAbs_sub_le_add _ ((y + fun σ ↦ (r σ : ZMod (n * N))) σ) _).trans
      (add_le_add (hr' σ) (natAbs_valMinAbs_sub_add_single_le _ α σ))
  have hwa := norm_minimizerWeight_le_fin_three hN hM hK hR hs hRγ hr1 μ ⟨z', ν⟩
  have hwc := norm_minimizerWeight_add_intCast_sub_le_fin_three hN hM hK hR hs hRγ
    (natAbs_valMinAbs_sub_add_single_le y α) r hr μ ⟨z', ν⟩
  rw [add_right_comm y (Pi.single α 1)] at hwc
  have hwb := mul_norm_minimizerWeight_add_single_sub_le_fin_three hN hM hK hR hs hRγ hr' μ α
    ⟨z', ν⟩
  have hwd := mul_norm_minimizerWeight_sub_sub_le_fin_three hN hM hK hR hs hRγ y r hr μ α ⟨z', ν⟩
  have hpath := abs_add_intCast_sub_le_of_abs_mul_add_single_sub_le hγ0
    (fun p ↦ (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨p, μ⟩) (fun p α' ↦ hD p μ α') y r hr
  simp only [weakenedLineMinimizer]
  set D := ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖
  set P := R ^ 402 * Real.exp (γ / 2 * D)
  set E := Real.exp (-(γ * D))
  have hℓ : (∑ σ, |(r σ : ℝ)|) / n ≤ 3 * (‖r‖ / n) := by
    have : ∑ σ, |(r σ : ℝ)| ≤ 3 * ‖r‖ := by
      calc ∑ σ, |(r σ : ℝ)| ≤ ∑ _σ : Fin 3, ‖r‖ := sum_le_sum fun σ _ ↦ by
            have := norm_le_pi_norm r σ
            rwa [Int.norm_eq_abs] at this
        _ = 3 * ‖r‖ := by simp
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right this hn0.le
  set ρ := ‖r‖ / n
  have hρ0 : 0 ≤ ρ := div_nonneg (norm_nonneg r) hn0.le
  have hρ1 : ρ ≤ 1 := by rw [div_le_one hn0]; exact hr
  have hρθ : ρ ≤ ρ ^ θ := Real.self_le_rpow_of_le_one hρ0 hρ1 hθ1
  have he : Real.exp γ ≤ 2.7182818286 :=
    (Real.exp_le_exp.2 hγ1).trans Real.exp_one_lt_d9.le
  have heγ : 0 ≤ Real.exp γ := (Real.exp_pos γ).le
  have hR0 : 0 ≤ R ^ 402 := pow_nonneg (by linarith) _
  have hP : 0 ≤ P := by positivity
  have hX : 0 ≤ C * (n : ℝ)⁻¹ * E := by positivity
  have hEP : E * P = R ^ 402 * Real.exp (-(γ / 2 * D)) := by
    simp only [E, P]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hpath' : |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
        LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
          ⟨(y + fun σ ↦ (r σ : ZMod (n * N)) : Fin 3 → ZMod (n * N)), μ⟩ -
      (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
        LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
      3 * ρ * (C * (n : ℝ)⁻¹ * Real.exp γ * E) :=
    hpath.trans (mul_le_mul_of_nonneg_right hℓ (by positivity))
  refine (norm_natCast_mul_sub_sub_le n _ _ _ _ _ _ _ _).trans ?_
  calc _ ≤ (C * (n : ℝ)⁻¹ * ρ ^ θ * E) * P + (C * (n : ℝ)⁻¹ * E) * (27 * ρ * P) +
        3 * ρ * (C * (n : ℝ)⁻¹ * Real.exp γ * E) * (9 * P) +
          (C * (n : ℝ)⁻¹ * E) * (14 * ρ * P) :=
        add_le_add (add_le_add (add_le_add
          (mul_le_mul (hHo y r hr μ α) hwa (norm_nonneg _) (by positivity))
          (mul_le_mul (hD y μ α) hwc (norm_nonneg _) hX))
          (mul_le_mul hpath' hwb (by positivity) (by positivity)))
          (mul_le_mul (hH y μ) hwd (by positivity) hX)
    _ = (C * (n : ℝ)⁻¹ * (E * P)) * (ρ ^ θ + 27 * ρ + 27 * Real.exp γ * ρ + 14 * ρ) := by ring
    _ ≤ (C * (n : ℝ)⁻¹ * (E * P)) * (116 * ρ ^ θ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 : Real.exp γ * ρ ≤ 2.7182818286 * ρ ^ θ :=
          mul_le_mul he hρθ hρ0 (by norm_num)
        nlinarith [Real.rpow_nonneg hρ0 θ]
    _ = _ := by rw [hEP]; ring

end Kernel

section LevelZero

/-- The sup distance of `(ℤ/m)^ι` is at most the `ℓ¹` distance. -/
theorem norm_valMinAbs_sub_le_torusDist {ι : Type*} [Fintype ι] {m : ℕ} (x y : ι → ZMod m) :
    ‖fun σ ↦ (x σ - y σ).valMinAbs‖ ≤ torusDist x y := by
  refine (pi_norm_le_iff_of_nonneg (LatticeGauge.Abelian.torusDist_nonneg' x y)).2 fun σ ↦ ?_
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact single_le_sum (f := fun ν ↦ ((x ν - y ν).valMinAbs.natAbs : ℝ))
    (fun _ _ ↦ by positivity) (mem_univ σ)

variable {N M K : ℕ} [NeZero N] [NeZero K]

/-- **A level-zero entry near `y`** (MBM1 (photon-weakened-level-zero)): if the row link is based
within sup distance `t` of `y`, the entry of the diagonal family is at most
`R^{27} e^{γ t / 2} e^{-γ d(y, b') / 2}` (at most `27` factors). -/
theorem norm_weakenedDiagonal_le_of_norm_valMinAbs_le (hN : M * K = N) (hM : 0 < M)
    {R γ t : ℝ} (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R) (hγ : 0 ≤ γ)
    {y q : Fin 3 → ZMod N} (hq : ‖fun σ ↦ (y σ - q σ).valMinAbs‖ ≤ t) (μ : Fin 3)
    (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)) :
    ‖weakenedDiagonal M K s ⟨q, μ⟩ b'‖ ≤ R ^ 27 * Real.exp (γ / 2 * t) *
      Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) := by
  have h := norm_weakenedDiagonal_apply_le hN hM hR hs ⟨q, μ⟩ b'
  simp only [Fintype.card_fin] at h
  have hR0 : 0 ≤ R := by linarith
  split_ifs at h with hb
  · subst hb
    dsimp only
    have hD : ‖fun σ ↦ (y σ - q σ).valMinAbs‖ ≤ t := hq
    have h1 : 1 ≤ Real.exp (γ / 2 * t) * Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - q σ).valMinAbs‖)) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc ‖weakenedDiagonal M K s ⟨q, μ⟩ ⟨q, μ⟩‖ ≤ R ^ 27 * 1 := by norm_num at h ⊢; exact h
      _ ≤ R ^ 27 * (Real.exp (γ / 2 * t) *
          Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - q σ).valMinAbs‖))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  · exact h.trans (by positivity)

/-- **The level-zero diagonal family at the printed constant** (MBM1 (photon-weakened-level-zero),
MBM1.tex:1293–1304): with `C ≥ 4 e²` and `0 ≤ γ ≤ 1`, on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, the
entries of `H_0(s)`, its first differences (two diagonal terms) and its Hölder differences over
sup displacements `‖r‖ ≤ 1` (four terms within sup distance two) are at most
`116 C R^{n_P} e^{-γ d / 2}`, resp. `116 C R^{n_P} ‖r‖^θ e^{-γ d / 2}` (their entries are at most
`4 e^{γ} R^{27} e^{-γ d / 2}`). -/
theorem norm_weakenedDiagonal_bounds_fin_three (hN : M * K = N) (hM : 0 < M) {R γ C θ : ℝ}
    (hR : 1 ≤ R) {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R) (hC : 4 * Real.exp 2 ≤ C)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∀ (y : Fin 3 → ZMod N) (μ : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)),
      ‖weakenedDiagonal M K s ⟨y, μ⟩ b'‖ ≤ 116 * C * R ^ 402 *
        Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖))) ∧
    (∀ (y : Fin 3 → ZMod N) (μ α : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)),
      ‖weakenedDiagonal M K s ⟨y + Pi.single α 1, μ⟩ b' - weakenedDiagonal M K s ⟨y, μ⟩ b'‖ ≤
        116 * C * R ^ 402 * Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖))) ∧
    ∀ (y : Fin 3 → ZMod N) (r : Fin 3 → ℤ), ‖r‖ ≤ 1 →
      ∀ (μ α : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)),
      ‖(weakenedDiagonal M K s ⟨y + (fun σ ↦ (r σ : ZMod N)) + Pi.single α 1, μ⟩ b' -
          weakenedDiagonal M K s ⟨y + fun σ ↦ (r σ : ZMod N), μ⟩ b') -
        (weakenedDiagonal M K s ⟨y + Pi.single α 1, μ⟩ b' - weakenedDiagonal M K s ⟨y, μ⟩ b')‖ ≤
        116 * C * R ^ 402 * ‖r‖ ^ θ *
          Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) := by
  have hR0 : 0 ≤ R ^ 27 := pow_nonneg (by linarith) _
  have hRR : R ^ 27 ≤ R ^ 402 := pow_le_pow_right₀ hR (by norm_num)
  have he2 : (4 : ℝ) ≤ 4 * Real.exp 2 := by
    have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hC4 : (4 : ℝ) ≤ C := he2.trans hC
  have hexp : ∀ t : ℝ, t ≤ 2 → Real.exp (γ / 2 * t) ≤ 3 := fun t ht ↦
    (Real.exp_le_exp.2 (by nlinarith : γ / 2 * t ≤ 1)).trans Real.exp_one_lt_three.le
  have hd0 : ∀ q : Fin 3 → ZMod N, ‖fun σ ↦ (q σ - q σ).valMinAbs‖ ≤ 0 := fun q ↦ by
    exact_mod_cast norm_valMinAbs_sub_le_of_natAbs_le (t := 0) fun σ ↦ by simp
  have hd1 : ∀ (q : Fin 3 → ZMod N) (α : Fin 3),
      ‖fun σ ↦ (q σ - (q + Pi.single α 1 : Fin 3 → ZMod N) σ).valMinAbs‖ ≤ 1 := fun q α ↦ by
    exact_mod_cast norm_valMinAbs_sub_le_of_natAbs_le (t := 1)
      (natAbs_valMinAbs_sub_add_single_le q α)
  -- the common estimate: `≤ 3 R^27 e^{-γ d / 2}` per entry within sup distance two
  have hent : ∀ {q y : Fin 3 → ZMod N} {t : ℝ}, ‖fun σ ↦ (y σ - q σ).valMinAbs‖ ≤ t → t ≤ 2 →
      ∀ μ b', ‖weakenedDiagonal M K s ⟨q, μ⟩ b'‖ ≤ 3 * R ^ 27 *
        Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) := fun {q y t} hq ht μ b' ↦ by
    refine (norm_weakenedDiagonal_le_of_norm_valMinAbs_le hN hM hR hs hγ0 hq μ b').trans ?_
    have := hexp _ ht
    calc R ^ 27 * Real.exp (γ / 2 * t) *
          Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖))
        ≤ R ^ 27 * 3 * Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) := by gcongr
      _ = _ := by ring
  have hC0 : 0 ≤ C := by linarith
  have hR4 : 0 ≤ R ^ 402 := pow_nonneg (by linarith) _
  have hk : ∀ k : ℝ, 0 ≤ k → k ≤ 12 → k * R ^ 27 ≤ 116 * C * R ^ 402 := fun k hk0 hk1 ↦ by
    nlinarith [mul_le_mul_of_nonneg_right hC4 hR4, mul_le_mul_of_nonneg_left hRR hk0]
  refine ⟨fun y μ b' ↦ ?_, fun y μ α b' ↦ ?_, fun y r hr μ α b' ↦ ?_⟩
  · exact (hent (hd0 y) (by norm_num) μ b').trans
      (mul_le_mul_of_nonneg_right (hk 3 (by norm_num) (by norm_num)) (Real.exp_pos _).le)
  · calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 3 * R ^ 27 * Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) +
          3 * R ^ 27 * Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) :=
        add_le_add (hent (hd1 y α) (by norm_num) μ b') (hent (hd0 y) (by norm_num) μ b')
      _ = 6 * R ^ 27 * Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hk 6 (by norm_num) (by norm_num)) (Real.exp_pos _).le
  · by_cases hr0 : ∀ σ, r σ = 0
    · have hz : (fun σ ↦ (r σ : ZMod N)) = 0 := funext fun σ ↦ by simp [hr0 σ]
      rw [hz, add_zero, sub_self, norm_zero]
      positivity
    push Not at hr0
    obtain ⟨τ, hτ⟩ := hr0
    have hρ : ‖r‖ = 1 := by
      refine le_antisymm hr ?_
      have h1 := norm_le_pi_norm r τ
      rw [Int.norm_eq_abs] at h1
      have : (1 : ℝ) ≤ |(r τ : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hτ
      linarith
    have hry : ‖fun σ ↦ (y σ - (y + fun σ ↦ (r σ : ZMod N)) σ).valMinAbs‖ ≤ 1 := by
      exact_mod_cast norm_valMinAbs_sub_le_of_natAbs_le (t := 1) fun σ ↦
        (natAbs_valMinAbs_sub_add_intCast_le y r σ).trans
          (natAbs_le_of_norm_le (n := 1) (by rw [Nat.cast_one]; exact hr) σ)
    have hrey : ‖fun σ ↦ (y σ - (y + (fun σ ↦ (r σ : ZMod N)) + Pi.single α 1 :
        Fin 3 → ZMod N) σ).valMinAbs‖ ≤ 2 := by
      exact_mod_cast norm_valMinAbs_sub_le_of_natAbs_le (t := 2) fun σ ↦
        (natAbs_valMinAbs_sub_le_add _ ((y + fun σ ↦ (r σ : ZMod N)) σ) _).trans
          (add_le_add ((natAbs_valMinAbs_sub_add_intCast_le y r σ).trans
            (natAbs_le_of_norm_le (n := 1) (by rw [Nat.cast_one]; exact hr) σ))
            (natAbs_valMinAbs_sub_add_single_le _ α σ))
    rw [hρ, Real.one_rpow, mul_one]
    set E := Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖))
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ (3 * R ^ 27 * E + 3 * R ^ 27 * E) + (3 * R ^ 27 * E + 3 * R ^ 27 * E) :=
        add_le_add ((norm_sub_le _ _).trans (add_le_add (hent hrey (by norm_num) μ b')
          (hent hry (by norm_num) μ b'))) ((norm_sub_le _ _).trans
          (add_le_add (hent (hd1 y α) (by norm_num) μ b') (hent (hd0 y) (by norm_num) μ b')))
      _ = 12 * R ^ 27 * E := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hk 12 (by norm_num) le_rfl) (Real.exp_pos _).le

end LevelZero

/-- **The sup distance to `z` drops by at most `‖s‖` under the displacement `s`.** -/
theorem norm_valMinAbs_sub_le_add_norm {ι : Type*} [Fintype ι] {m : ℕ} [NeZero m]
    (y z : ι → ZMod m) (s : ι → ℤ) :
    ‖fun σ ↦ (y σ - z σ).valMinAbs‖ ≤
      ‖fun σ ↦ ((y + fun σ ↦ (s σ : ZMod m)) σ - z σ).valMinAbs‖ + ‖s‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ ↦ ?_
  have htri := ZMod.natAbs_valMinAbs_add_le (y σ - (y + fun σ ↦ (s σ : ZMod m)) σ)
    ((y + fun σ ↦ (s σ : ZMod m)) σ - z σ)
  rw [sub_add_sub_cancel] at htri
  rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h1 : ((y σ - (y + fun σ ↦ (s σ : ZMod m)) σ).valMinAbs.natAbs : ℝ) ≤ (s σ).natAbs := by
    exact_mod_cast natAbs_valMinAbs_sub_add_intCast_le y s σ
  have h2 : ((s σ).natAbs : ℝ) ≤ ‖s‖ := by
    have := norm_le_pi_norm s σ
    rw [Int.norm_eq_abs] at this
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact this
  have h3 : (((y + fun σ ↦ (s σ : ZMod m)) σ - z σ).valMinAbs.natAbs : ℝ) ≤
      ‖fun σ ↦ ((y + fun σ ↦ (s σ : ZMod m)) σ - z σ).valMinAbs‖ := by
    have := norm_le_pi_norm (fun σ ↦ ((y + fun σ ↦ (s σ : ZMod m)) σ - z σ).valMinAbs) σ
    rwa [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at this
  have h4 : ((y σ - z σ).valMinAbs.natAbs : ℝ) ≤
      ((y σ - (y + fun σ ↦ (s σ : ZMod m)) σ).valMinAbs.natAbs : ℝ) +
        (((y + fun σ ↦ (s σ : ZMod m)) σ - z σ).valMinAbs.natAbs : ℝ) := by
    exact_mod_cast htri.trans (Int.natAbs_add_le _ _)
  linarith

/-- **The common photon constants** (MBM1 thm:maxwell-block, kernel clauses and last clause, and
(photon-square-root-decay), OLD MBM1.tex:208–239, 597–603, 882–899; eq:photon-kernel-regularity
= QED3.tex:4557–4563): for `0 ≤ θ < 1` there are `C_P ≥ 4 e²` and `0 < γ_P ≤ 1` such that,
uniformly in the odd side `n` and the torus, the straight-line minimiser kernel
`H(δ_{(z', ν)})(y, μ)`, its fine difference
`n (H(y + e_α) - H(y))` and the Hölder difference of the fine difference over a displacement `s`
of sup norm `‖s‖ ≤ n` (initial points at distance at most one unit, QED3.tex:4562) are bounded by
`C_P n⁻¹ e^{-γ_P d}`, `C_P n⁻¹ e^{-γ_P d}` and `C_P n⁻¹ (‖s‖ / n)^θ e^{-γ_P d}` (`d` the periodic
sup distance of the block `z` of `y` from `z'`), and at every level the coordinate root
`C_k^{1/2}` is primitive along the supports with `(C_P, γ_P)`. From the `ℓ¹` form
(`exists_photonConstants_sum_abs`) by chains of coordinate displacements, at
`C_P = (#ι + 1) e C`. -/
theorem exists_photonConstants {ι : Type*} [Fintype ι] [LinearOrder ι] {θ : ℝ} (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 4 * Real.exp 2 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (μ : ι),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (μ α : ι),
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : ι → ZMod N) (ν : ι) (y : ι → ZMod (n * N)) (s : ι → ℤ),
          ‖s‖ ≤ n → ∀ μ α : ι,
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ)
                ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ)
                ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : ι → ZMod (n * N)), μ⟩) -
            (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨(y + Pi.single α 1 : ι → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      ∀ (k N : ℕ) [NeZero N], IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
        ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) C γ := by
  obtain ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, h3⟩ := exists_photonConstants_sum_abs hθ0 hθ1 L hL b
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hK : 1 ≤ ((Fintype.card ι : ℝ) + 1) * Real.exp 1 := by
    nlinarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  have hCC : C ≤ ((Fintype.card ι : ℝ) + 1) * Real.exp 1 * C := le_mul_of_one_le_left hC hK
  refine ⟨((Fintype.card ι : ℝ) + 1) * Real.exp 1 * C, γ, hC4.trans hCC, hγ, hγ1,
    fun n N _ _ hn z' ν y μ ↦ (h0 n N hn z' ν y μ).trans (by gcongr),
    fun n N _ _ hn z' ν y μ α ↦ (h1 n N hn z' ν y μ α).trans (by gcongr),
    fun n N _ _ hn z' ν y s hs μ α ↦ ?_, fun k N _ Υ Υ' ↦ (h3 k N Υ Υ').trans
      (mul_le_mul_of_nonneg_right hCC (Real.exp_pos _).le)⟩
  have h := norm_add_intCast_sub_le_card_mul_exp_of_sum_abs (E := ℝ) hθ0
    (B := C * (n : ℝ)⁻¹) (mul_nonneg hC (inv_nonneg.2 (Nat.cast_nonneg _))) hγ.le
    (fun p ↦ (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
      LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨p + Pi.single α 1, μ⟩ -
      (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨p, μ⟩))
    (fun p ↦ ‖fun σ ↦ (torusBlockIndex n N p σ - z' σ).valMinAbs‖) y s hs
    (fun s' hs' ↦ norm_valMinAbs_torusBlockIndex_sub_le_add_one_of_natAbs_le
      (fun σ ↦ (natAbs_valMinAbs_sub_add_intCast_le y s' σ).trans
        (natAbs_le_of_norm_le hs' σ)) z')
    (fun y' t ht ↦ by rw [Real.norm_eq_abs]; exact h2 n N hn z' ν y' t ht μ α)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  have heγ : Real.exp γ ≤ Real.exp 1 := Real.exp_le_exp.2 hγ1
  have hX : 0 ≤ (n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
      Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)) := by positivity
  calc _ = (Fintype.card ι * Real.exp γ) * (C * ((n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
        Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))) := by ring
    _ ≤ (((Fintype.card ι : ℝ) + 1) * Real.exp 1) * (C * ((n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
        Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) heγ (Real.exp_pos _).le
          (by positivity)) (mul_nonneg hC hX)
    _ = _ := by ring

/-- **MBM1 prop:photon-weakened-bounds** (OLD MBM1.tex:1198–1304 = QED3.tex:5121–5226,
prop:photon-weakened-bounds L5153–5169, eq:photon-weakened-level-zero L5218): for
`0 ≤ θ < 1` there are the photon constants `C_P ≥ 4 e²`, `0 < γ_P ≤ 1` of thm:maxwell-block
(`exists_photonConstants`: the three kernels of `H` at `C_P n⁻¹ e^{-γ_P d}`, the coordinate root
primitive with `(C_P, γ_P)`) such that, under (photon-weakening-scale) `2 n_P log R ≤ γ_P M`,
`n_P = 402`, `M ≥ 9` (MBM1's `M = L^m ≥ L²`), on the closed polydisc `‖s_a‖ ≤ R`, `R ≥ 1`
(MBM1's `R = M^{α₀}`), with `C^P = 116 C_P R^{n_P}` and `γ^P = γ_P / 2`:
* (photon-weakened-regularity): `‖H(s)(b, b')‖`, `‖∂H(s)(b, b')‖ ≤ C^P n⁻¹ e^{-γ^P d}` and the
  Hölder difference `‖∂H(s)(b̃, b') - ∂H(s)(b, b')‖ ≤ C^P n⁻¹ (‖r‖ / n)^θ e^{-γ^P d}` for
  `b̃ = b + r` at sup distance `‖r‖ ≤ n` (one unit; `d` the periodic sup distance of the block of
  `b` from the initial site of `b'`, `n⁻¹` the normalisation of a fine link of a coarse unit
  field);
* (photon-weakened-root-decay): the weakened coordinate root `C_k^{1/2}(s)` is primitive along the
  supports with `(C^P, γ^P)` at every level;
* (photon-weakened-level-zero): at level zero (`n = 1`) the diagonal family `H_0(s)`, its first
  differences and its Hölder differences over `‖r‖ ≤ 1` satisfy the same bounds (by
  `C_P ≥ 4 e²`; any `M > 0`).
The `(C_P, γ_P)` are those of `exists_photonConstants`, and the proof is MBM1's: in the Hölder
product rule the four terms carry the printed factors `1, 27, 27 e^{γ_P}, 14` (the source cutoff
`χ_c = linkCutoff`, `27` cubes, `M ≥ 9`), whose sum is at most `116`. -/
theorem exists_photonConstants_weakened_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (L : ℕ)
    [NeZero L] (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ C γ : ℝ, 4 * Real.exp 2 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3),
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (s : Fin 3 → ℤ),
          ‖s‖ ≤ n → ∀ μ α : Fin 3,
          |(n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + (fun σ ↦ (s σ : ZMod (n * N))) + Pi.single α 1 :
                  Fin 3 → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + fun σ ↦ (s σ : ZMod (n * N)) : Fin 3 → ZMod (n * N)), μ⟩) -
            (n : ℝ) * ((lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ)
                ⟨(y + Pi.single α 1 : Fin 3 → ZMod (n * N)), μ⟩ -
            (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩)| ≤
            C * (n : ℝ)⁻¹ * (‖s‖ / n) ^ θ *
              Real.exp (-(γ * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (k N : ℕ) [NeZero N], IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
        ((sliceBasis N b)ᵀ * sliceCovarianceRoot (Fin 3) L N k * sliceBasis N b) C γ) ∧
      (∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], Odd n → M * K = N → 9 ≤ M → 2 ≤ K →
        ∀ R : ℝ, 1 ≤ R → 2 * 402 * Real.log R ≤ γ * M → ∀ s : (Fin 3 → ZMod K) → ℂ,
          (∀ a, ‖s a‖ ≤ R) →
          (∀ (y : Fin 3 → ZMod (n * N)) (μ : Fin 3) (z' : Fin 3 → ZMod N) (ν : Fin 3),
            ‖weakenedLineMinimizer n M K s ⟨y, μ⟩ ⟨z', ν⟩‖ ≤ 116 * C * R ^ 402 * (n : ℝ)⁻¹ *
              Real.exp (-(γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
          (∀ (y : Fin 3 → ZMod (n * N)) (μ α : Fin 3) (z' : Fin 3 → ZMod N) (ν : Fin 3),
            ‖(n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
                weakenedLineMinimizer n M K s ⟨y, μ⟩ ⟨z', ν⟩)‖ ≤
              116 * C * R ^ 402 * (n : ℝ)⁻¹ *
                Real.exp (-(γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
          ∀ (y : Fin 3 → ZMod (n * N)) (r : Fin 3 → ℤ), ‖r‖ ≤ n →
            ∀ (μ α : Fin 3) (z' : Fin 3 → ZMod N) (ν : Fin 3),
            ‖(n : ℂ) * (weakenedLineMinimizer n M K s
                  ⟨y + (fun σ ↦ (r σ : ZMod (n * N))) + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
                weakenedLineMinimizer n M K s ⟨y + fun σ ↦ (r σ : ZMod (n * N)), μ⟩ ⟨z', ν⟩) -
              (n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ ⟨z', ν⟩ -
                weakenedLineMinimizer n M K s ⟨y, μ⟩ ⟨z', ν⟩)‖ ≤
              116 * C * R ^ 402 * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ *
                Real.exp (-(γ / 2 * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) ∧
      (∀ (N M K k : ℕ) [NeZero N] [NeZero K], M * K = N → 9 ≤ M → ∀ R : ℝ, 1 ≤ R →
        2 * 402 * Real.log R ≤ γ * M → ∀ s : (Fin 3 → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
          IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
            (weakenedSliceCovarianceRoot L M K k b s) (116 * C * R ^ 402) (γ / 2)) ∧
      ∀ (N M K : ℕ) [NeZero N] [NeZero K], M * K = N → 0 < M → ∀ R : ℝ, 1 ≤ R →
        ∀ s : (Fin 3 → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
        (∀ (y : Fin 3 → ZMod N) (μ : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)),
          ‖weakenedDiagonal M K s ⟨y, μ⟩ b'‖ ≤ 116 * C * R ^ 402 *
            Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖))) ∧
        (∀ (y : Fin 3 → ZMod N) (μ α : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)),
          ‖weakenedDiagonal M K s ⟨y + Pi.single α 1, μ⟩ b' - weakenedDiagonal M K s ⟨y, μ⟩ b'‖ ≤
            116 * C * R ^ 402 * Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖))) ∧
        ∀ (y : Fin 3 → ZMod N) (r : Fin 3 → ℤ), ‖r‖ ≤ 1 →
          ∀ (μ α : Fin 3) (b' : LatticeLink (Fin 3 → ZMod N) (Fin 3)),
          ‖(weakenedDiagonal M K s ⟨y + (fun σ ↦ (r σ : ZMod N)) + Pi.single α 1, μ⟩ b' -
              weakenedDiagonal M K s ⟨y + fun σ ↦ (r σ : ZMod N), μ⟩ b') -
            (weakenedDiagonal M K s ⟨y + Pi.single α 1, μ⟩ b' -
              weakenedDiagonal M K s ⟨y, μ⟩ b')‖ ≤
            116 * C * R ^ 402 * ‖r‖ ^ θ *
              Real.exp (-(γ / 2 * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)) := by
  obtain ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, h3⟩ := exists_photonConstants (ι := Fin 3) hθ0 hθ1 L hL b
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  refine ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, h3,
    fun n N M K _ _ _ hn hN hM hK R hR hRγ s hs ↦ ⟨fun y μ z' ν ↦
      norm_weakenedLineMinimizer_le_fin_three hN hM hK hR hs hRγ hC (h0 n N hn z' ν) y μ,
      fun y μ α z' ν ↦ norm_mul_sub_weakenedLineMinimizer_le_fin_three hN hM hK hR hs hRγ hC
        (h0 n N hn z' ν) (h1 n N hn z' ν) y μ α,
      fun y r hr μ α z' ν ↦ norm_sub_mul_sub_weakenedLineMinimizer_le_fin_three hN hM hK hR hs
        hRγ hC hγ.le hγ1 hθ1.le (h0 n N hn z' ν) (h1 n N hn z' ν)
        (fun y t ht μ α ↦ h2 n N hn z' ν y t ht μ α) y r hr μ α⟩,
    fun N M K k _ _ hN hM R hR hRγ s hs Υ Υ' ↦ ?_,
    fun N M K _ _ hN hM R hR s hs ↦
      norm_weakenedDiagonal_bounds_fin_three hN hM hR hs hC4 hγ.le hγ1⟩
  have h := isPrimitiveKernelOn_weakenedSliceCovarianceRoot_of_isPrimitiveKernelOn b k (h3 k N)
    hN hM hR hRγ hs Υ Υ'
  have hR0 : 0 ≤ R ^ 402 := pow_nonneg (by linarith) _
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  nlinarith [mul_nonneg hC hR0]

section RowSum

/-- **A weighted row against a bounded vector** (the summation step of
prop:photon-domain-preservation, OLD MBM1.tex:1415–1426 = QED3.tex:5328–5340): if
`‖a_j‖ ≤ C w_j`, `∑_j w_j ≤ c` and `‖v‖_∞ ≤ V`, then `‖∑_j a_j v_j‖ ≤ C c V`. -/
theorem norm_sum_mul_le_of_row {J 𝕜 : Type*} [Fintype J] [SeminormedRing 𝕜] {a v : J → 𝕜}
    {w : J → ℝ} {C c V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (ha : ∀ j, ‖a j‖ ≤ C * w j)
    (hw : ∑ j, w j ≤ c) (hv : ∀ j, ‖v j‖ ≤ V) : ‖∑ j, a j * v j‖ ≤ C * c * V :=
  calc ‖∑ j, a j * v j‖ ≤ ∑ j, ‖a j‖ * ‖v j‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ norm_mul_le _ _)
    _ ≤ ∑ j, C * w j * V := sum_le_sum fun j _ ↦
        mul_le_mul (ha j) (hv j) (norm_nonneg _) ((norm_nonneg _).trans (ha j))
    _ = C * (∑ j, w j) * V := by rw [← sum_mul, ← mul_sum]
    _ ≤ C * c * V := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC) hV

/-- **A row of a matrix against a bounded vector**: if `‖A i j‖ ≤ C w_j` along the row `i`,
`∑_j w_j ≤ c` and `‖v‖_∞ ≤ V`, then `‖(A v)_i‖ ≤ C c V` (`norm_sum_mul_le_of_row`). -/
theorem norm_mulVec_apply_le_of_row {I J 𝕜 : Type*} [Fintype J] [SeminormedRing 𝕜]
    {A : Matrix I J 𝕜} {v : J → 𝕜} {w : J → ℝ} {C c V : ℝ} {i : I} (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hA : ∀ j, ‖A i j‖ ≤ C * w j) (hw : ∑ j, w j ≤ c) (hv : ∀ j, ‖v j‖ ≤ V) :
    ‖(A *ᵥ v) i‖ ≤ C * c * V := by
  simp only [mulVec, dotProduct]
  exact norm_sum_mul_le_of_row hC hV hA hw hv

/-- **The input-bond row sums** (the second supremum defining `c_γ`, OLD MBM1.tex:1357–1366 =
QED3.tex:5279–5287) in the periodic sup distance:
`∑_{b'} e^{-γ |x - x_{b'}|_∞} ≤ #ι T_{#ι}(γ / #ι)`, uniformly in the torus. -/
theorem sum_exp_neg_mul_norm_valMinAbs_site_le {ι : Type*} [Fintype ι] [LinearOrder ι]
    [Nonempty ι] {m : ℕ} [NeZero m] (x : ι → ZMod m) {γ : ℝ} (hγ : 0 < γ) :
    ∑ l : LatticeLink (ι → ZMod m) ι, Real.exp (-(γ * ‖fun σ ↦ (x σ - l.site σ).valMinAbs‖)) ≤
      Fintype.card ι * Abelian.torusExpSum (Fintype.card ι) (γ / Fintype.card ι) := by
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  refine (sum_le_sum fun l _ ↦ Real.exp_le_exp.2 ?_).trans
    (sum_exp_neg_mul_torusDist_site_le x (div_pos hγ hd))
  have h := mul_le_mul_of_nonneg_left (torusDist_le_card_mul_norm x l.site)
    (div_pos hγ hd).le
  rw [← mul_assoc, div_mul_cancel₀ γ hd.ne'] at h
  linarith

/-- **The sup distance of two points of two sets** is at most the set distance plus the two sup
radii about the points. -/
theorem torusSupDist_le_setTorusSupDist_add {ι : Type*} [Fintype ι] {m D : ℕ}
    {A B : Finset (ι → ZMod m)} {x x' : ι → ZMod m} (hx : x ∈ A) (hx' : x' ∈ B)
    (hA : ∀ a ∈ A, torusSupDist x a ≤ D) (hB : ∀ b ∈ B, torusSupDist b x' ≤ D) :
    torusSupDist x x' ≤ setTorusSupDist A B + 2 * D := by
  obtain ⟨a, ha, b, hb, hab⟩ := exists_eq_setTorusSupDist ⟨x, hx⟩ ⟨x', hx'⟩
  have h1 := torusSupDist_triangle x a x'
  have h2 := torusSupDist_triangle a b x'
  have h3 := hA a ha
  have h4 := hB b hb
  omega

/-- **The sites of a basis vector are within sup distance `#ι L` of each other.** -/
theorem torusSupDist_le_of_mem_sliceBasisSites {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*} (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
    {x x' : ι → ZMod (L * N)} (hx : x ∈ sliceBasisSites L N Υ)
    (hx' : x' ∈ sliceBasisSites L N Υ) : torusSupDist x x' ≤ Fintype.card ι * L := by
  refine torusSupDist_le_iff.2 fun μ ↦ ?_
  have h := torusDist_le_of_mem_sliceBasisSites Υ hx hx'
  rw [torusDist] at h
  have := single_le_sum (f := fun ν ↦ ((x ν - x' ν).valMinAbs.natAbs : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ μ)
  exact_mod_cast this.trans h

/-- **The basis-coordinate row sums** (the first supremum defining `c_γ`, OLD MBM1.tex:1357–1366 =
QED3.tex:5279–5287): `∑_{Υ'} e^{-γ d(St Υ, St Υ')}` is at most
`e^{2γ #ι L} (#κ + #ι) T_{#ι}(γ / #ι)`, uniformly in the level and the torus. -/
theorem sum_exp_neg_mul_setTorusSupDist_sliceBasisSites_le {ι : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*} [Fintype κ]
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) {γ : ℝ} (hγ : 0 < γ) :
    ∑ Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N,
        Real.exp (-γ * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤
      Real.exp (2 * γ * (Fintype.card ι * L)) *
        ((Fintype.card κ + Fintype.card ι) *
          Abelian.torusExpSum (Fintype.card ι) (γ / Fintype.card ι)) := by
  classical
  obtain ⟨x, hx⟩ := sliceBasisPoints_nonempty (L := L) Υ
  have hxS := sliceBasisPoints_subset_sliceBasisSites Υ hx
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  set E := Real.exp (2 * γ * (Fintype.card ι * L))
  set g : (ι → ZMod (L * N)) → ℝ := fun x' ↦ Real.exp (-(γ * torusSupDist x x'))
  have hpt : ∀ (Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) x', x' ∈ sliceBasisSites L N Υ' →
      Real.exp (-γ * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤
        E * g x' := by
    intro Υ' x' hx'
    have h := torusSupDist_le_setTorusSupDist_add hxS hx'
      (fun a ha ↦ torusSupDist_le_of_mem_sliceBasisSites Υ hxS ha)
      (fun b hb ↦ torusSupDist_le_of_mem_sliceBasisSites Υ' hb hx')
    have h' : (torusSupDist x x' : ℝ) ≤ setTorusSupDist (sliceBasisSites L N Υ)
        (sliceBasisSites L N Υ') + 2 * (Fintype.card ι * L) := by exact_mod_cast h
    simp only [E, g]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hS : ∑ x', g x' ≤ Abelian.torusExpSum (Fintype.card ι) (γ / Fintype.card ι) := by
    refine (sum_le_sum fun x' _ ↦ Real.exp_le_exp.2 ?_).trans
      (sum_exp_neg_mul_torusDist_le x (div_pos hγ hd))
    have h := mul_le_mul_of_nonneg_left (OddCover.torusDist_le_card_mul_torusSupDist x x')
      (div_pos hγ hd).le
    rw [← mul_assoc, div_mul_cancel₀ γ hd.ne'] at h
    linarith
  have hg : ∀ x', 0 ≤ g x' := fun _ ↦ (Real.exp_pos _).le
  have hc : ∑ c : ι → ZMod N, g (torusBlockCenter L N c) ≤ ∑ x', g x' := by
    exact (sum_map univ ⟨_, torusBlockCenter_injective⟩ g).symm.trans_le
      (sum_le_univ_sum_of_nonneg hg)
  have hf : ∑ f : NoncentralFace ι L N, g f.1.site ≤ Fintype.card ι * ∑ x', g x' := by
    calc ∑ f : NoncentralFace ι L N, g f.1.site
        = ∑ l ∈ univ.map (Function.Embedding.subtype _), g (LatticeLink.site l) :=
          (sum_map univ (Function.Embedding.subtype _)
            (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ g l.site)).symm
      _ ≤ ∑ l : LatticeLink (ι → ZMod (L * N)) ι, g l.site :=
          sum_le_univ_sum_of_nonneg fun _ ↦ hg _
      _ = Fintype.card ι * ∑ x', g x' := by
          rw [sum_latticeLink_eq (fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ g l.site)]
          simp
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  calc _ ≤ ∑ c : ι → ZMod N, ∑ _κ' : κ, E * g (torusBlockCenter L N c) +
        ∑ f : NoncentralFace ι L N, E * g f.1.site :=
        add_le_add (sum_le_sum fun c _ ↦ sum_le_sum fun κ' _ ↦ hpt _ _
          (sliceBasisPoints_subset_sliceBasisSites (Sum.inl (c, κ')) (by simp [sliceBasisPoints])))
          (sum_le_sum fun f _ ↦ hpt _ _ (by simp [sliceBasisSites]))
    _ = E * (Fintype.card κ * ∑ c : ι → ZMod N, g (torusBlockCenter L N c) +
        ∑ f : NoncentralFace ι L N, g f.1.site) := by
        simp only [sum_const, card_univ, nsmul_eq_mul, mul_add, mul_sum]
        congr 1
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ E * (Fintype.card κ * Abelian.torusExpSum (Fintype.card ι) (γ / Fintype.card ι) +
        Fintype.card ι * Abelian.torusExpSum (Fintype.card ι) (γ / Fintype.card ι)) := by
        gcongr
        · exact hc.trans hS
        · exact hf.trans (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg _))
    _ = _ := by ring

/-- **Reduction of the fluctuation clause of MBM1 prop:photon-domain-preservation to row bounds**
(OLD MBM1.tex:1415–1426 = QED3.tex:5328–5340: the three norms of `𝒵 = H(s) C C^{1/2}(s) ζ`): if
the three kernels of `W` are at most `C_w n⁻¹ ω(y, b')` (the Hölder one over sup displacements
`‖r‖ ≤ n` times `(‖r‖ / n)^θ`), `∑_{b'} ω(y, b') ≤ c_γ`, the rows of the coordinate map have
`∑_Υ ‖C(b, Υ)‖ ≤ c_C`, the root has `‖R(Υ, Υ')‖ ≤ C_w ρ(Υ, Υ')` with `∑_{Υ'} ρ(Υ, Υ') ≤ c_γ`,
and `‖ζ‖_∞ ≤ p₀`, then `W C R ζ` is regular on the whole torus with the three bounds
`C_w² c_γ² c_C p₀`. Its instance at the weakened photon operators of level `k ≥ 1` is
`isLocallyRegular_weakenedFluctuation_mulVec_of_row`, at level zero
`isLocallyRegular_weakenedFluctuation_one_mulVec_of_row`; the source corollary under MBM1's
constants is `exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`. -/
theorem isLocallyRegular_mul_mul_mulVec_of_row {ι : Type*} [Fintype ι] [LinearOrder ι]
    {m n : ℕ} {J Y : Type*} [Fintype J] [Fintype Y] (W : Matrix (LatticeLink (ι → ZMod m) ι) J ℂ)
    (Cm : Matrix J Y ℂ) (Rt : Matrix Y Y ℂ) (ω : (ι → ZMod m) → J → ℝ) (ρ : Y → Y → ℝ)
    {θ Cw cγ cC p₀ : ℝ} (hn : 0 < n) (hCw : 0 ≤ Cw) (hcγ : 0 ≤ cγ) (hcC : 0 ≤ cC)
    (hp₀ : 0 ≤ p₀) (hW0 : ∀ y μ j, ‖W ⟨y, μ⟩ j‖ ≤ Cw * (n : ℝ)⁻¹ * ω y j)
    (hW1 : ∀ y α μ j, ‖(n : ℂ) * (W ⟨y + Pi.single α 1, μ⟩ j - W ⟨y, μ⟩ j)‖ ≤
      Cw * (n : ℝ)⁻¹ * ω y j)
    (hW2 : ∀ (y : ι → ZMod m) (r : ι → ℤ), ‖r‖ ≤ n → ∀ α μ j,
      ‖(n : ℂ) * (W ⟨y + (fun σ ↦ (r σ : ZMod m)) + Pi.single α 1, μ⟩ j -
          W ⟨y + fun σ ↦ (r σ : ZMod m), μ⟩ j) -
        (n : ℂ) * (W ⟨y + Pi.single α 1, μ⟩ j - W ⟨y, μ⟩ j)‖ ≤
        Cw * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ * ω y j)
    (hω : ∀ y, ∑ j, ω y j ≤ cγ) (hC : ∀ j, ∑ Υ, ‖Cm j Υ‖ ≤ cC)
    (hR : ∀ Υ Υ', ‖Rt Υ Υ'‖ ≤ Cw * ρ Υ Υ') (hρ : ∀ Υ, ∑ Υ', ρ Υ Υ' ≤ cγ) (z : Y → ℂ)
    (hz : ∀ Υ, ‖z Υ‖ ≤ p₀) :
    IsLocallyRegular n Set.univ θ (Cw ^ 2 * cγ ^ 2 * cC * p₀) (Cw ^ 2 * cγ ^ 2 * cC * p₀)
      (Cw ^ 2 * cγ ^ 2 * cC * p₀) ((W * Cm * Rt) *ᵥ z) := by
  have hV : 0 ≤ Cw * cγ * p₀ := mul_nonneg (mul_nonneg hCw hcγ) hp₀
  have hu : ∀ Υ, ‖(Rt *ᵥ z) Υ‖ ≤ Cw * cγ * p₀ := fun Υ ↦
    norm_mulVec_apply_le_of_row hCw hp₀ (hR Υ) (hρ Υ) hz
  have hv : ∀ j, ‖(Cm *ᵥ (Rt *ᵥ z)) j‖ ≤ 1 * cC * (Cw * cγ * p₀) := fun j ↦
    norm_mulVec_apply_le_of_row zero_le_one hV (fun Υ ↦ (one_mul _).symm.le) (hC j) hu
  have hV2 : 0 ≤ 1 * cC * (Cw * cγ * p₀) := mul_nonneg (mul_nonneg zero_le_one hcC) hV
  have hZ : (W * Cm * Rt) *ᵥ z = W *ᵥ (Cm *ᵥ (Rt *ᵥ z)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
  rw [hZ]
  generalize Cm *ᵥ (Rt *ᵥ z) = v at hv
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hK : 0 ≤ Cw * (n : ℝ)⁻¹ := mul_nonneg hCw (inv_nonneg.2 hn'.le)
  have he : (n : ℝ) * (Cw * (n : ℝ)⁻¹ * cγ * (1 * cC * (Cw * cγ * p₀))) =
      Cw ^ 2 * cγ ^ 2 * cC * p₀ := by field_simp
  refine ⟨fun y _ μ _ ↦ ?_, fun y _ α _ μ _ _ ↦ ?_, fun y r α μ hr _ _ _ _ _ _ _ _ ↦ ?_⟩
  · have h := norm_sum_mul_le_of_row hK hV2 (hW0 y μ) (hω y) hv
    rw [← he]
    exact mul_le_mul_of_nonneg_left h hn'.le
  · have e : (n : ℂ) * ((W *ᵥ v) ⟨y + Pi.single α 1, μ⟩ - (W *ᵥ v) ⟨y, μ⟩) =
        ∑ j, (n : ℂ) * (W ⟨y + Pi.single α 1, μ⟩ j - W ⟨y, μ⟩ j) * v j := by
      simp only [mulVec, dotProduct]
      rw [← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    have h := norm_sum_mul_le_of_row hK hV2 (hW1 y α μ) (hω y) hv
    rw [e, ← he]
    exact mul_le_mul_of_nonneg_left h hn'.le
  · set rZ : ι → ZMod m := fun σ ↦ (r σ : ZMod m)
    have e : (n : ℂ) * ((W *ᵥ v) ⟨y + rZ + Pi.single α 1, μ⟩ - (W *ᵥ v) ⟨y + rZ, μ⟩) -
        (n : ℂ) * ((W *ᵥ v) ⟨y + Pi.single α 1, μ⟩ - (W *ᵥ v) ⟨y, μ⟩) =
        ∑ j, ((n : ℂ) * (W ⟨y + rZ + Pi.single α 1, μ⟩ j - W ⟨y + rZ, μ⟩ j) -
          (n : ℂ) * (W ⟨y + Pi.single α 1, μ⟩ j - W ⟨y, μ⟩ j)) * v j := by
      simp only [mulVec, dotProduct]
      rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    have hKr : 0 ≤ Cw * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ := mul_nonneg hK (by positivity)
    have h := norm_sum_mul_le_of_row hKr hV2 (hW2 y r hr α μ) (hω y) hv
    rw [e]
    calc (n : ℝ) * ‖_‖ ≤ n * (Cw * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ * cγ *
          (1 * cC * (Cw * cγ * p₀))) := mul_le_mul_of_nonneg_left h hn'.le
      _ = Cw ^ 2 * cγ ^ 2 * cC * p₀ * (‖r‖ / n) ^ θ := by field_simp

/-- **Reduction of the fluctuation clause of MBM1 prop:photon-domain-preservation at `k ≥ 1` to the
weakened bounds** (OLD MBM1.tex:1356–1426 = QED3.tex:5279–5340): at odd side `n ≠ 1`, if the three
kernels of the weakened minimiser `H(s)` are at most `C_w n⁻¹ e^{-γ_w d}` (the Hölder one over sup
displacements `‖r‖ ≤ n` times `(‖r‖ / n)^θ`), the weakened root `C^{1/2}(s')` is primitive along
the supports with `(C_w, γ_w)`, `c_γ` bounds both row sums (fine output bonds against unit input
bonds; basis elements against basis elements) and `‖ζ‖_∞ ≤ p₀`, then the fluctuation field
`𝒵(s, s') ζ = H(s) C C^{1/2}(s') ζ` is regular on the whole torus with the three bounds
`C_w² c_γ² c_C p₀`, `c_C = 3 L^{9/2}` (`sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three`).
The weakened bounds at `C_w ≥ 116 C_P R^{402}`, `γ_w ≤ γ_P / 2` are
`exists_photonConstants_weakened_bounds`; the combined source corollary is
`exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation`. -/
theorem isLocallyRegular_weakenedFluctuation_mulVec_of_row {n L N M K M' K' : ℕ} [NeZero n]
    [NeZero L] [NeZero N] [NeZero K] [NeZero K'] {κ : Type*} [Fintype κ] (hL : Odd L)
    (hn1 : n ≠ 1) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {θ Cw γw cγ p₀ : ℝ} (hCw : 0 ≤ Cw) (hcγ : 0 ≤ cγ) (hp₀ : 0 ≤ p₀)
    (s : (Fin 3 → ZMod K) → ℂ) (s' : (Fin 3 → ZMod K') → ℂ)
    (hW0 : ∀ (y : Fin 3 → ZMod (n * (L * N))) (μ : Fin 3) (j : LatticeLink (Fin 3 → ZMod (L * N))
      (Fin 3)), ‖weakenedLineMinimizer n M K s ⟨y, μ⟩ j‖ ≤ Cw * (n : ℝ)⁻¹ *
        Real.exp (-(γw * ‖fun σ ↦ (torusBlockIndex n (L * N) y σ - j.site σ).valMinAbs‖)))
    (hW1 : ∀ (y : Fin 3 → ZMod (n * (L * N))) (α μ : Fin 3)
      (j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3)),
      ‖(n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ j -
          weakenedLineMinimizer n M K s ⟨y, μ⟩ j)‖ ≤ Cw * (n : ℝ)⁻¹ *
        Real.exp (-(γw * ‖fun σ ↦ (torusBlockIndex n (L * N) y σ - j.site σ).valMinAbs‖)))
    (hW2 : ∀ (y : Fin 3 → ZMod (n * (L * N))) (r : Fin 3 → ℤ), ‖r‖ ≤ n → ∀ (α μ : Fin 3)
      (j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3)),
      ‖(n : ℂ) * (weakenedLineMinimizer n M K s
            ⟨y + (fun σ ↦ (r σ : ZMod (n * (L * N)))) + Pi.single α 1, μ⟩ j -
          weakenedLineMinimizer n M K s ⟨y + fun σ ↦ (r σ : ZMod (n * (L * N))), μ⟩ j) -
        (n : ℂ) * (weakenedLineMinimizer n M K s ⟨y + Pi.single α 1, μ⟩ j -
          weakenedLineMinimizer n M K s ⟨y, μ⟩ j)‖ ≤ Cw * (n : ℝ)⁻¹ * (‖r‖ / n) ^ θ *
        Real.exp (-(γw * ‖fun σ ↦ (torusBlockIndex n (L * N) y σ - j.site σ).valMinAbs‖)))
    (hRt : IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
      (weakenedSliceCovarianceRoot L M' K' k b s') Cw γw)
    (hω : ∀ y : Fin 3 → ZMod (n * (L * N)), ∑ j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3),
      Real.exp (-(γw * ‖fun σ ↦ (torusBlockIndex n (L * N) y σ - j.site σ).valMinAbs‖)) ≤ cγ)
    (hρ : ∀ Υ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
      ∑ Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
        Real.exp (-γw * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤ cγ)
    (z : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℂ) (hz : ∀ Υ, ‖z Υ‖ ≤ p₀) :
    IsLocallyRegular n Set.univ θ (Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀)
      (Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀)
      (Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀)
      (weakenedFluctuation n L M K M' K' k b s s' *ᵥ z) := by
  rw [weakenedFluctuation]
  simp only [hn1, ↓reduceIte]
  refine isLocallyRegular_mul_mul_mulVec_of_row (weakenedLineMinimizer n M K s)
    ((sliceCoordinate (Fin 3) L N * sliceBasis N b).map ((↑) : ℝ → ℂ))
    (weakenedSliceCovarianceRoot L M' K' k b s')
    (fun y j ↦ Real.exp (-(γw * ‖fun σ ↦ (torusBlockIndex n (L * N) y σ - j.site σ).valMinAbs‖)))
    (fun Υ Υ' ↦ Real.exp (-γw * setTorusSupDist (sliceBasisSites L N Υ)
      (sliceBasisSites L N Υ'))) (NeZero.pos n) hCw hcγ (by positivity) hp₀
    (fun y μ j ↦ hW0 y μ j) (fun y α μ j ↦ hW1 y α μ j) (fun y r hr α μ j ↦ hW2 y r hr α μ j)
    hω (fun j ↦ ?_) (fun Υ Υ' ↦ hRt Υ Υ') hρ z hz
  simp only [map_apply, Complex.norm_real, Real.norm_eq_abs]
  exact sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three hL b j


/-- The relabelling `ZMod a ≃ ZMod b` (`a = b`) preserves the minimal-absolute-value
representative. -/
theorem valMinAbs_ringEquivCongr {a b : ℕ} (h : a = b) (x : ZMod a) :
    (ZMod.ringEquivCongr h x).valMinAbs = x.valMinAbs := by
  subst h
  rw [ZMod.ringEquivCongr_refl_apply]

/-- **Blocks of side one are the relabelling** `(ℤ/1·N)^ι = (ℤ/N)^ι` (`⌊x / 1⌋ = x`). -/
theorem torusBlockIndex_one {ι : Type*} {N : ℕ} [NeZero N] (y : ι → ZMod (1 * N)) :
    torusBlockIndex 1 N y = fun σ ↦ ZMod.ringEquivCongr (one_mul N) (y σ) := by
  funext σ
  rw [torusBlockIndex, Nat.div_one, ← ZMod.ringEquivCongr_val (one_mul N),
    ZMod.natCast_zmod_val]

/-- **The relabelled distance at side one**: the minimal representatives of `y - j` read in
`ZMod (1 · N)` are those of `⌊y / 1⌋ - j` in `ZMod N`. -/
theorem valMinAbs_sub_ringEquivCongr_one_mul {ι : Type*} {N : ℕ} [NeZero N]
    (y : ι → ZMod (1 * N)) (j : ι → ZMod N) :
    (fun σ ↦ (y σ - ZMod.ringEquivCongr (one_mul N).symm (j σ)).valMinAbs) =
      fun σ ↦ (torusBlockIndex 1 N y σ - j σ).valMinAbs := by
  funext σ
  rw [torusBlockIndex_one, ← valMinAbs_ringEquivCongr (one_mul N).symm, map_sub,
    ZMod.ringEquivCongr_ringEquivCongr_apply, ZMod.ringEquivCongr_refl_apply]

/-- **Right multiplication by the relabelling matrix** reads the column at the relabelled link:
`(A T)(x, j) = A(x, j)` with `j` read on `(ℤ/Q)^ι`, `T` the matrix of `linkTransport`. -/
theorem mul_map_toMatrix'_linkTransport_apply {ι X : Type*} [Fintype ι] [LinearOrder ι]
    {P Q : ℕ} [NeZero P] [NeZero Q] (h : P = Q) (A : Matrix X (LatticeLink (ι → ZMod Q) ι) ℂ)
    (x : X) (j : LatticeLink (ι → ZMod P) ι) :
    (A * (LinearMap.toMatrix' (linkTransport (ι := ι) h).toLinearMap).map ((↑) : ℝ → ℂ)) x j =
      A x ⟨fun σ ↦ ZMod.ringEquivCongr h (j.site σ), j.dir⟩ := by
  subst h
  have hT : LinearMap.toMatrix' (linkTransport (ι := ι) (rfl : P = P)).toLinearMap = 1 := by
    ext a c
    rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_coe, linkTransport_self, Pi.single_apply,
      Matrix.one_apply]
  simp only [hT, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one,
    ZMod.ringEquivCongr_refl_apply]

/-- **Reduction of the fluctuation clause of MBM1 prop:photon-domain-preservation at level zero to
the diagonal bounds** (OLD MBM1.tex:1356–1426 = QED3.tex:5279–5340, "these estimates include the
diagonal family at zero"): at side `n = 1` the minimiser is the relabelling and its weakening is
the diagonal family `H_0(s)` (`weakenedFluctuation_one_side`). If `H_0(s)`, its first differences
and its Hölder differences over `‖r‖ ≤ 1` are at most `C_w e^{-γ_w d}` (resp.
`C_w ‖r‖^θ e^{-γ_w d}`, the form of (photon-weakened-level-zero)), the weakened root is primitive
with `(C_w, γ_w)`, `c_γ` bounds both row sums and `‖ζ‖_∞ ≤ p₀`, then `𝒵(s, s') ζ` is regular on
the whole torus with the three bounds `C_w² c_γ² c_C p₀`, `c_C = 3 L^{9/2}`. -/
theorem isLocallyRegular_weakenedFluctuation_one_mulVec_of_row {L N M K M' K' : ℕ} [NeZero L]
    [NeZero N] [NeZero K] [NeZero K'] {κ : Type*} [Fintype κ] (hL : Odd L) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {θ Cw γw cγ p₀ : ℝ} (hCw : 0 ≤ Cw)
    (hcγ : 0 ≤ cγ) (hp₀ : 0 ≤ p₀) (s : (Fin 3 → ZMod K) → ℂ) (s' : (Fin 3 → ZMod K') → ℂ)
    (hD0 : ∀ (y : Fin 3 → ZMod (1 * (L * N))) (μ : Fin 3)
      (b' : LatticeLink (Fin 3 → ZMod (1 * (L * N))) (Fin 3)),
      ‖weakenedDiagonal (1 * M) K s ⟨y, μ⟩ b'‖ ≤
        Cw * Real.exp (-(γw * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)))
    (hD1 : ∀ (y : Fin 3 → ZMod (1 * (L * N))) (μ α : Fin 3)
      (b' : LatticeLink (Fin 3 → ZMod (1 * (L * N))) (Fin 3)),
      ‖weakenedDiagonal (1 * M) K s ⟨y + Pi.single α 1, μ⟩ b' -
          weakenedDiagonal (1 * M) K s ⟨y, μ⟩ b'‖ ≤
        Cw * Real.exp (-(γw * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)))
    (hD2 : ∀ (y : Fin 3 → ZMod (1 * (L * N))) (r : Fin 3 → ℤ), ‖r‖ ≤ 1 → ∀ (μ α : Fin 3)
      (b' : LatticeLink (Fin 3 → ZMod (1 * (L * N))) (Fin 3)),
      ‖(weakenedDiagonal (1 * M) K s
            ⟨y + (fun σ ↦ (r σ : ZMod (1 * (L * N)))) + Pi.single α 1, μ⟩ b' -
          weakenedDiagonal (1 * M) K s ⟨y + fun σ ↦ (r σ : ZMod (1 * (L * N))), μ⟩ b') -
        (weakenedDiagonal (1 * M) K s ⟨y + Pi.single α 1, μ⟩ b' -
          weakenedDiagonal (1 * M) K s ⟨y, μ⟩ b')‖ ≤
        Cw * ‖r‖ ^ θ * Real.exp (-(γw * ‖fun σ ↦ (y σ - b'.site σ).valMinAbs‖)))
    (hRt : IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
      (weakenedSliceCovarianceRoot L M' K' k b s') Cw γw)
    (hω : ∀ y : Fin 3 → ZMod (1 * (L * N)), ∑ j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3),
      Real.exp (-(γw * ‖fun σ ↦ (torusBlockIndex 1 (L * N) y σ - j.site σ).valMinAbs‖)) ≤ cγ)
    (hρ : ∀ Υ : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
      ∑ Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N,
        Real.exp (-γw * setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ')) ≤ cγ)
    (z : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N → ℂ) (hz : ∀ Υ, ‖z Υ‖ ≤ p₀) :
    IsLocallyRegular 1 Set.univ θ (Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀)
      (Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀)
      (Cw ^ 2 * cγ ^ 2 * (3 * (L : ℝ) ^ (9 / 2 : ℝ)) * p₀)
      (weakenedFluctuation (N := N) 1 L M K M' K' k b s s' *ᵥ z) := by
  have hd : ∀ (y : Fin 3 → ZMod (1 * (L * N))) (j : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3)),
      ‖fun σ ↦ (y σ - ZMod.ringEquivCongr (one_mul (L * N)).symm (j.site σ)).valMinAbs‖ =
        ‖fun σ ↦ (torusBlockIndex 1 (L * N) y σ - j.site σ).valMinAbs‖ := fun y j ↦ by
    rw [valMinAbs_sub_ringEquivCongr_one_mul]
  rw [weakenedFluctuation_one_side]
  refine isLocallyRegular_mul_mul_mulVec_of_row _
    ((sliceCoordinate (Fin 3) L N * sliceBasis N b).map ((↑) : ℝ → ℂ))
    (weakenedSliceCovarianceRoot L M' K' k b s')
    (fun y j ↦ Real.exp (-(γw * ‖fun σ ↦ (torusBlockIndex 1 (L * N) y σ - j.site σ).valMinAbs‖)))
    (fun Υ Υ' ↦ Real.exp (-γw * setTorusSupDist (sliceBasisSites L N Υ)
      (sliceBasisSites L N Υ'))) one_pos hCw hcγ (by positivity) hp₀
    (fun y μ j ↦ ?_) (fun y α μ j ↦ ?_) (fun y r hr α μ j ↦ ?_) hω (fun j ↦ ?_)
    (fun Υ Υ' ↦ hRt Υ Υ') hρ z hz
  · rw [mul_map_toMatrix'_linkTransport_apply, Nat.cast_one, inv_one, mul_one, ← hd]
    exact hD0 y μ _
  · rw [mul_map_toMatrix'_linkTransport_apply, mul_map_toMatrix'_linkTransport_apply,
      Nat.cast_one, one_mul, Nat.cast_one, inv_one, mul_one, ← hd]
    exact hD1 y μ α _
  · rw [mul_map_toMatrix'_linkTransport_apply, mul_map_toMatrix'_linkTransport_apply,
      mul_map_toMatrix'_linkTransport_apply, mul_map_toMatrix'_linkTransport_apply,
      Nat.cast_one, one_mul (_ - _ : ℂ), one_mul (_ - _ : ℂ), Nat.cast_one, inv_one, mul_one,
      div_one, ← hd]
    rw [Nat.cast_one] at hr
    exact hD2 y r hr μ α _
  · simp only [map_apply, Complex.norm_real, Real.norm_eq_abs]
    exact sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three hL b j

end RowSum

end AbelianGauge
