/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonWitness

/-!
# The regime of the photon-base kernel rows at the frame's objects

The closed hypotheses of `eventually_photonBase_stopCoarseKernel_treeConstants` that depend on the
regime (QED3.tex 31a47c5 eq:interacting-mark-radii l.17920–17925, the carrier's window of
l.17306–17307, the stop mass window l.13484–13491, the charge ceilings of l.18188 and l.17418,
the separation of the marks l.19297–19300), as corollaries at the frame's objects: the window
`sc = L^k L^m`, `K' = L s`, `N' = L (L^m s)`, the radii `t_x < t_x^+`, the stop mass `μ_* ≤ 1`,
the two charge ceilings eventually as `e_* → 0+`, and the disjointness of the coarse supports of
two marks under the frame's separation `B_hsepQ` with `6M + 8 ≤ d_sep`. The lower stop-mass bound
`L^{-3} ≤ μ_*` and `e_* ≤ e √h` are `inv_pow_three_le_stopMass` and `stopCharge_le_mul_sqrt`
(QED-REF r23, StopTreeLogPhotonBase). The statements are those of RV273's review scratches
(ruling 468), landed at carrier names.

* `AbelianGauge.markRadius_lt_markRadiusPlus`: `t_x < t_x^+`.
* `AbelianGauge.stopCoarseWindow_of_le`: the window hypotheses at `sc = L^k L^m`.
* `AbelianGauge.eventually_le_natCast_pow`: `M₀ ≤ L^m` eventually in `m`.
* `AbelianGauge.stopMass_le_one`: `L^k m̂(K) ≤ 1` at every depth `K = k + s`.
* `AbelianGauge.eventually_stopCharge_ceilings`: the two charge ceilings eventually.
* `AbelianGauge.disjoint_of_le_torusSupDist`: separated supports are disjoint.
* `AbelianGauge.stopCoarseKernelRegime_witness`: the hypotheses together at one datum.
* `AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants_witness_two_marks`: the
  merged statement's four conjuncts at a positive curvature bound and two marks (RV273, s2).

## References

* QED3.tex 31a47c5: l.13484–13491, l.17306–17307, l.17418, l.17920–17925, l.18188,
  l.19297–19300.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace AbelianGauge

/-- **The radius of the marks is below the enlarged radius** (QED3.tex 31a47c5 l.17920–17925:
`t_x = e_*^{3ε}/(1 + √h C_β) < t_x^+ = e_*^{3ε}/(√h C_β)`), for `e_* > 0`, `h > 0`, `C_β > 0`. -/
theorem markRadius_lt_markRadiusPlus {q h Cβ ε : ℝ} (hq : 0 < q) (hh : 0 < h) (hCβ : 0 < Cβ) :
    q ^ (3 * ε) / (1 + √h * Cβ) < q ^ (3 * ε) / (√h * Cβ) := by
  have hs : 0 < √h * Cβ := mul_pos (Real.sqrt_pos.2 hh) hCβ
  have hp : 0 < q ^ (3 * ε) := Real.rpow_pos_of_pos hq _
  rw [div_lt_div_iff_of_pos_left hp (by positivity) hs]
  linarith

/-- **The carrier's window at the frame's sides** (the window `sc K' = L^k N'`, `L^k ∣ sc`,
`sc/L^k` odd, `3 sc + L^k ≤ L^k N'`, `4 L^k < sc`, `M₀ L^k ≤ sc` of the statements at the photon
base, l.17306–17307): at `sc = L^k L^m`, `K' = L s`, `N' = L (L^m s)` for odd `L ≥ 5`, `m ≥ 1`,
`s ≥ 1` and `M₀ ≤ L^m`. -/
theorem stopCoarseWindow_of_le {L m s k : ℕ} [NeZero L] (hLo : Odd L) (hL5 : 5 ≤ L) (hm : 1 ≤ m)
    (hs : 1 ≤ s) {M₀ : ℝ} (hM : M₀ ≤ ((L ^ m : ℕ) : ℝ)) :
    (L ^ k * L ^ m) * (L * s) = L ^ k * (L * (L ^ m * s)) ∧ L ^ k ∣ L ^ k * L ^ m ∧
      Odd (L ^ k * L ^ m / L ^ k) ∧ 3 * (L ^ k * L ^ m) + L ^ k ≤ L ^ k * (L * (L ^ m * s)) ∧
      4 * L ^ k < L ^ k * L ^ m ∧ M₀ * ((L ^ k : ℕ) : ℝ) ≤ ((L ^ k * L ^ m : ℕ) : ℝ) := by
  have hLk : 0 < L ^ k := pow_pos (by omega) k
  have hLm5 : 5 ≤ L ^ m := le_trans hL5 (by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ m := Nat.pow_le_pow_right (by omega) hm)
  refine ⟨by ring, dvd_mul_right _ _, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_div_cancel_left _ hLk]
    exact hLo.pow
  · have h1 : 3 * L ^ m + 1 ≤ L * (L ^ m * s) := by
      have ha : L ^ m ≤ L ^ m * s := Nat.le_mul_of_pos_right _ hs
      have hb : 5 * (L ^ m * s) ≤ L * (L ^ m * s) := Nat.mul_le_mul_right _ hL5
      omega
    calc 3 * (L ^ k * L ^ m) + L ^ k = L ^ k * (3 * L ^ m + 1) := by ring
      _ ≤ L ^ k * (L * (L ^ m * s)) := Nat.mul_le_mul_left _ h1
  · calc 4 * L ^ k < 5 * L ^ k := by omega
      _ ≤ L ^ m * L ^ k := Nat.mul_le_mul_right _ hLm5
      _ = L ^ k * L ^ m := by ring
  · have hLk0 : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
    calc M₀ * ((L ^ k : ℕ) : ℝ) ≤ ((L ^ m : ℕ) : ℝ) * ((L ^ k : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hM hLk0
      _ = ((L ^ k * L ^ m : ℕ) : ℝ) := by push_cast; ring

/-- **The window threshold is met eventually in the cube exponent**: `M₀ ≤ L^m` for all large `m`
(`L > 1`). -/
theorem eventually_le_natCast_pow {L : ℕ} (hL : 1 < L) (M₀ : ℝ) :
    ∀ᶠ m in (atTop : Filter ℕ), M₀ ≤ ((L ^ m : ℕ) : ℝ) := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have ht := tendsto_pow_atTop_atTop_of_one_lt hL1
  filter_upwards [ht.eventually_ge_atTop M₀] with m hm
  simpa using hm

/-- **The stop mass is at most one** (QED3.tex 31a47c5 l.13484–13491 with the mass of
eq:rgfl-physical-scales): `μ_* = L^k m̂(K) ≤ 1` at every level `k` of a depth `K = k + s`, for
`L > 1` and `m̄ > 0` (`depthMass_bounds`). The lower bound `L^{-3} ≤ μ_*` at the reference stop
is `inv_pow_three_le_stopMass`. -/
theorem stopMass_le_one {L : ℕ} (hL : 1 < L) {mbar : ℝ} (hm : 0 < mbar) {K k s : ℕ}
    (hks : k + s = K) : (L : ℝ) ^ k * depthMass L mbar K ≤ 1 := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans hL
  have he : (L : ℝ) ^ k * depthMass L mbar K = depthMass L mbar s := by
    simp only [depthMass]
    rw [← hks, mul_left_comm, ← zpow_natCast, ← zpow_add₀ hL0.ne']
    congr 2
    push_cast
    ring
  rw [he]
  have hb := (depthMass_bounds hL hm s).2
  have hi0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have hi1 : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hL.le)
  exact hb.trans (pow_le_one₀ hi0 hi1)

/-- **The two charge ceilings hold eventually** (QED3.tex 31a47c5 l.18188 and l.17418 in the
carrier's form): at fixed `g`, `𝒮`, `c_δ > 0` and `0 < ε < 1`,
`2 g (1328 𝒮²) e_*^{2ε} ≤ 1/2` and `e_*^{1-ε} ≤ 2 c_δ` for all small `e_* > 0`. -/
theorem eventually_stopCharge_ceilings {g S cδ ε : ℝ} (hcδ : 0 < cδ) (hε : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ es in 𝓝[>] (0 : ℝ),
      2 * g * (1328 * S ^ 2) * es ^ (2 * ε) ≤ 1 / 2 ∧ es ^ (1 - ε) ≤ 2 * cδ := by
  have h1 : Tendsto (fun es : ℝ ↦ es ^ (2 * ε)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 2 * ε)).tendsto 0
    rwa [Real.zero_rpow (by linarith)] at this
  have h2 : Tendsto (fun es : ℝ ↦ es ^ (1 - ε)) (𝓝 0) (𝓝 0) := by
    have := (Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 - ε)).tendsto 0
    rwa [Real.zero_rpow (by linarith)] at this
  have h3 : Tendsto (fun es : ℝ ↦ 2 * g * (1328 * S ^ 2) * es ^ (2 * ε)) (𝓝 0)
      (𝓝 (2 * g * (1328 * S ^ 2) * 0)) := h1.const_mul _
  rw [mul_zero] at h3
  exact nhdsWithin_le_nhds ((h3.eventually (eventually_le_nhds (by norm_num))).and
    (h2.eventually (eventually_le_nhds (by linarith))))

/-- **Separated coarse supports are disjoint** (the frame's `B_hsepQ`, QED3.tex 31a47c5
l.19297–19300, gives the `Disjoint P P'` hypothesis of the mixed row at `P = Q_c`, `P' = Q_c'`):
if every point of `Q` is at periodic sup distance at least `d_sep` from every point of `Q'` and
`6M + 8 ≤ d_sep` with `M ≥ 0`, then `Q` and `Q'` are disjoint. -/
theorem disjoint_of_le_torusSupDist {N : ℕ} {M dsep : ℝ} (hM : 0 ≤ M) (hsep : 6 * M + 8 ≤ dsep)
    {Q Q' : Finset (Fin 3 → ZMod N)}
    (hQ : ∀ z ∈ Q, ∀ z' ∈ Q', dsep ≤ (ZMod.torusSupDist z z' : ℝ)) : Disjoint Q Q' := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  have h := hQ z hz z hz'
  rw [ZMod.torusSupDist_self] at h
  push_cast at h
  linarith

/-- **Witness** for the statements of this file at one datum: `e_* = h = C_β = 1`, `ε = 1/2`;
the window at `L = 5`, `m = s = 1`, `k = 2`, `M₀ = 5`; the stop mass at `m̄ = 1`, `k = 2`,
`K = 3`; the separation at `M = 0`, `d_sep = 8` for `{0}` and `∅` (LIMIT, said: the separation
instance is vacuous). -/
theorem stopCoarseKernelRegime_witness :
    (1 : ℝ) ^ (3 * (1 / 2 : ℝ)) / (1 + √1 * 1) < 1 ^ (3 * (1 / 2 : ℝ)) / (√1 * 1) ∧
      (4 * 5 ^ 2 < 5 ^ 2 * 5 ^ 1) ∧ (5 : ℝ) ^ 2 * depthMass 5 1 3 ≤ 1 ∧
      Disjoint ({0} : Finset (Fin 3 → ZMod 2)) ∅ := by
  refine ⟨markRadius_lt_markRadiusPlus one_pos one_pos one_pos,
    (stopCoarseWindow_of_le (L := 5) (m := 1) (s := 1) (k := 2) ⟨2, by norm_num⟩ le_rfl le_rfl
      le_rfl (M₀ := 5) (by norm_num)).2.2.2.2.1, stopMass_le_one (by norm_num) one_pos
      (by norm_num : 2 + 1 = 3), disjoint_of_le_torusSupDist (dsep := 8) le_rfl (by norm_num) ?_⟩
  intro z _ z' hz'
  simp at hz'

section TwoMarks

open Finset Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian CubicalCell AbelianGauge.Extraction
open scoped NNReal

/-- **Joint witness at a positive curvature bound and two marks** for
`eventually_photonBase_stopCoarseKernel_treeConstants` (RV273's scratch s2, ruling 468, landed):
at `ρ = 1`, one pair `(C^F, γ^F)` of the eventual statement, `L = 3`, `k = 1`, the window
`sc = 3 (2c + 1)`, `K' = 4`, `N = 4 (2c + 1)` with `c = ⌈max(M₀, 5)⌉`, `μ = μ₋ = 1`, the photon
constants of `exists_photonConstants`, `C_c = γ_c = 1`, `e = h = 1`, `C_β = 3`, `ε = 1/2`, the stop
charge `e_* = min(e₀, c_δ²)`, the curvature bound `p_t = 4 t₀ > 0` with
`t₀ = 1/(16 (|C₀| + 1) N²)` (so the fourth stop condition `4 C₀ N² p_t ≤ e_*^{-ε}` is exercised),
the two-link field `A` of `twoLink_mem_terminalSmall_and_curl` (curl `2 t₀ ≠ 0` on a plaquette),
two marks `ĉ_0, ĉ_1` (indicators of two links) with the disjoint nonempty block sets `P`, `P'`,
`c ≠ c'`, `M = 1`: the four conjuncts (I), (Q), (R) and (M) of the merged statement are
instantiated at this one instance inside the proof (every hypothesis of each is discharged
there). The statement records the instance's field and supports. LIMIT, said: block (VI) of the
merged statement (`B_hF`, `B_hF'`, `B_hG'`) is not instantiated here; the hypotheses of its
source `exists_referenceTail_hF_hF'_hG'_stopLegMap_chamberPhotonField` are instantiated by
`exists_terminalInput_chamberPhotonField_witness` (at the curvature bound `0`). -/
theorem eventually_photonBase_stopCoarseKernel_treeConstants_witness_two_marks :
    ∀ [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))],
    ∃ (N : ℕ) (t₀ : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (P P' : Finset (Fin 3 → ZMod N)), 0 < t₀ ∧ A ∈ terminalSmall (Fin 3) N (4 * t₀) ∧
      (∃ Q, Abelian.curl (Pi.single · 1) A Q ≠ 0) ∧ Disjoint P P' ∧ P.Nonempty ∧
      P'.Nonempty := by
  intro _
  obtain ⟨M₀, cδ, hcδ, H⟩ :=
    eventually_photonBase_stopCoarseKernel_treeConstants.{0} (ρ := 1) one_pos le_rfl
  obtain ⟨CF, H⟩ := H.exists
  obtain ⟨γF, H⟩ := H.exists
  obtain ⟨-, hγ0, -, hres, HP, -, -⟩ := H
  obtain ⟨CP, γP, hCP, hγP, -, hKer, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max M₀ 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by rw [hc]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * c + 1) * 4 := ⟨_, rfl⟩
  have hN44 : 44 ≤ N := by rw [hN]; omega
  have hN0 : NeZero N := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * N) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hF1 : Fact (1 < 3 ^ 1 * N) := ⟨by omega⟩
  obtain ⟨e₀, he₀, he₀1, -, -, hcond₀, -, -⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 N (by norm_num) (μm := 1) one_pos hres
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min e₀ (cδ ^ 2) := ⟨_, rfl⟩
  have hes0 : 0 < es := by rw [hes]; exact lt_min he₀ (pow_pos hcδ 2)
  have hes1 : es ≤ 1 := by rw [hes]; exact (min_le_left _ _).trans he₀1
  have hesh : es ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hes1
  have hqe : |es| ≤ es := (abs_of_pos hes0).le
  have hg : (0 : ℝ) ≤ 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) *
      (1328 * responseScaleConst CF γF ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (by positivity)
  have hcond : 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF γF ^ 2) *
      es ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hg) hcond₀
    exact Real.rpow_le_rpow hes0.le (by rw [hes]; exact min_le_left _ _) (by norm_num)
  have hecδ : es ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ := by
    have h1 : es ^ (1 - 1 / 2 : ℝ) ≤ (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow hes0.le (by rw [hes]; exact min_le_right _ _) (by norm_num)
    have h2 : (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) = cδ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcδ.le]
    rw [h2] at h1
    linarith
  -- the positive curvature bound and the fourth stop condition, exercised
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = terminalCalibConst CP γP 1 1 := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 1 / (16 * (|C₀| + 1) * (N : ℝ) ^ 2) := ⟨_, rfl⟩
  have ht₀pos : 0 < t₀ := by rw [ht₀]; positivity
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * (4 * t₀) ≤
      es ^ (-(1 / 2 : ℝ)) := by
    have hC1 : (|C₀| + 1) ≠ 0 := by positivity
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have h1 : 4 * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * (4 * t₀) = C₀ / (|C₀| + 1) := by
      rw [ht₀, ← hC₀]
      field_simp
      ring
    have h2 : C₀ / (|C₀| + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [le_abs_self C₀])
    have h3 : 1 ≤ es ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hes0 hes1 (by norm_num)
    linarith
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hA, hmean, hcurl⟩ := twoLink_mem_terminalSmall_and_curl N hN2 ht₀pos
  obtain ⟨A, hAdef⟩ : ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      A = fun l ↦ (if l = ⟨0, 0⟩ then t₀ else 0) -
        if l = ⟨(Pi.single 1 1 : Fin 3 → ZMod N), 0⟩ then t₀ else 0 := ⟨_, rfl⟩
  have hAs : A ∈ terminalSmall (Fin 3) N (4 * t₀) := by rw [hAdef]; exact hA
  have hAc : Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ ≠ 0 := by
    rw [hAdef, hcurl]
    positivity
  -- two nonzero marks with disjoint block sets
  have h9lt : 9 < 3 ^ 1 * N := by omega
  have h10lt : 10 < 3 ^ 1 * N := by omega
  have h9 : ((9 : ℕ) : ZMod (3 ^ 1 * N)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h3 : ((3 : ℕ) : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  obtain ⟨l₀, hl₀⟩ : ∃ l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3), l = ⟨0, 0⟩ :=
    ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3),
      l = ⟨Pi.single 0 ((9 : ℕ) : ZMod (3 ^ 1 * N)), 0⟩ := ⟨_, rfl⟩
  have hne : l₀ ≠ l₁ := by
    rw [hl₀, hl₁]
    intro h
    have h' := congrArg (fun l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ l.site 0) h
    simp only [Pi.zero_apply, Pi.single_eq_same] at h'
    exact h9 h'.symm
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℝ,
      ĉ = fun c l ↦ if l = ![l₀, l₁] c then 1 else 0 := ⟨_, rfl⟩
  have hĉ0 : ∀ l, ĉ 0 l = if l = l₀ then 1 else 0 := fun l ↦ by
    rw [hĉ]
    rfl
  have hĉ1 : ∀ l, ĉ 1 l = if l = l₁ then 1 else 0 := fun l ↦ by
    rw [hĉ]
    rfl
  have hM0 : ∀ l, |ĉ 0 l| ≤ 1 := fun l ↦ by
    rw [hĉ0]
    split_ifs <;> norm_num
  have hM1 : ∀ l, |ĉ 1 l| ≤ 1 := fun l ↦ by
    rw [hĉ1]
    split_ifs <;> norm_num
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  have hstop : ∀ (t : Fin 2 → ℂ) (l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3)),
      ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
        ‖t‖ * (((3 ^ 1 : ℕ) : ℝ) / 1) := by
    intro t l
    have key : ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ := by
      rw [Finset.sum_apply, Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, hĉ0, hĉ1]
      by_cases h0 : l = l₀
      · have h1 : ¬ l = l₁ := fun h ↦ hne (h0.symm.trans h)
        rw [ite_eq_left h0, ite_eq_right h1]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero]
        exact norm_le_pi_norm t 0
      · by_cases h1 : l = l₁
        · rw [ite_eq_right h0, ite_eq_left h1]
          simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add]
          exact norm_le_pi_norm t 1
        · rw [ite_eq_right h0, ite_eq_right h1]
          simp only [Complex.ofReal_zero, mul_zero, add_zero, norm_zero]
          exact norm_nonneg _
    calc ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
        ((3 ^ 1 : ℕ) : ℝ) * ‖t‖ := mul_le_mul_of_nonneg_left key hCβ.le
      _ = ‖t‖ * (((3 ^ 1 : ℕ) : ℝ) / 1) := by ring
  have hb : ∀ (x : Fin 3 → ZMod (3 ^ 1 * N)) (μ : Fin 3),
      torusBlockIndex (3 ^ 1) N (siteCast rfl x) μ = (((x μ).val / 3 ^ 1 : ℕ) : ZMod N) := by
    intro x μ
    rw [siteCast_rfl]
    rfl
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 3 → ZMod N), P =
      {torusBlockIndex (3 ^ 1) N (siteCast rfl l₀.site),
        torusBlockIndex (3 ^ 1) N (siteCast rfl (l₀.site + Pi.single l₀.dir 1))} := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P : Finset (Fin 3 → ZMod N), P =
      {torusBlockIndex (3 ^ 1) N (siteCast rfl l₁.site),
        torusBlockIndex (3 ^ 1) N (siteCast rfl (l₁.site + Pi.single l₁.dir 1))} := ⟨_, rfl⟩
  have hP0 : ∀ z ∈ P, z 0 = 0 := by
    intro z hz
    rw [hP, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [hb, hl₀]
      simp
    · rw [hb, hl₀]
      simp [ZMod.val_one]
  have e10 : ((9 : ℕ) : ZMod (3 ^ 1 * N)) + 1 = ((10 : ℕ) : ZMod (3 ^ 1 * N)) := by
    push_cast
    norm_num
  have hP'3 : ∀ z ∈ P', z 0 = ((3 : ℕ) : ZMod N) := by
    intro z hz
    rw [hP', Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rw [hb, hl₁]
      simp only [Pi.single_eq_same, ZMod.val_natCast, Nat.mod_eq_of_lt h9lt]
      norm_num
    · rw [hb, hl₁]
      simp only [Pi.add_apply, Pi.single_eq_same, e10, ZMod.val_natCast,
        Nat.mod_eq_of_lt h10lt]
      norm_num
  have hdisj : Disjoint P P' := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    exact h3 ((hP'3 z hz').symm.trans (hP0 z hz))
  have hs0 : ∀ l, ĉ 0 l ≠ 0 → torusBlockIndex (3 ^ 1) N (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (3 ^ 1) N (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P := by
    intro l hl
    have hl' : l = l₀ := by
      by_contra h
      rw [hĉ0, ite_eq_right h] at hl
      exact hl rfl
    rw [hl', hP]
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hs1 : ∀ l, ĉ 1 l ≠ 0 → torusBlockIndex (3 ^ 1) N (siteCast rfl l.site) ∈ P' ∧
      torusBlockIndex (3 ^ 1) N (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P' := by
    intro l hl
    have hl' : l = l₁ := by
      by_contra h
      rw [hĉ1, ite_eq_right h] at hl
      exact hl rfl
    rw [hl', hP']
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  -- the carrier window
  have hNK : 3 ^ 1 * (2 * c + 1) * 4 = 3 ^ 1 * N := by rw [hN]; ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * N := by
    rw [hN]
    simp only [pow_one]
    omega
  have h4 : 4 * 3 ^ 1 < 3 ^ 1 * (2 * c + 1) := by
    simp only [pow_one]
    omega
  have hM : M₀ * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) := by
    rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
    linarith [hcM, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  have hpos : 0 < es ^ (3 * (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  have htx : es ^ (3 * (1 / 2 : ℝ)) / 4 < es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)) := by
    have h3' : ((3 ^ 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [Real.sqrt_one, one_mul, h3']
    exact div_lt_div_of_pos_left hpos (by norm_num) (by norm_num)
  have HB := HP hCP0 hγP hKer 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl N rfl 1 1
    one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 hM es (4 * t₀)
    (fun _ ↦ Real.pi / es) (Fin 2) ĉ 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2)
    (es ^ (3 * (1 / 2 : ℝ)) / 4) hes0 hes1 one_pos hCβ hesh (by norm_num) hqe hstop hcond
    (by positivity) hs₄ hecδ htx (fun _ _ ↦ 1) {((0 : Fin 3 → ℝ), A)}
    (fun x hx ↦ by rw [Set.mem_singleton_iff.1 hx]; exact hAs)
  have hx : ((0 : Fin 3 → ℝ), A) ∈ ({((0 : Fin 3 → ℝ), A)} : Set _) := Set.mem_singleton _
  have h0t : (0 : Fin 2 → ℂ) ∈ Set.univ.pi fun _ : Fin 2 ↦
      Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ))) :=
    Set.mem_univ_pi.2 fun _ ↦ by
      rw [Pi.zero_apply]
      exact Metric.mem_ball_self (by positivity)
  have _hI := HB.1 _ hx 0 h0t
  have _hQ := HB.2.1 1 0 (1328 * responseScaleConst CF γF ^ 2) (1 / 2) zero_le_one le_rfl
    (half_pos hγ0).le le_rfl (by norm_num) _ hx 0 (fun b ↦ by
      rw [Pi.zero_apply, norm_zero]
      positivity)
  have _hR := HB.2.2.1 _ hx 0 h0t 0 1 hM0 P hs0 0
  have _hMx := HB.2.2.2 _ hx 0 h0t 0 1 (by decide) 1 1 hM0 hM1 P P' hdisj hs0 hs1 1 le_rfl 0
  exact ⟨N, t₀, A, P, P', ht₀pos, hAs, ⟨_, hAc⟩, hdisj,
    ⟨_, by rw [hP]; exact Finset.mem_insert_self _ _⟩,
    ⟨_, by rw [hP']; exact Finset.mem_insert_self _ _⟩⟩

end TwoMarks

end AbelianGauge

/-- info: 'AbelianGauge.markRadius_lt_markRadiusPlus' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.markRadius_lt_markRadiusPlus

/-- info: 'AbelianGauge.stopCoarseWindow_of_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopCoarseWindow_of_le

/-- info: 'AbelianGauge.eventually_le_natCast_pow' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_le_natCast_pow

/-- info: 'AbelianGauge.stopMass_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopMass_le_one

/-- info: 'AbelianGauge.eventually_stopCharge_ceilings' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_stopCharge_ceilings

/-- info: 'AbelianGauge.disjoint_of_le_torusSupDist' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.disjoint_of_le_torusSupDist

/-- info: 'AbelianGauge.stopCoarseKernelRegime_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.stopCoarseKernelRegime_witness

/--
info: 'AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants_witness_two_marks' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_photonBase_stopCoarseKernel_treeConstants_witness_two_marks
