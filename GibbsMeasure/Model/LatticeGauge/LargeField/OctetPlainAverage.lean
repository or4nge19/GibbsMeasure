/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverage

/-!
# The averaged octet datum: the second clause of (eq:octet-comb-datum) from the comb bound

YM3_main.tex @5d883a6, verification of (eq:octet-comb-datum) (L40343–40377): in the comb gauge,
"`|W - I| ≤ 30 (M/L) α₀ η_n`, `|a₂| ≤ 33 (M/L) α₀ η_n`, `a₂ = i⁻¹ log W`. […] Decrease `a_□` until
all these logarithms and their averaging corridors lie in the domain of I-27-78. […] The bound
`|Q_q(a₂)| ≤ 33 C_Q (M/L) α₀ ≤ 1/10` gives `|V - I| ≤ 37 C_Q (M/L) α₀ < K_□ M α₀`", `K_□ = 5 C_Q`.

* `complexLevelAverage_sub_one_le_of_near_one`: **Proposition I-27-78 at the flat base**: a
  special field `W` within `ε < 1` of `1` on the determining links `𝖣_j(c)`, with
  `L^j ε/(1 - ε) ≤ τ < c_plain`, has its `j`-fold complex average defined at `c` and within
  `C_Q τ/2` of `1` (`plainAverage_relative_bound` at `U₀ = 1`, `a₀ = i⁻¹ log W` on `𝖣_j(c)`);
* `norm_complexLevelAverage_sub_one_lt_octetBound`: **reduction of the second clause of
  (eq:octet-comb-datum) to the comb bound** `|W - I| ≤ 30 (M/L) α₀ η` (`η = L^{-j}`, the first
  display of L40354–40356): under the smallness the source obtains by decreasing `a_□`
  (`30 (M/L) α₀ ≤ 1/11`, `33 (M/L) α₀ < c_plain`) and `L ≥ 4`, `|V - I| < K_□ M α₀`.
* `complexLevelAverage_gaugeTransform_of_near_one`: **averaging covariance under a complex gauge
  near the identity on a field near the identity** (L40366–40373: "Decrease `a_□` until all these
  logarithms and their averaging corridors lie in the domain of I-27-78. Averaging covariance holds
  there"): a special field within `e^E - 1` of `1` on `𝖣_j(c)`, a gauge within `e^s - 1` of `1` on
  the blocks of `c₋, c₊`, `L^j E ≤ r_st²/256`, `8 s ≤ r_st`: both iterates are defined at `c` and
  `𝓜^j(X^v)(c) = v(x₋) 𝓜^j(X)(c) v(x₊)⁻¹` (`complexLevelAverage_gaugeTransform_frame`).

The constant: `C_Q τ/2` with `τ = 33 (M/L) α₀` is `16.5 C_Q (M/L) α₀`, below the printed
`37 C_Q (M/L) α₀` (the source bounds the logarithm first); `16.5/L < 5` for `L ≥ 4`.

Elsewhere: the comb bound itself at `W = octetCombField` (the first display of L40354–40356) is
`norm_octetCombField_sub_one_le` (OctetCombBound), and the reading of `V = M_{𝐁^□_n}(W)` on the
reduced rows of the octet tower through `finestComplexAverage`, the second clause of
(eq:octet-comb-datum) at the octet objects, is `norm_octetRow_sub_one_lt` (OctetCombAverage).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **Proposition I-27-78 at the flat base** (YM3 L38786–38820 at `U₀ = 1`, `ϖ(U₀) = 0`; three
directions, `#n ≤ 3`, `L ≥ 2`, `N ≥ 3`): if `W` is special and within `ε < 1` of `1` on the
determining links `𝖣_j(c)` and `L^j ε/(1 - ε) ≤ τ < c_plain`, then the `j`-fold complex average of
`W` is defined at `c` and `|𝓜^j W(c) - 1| ≤ C_Q τ/2`: on `𝖣_j(c)`, `W = e^{ia₂}` with
`a₂ = i⁻¹ log W` traceless and `|a₂| ≤ ε/(1 - ε)` (`norm_seriesLog_le`), and the iterates read only
`𝖣_j(c)` (`complexLevelAverage_congr`). -/
theorem complexLevelAverage_sub_one_le_of_near_one (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) (m j : ℕ)
    {W : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} {ε τ : ℝ}
    (hW : ∀ l ∈ determiningLinks L N m j c,
      (W l : Matrix n n ℂ).det = 1 ∧ ‖(W l : Matrix n n ℂ) - 1‖ ≤ ε)
    (hε : ε < 1) (hτ : (L : ℝ) ^ j * (ε / (1 - ε)) ≤ τ)
    (hτc : τ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j W c ∧
      ‖((complexLevelAverage L N m j W c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
        plainAverageConstant (Fintype.card ι) L * τ / 2 := by
  classical
  -- the logarithm of `W` on `𝖣_j(c)`
  have hmem : ∀ l ∈ determiningLinks L N m j c,
      (-Complex.I) • seriesLog ℂ (W l : Matrix n n ℂ) ∈ tracelessSubmodule n := by
    intro l hl
    refine LinearMap.mem_ker.2 ?_
    rw [map_smul, Matrix.traceLinearMap_apply, Matrix.trace_seriesLog_eq_zero_of_det_eq_one
      ((hW l hl).2.trans_lt hε) (hW l hl).1 hn, smul_zero]
  obtain ⟨a, ha⟩ : ∃ a : Form ι n (ι → ZMod (towerSize L N (m + j))), a = fun l ↦
      if hl : l ∈ determiningLinks L N m j c then ⟨_, hmem l hl⟩ else 0 := ⟨_, rfl⟩
  have hEa : ∀ l ∈ determiningLinks L N m j c,
      (expField (fun l ↦ (a l : Matrix n n ℂ)) * 1) l = W l := by
    intro l hl
    refine Units.ext ?_
    rw [Pi.mul_apply, Pi.one_apply, mul_one, coe_expField, ha]
    simp only [hl, ↓reduceDIte]
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact exp_seriesLog ((hW l hl).2.trans_lt hε)
  have hna : ∀ l ∈ determiningLinks L N m j c, (L : ℝ) ^ j * ‖a l‖ ≤ τ := by
    intro l hl
    have h1 : ‖a l‖ = ‖seriesLog ℂ (W l : Matrix n n ℂ)‖ := by
      rw [ha]
      simp only [hl, ↓reduceDIte]
      change ‖(-Complex.I) • seriesLog ℂ (W l : Matrix n n ℂ)‖ = _
      rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    have hW1 := (hW l hl).2
    have h0 := norm_nonneg ((W l : Matrix n n ℂ) - 1)
    have h2 := norm_seriesLog_le (𝕂 := ℂ) (hW1.trans_lt hε)
    have h3 : ‖(W l : Matrix n n ℂ) - 1‖ / (1 - ‖(W l : Matrix n n ℂ) - 1‖) ≤ ε / (1 - ε) :=
      div_le_div₀ (by linarith) hW1 (by linarith) (by linarith)
    rw [h1]
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)).trans hτ
  obtain ⟨-, hdA, hrel, -⟩ := plainAverage_relative_bound hN hd hn hL m j
    (U₀ := fun _ ↦ 1) (U := 1) (fun l ↦ by simp) (fun p _ _ ↦ by
      have h1 : (fun _ : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι ↦
          Matrix.specialUnitaryGroup.toUnitary (1 : Matrix.specialUnitaryGroup n ℂ)) = 1 :=
        funext fun _ ↦ map_one _
      rw [h1]
      simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
        OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg (plainAverageCurvatureRadius_pos _ L).le (by positivity)) hna hτc
  have h1 : complexLevelAverage L N m j
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ) c = 1 := by
    rw [complexLevelAverage_one, Pi.one_apply]
  rw [h1, inv_one, mul_one] at hrel
  obtain ⟨hc, hdef⟩ := complexLevelAverage_congr (A := Matrix n n ℂ) m j hEa
  exact ⟨hdef.1 hdA, hc ▸ hrel⟩

/-- **The second clause of (eq:octet-comb-datum) from the comb bound** (YM3 L40354–40377; a
reduction: the comb bound `|W - I| ≤ 30 (M/L) α₀ η`, `η = L^{-j}`, is the first display of
L40354–40356, proved at `W = octetCombField` in `norm_octetCombField_sub_one_le`; the instance at
the octet rows is `norm_octetRow_sub_one_lt`): if `W` is special and within `30 (M/L) α₀ L^{-j}` of
`1` on `𝖣_j(c)`, with the smallness `30 (M/L) α₀ ≤ 1/11` and `33 (M/L) α₀ < c_plain` (the source's
"decrease `a_□` until all these logarithms and their averaging corridors lie in the domain of
I-27-78", L40370–40371), `M, α₀ > 0` and `L ≥ 4`, then `V = 𝓜^j W(c)` is defined and
`|V - I| < K_□ M α₀`, `K_□ = 5 C_Q`. -/
theorem norm_complexLevelAverage_sub_one_lt_octetBound (hN : 3 ≤ N) (hd : Fintype.card ι = 3)
    (hn : Fintype.card n < 4) (hL : 4 ≤ L) (m j : ℕ)
    {W : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} {M α₀ : ℝ} (hM : 0 < M) (hα₀ : 0 < α₀)
    (hW : ∀ l ∈ determiningLinks L N m j c, (W l : Matrix n n ℂ).det = 1 ∧
      ‖(W l : Matrix n n ℂ) - 1‖ ≤ 30 * (M / L) * α₀ / (L : ℝ) ^ j)
    (h11 : 30 * (M / L) * α₀ ≤ 1 / 11)
    (hc : 33 * (M / L) * α₀ < plainAveragePerturbationRadius (Fintype.card ι) L) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j W c ∧
      ‖((complexLevelAverage L N m j W c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ <
        5 * plainAverageConstant (Fintype.card ι) L * M * α₀ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by linarith)
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = 30 * (M / L) * α₀ / (L : ℝ) ^ j := ⟨_, rfl⟩
  have hx0 : 0 < 30 * (M / L) * α₀ := by positivity
  have hε0 : 0 ≤ ε := by rw [hεd]; positivity
  have hε11 : ε ≤ 1 / 11 := by
    rw [hεd, div_le_iff₀ (by positivity)]
    nlinarith
  have hτ : (L : ℝ) ^ j * (ε / (1 - ε)) ≤ 33 * (M / L) * α₀ := by
    have h1 : ε / (1 - ε) ≤ 11 / 10 * ε := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : (L : ℝ) ^ j * ε = 30 * (M / L) * α₀ := by
      rw [hεd]
      field_simp
    calc (L : ℝ) ^ j * (ε / (1 - ε)) ≤ (L : ℝ) ^ j * (11 / 10 * ε) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 11 / 10 * ((L : ℝ) ^ j * ε) := by ring
      _ = 33 * (M / L) * α₀ := by rw [h2]; ring
  obtain ⟨hdef, hV⟩ := complexLevelAverage_sub_one_le_of_near_one hN hd hn (by omega) m j
    (fun l hl ↦ ⟨(hW l hl).1, hεd ▸ (hW l hl).2⟩) (by linarith) hτ hc
  refine ⟨hdef, hV.trans_lt ?_⟩
  have hCQ := plainAverageConstant_pos (Fintype.card ι) L
  have hML : M / L ≤ M / 4 := div_le_div_of_nonneg_left hM.le (by norm_num) hL4
  have h1 : plainAverageConstant (Fintype.card ι) L * (33 * (M / L) * α₀) / 2 ≤
      plainAverageConstant (Fintype.card ι) L * (33 * (M / 4) * α₀) / 2 := by
    gcongr
  refine h1.trans_lt ?_
  nlinarith [mul_pos hCQ (mul_pos hM hα₀)]

/-- **The complex iterate is covariant under a complex gauge near the identity, on a field near
the identity** (YM3 L40366–40373: "Decrease `a_□` until all these logarithms and their averaging
corridors lie in the domain of I-27-78. Averaging covariance holds there"; L38806–38812 and I-3-55
for complex gauges along `𝓜^j`, read on `𝖣_j(c)`; `#n ≤ 3`, `L ≥ 2`): if `X` is special and
within `e^E - 1` of `1` on the determining links `𝖣_j(c)`, the gauge `v` and its inverse are
within `e^s - 1` of `1` on the blocks `B^j(c₋) ∪ B^j(c₊)`, `L^j E ≤ r_st²/256` and `8 s ≤ r_st`,
then the `j`-fold complex averages of `X` and of `X^v` are defined at `c` and
`𝓜^j(X^v)(c) = v(x₋) 𝓜^j(X)(c) v(x₊)⁻¹`, `x_±` the iterated block centres of `c_±`
(`levelEmbedN`). Off `𝖣_j(c)` and the blocks the field and the gauge are set to `1`
(`complexLevelAverage_congr`), `X = e^{ia}` with `a = i⁻¹ log X`
(`exists_form_expField_eq_of_det_eq_one`), and the iterate is
`complexLevelAverage_gaugeTransform_frame` at `β = 0`, `w = g = 1`. -/
theorem complexLevelAverage_gaugeTransform_of_near_one (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (m j : ℕ) {X : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ}
    {v : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} {E s : ℝ} (hE : 0 ≤ E) (hs : 0 ≤ s)
    (hX : ∀ l ∈ determiningLinks L N m j c,
      (X l : Matrix n n ℂ).det = 1 ∧ ‖(X l : Matrix n n ℂ) - 1‖ ≤ Real.exp E - 1)
    (hv : ∀ y, (towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1) →
      ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (hEr : (L : ℝ) ^ j * E ≤ straighteningRadius (Fintype.card ι) L ^ 2 / 256)
    (hsr : 8 * s ≤ straighteningRadius (Fintype.card ι) L) :
    complexLevelAverageDefined (Matrix n n ℂ) L N m j X c ∧
      complexLevelAverageDefined (Matrix n n ℂ) L N m j
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v X) c ∧
      complexLevelAverage L N m j
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v X) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun y ↦ v (levelEmbedN L N (m + j) m y)) (complexLevelAverage L N m j X) c := by
  classical
  -- the constants
  obtain ⟨r, hrd⟩ : ∃ r, r = straighteningRadius (Fintype.card ι) L := ⟨_, rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H, H = straighteningRemainderConstant (Fintype.card ι) L := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = straighteningKernelConstant (Fintype.card ι) L := ⟨_, rfl⟩
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = straighteningKappa (Fintype.card ι) L := ⟨_, rfl⟩
  rw [← hrd] at hEr hsr
  have hr0 : 0 < r := hrd ▸ straighteningRadius_pos _ L
  have hr16 : r ≤ 1 / 16 :=
    hrd ▸ (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by linarith)
  have hrr : r ^ 2 ≤ r / 16 := by nlinarith
  have hE4 : E ≤ 1 / 4 := by
    have h1 : E ≤ (L : ℝ) ^ j * E := le_mul_of_one_le_left hE hLj
    linarith
  obtain ⟨τ₀, hτd⟩ : ∃ τ₀, τ₀ = (L : ℝ) ^ j * (4 * E) := ⟨_, rfl⟩
  have hτ₀ : 0 ≤ τ₀ := by rw [hτd]; positivity
  have hτr : τ₀ ≤ r ^ 2 / 64 := by
    rw [hτd, show (L : ℝ) ^ j * (4 * E) = 4 * ((L : ℝ) ^ j * E) by ring]
    linarith
  have hr : 2 * 0 + 2 * τ₀ < r := by linarith
  have hH0 : 0 ≤ H := by rw [hHd]; unfold straighteningRemainderConstant; positivity
  have hκ0 : 0 ≤ κ := by rw [hκd]; exact inv_nonneg.2 (straighteningRadius_pos _ L).le
  have hHτ : H * τ₀ ≤ 11 / 64 := by
    have h1 : (r ^ 2)⁻¹ * τ₀ ≤ 1 / 64 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [hHd, straighteningRemainderConstant, ← hrd, inv_pow,
      show 11 * (r ^ 2)⁻¹ * τ₀ = 11 * ((r ^ 2)⁻¹ * τ₀) by ring]
    linarith
  have hκτ : κ * τ₀ ≤ r / 64 := by
    rw [hκd, straighteningKappa, ← hrd, inv_mul_le_iff₀ hr0, show r * (r / 64) = r ^ 2 / 64 by
      ring]
    exact hτr
  -- the tower sum
  obtain ⟨θ, hθd⟩ : ∃ θ, θ = ((L : ℝ) ^ j)⁻¹ := ⟨_, rfl⟩
  have hθ : 0 ≤ θ := by rw [hθd]; positivity
  have hθL : θ * (L : ℝ) ^ j ≤ 1 := le_of_eq (by rw [hθd, inv_mul_cancel₀ (by positivity)])
  have hS1 : θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i ≤ 1 := by
    rw [hθd]
    calc ((L : ℝ) ^ j)⁻¹ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i
        ≤ ((L : ℝ) ^ j)⁻¹ * (2 / L * (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_of_two_le L hL j) (by positivity)
      _ = 2 / L := by field_simp
      _ ≤ 1 := by rw [div_le_one hL0]; exact hL2
  -- the budgets of the iteration
  have hbc : 0 + 2 * H * 0 / L * θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i ≤ Real.log 2 := by
    simp only [mul_zero, zero_div, zero_mul, add_zero]
    exact (Real.log_pos one_lt_two).le
  have hbe : 0 + (4 * κ * 0 + 2 * K * 0 / L + 2 * H * τ₀ / L) * θ *
      ∑ i ∈ Finset.range j, (L : ℝ) ^ i ≤ Real.log 2 := by
    have e1 : 0 + (4 * κ * 0 + 2 * K * 0 / L + 2 * H * τ₀ / L) * θ *
        ∑ i ∈ Finset.range j, (L : ℝ) ^ i =
        2 * (H * τ₀) / L * (θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i) := by ring
    have h1 : 2 * (H * τ₀) / L ≤ H * τ₀ := by
      rw [div_le_iff₀ hL0]
      nlinarith [mul_nonneg hH0 hτ₀]
    have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * (H * τ₀) / L) hS1
    have := Real.log_two_gt_d9
    rw [e1]
    linarith
  have hκS : κ * (4 * τ₀) * θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i ≤ r / 16 := by
    have e1 : κ * (4 * τ₀) * θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i =
        4 * (κ * τ₀) * (θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i) := by ring
    have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ 4 * (κ * τ₀)) hS1
    rw [e1]
    linarith
  have hbg : 4 * (0 + κ * (2 * 0) * θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i) ≤ r := by
    simp only [mul_zero, zero_mul, add_zero]
    exact hr0.le
  have hbw : 4 * (0 + κ * (4 * τ₀) * θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i) ≤ r := by linarith
  have hbws : 4 * (s + κ * (4 * τ₀) * θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i) ≤ r := by linarith
  have hbv : 4 * (s + 0 + κ * (4 * τ₀) * θ * ∑ i ∈ Finset.range j, (L : ℝ) ^ i) ≤ r := by
    linarith
  -- the field and the gauge, set to `1` off `𝖣_j(c)` and off the blocks
  obtain ⟨X', hX'd⟩ : ∃ X' : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι → (Matrix n n ℂ)ˣ,
      X' = fun l ↦ if l ∈ determiningLinks L N m j c then X l else 1 := ⟨_, rfl⟩
  obtain ⟨v', hv'd⟩ : ∃ v' : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ,
      v' = fun y ↦ if towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1 then v y else 1 := ⟨_, rfl⟩
  have hX'1 (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      ‖(X' l : Matrix n n ℂ) - 1‖ ≤ Real.exp E - 1 := by
    rw [hX'd]
    by_cases hl : l ∈ determiningLinks L N m j c
    · simp only [hl, ↓reduceIte]
      exact (hX l hl).2
    · simp only [hl, ↓reduceIte, Units.val_one, sub_self, norm_zero, sub_nonneg]
      exact Real.one_le_exp hE
  have hX'det (l : LatticeLink (ι → ZMod (towerSize L N (m + j))) ι) :
      (X' l : Matrix n n ℂ).det = 1 := by
    rw [hX'd]
    by_cases hl : l ∈ determiningLinks L N m j c
    · simp only [hl, ↓reduceIte]
      exact (hX l hl).1
    · simp only [hl, ↓reduceIte, Units.val_one, Matrix.det_one]
  have hv'1 (y : ι → ZMod (towerSize L N (m + j))) :
      ‖(v' y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
        ‖(↑(v' y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 := by
    rw [hv'd]
    by_cases hy : towerIndex L N (m + j) m y = c.site ∨
        towerIndex L N (m + j) m y = c.site + Pi.single c.dir 1
    · simp only [hy, ↓reduceIte]
      exact hv y hy
    · simp only [hy, ↓reduceIte, inv_one, Units.val_one, sub_self, norm_zero, sub_nonneg,
        and_self]
      exact Real.one_le_exp hs
  have h1g (y : ι → ZMod (towerSize L N (m + j))) :
      ‖(((1 : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ) y : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ ≤ Real.exp 0 - 1 ∧
      ‖(↑((1 : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ) y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp 0 - 1 := by
    simp
  -- `X' = e^{ia}`
  obtain ⟨a, -, hXa, hna⟩ := exists_form_expField_eq_of_det_eq_one hn
    (N' := towerSize L N (m + j)) hE hE4 hX'1 hX'det
  have hE1 : (expField fun l ↦ (a l : Matrix n n ℂ)) *
      (expField fun l ↦ ((0 : Form ι n (ι → ZMod (towerSize L N (m + j)))) l :
        Matrix n n ℂ)) = X' := by
    have h0 : (fun l ↦ ((0 : Form ι n (ι → ZMod (towerSize L N (m + j)))) l : Matrix n n ℂ)) =
        0 := rfl
    rw [h0, expField_zero, mul_one, ← hXa]
  have haθ : ‖a‖ ≤ θ * τ₀ := by
    rw [hθd, hτd, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    exact hna
  have hβ0 : ‖(0 : Form ι n (ι → ZMod (towerSize L N (m + j))))‖ ≤ θ * 0 := by
    rw [norm_zero, mul_zero]
  -- the iteration at `β = 0`, `w = g = 1`
  have hF1 : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      ((1 : (ι → ZMod (towerSize L N (m + j))) → (Matrix n n ℂ)ˣ) * 1)
      ((expField fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦
        ((0 : Form ι n (ι → ZMod (towerSize L N (m + j)))) l : Matrix n n ℂ)) = X' := by
    rw [mul_one, gaugeTransform_one, hE1]
  have hF2 : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (v' * 1)
      ((expField fun l ↦ (a l : Matrix n n ℂ)) * expField fun l ↦
        ((0 : Form ι n (ι → ZMod (towerSize L N (m + j)))) l : Matrix n n ℂ)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v' X' := by
    rw [mul_one, hE1]
  have hdef1 := (complexLevelAverage_frame L hn N m hrd hHd hKd hκd le_rfl hτ₀ hr j θ 0 0 τ₀ 0
    0 0 a 0 1 1 hθ hθL le_rfl hβ0 (by simp) hbc hτ₀ haθ (by simp) hbe le_rfl le_rfl h1g h1g hbg
    hbw).1 c
  have hdef2 := (complexLevelAverage_frame L hn N m hrd hHd hKd hκd le_rfl hτ₀ hr j θ 0 0 τ₀ 0
    s 0 a 0 v' 1 hθ hθL le_rfl hβ0 (by simp) hbc hτ₀ haθ (by simp) hbe hs le_rfl hv'1 h1g hbg
    hbws).1 c
  have hcov := complexLevelAverage_gaugeTransform_frame L hn N m hrd hHd hKd hκd le_rfl hτ₀ hr
    j θ 0 0 τ₀ 0 0 0 s a 0 1 1 v' hθ hθL le_rfl hβ0 (by simp) hbc hτ₀ haθ (by simp) hbe le_rfl
    le_rfl hs h1g h1g hv'1 hbg hbv c
  rw [hF1] at hdef1 hcov
  rw [hF2] at hdef2
  -- back to `X` and `v`
  have hXX' : ∀ l ∈ determiningLinks L N m j c, X' l = X l := fun l hl ↦ by
    rw [hX'd]
    simp only [hl, ↓reduceIte]
  have hvX : ∀ l ∈ determiningLinks L N m j c,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v' X' l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v X l := by
    intro l hl
    obtain ⟨h1, h2⟩ := mem_determiningLinks.1 hl
    rw [gaugeTransform_apply, gaugeTransform_apply, hXX' l hl, hv'd]
    simp only [LatticeLink.target, h1, h2, ↓reduceIte]
  obtain ⟨hcX, hdX⟩ := complexLevelAverage_congr (A := Matrix n n ℂ) m j hXX'
  obtain ⟨hcvX, hdvX⟩ := complexLevelAverage_congr (A := Matrix n n ℂ) m j hvX
  have he1 : v' (levelEmbedN L N (m + j) m c.site) = v (levelEmbedN L N (m + j) m c.site) := by
    rw [hv'd]
    simp only [towerIndex_levelEmbedN (Nat.le_add_right m j), true_or, ↓reduceIte]
  have he2 : v' (levelEmbedN L N (m + j) m (c.site + Pi.single c.dir 1)) =
      v (levelEmbedN L N (m + j) m (c.site + Pi.single c.dir 1)) := by
    rw [hv'd]
    simp only [towerIndex_levelEmbedN (Nat.le_add_right m j), or_true, ↓reduceIte]
  refine ⟨hdX.1 hdef1, hdvX.1 hdef2, ?_⟩
  rw [← hcvX, hcov]
  simp only [gaugeTransform_apply, LatticeLink.target, he1, he2, hcX]

end LatticeGauge.LargeField
