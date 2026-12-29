/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningDerivative

/-!
# The background averages of prop:flat-complex-averaging

YM3/YM3_main.tex @5d883a6, proof of prop:flat-complex-averaging (L19044–19080), the background
averages at the reference configuration `1`: `a'_0 = η A'`, `a'_{n+1} = 𝒬¹(1, a'_n)` (the
straightened iterates `straightenedIterate` of the flat field), with `θ_n = L^n η`, `η = L^{-k}`:

* `norm_straighteningStep_one_le`: the sharp one-step bound
  `‖𝒬¹(1, a)‖_∞ ≤ L ‖a‖_∞ + H_st ‖a‖²_∞` for `‖a‖_∞ < r_st` (the identity row bound `‖𝐒‖_row ≤ L`
  and the quadratic remainder; L19066–19068);
* `straighteningStep_one_step`: with the one-step domain on every level of the tower;
* `sum_range_pow_le_of_two_le`: eq:flat-iteration-geometric-sum, `∑_{j<k} L^j ≤ 2 L^{-1} L^k`;
* `straightenedIterate_one_bound_of_step`: the multiplicative induction of `t_n = ‖a'_n‖_∞/θ_n`,
  `t_{n+1} ≤ t_n (1 + H L⁻¹ θ_n t_n)`, in the form "remaining steps from scale `θ`" (a reduction
  to the one-step bound, instantiated by `straightenedIterate_one_le`);
* `straightenedIterate_one_le`: for `L ≥ 2` and `‖A'‖_∞ ≤ c₀`,
  `c₀ = min {r_st/4, L² log 2/(8 H_st)}` — the source's `c₀ ≤ min {r/4, L² log 2/(8H)}`
  (L19055–19057) — the iterates are defined on their domain at every level and
  `‖a'_k‖_∞ ≤ 2 θ_k ‖A'‖_∞ = 2 ‖A'‖_∞`, uniformly in `k` (L19069–19075).

The actual bases `W_n = 𝓜^n 𝐔` (prop:flat-complex-averaging (i): `W_n = e^{iB_n}` with
`‖B_n‖_∞ ≤ D L^n η ‖A'‖_∞`) and the second perturbation (ii) at `W_n`
(`t_{n+1} ≤ t_n (1 + K_st L⁻¹ β_n + H L⁻¹ θ_n t_n)`, L19185–19200) are proved in
`FlatAveragingBases` (`flatComplexAveraging_bases`) and `FlatAveragingIterates`
(`flatComplexAveraging_iterates`).
-/

@[expose] public section

open NormedSpace Finset Metric

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L]

/-- **The sharp one-step bound at the identity** (YM3 L19066–19068): for `‖a‖_∞ < r_st`,
`‖𝒬¹(1, a)‖_∞ ≤ L ‖a‖_∞ + H_st ‖a‖²_∞`, by `‖(𝐒 a)(c)‖ ≤ L ‖a‖_∞` (`L^d · L` terms with weight
`L^{-d}`) and `|C¹(1, a)(c)| ≤ H_st ‖a‖²_∞`. -/
theorem norm_straighteningStep_one_le {N : ℕ} [NeZero N] {a : Form ι n (ι → ZMod (L * N))}
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) :
    ‖straighteningStep (n := n) L N 1 a‖ ≤
      L * ‖a‖ + straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hb0 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N) 1
  have hL : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have h0 : 0 ≤ L * ‖a‖ + straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
    unfold straighteningRemainderConstant
    positivity
  refine (pi_norm_le_iff_of_nonneg h0).2 fun c ↦ ?_
  have hrem := norm_straighteningRemainder_le L (b := (0 : Form ι n (ι → ZMod (L * N))))
    (by rw [norm_zero]; exact hr0) ha c
  rw [hb0] at hrem
  have hS : ‖fderiv ℂ (straighteningStep (n := n) L N 1) 0 a c‖ ≤ L * ‖a‖ := by
    rw [fderiv_straighteningStep_one_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun m _ ↦ (norm_sum_le _ _).trans
      (sum_le_sum fun j _ ↦ norm_le_pi_norm a _)) (by positivity)).trans (le_of_eq ?_)
    rw [sum_const, sum_const, card_range, card_blockOffsets, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  have htri := norm_add_le (straighteningStep (n := n) L N 1 a c -
    fderiv ℂ (straighteningStep (n := n) L N 1) 0 a c)
      (fderiv ℂ (straighteningStep (n := n) L N 1) 0 a c)
  rw [sub_add_cancel] at htri
  linarith

omit [NeZero L] in
/-- **The geometric sum of the scales** (eq:flat-iteration-geometric-sum, L19051–19054): for
`L ≥ 2`, `∑_{j < k} L^j ≤ 2 L^{-1} L^k`. -/
theorem sum_range_pow_le_of_two_le (hL : 2 ≤ L) (k : ℕ) :
    ∑ j ∈ range k, (L : ℝ) ^ j ≤ 2 / L * (L : ℝ) ^ k := by
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hg := geom_sum_mul (L : ℝ) k
  have hpos : (0 : ℝ) < L - 1 := by linarith
  have hk : (0 : ℝ) ≤ (L : ℝ) ^ k := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have hs : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
  nlinarith

variable {N : ℕ} [NeZero N]

omit [Nonempty n] in
/-- **The multiplicative induction of the background averages** (YM3 L19064–19075), in the form
"`k` remaining steps from scale `θ`", for any one-step bound `‖𝒬¹(1, a)‖_∞ ≤ L ‖a‖_∞ + H ‖a‖²_∞`
and domain on `‖a‖_∞ < r` (the reduction; `straightenedIterate_one_le` instantiates it at
`r_st`, `H_st`): if `θ L^k ≤ 1`, `‖a‖_∞ ≤ θ u`, `u ≤ u₀ e^{c}`,
`c + 2 H u₀ L⁻¹ θ ∑_{j<k} L^j ≤ log 2` and `2 u₀ < r`, every step of the straightened iterates of
the flat field is on its domain and
`‖𝒬_k(1; a)‖_∞ ≤ θ L^k u₀ exp (c + 2 H u₀ L⁻¹ θ ∑_{j<k} L^j)`. -/
theorem straightenedIterate_one_bound_of_step (m : ℕ) {r H u₀ : ℝ} (hH : 0 ≤ H)
    (hstep : ∀ (j : ℕ) (a : Form ι n (ι → ZMod (L * towerSize L N j))), ‖a‖ < r →
      (∀ l, straighteningStepDefined L (towerSize L N j) 1 a l) ∧
      ‖straighteningStep (n := n) L (towerSize L N j) 1 a‖ ≤ L * ‖a‖ + H * ‖a‖ ^ 2)
    (hu₀ : 0 ≤ u₀) (hr : 2 * u₀ < r) : ∀ (k : ℕ) (θ u c : ℝ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + k)))), 0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u →
    ‖a‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + 2 * H * u₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    (∀ c' : LatticeLink (ι → ZMod (towerSize L N m)) ι,
      straightenedIterateDefined L N m k 1 a c') ∧
    ‖straightenedIterate L N m k 1 a‖ ≤ θ * L ^ k * (u₀ * Real.exp (c +
      2 * H * u₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j))
  | 0, θ, u, c, a, hθ, _, _, ha, hu, _ => by
    refine ⟨fun _ ↦ trivial, ?_⟩
    simp only [pow_zero, mul_one, range_zero, sum_empty, mul_zero, add_zero]
    exact ha.trans (mul_le_mul_of_nonneg_left hu hθ)
  | k + 1, θ, u, c, a, hθ, hθk, hu0, ha, hu, hc => by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hL0 : (L : ℝ) ≠ 0 := by positivity
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hterm0 : 0 ≤ 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
    have hexpc : Real.exp c ≤ 2 := by
      have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hu2 : u ≤ 2 * u₀ := hu.trans (by nlinarith [Real.exp_pos c])
    have hnorm : ‖a‖ ≤ θ * (2 * u₀) := ha.trans (mul_le_mul_of_nonneg_left hu2 hθ)
    have hlt : ‖a‖ < r := by nlinarith
    obtain ⟨hdef1, hstep1⟩ := hstep (m + k) a hlt
    have hx : H / L * θ * u ≤ 2 * H * u₀ / L * θ := by
      have : H / L * θ * u ≤ H / L * θ * (2 * u₀) :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      calc H / L * θ * u ≤ H / L * θ * (2 * u₀) := this
        _ = 2 * H * u₀ / L * θ := by ring
    have hstep' : ‖straighteningStep (n := n) L (towerSize L N (m + k)) 1 a‖ ≤
        (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by
      refine hstep1.trans ?_
      have h1 : L * ‖a‖ + H * ‖a‖ ^ 2 ≤ L * (θ * u) + H * (θ * u) ^ 2 := by
        have h2 : ‖a‖ ^ 2 ≤ (θ * u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
        nlinarith
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (H / L * θ * u)).trans (Real.exp_le_exp.2 hx)
      have hLθu : 0 ≤ L * θ * u := by positivity
      have heq : (L : ℝ) * (θ * u) + H * (θ * u) ^ 2 = (L * θ * u) * (H / L * θ * u + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u) * (H / L * θ * u + 1) ≤ (L * θ * u) * Real.exp (2 * H * u₀ / L * θ) :=
            mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u * Real.exp (2 * H * u₀ / L * θ)) := by ring
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    have hc' : c + 2 * H * u₀ / L * θ + 2 * H * u₀ / L * (L * θ) *
        ∑ j ∈ range k, (L : ℝ) ^ j = c + 2 * H * u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]
      ring
    obtain ⟨hdef, hbd⟩ := straightenedIterate_one_bound_of_step m hH hstep hu₀ hr k (L * θ)
      (u * Real.exp (2 * H * u₀ / L * θ)) (c + 2 * H * u₀ / L * θ)
      (straighteningStep (n := n) L (towerSize L N (m + k)) 1 a) (by positivity)
      (by calc (L : ℝ) * θ * L ^ k = θ * L ^ (k + 1) := by ring
            _ ≤ 1 := hθk) (by positivity) hstep'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hc']; exact hc)
    refine ⟨fun c' ↦ ?_, ?_⟩
    · change (∀ l ∈ determiningLinks L N m k c',
          straighteningStepDefined L (towerSize L N (m + k)) 1 a l) ∧
        straightenedIterateDefined L N m k (complexBlockAverage L (towerSize L N (m + k)) 1)
          (straighteningStep L (towerSize L N (m + k)) 1 a) c'
      rw [complexBlockAverage_one_eq]
      exact ⟨fun l _ ↦ hdef1 l, hdef c'⟩
    · change ‖straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k)) 1)
          (straighteningStep L (towerSize L N (m + k)) 1 a)‖ ≤ _
      rw [complexBlockAverage_one_eq]
      refine hbd.trans (le_of_eq ?_)
      rw [hc', pow_succ']
      ring

/-- **The one-step domain and bound at the identity** on every level of the tower: for
`‖a‖_∞ < r_st` the one-step straightened average of the flat field is defined at every coarse link
and `‖𝒬¹(1, a)‖_∞ ≤ L ‖a‖_∞ + H_st ‖a‖²_∞`. -/
theorem straighteningStep_one_step (j : ℕ) (a : Form ι n (ι → ZMod (L * towerSize L N j)))
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) :
    (∀ l, straighteningStepDefined L (towerSize L N j) 1 a l) ∧
      ‖straighteningStep (n := n) L (towerSize L N j) 1 a‖ ≤
        L * ‖a‖ + straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 := by
  have hb0 : (expField fun l ↦
      ((0 : Form ι n (ι → ZMod (L * towerSize L N j))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := towerSize L N j) 1
  have hdef := (oneStepStraightening_bounds L (N := towerSize L N j)
    (b := (0 : Form ι n (ι → ZMod (L * towerSize L N j))))
    (by rw [norm_zero]; exact straighteningRadius_pos _ L) ha).1
  rw [hb0] at hdef
  exact ⟨hdef, norm_straighteningStep_one_le L ha⟩

/-- **The background averages, uniformly in `k`** (YM3 prop:flat-complex-averaging, proof,
L19055–19075): for `L ≥ 2` (YM3: `L ≥ 3` odd, L457), `c₀ = min {r_st/4, L² log 2/(8 H_st)}`
(L19055–19057) and a bare field `A'` on the level-`(m + k)` torus with `‖A'‖_∞ ≤ c₀`, the
straightened iterates of the flat field from `a'_0 = η A'`, `η = L^{-k}`, are taken on their domain
at every step, and `‖a'_k‖_∞ ≤ 2 θ_k ‖A'‖_∞ = 2 ‖A'‖_∞` (`θ_k = L^k η = 1`). -/
theorem straightenedIterate_one_le (hL : 2 ≤ L) (m k : ℕ)
    {A : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA : ‖A‖ ≤ min (straighteningRadius (Fintype.card ι) L / 4)
      ((L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant (Fintype.card ι) L))) :
    (∀ c, straightenedIterateDefined L N m k 1 (((L : ℝ) ^ k)⁻¹ • A) c) ∧
      ‖straightenedIterate L N m k 1 (((L : ℝ) ^ k)⁻¹ • A)‖ ≤ 2 * ‖A‖ := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hH : 0 < straighteningRemainderConstant (Fintype.card ι) L := by
    unfold straighteningRemainderConstant
    positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hA1 := hA.trans (min_le_left _ _)
  have hA2 := hA.trans (min_le_right _ _)
  have hu₀ : 0 ≤ ‖A‖ := norm_nonneg A
  have hgeo := sum_range_pow_le_of_two_le L hL k
  have hc : 0 + 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L *
      ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 / 2 := by
    have h1 : ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ 2 / L := by
      rw [inv_mul_le_iff₀ hLk]
      linarith
    have h2 : 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L * (2 / L) ≤
        Real.log 2 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hA2
      rw [show 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L * (2 / L) =
        4 * (‖A‖ * (8 * straighteningRemainderConstant (Fintype.card ι) L)) / (8 * L ^ 2) by
          field_simp
          ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.log_pos one_lt_two]
    have h3 : 0 ≤ 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L := by
      positivity
    calc 0 + 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L * ((L : ℝ) ^ k)⁻¹ *
          ∑ j ∈ range k, (L : ℝ) ^ j
        = 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L *
          (((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j) := by ring
      _ ≤ 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L * (2 / L) :=
          mul_le_mul_of_nonneg_left h1 h3
      _ ≤ Real.log 2 / 2 := h2
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨hdef, hbd⟩ := straightenedIterate_one_bound_of_step L m hH.le
    (fun j a ha ↦ straighteningStep_one_step L j a ha) hu₀ (by linarith) k ((L : ℝ) ^ k)⁻¹ ‖A‖ 0
    (((L : ℝ) ^ k)⁻¹ • A) (by positivity) (by rw [inv_mul_cancel₀ hLk.ne']) hu₀
    (by rw [norm_smul, Real.norm_of_nonneg (by positivity)]) (by rw [Real.exp_zero, mul_one])
    (by linarith)
  refine ⟨hdef, hbd.trans ?_⟩
  rw [inv_mul_cancel₀ hLk.ne', one_mul]
  refine (mul_le_mul_of_nonneg_left (?_ : Real.exp _ ≤ 2) hu₀).trans_eq (mul_comm _ _)
  exact (Real.exp_le_exp.2 (show _ ≤ Real.log 2 by linarith)).trans_eq (Real.exp_log two_pos)

end LatticeGauge.LargeField
