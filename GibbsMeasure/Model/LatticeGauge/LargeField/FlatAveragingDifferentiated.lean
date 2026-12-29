/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingKernels

/-!
# The differentiated kernel of the flat complex averages

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging (iv) (L18839–18849), the first line of
eq:flat-complex-differentiated-kernel, with the proof L19209–19224: for
`K_A(c, b) = ∂𝒬_k(𝐔; A)(c)/∂A(b)` (the kernel of the native `fderiv` of `A ↦ 𝒬_k(𝐔; A)`),
`|K_A(c, b)| ≤ η³ (1 + C_av a' + C₂ ‖A‖_∞)`, and `|K_A(c, b)| ≤ 2 η³`.

* `differentiableAt_straightenedIterate`, `fderiv_straightenedIterate_succ`: where the iterates
  are defined at every link, `a ↦ 𝒬_k(U; a)` is differentiable and its derivative is the ordered
  product `K_A = (𝒬¹)'(W_{k-1}, a_{k-1}) ⋯ (𝒬¹)'(W_0, a_0)` ("the same rule gives", L19210);
* `weightedColNorm_fderiv_straightenedIterate_succ_le`: the column norm of the product;
* `straightenedIterate_gaugeTransform_fderiv_le`: the multiplication of
  eq:straightening-derivative-column along the tower, at the joint induction of
  `straightenedIterate_gaugeTransform_le`;
* `flatDerivativeConstant`: `C₂ = max {48 H_st L, 4/c_av}`, the least value with the two printed
  requirements (L19223, L19227) (defined in `StraighteningConstants`);
* `flatComplexAveraging_differentiatedKernel`: the first line of
  eq:flat-complex-differentiated-kernel (with `min {2, ·}`).

The source is at `d = 3` (`η³`); here `d = #ι ≤ 3` with `η^d`.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

section Generic

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straightened iterates are differentiable** in the form at every point where they are
defined at every link of level `m`. -/
theorem differentiableAt_straightenedIterate (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + k)))),
    (∀ c, straightenedIterateDefined L N m k U a c) →
    DifferentiableAt ℂ (straightenedIterate L N m k U) a
  | 0, _, a, _ => differentiableAt_id (x := a)
  | k + 1, U, a, hdef => by
    have hstep (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
        straighteningStepDefined L (towerSize L N (m + k)) U a l :=
      (hdef ⟨towerIndex L N (m + k) m l.site, l.dir⟩).1 l (mem_determiningLinks_towerIndex m k l)
    have hd : DifferentiableAt ℂ (straighteningStep L (towerSize L N (m + k)) U) a :=
      differentiableAt_pi.2 fun l ↦ (analyticAt_straighteningStep L
        (fun _ : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) ↦ U) id
        (fun _ ↦ analyticAt_const)
        (fun l' ↦ analyticAt_coe_apply (n := n) l' a) (hstep l)).differentiableAt
    have ih := differentiableAt_straightenedIterate m k
      (complexBlockAverage L (towerSize L N (m + k)) U)
      (straighteningStep L (towerSize L N (m + k)) U a) fun c ↦ (hdef c).2
    exact ih.comp a hd

/-- **The chain rule for the straightened iterates** (YM3 L19209–19211): where the iterates are
defined at every link, the derivative at `a` of `a ↦ 𝒬_{k+1}(U; a)` is the derivative of the
remaining `k` steps at `𝒬¹(U, a)` composed with `(𝒬¹)'(U, a)`. -/
theorem fderiv_straightenedIterate_succ (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))))
    (hdef : ∀ c, straightenedIterateDefined L N m (k + 1) U a c) :
    fderiv ℂ (straightenedIterate L N m (k + 1) U) a =
      (fderiv ℂ (straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k)) U))
        (straighteningStep L (towerSize L N (m + k)) U a)).comp
      (fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) a) := by
  have hstep (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
      straighteningStepDefined L (towerSize L N (m + k)) U a l :=
    (hdef ⟨towerIndex L N (m + k) m l.site, l.dir⟩).1 l (mem_determiningLinks_towerIndex m k l)
  have hd : DifferentiableAt ℂ (straighteningStep L (towerSize L N (m + k)) U) a :=
    differentiableAt_pi.2 fun l ↦ (analyticAt_straighteningStep L
      (fun _ : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) ↦ U) id
      (fun _ ↦ analyticAt_const)
      (fun l' ↦ analyticAt_coe_apply (n := n) l' a) (hstep l)).differentiableAt
  have ih := differentiableAt_straightenedIterate m k
    (complexBlockAverage L (towerSize L N (m + k)) U)
    (straighteningStep L (towerSize L N (m + k)) U a) fun c ↦ (hdef c).2
  exact fderiv_comp a ih hd

omit [Nonempty n] in
/-- At `k = 0` the derivative is the identity, with column norm at most `1`. -/
theorem weightedColNorm_fderiv_straightenedIterate_zero_le (m : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + 0))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + 0)))) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straightenedIterate L N m 0 U) a).restrictScalars ℝ)) : ℝ) ≤ 1 := by
  have h : fderiv ℂ (straightenedIterate L N m 0 U) a =
      ContinuousLinearMap.id ℂ (Form ι n (ι → ZMod (towerSize L N (m + 0)))) :=
    (hasFDerivAt_id (𝕜 := ℂ) a).fderiv
  rw [h]
  exact Matrix.weightedColNorm_one_id_le

/-- **The column norm of the differentiated product** at `k + 1` is at most the product of the
column norms of the remaining `k` steps (at `𝒬¹(U, a)`) and of `(𝒬¹)'(U, a)`. -/
theorem weightedColNorm_fderiv_straightenedIterate_succ_le (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))))
    (hdef : ∀ c, straightenedIterateDefined L N m (k + 1) U a c) :
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straightenedIterate L N m (k + 1) U) a).restrictScalars ℝ)) : ℝ) ≤
      Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straightenedIterate L N m k
          (complexBlockAverage L (towerSize L N (m + k)) U))
            (straighteningStep L (towerSize L N (m + k)) U a)).restrictScalars ℝ)) *
      Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) a).restrictScalars ℝ)) := by
  rw [fderiv_straightenedIterate_succ m k U a hdef]
  have h := NNReal.coe_le_coe.2 (Matrix.weightedColNorm_one_comp_le
    ((fderiv ℂ (straightenedIterate L N m k
      (complexBlockAverage L (towerSize L N (m + k)) U))
        (straighteningStep L (towerSize L N (m + k)) U a)).restrictScalars ℝ)
    ((fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) a).restrictScalars ℝ))
  rw [NNReal.coe_mul] at h
  exact h

end Generic

section Tower

variable (L : ℕ) [NeZero L]

/-- **The differentiated kernel along the tower** (YM3 L19209–19219: "`K_A = η (𝒬¹)'(W_{k-1},
a_{k-1}) ⋯ (𝒬¹)'(W_0, a_0)`. By eq:straightening-derivative-column …", in the form "`k`
remaining steps from scale `θ`"; `#n ≤ 3`, `L ≥ 2`): at the joint induction of
`straightenedIterate_gaugeTransform_le` (the same data), with `8 u₀ < 3 r_st`, the column norm of
the kernel of the derivative `d_a 𝒬_k((e^{ia'})^v; a)` is at most `ρ^k exp (G₂ θ ∑_{j<k} L^j)`,
`ρ = L^{1-d}`, `G₂ = (K_st (16 κ_st + 8) v₀ + 2d H_st · 2u₀) / ρ` (each factor is at most
`L^{1-d} + K_st β_n + 2d H_st ‖a_n‖_∞`, eq:straightening-derivative-column). -/
theorem straightenedIterate_gaugeTransform_fderiv_le (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (N : ℕ) [NeZero N] (m : ℕ) {r H K κ : ℝ} (hrd : r = straighteningRadius (Fintype.card ι) L)
    (hHd : H = straighteningRemainderConstant (Fintype.card ι) L)
    (hKd : K = straighteningKernelConstant (Fintype.card ι) L)
    (hκd : κ = straighteningKappa (Fintype.card ι) L) {v₀ u₀ : ℝ} (hv₀ : 2 * v₀ < r)
    (hβ : (16 * κ + 8) * v₀ < r)
    (hu₀ : 2 * u₀ < r) {G : ℝ} (hGd : G = 2 * H * u₀ / L + K * ((16 * κ + 8) * v₀) / L)
    {ρ G₂ : ℝ} (hρ : ρ = (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) (ha₀ : 8 * u₀ < 3 * r)
    (hG₂ : G₂ = (K * ((16 * κ + 8) * v₀) + 2 * (Fintype.card ι : ℝ) * H * (2 * u₀)) / ρ) :
    ∀ (k : ℕ) (θ u' c' s u c : ℝ) (a' a : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (v : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ),
    0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u' → ‖a'‖ ≤ θ * u' → u' ≤ v₀ * Real.exp c' →
    c' + 2 * H * v₀ / L * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    0 ≤ s → s ≤ 2 * κ * v₀ * θ →
    (∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1) →
    (∀ y, (v y : Matrix n n ℂ).det = 1) →
    2 * (s + κ * (2 * v₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r →
    0 ≤ u → ‖a‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + G * θ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 →
    (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (straightenedIterate L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ)))) a
          ).restrictScalars ℝ)) : ℝ) ≤
      ρ ^ k * Real.exp (G₂ * θ * ∑ j ∈ range k, (L : ℝ) ^ j)
  | 0, _, _, _, _, _, _, _, a, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    simp only [pow_zero, range_zero, sum_empty, mul_zero, Real.exp_zero, one_mul]
    exact weightedColNorm_fderiv_straightenedIterate_zero_le m _ a
  | k + 1, θ, u', c', s, u, c, a', a, v, hθ, hθk, hu'0, ha', hu', hc', hs, hsθ, hv, hdet, hbud,
      hu0, ha, hu, hc => by
    have hdef := (straightenedIterate_gaugeTransform_le L hn hL N m hrd hHd hKd hκd hv₀ hβ hu₀ hGd
      (k + 1) θ u' c' s u c a' a v hθ hθk hu'0 ha' hu' hc' hs hsθ hv hdet hbud hu0 ha hu hc).1
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hH : 0 ≤ H := by rw [hHd]; unfold straighteningRemainderConstant; positivity
    have hK : 0 ≤ K := by rw [hKd]; unfold straighteningKernelConstant; positivity
    have hκ : 0 ≤ κ := by
      rw [hκd]; unfold straighteningKappa
      exact inv_nonneg.2 (straighteningRadius_pos (Fintype.card ι) L).le
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hsumk : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    have hv₀0 : 0 ≤ v₀ := by
      by_contra h
      have : v₀ * Real.exp c' < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos c')
      linarith
    have hu₀0 : 0 ≤ u₀ := by
      by_contra h
      have : u₀ * Real.exp c < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos c)
      linarith
    have hG0 : 0 ≤ G := by rw [hGd]; positivity
    have hexpc' : Real.exp c' ≤ 2 := by
      have hterm : 0 ≤ 2 * H * v₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
      have := Real.exp_le_exp.2 (show c' ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hexpc : Real.exp c ≤ 2 := by
      have hterm : 0 ≤ G * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
      have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hu'2 : u' ≤ 2 * v₀ := hu'.trans (by
      have := mul_le_mul_of_nonneg_left hexpc' hv₀0
      linarith only [this])
    have hu2 : u ≤ 2 * u₀ := hu.trans (by
      have := mul_le_mul_of_nonneg_left hexpc hu₀0
      linarith only [this])
    -- the background step
    have hst := gaugeTransform_expField_step L hn (N' := towerSize L N (m + k)) hv₀0
      (by rw [← hκd, ← hrd]; exact hβ) hθ hθ1 ha' hu'2 hs (by rw [← hκd]; exact hsθ) hv hdet
    have hM := hst.2.1
    have hbg1 := hst.2.2.1
    have hv₁ := hst.2.2.2.1
    have hdet₁ := hst.2.2.2.2.1
    refine hst.2.2.2.2.2.elim fun B hBB ↦ ?_
    have hXB := hBB.1
    have hB := hBB.2
    rw [← hHd] at hbg1
    rw [← hκd] at hv₁ hB
    -- the iterate step at the base `e^{iB}`
    have hna : ‖a‖ ≤ θ * (2 * u₀) := ha.trans (mul_le_mul_of_nonneg_left hu2 hθ)
    have hna1 : θ * (2 * u₀) ≤ 2 * u₀ := mul_le_of_le_one_left (by positivity) hθ1
    have hlt : ‖a‖ < r := by linarith only [hna, hna1, hu₀]
    have hlt3 : ‖a‖ < 3 * r / 4 := by linarith only [hna, hna1, ha₀]
    have hBr : ‖B‖ < r := by
      have : (16 * κ + 8) * v₀ * θ ≤ (16 * κ + 8) * v₀ :=
        mul_le_of_le_one_right (by positivity) hθ1
      linarith only [hB, this, hβ]
    have hstep0 := norm_straighteningStep_le_of_lt L (N := towerSize L N (m + k)) (hrd ▸ hBr)
      (hrd ▸ hlt)
    rw [← hKd, ← hHd] at hstep0
    have hstep1 : ‖straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a‖ ≤
        (L + K * ‖B‖) * ‖a‖ + H * ‖a‖ ^ 2 := by
      rw [hXB]; exact hstep0
    have hx : H / L * θ * u ≤ 2 * H * u₀ / L * θ := by
      have : H / L * θ * u ≤ H / L * θ * (2 * u₀) :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      calc H / L * θ * u ≤ H / L * θ * (2 * u₀) := this
        _ = 2 * H * u₀ / L * θ := by ring
    have hxK : K * ‖B‖ / L ≤ K * ((16 * κ + 8) * v₀) / L * θ := by
      have := mul_le_mul_of_nonneg_left hB hK
      calc K * ‖B‖ / L ≤ K * ((16 * κ + 8) * v₀ * θ) / L :=
            div_le_div_of_nonneg_right this (by positivity)
        _ = K * ((16 * κ + 8) * v₀) / L * θ := by ring
    have hstep' : ‖straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a‖ ≤
        (L * θ) * (u * Real.exp (G * θ)) := by
      refine hstep1.trans ?_
      have h1 : (L + K * ‖B‖) * ‖a‖ + H * ‖a‖ ^ 2 ≤
          (L + K * ‖B‖) * (θ * u) + H * (θ * u) ^ 2 := by
        have h2 : ‖a‖ ^ 2 ≤ (θ * u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
        have h3 : 0 ≤ L + K * ‖B‖ := by positivity
        exact add_le_add (mul_le_mul_of_nonneg_left ha h3) (mul_le_mul_of_nonneg_left h2 hH)
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (K * ‖B‖ / L + H / L * θ * u)).trans
        (Real.exp_le_exp.2 (show K * ‖B‖ / L + H / L * θ * u ≤ G * θ by
          have : G * θ = K * ((16 * κ + 8) * v₀) / L * θ + 2 * H * u₀ / L * θ := by
            rw [hGd]; ring
          rw [this]; linarith))
      have hLθu : 0 ≤ L * θ * u := by positivity
      have heq : (L + K * ‖B‖) * (θ * u) + H * (θ * u) ^ 2 =
          (L * θ * u) * (K * ‖B‖ / L + H / L * θ * u + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u) * (K * ‖B‖ / L + H / L * θ * u + 1)
          ≤ (L * θ * u) * Real.exp (G * θ) := mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u * Real.exp (G * θ)) := by ring
    -- the next background form and gauge
    have hx' : H / L * θ * u' ≤ 2 * H * v₀ / L * θ := by
      have : H / L * θ * u' ≤ H / L * θ * (2 * v₀) :=
        mul_le_mul_of_nonneg_left hu'2 (by positivity)
      calc H / L * θ * u' ≤ H / L * θ * (2 * v₀) := this
        _ = 2 * H * v₀ / L * θ := by ring
    have hbg' : ‖straighteningStep (n := n) L (towerSize L N (m + k)) 1 a'‖ ≤
        (L * θ) * (u' * Real.exp (2 * H * v₀ / L * θ)) := by
      refine hbg1.trans ?_
      have h1 : L * ‖a'‖ + H * ‖a'‖ ^ 2 ≤ L * (θ * u') + H * (θ * u') ^ 2 := by
        have h2 : ‖a'‖ ^ 2 ≤ (θ * u') ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha' 2
        exact add_le_add (mul_le_mul_of_nonneg_left ha' (by positivity))
          (mul_le_mul_of_nonneg_left h2 hH)
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (H / L * θ * u')).trans (Real.exp_le_exp.2 hx')
      have hLθu : 0 ≤ L * θ * u' := by positivity
      have heq : (L : ℝ) * (θ * u') + H * (θ * u') ^ 2 = (L * θ * u') * (H / L * θ * u' + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u') * (H / L * θ * u' + 1)
          ≤ (L * θ * u') * Real.exp (2 * H * v₀ / L * θ) := mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u' * Real.exp (2 * H * v₀ / L * θ)) := by ring
    have hθu' : θ * u' ≤ θ * (2 * v₀) := mul_le_mul_of_nonneg_left hu'2 hθ
    have hκa : κ * ‖a'‖ ≤ κ * (2 * v₀) * θ := by
      have := mul_le_mul_of_nonneg_left (ha'.trans hθu') hκ
      linarith only [this]
    have hc'' : c' + 2 * H * v₀ / L * θ + 2 * H * v₀ / L * (L * θ) *
        ∑ j ∈ range k, (L : ℝ) ^ j = c' + 2 * H * v₀ / L * θ * ∑ j ∈ range (k + 1),
          (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hcG : c + G * θ + G * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
        c + G * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]; ring
    have hbud' : 2 * (s + κ * ‖a'‖ + κ * (2 * v₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j) ≤ r := by
      have h1 : s + κ * (2 * v₀) * θ + κ * (2 * v₀) * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j =
          s + κ * (2 * v₀) * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
        rw [hsplit]; ring
      linarith only [hbud, h1, hκa]
    have hsθ' : s + κ * ‖a'‖ ≤ 2 * κ * v₀ * (L * θ) := by
      have h1 : 2 * κ * v₀ * θ * 2 ≤ 2 * κ * v₀ * θ * L :=
        mul_le_mul_of_nonneg_left hL2 (by positivity)
      linarith only [hsθ, hκa, h1]
    -- the factor `(𝒬¹)'(e^{iB}, a)`
    have hcol0 := weightedColNorm_fderiv_straighteningStep_le L (N := towerSize L N (m + k))
      (hrd ▸ hBr) (by rw [← hrd]; exact hlt3)
    rw [← hKd, ← hHd, ← hρ] at hcol0
    have hfac : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straighteningStep L (towerSize L N (m + k))
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
            (expField fun l ↦ (a' l : Matrix n n ℂ)))) a).restrictScalars ℝ)) : ℝ) ≤
        ρ + 1 * (K * ‖B‖ + 2 * (Fintype.card ι : ℝ) * H * ‖a‖) := by
      have hcol1 : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
          ((fderiv ℂ (straighteningStep L (towerSize L N (m + k))
            (expField fun l ↦ (B l : Matrix n n ℂ))) a).restrictScalars ℝ)) : ℝ) ≤
          ρ + K * ‖B‖ + 2 * (Fintype.card ι : ℝ) * H * ‖a‖ := hcol0
      rw [hXB]
      linarith only [hcol1]
    have hbβ : K * ‖B‖ + 2 * (Fintype.card ι : ℝ) * H * ‖a‖ ≤
        (K * ((16 * κ + 8) * v₀) + 2 * (Fintype.card ι : ℝ) * H * (2 * u₀)) * θ := by
      have h1 := mul_le_mul_of_nonneg_left hB hK
      have h2 := mul_le_mul_of_nonneg_left hna (by positivity : (0 : ℝ) ≤
        2 * (Fintype.card ι : ℝ) * H)
      linarith only [h1, h2, show (K * ((16 * κ + 8) * v₀) + 2 * (Fintype.card ι : ℝ) * H *
        (2 * u₀)) * θ = K * ((16 * κ + 8) * v₀ * θ) + 2 * (Fintype.card ι : ℝ) * H *
          (θ * (2 * u₀)) by ring]
    -- the remaining `k` steps
    have ih := straightenedIterate_gaugeTransform_fderiv_le hn hL N m hrd hHd hKd hκd hv₀ hβ hu₀
      hGd hρ ha₀ hG₂ k (L * θ) (u' * Real.exp (2 * H * v₀ / L * θ)) (c' + 2 * H * v₀ / L * θ)
      (s + κ * ‖a'‖) (u * Real.exp (G * θ)) (c + G * θ)
      (straighteningStep L (towerSize L N (m + k)) 1 a')
      (straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ))) a)
      (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 a' y) (by positivity)
      (by calc (L : ℝ) * θ * L ^ k = θ * L ^ (k + 1) := by ring
            _ ≤ 1 := hθk) (by positivity) hbg'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu' (Real.exp_pos _).le)
      (by rw [hc'']; exact hc') (by positivity) hsθ' hv₁ hdet₁ hbud' (by positivity) hstep'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hcG]; exact hc)
    have ih' : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((fderiv ℂ (straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k))
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
            (expField fun l ↦ (a' l : Matrix n n ℂ)))))
          (straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a' l : Matrix n n ℂ)))
              a)).restrictScalars ℝ)) : ℝ) ≤
        ρ ^ k * Real.exp (G₂ * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j) := by
      rw [hM]; exact ih
    have hsucc := weightedColNorm_fderiv_straightenedIterate_succ_le m k
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a' l : Matrix n n ℂ))) a hdef
    have hP := mul_le_pow_succ_mul_exp k hρ0 zero_le_one hbβ ih' (by positivity) hfac
    have hGe : G₂ * (L * θ) * ∑ j ∈ range k, (L : ℝ) ^ j + 1 * ((K * ((16 * κ + 8) * v₀) +
        2 * (Fintype.card ι : ℝ) * H * (2 * u₀)) * θ) / ρ =
        G₂ * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit, hG₂]; field_simp; ring
    rw [hGe] at hP
    exact hsucc.trans hP

end Tower

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n] in
/-- **The `A`-exponent of the differentiated kernel** (L19215–19221), as real arithmetic: for
`η ∑_{j<k} L^j ≤ 2/L`, `M ≤ L²`, `d ≤ 3`, `x · 96 H_st L ≤ log 2` and `48 H_st L ≤ C`, the
exponent `s = 2d H_st (2x) M η ∑_{j<k} L^j` has `0 ≤ s ≤ log 2 / 4` and `2 s ≤ C x`. -/
theorem flatDerivative_exponent_le {Lr H d x M η S C : ℝ} (hL : 2 ≤ Lr) (hH : 0 ≤ H)
    (hd0 : 0 ≤ d) (hd : d ≤ 3) (hx : 0 ≤ x) (hM0 : 0 ≤ M) (hM : M ≤ Lr ^ 2) (hη : 0 ≤ η)
    (hS : 0 ≤ S) (hηS : η * S ≤ 2 / Lr) (hfact : x * (96 * H * Lr) ≤ Real.log 2)
    (hC : 48 * H * Lr ≤ C) :
    0 ≤ 2 * d * H * (2 * x) * M * η * S ∧ 2 * d * H * (2 * x) * M * η * S ≤ Real.log 2 / 4 ∧
      2 * (2 * d * H * (2 * x) * M * η * S) ≤ C * x := by
  have hL0 : 0 < Lr := by linarith
  have hA : 0 ≤ 2 * d * H * (2 * x) := by positivity
  have h2 : 2 * d * H * (2 * x) * M * (η * S) ≤ 2 * d * H * (2 * x) * M * (2 / Lr) :=
    mul_le_mul_of_nonneg_left hηS (by positivity)
  have h3 : M * (2 / Lr) ≤ 2 * Lr := by
    rw [mul_div_assoc', div_le_iff₀ hL0]; nlinarith
  have h4 : 2 * d * H * (2 * x) * M * (2 / Lr) ≤ 2 * d * H * (2 * x) * (2 * Lr) := by
    have := mul_le_mul_of_nonneg_left h3 hA
    linarith only [this, show 2 * d * H * (2 * x) * M * (2 / Lr) =
      2 * d * H * (2 * x) * (M * (2 / Lr)) by ring]
  have h5 : 2 * d * H * (2 * x) * (2 * Lr) ≤ 24 * (H * x * Lr) := by
    have : 0 ≤ H * x * Lr := by positivity
    nlinarith
  have heq : 2 * d * H * (2 * x) * M * η * S = 2 * d * H * (2 * x) * M * (η * S) := by ring
  refine ⟨by positivity, ?_, ?_⟩
  · have : 24 * (H * x * Lr) ≤ Real.log 2 / 4 := by nlinarith
    linarith
  · have : 48 * (H * x * Lr) ≤ C * x := by nlinarith
    linarith

section Flat

variable (L : ℕ) [NeZero L]

/-- **prop:flat-complex-averaging (iv), first line of eq:flat-complex-differentiated-kernel**
(YM3 L18839–18845, proof L19209–19224; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for bare fields `A', A`
on the level-`(m + k)` torus with `a' = ‖A'‖_∞, ‖A‖_∞ < c_av`, `η = L^{-k}` and `𝐔 = e^{iηA'}`,
the kernel `K_A(c, b) = ∂𝒬_k(𝐔; A)(c)/∂A(b)` (counting measure, operator-norm entries) of the
native derivative of `A ↦ 𝒬_k(𝐔; A)` (`a_0 = η A`) has
`|K_A(c, b)| ≤ η^d min {2, 1 + C_av a' + C₂ ‖A‖_∞}` (the printed
`η³ (1 + C_av a' + C₂ ‖A‖_∞)` and `|K_A| ≤ 2 η³` at `d = 3`), `C_av = flatAveragingKernelConstant`,
`C₂ = flatDerivativeConstant`. -/
theorem flatComplexAveraging_differentiatedKernel (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L) (N : ℕ) [NeZero N] (m k : ℕ)
    {A' A : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hA : ‖A‖ < flatAveragingRadius (Fintype.card ι) L)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • X)) A).restrictScalars ℝ) c b‖ ≤
      (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι *
        min 2 (1 + flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ +
          flatDerivativeConstant (Fintype.card ι) L * ‖A‖) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hη0 : 0 ≤ ((L : ℝ) ^ k)⁻¹ := by positivity
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hH : 0 < straighteningRemainderConstant (Fintype.card ι) L := by
    unfold straighteningRemainderConstant; positivity
  have hK : 0 ≤ straighteningKernelConstant (Fintype.card ι) L := by
    unfold straighteningKernelConstant; positivity
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa; exact inv_nonneg.2 hr0.le
  have hD8 : 8 ≤ flatBaseConstant (Fintype.card ι) L := by unfold flatBaseConstant; linarith
  obtain ⟨f1, f3, f4, -⟩ := flatAveragingRadius_facts (L := L) hA'
  obtain ⟨g1, -, -, g5⟩ := flatAveragingRadius_facts (L := L) hA
  have ha₀ : 8 * ‖A‖ < 3 * straighteningRadius (Fintype.card ι) L := by
    have := mul_le_mul_of_nonneg_left hD8 (norm_nonneg A)
    nlinarith [norm_nonneg A]
  have hS0 : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
  have hηS : ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j ≤ 2 / L := by
    calc ((L : ℝ) ^ k)⁻¹ * ∑ j ∈ range k, (L : ℝ) ^ j
        ≤ ((L : ℝ) ^ k)⁻¹ * (2 / L * (L : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_of_two_le L hL k) hη0
      _ = 2 / L := by field_simp
  have f1' := f1
  have f4' := f4
  have g1' := g1
  unfold flatBaseConstant at f1' f4' g1'
  obtain ⟨hv₀, hβ, hu₀, hc', hbud, hcG⟩ := flatAveraging_budgets (Lr := (L : ℝ))
    (by exact_mod_cast hL) hr0 hH hK hκ (norm_nonneg A') (norm_nonneg A) hηS f1' g1' f3 f4' g5 rfl
  have hsm (X : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
      ‖((L : ℝ) ^ k)⁻¹ • X‖ ≤ ((L : ℝ) ^ k)⁻¹ * ‖X‖ := by
    rw [norm_smul, Real.norm_of_nonneg hη0]
  have hθk : ((L : ℝ) ^ k)⁻¹ * L ^ k ≤ 1 := by rw [inv_mul_cancel₀ hLk.ne']
  have hcol := straightenedIterate_gaugeTransform_fderiv_le L hn hL N m rfl rfl rfl rfl hv₀ hβ hu₀
    rfl (ρ := (L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) rfl ha₀ rfl k ((L : ℝ) ^ k)⁻¹ ‖A'‖ 0 0
    ‖A‖ 0 (((L : ℝ) ^ k)⁻¹ • A') (((L : ℝ) ^ k)⁻¹ • A) 1 (by positivity) hθk (norm_nonneg _)
    (hsm A') (by rw [Real.exp_zero, mul_one]) hc' le_rfl (by positivity) (fun y ↦ by simp)
    (fun y ↦ by simp) hbud (norm_nonneg _) (hsm A) (by rw [Real.exp_zero, mul_one]) hcG
  rw [gaugeTransform_one] at hcol
  -- `K_A = η (𝒬¹)' ⋯ (𝒬¹)'`
  have hdef := (flatComplexAveraging_iterates L hn hL N m k k le_rfl hA' hA).1
  have hdiff := differentiableAt_straightenedIterate m k _ _ hdef
  have hF := hdiff.hasFDerivAt.comp A
    ((hasFDerivAt_id (𝕜 := ℂ) A).fun_const_smul ((L : ℝ) ^ k)⁻¹)
  have hfd : fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ k)⁻¹ • X)) A = ((L : ℝ) ^ k)⁻¹ • fderiv ℂ (straightenedIterate L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)))
            (((L : ℝ) ^ k)⁻¹ • A) := by
    refine hF.fderiv.trans ?_
    rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  rw [hfd]
  refine (norm_measuredKernelOfCLM_smul_apply_le hη0 _ c b).trans ?_
  refine (mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_weightedColNorm_one _ c b) hη0).trans ?_
  refine (mul_le_mul_of_nonneg_left hcol hη0).trans ?_
  have hηρ : ((L : ℝ) ^ k)⁻¹ * ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹) ^ k =
      (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι := by
    have hpow : ((L : ℝ) ^ Fintype.card ι) ^ k = ((L : ℝ) ^ k) ^ Fintype.card ι := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [mul_pow, inv_pow, inv_pow, hpow, ← mul_assoc, inv_mul_cancel₀ hLk.ne', one_mul]
  rw [← mul_assoc, hηρ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- the exponent
  have hρd : ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹)⁻¹ ≤ (L : ℝ) ^ 2 := by
    rw [mul_inv, inv_inv, inv_mul_le_iff₀ hL0]
    calc (L : ℝ) ^ Fintype.card ι ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 hd
      _ = L * L ^ 2 := by ring
  have hCav : 4 * straighteningKernelConstant (Fintype.card ι) L *
      flatBaseConstant (Fintype.card ι) L * L ≤ flatAveragingKernelConstant (Fintype.card ι) L :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC₂ : 48 * straighteningRemainderConstant (Fintype.card ι) L * L ≤
      flatDerivativeConstant (Fintype.card ι) L := le_max_left _ _
  obtain ⟨e0, e1, e2⟩ := flatKernel_exponent_le
    (M := ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹)⁻¹) hL2 hK hκ rfl (norm_nonneg A')
    (by positivity) hρd hη0 hS0 hηS f4 hCav
  obtain ⟨g0, g1'', g2⟩ := flatDerivative_exponent_le
    (M := ((L : ℝ) * ((L : ℝ) ^ Fintype.card ι)⁻¹)⁻¹) hL2 hH.le (Nat.cast_nonneg _)
    (by exact_mod_cast hd) (norm_nonneg A) (by positivity) hρd hη0 hS0 hηS g5 hC₂
  have hlog0 := Real.log_pos one_lt_two
  have hE := exp_le_min_two_one_add (X := flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖ +
    flatDerivativeConstant (Fintype.card ι) L * ‖A‖) (add_nonneg e0 g0)
    (by linarith only [e1, g1'', hlog0]) (by linarith only [e2, g2])
  refine le_trans (le_of_eq ?_) (hE.trans_eq (by rw [add_assoc]))
  congr 1
  ring

end Flat

end LatticeGauge.LargeField
