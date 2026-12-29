/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingIterates
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundCoordinates
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningIterateCovariance
public import GibbsMeasure.Model.LatticeGauge.LargeField.PlainAverageConstants
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepReality

/-!
# The centered iteration of the plain average and its one-step factorization

YM3/YM3_main.tex @5d883a6, proof of Proposition I-27-78 (L38802–38820): "Use the centered
iteration of I-39-36, I-39-43 and its one-step factorization. […] Induction in the factorization
therefore gives the complex plain average
`𝓜^j(e^{ia₀} U₀)(c) = v_j(c₋) e^{ia_j(c)} W_j(c) v_j(c₊)⁻¹`, `W_j = 𝓜^j U₀`. The centered estimates
give `|a_j(c)| ≤ 2τ` and `|v_j(c_±)^{±1} - 1| ≤ C_v(L) τ`."

The tower recursions of the straightened iterates `a_j` (`straightenedIterate`,
eq:flat-straightened-recursion) and of their accumulated factors `v_j` (`accumulatedFactor`,
L28044–28049, the mean chart's `v_j[A]` of I-39-36), and the one-step tools of the factorization:

* `complexLevelAverage_succ_left`, `straightenedIterate_succ_left`,
  `accumulatedFactor_succ_left`: the three tower recursions with their coarsest step last
  (`𝓜^{j+1} = 𝓜 ∘ 𝓜^j`, `a_{j+1} = 𝒬¹(W_j, a_j)`, `v_{j+1}(y) = v_j(y_c) 𝗏(W_j, a_j)(y)`);
* `complexBlockAverage_gaugeTransform_of_norm_sub_one_le`: one step of "their conjugations
  preserve the strict logarithm domains" — the complex branch is covariant under a complex gauge
  near the identity, on a field near the identity, and the gauged field lies in `𝒪'_c`;
* `straighteningVertex_bounds`: `𝗏(e^{ib}, a)^{±1}` within `e^{κ_st ‖a‖} - 1` of `1`, special;
* `coe_complexBlockAverage_mem_unitary_of_norm_sub_one_le`: **the reality of one step** ("for real
  arguments the complex and real means coincide", L38819–38820): the complex branch of a unitary
  field near the identity is unitary (the `Θ`-equivariance `complexBlockAverage_unitsConjHom`).

The induction in the factorization along the tower is `PlainAverageFrame`
(`complexLevelAverage_frame`), the proposition `PlainAverage`.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

/-! ### The tower recursions with their coarsest step last -/

section SuccLeft

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] (L N : ℕ)

theorem straighteningVertex_heq {a a' : ℕ} (h : a = a')
    {U : LatticeLink (ι → ZMod (L * towerSize L N a)) ι → (Matrix n n ℂ)ˣ}
    {U' : LatticeLink (ι → ZMod (L * towerSize L N a')) ι → (Matrix n n ℂ)ˣ}
    {x : Form ι n (ι → ZMod (L * towerSize L N a))}
    {x' : Form ι n (ι → ZMod (L * towerSize L N a'))} {y : ι → ZMod (towerSize L N a)}
    {y' : ι → ZMod (towerSize L N a')} (hU : HEq U U') (hx : HEq x x') (hy : HEq y y') :
    straighteningVertex L (towerSize L N a) U x y =
      straighteningVertex L (towerSize L N a') U' x' y' := by
  subst h
  rw [eq_of_heq hU, eq_of_heq hx, eq_of_heq hy]

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] in
theorem levelEmbedN_heq {K K' : ℕ} (h : K = K') (i : ℕ) (y : ι → ZMod (towerSize L N i)) :
    HEq (levelEmbedN L N K i y) (levelEmbedN L N K' i y) := by
  subst h
  rfl

/-- **The accumulated factors with their coarsest step outermost**:
`v_{k+1}(y) = v_k(y_c) 𝗏(W_k, a_k)(y)` (YM3 L28044–28049, `v_{j+1} = v_j 𝗏(W_j, a_j)`), `y_c` the
centre of the block of `y`. -/
theorem accumulatedFactor_succ_left (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → (Matrix n n ℂ)ˣ)
    (U' : LatticeLink (ι → ZMod (towerSize L N (m + 1 + k))) ι → (Matrix n n ℂ)ˣ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))))
    (a' : Form ι n (ι → ZMod (towerSize L N (m + 1 + k)))), HEq U U' → HEq a a' →
    ∀ y : ι → ZMod (towerSize L N m),
    accumulatedFactor L N m (k + 1) U a y =
      accumulatedFactor L N (m + 1) k U' a' (torusBlockCenter L (towerSize L N m) y) *
        straighteningVertex L (towerSize L N m) (complexLevelAverage L N (m + 1) k U')
          (straightenedIterate L N (m + 1) k U' a') y
  | 0, U, U', a, a', hU, ha, y => by
    obtain rfl : U = U' := eq_of_heq hU
    obtain rfl : a = a' := eq_of_heq ha
    change straighteningVertex L (towerSize L N m) U a (levelEmbedN L N m m y) * 1 =
      1 * straighteningVertex L (towerSize L N m) U a y
    rw [mul_one, one_mul, levelEmbedN_self]
  | k + 1, U, U', a, a', hU, ha, y => by
    have ih := accumulatedFactor_succ_left m k _ _ _ _
      (heq_complexBlockAverage L N (by omega) hU) (heq_straighteningStep L N (by omega) hU ha) y
    have hv : straighteningVertex L (towerSize L N (m + (k + 1))) U a
        (levelEmbedN L N (m + (k + 1)) m y) =
      straighteningVertex L (towerSize L N (m + 1 + k)) U' a'
        (levelEmbedN L N (m + 1 + k) (m + 1) (torusBlockCenter L (towerSize L N m) y)) := by
      rw [levelEmbedN_succ_torusBlockCenter (by omega)]
      exact straighteningVertex_heq L N (by omega) hU ha (levelEmbedN_heq L N (by omega) m y)
    change straighteningVertex L (towerSize L N (m + (k + 1))) U a
        (levelEmbedN L N (m + (k + 1)) m y) *
      accumulatedFactor L N m (k + 1)
        (complexBlockAverage L (towerSize L N (m + (k + 1))) U)
        (straighteningStep L (towerSize L N (m + (k + 1))) U a) y =
      straighteningVertex L (towerSize L N (m + 1 + k)) U' a'
          (levelEmbedN L N (m + 1 + k) (m + 1) (torusBlockCenter L (towerSize L N m) y)) *
        accumulatedFactor L N (m + 1) k
          (complexBlockAverage L (towerSize L N (m + 1 + k)) U')
          (straighteningStep L (towerSize L N (m + 1 + k)) U' a')
          (torusBlockCenter L (towerSize L N m) y) *
      straighteningVertex L (towerSize L N m)
        (complexLevelAverage L N (m + 1) k
          (complexBlockAverage L (towerSize L N (m + 1 + k)) U'))
        (straightenedIterate L N (m + 1) k
          (complexBlockAverage L (towerSize L N (m + 1 + k)) U')
          (straighteningStep L (towerSize L N (m + 1 + k)) U' a')) y
    rw [ih, hv, mul_assoc]

end SuccLeft

/-! ### The reality of one step near the identity -/

section Reality

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ}

/-- **The complex branch of a unitary field near the identity is unitary** (YM3 L38819–38820:
"for real arguments the complex and real means coincide at each stage"; one step): if every link
of `X` is unitary and `X`, `X⁻¹` are within `δ` of `1` with `(1 + δ)^{2(dL + L)} ≤ 41/40`, then
`𝓜(X)(c)` is unitary. The loops `W_x` are then within `91/360` of `1`
(`norm_complexBlockLoop_sub_one_le_eleven_ninths`), so `‖log W_x‖ ≤ 91/269 < log 2`, and the
`Θ`-equivariance `𝓜(ΘX)(c) = Θ 𝓜(X)(c)` (`complexBlockAverage_unitsConjHom`, YM3-REAL) at the
`Θ`-fixed field `X` makes `𝓜(X)(c)` `Θ`-fixed. -/
theorem coe_complexBlockAverage_mem_unitary_of_norm_sub_one_le {A : Type*} [CStarAlgebra A]
    [Nontrivial A] {N' : ℕ} {X : LatticeLink (ι → ZMod (L * N')) ι → Aˣ} {δ : ℝ}
    (hX : ∀ l, ‖(X l : A) - 1‖ ≤ δ ∧ ‖(↑(X l)⁻¹ : A) - 1‖ ≤ δ)
    (hδ : (1 + δ) ^ (2 * (Fintype.card ι * L + L)) ≤ 41 / 40)
    (hU : ∀ l, (X l : A) ∈ unitary A) (c : LatticeLink (ι → ZMod N') ι) :
    (complexBlockAverage L N' X c : A) ∈ unitary A := by
  -- `Θ` fixes the unitary field
  have hfix (u : Aˣ) (hu : (u : A) ∈ unitary A) : unitsConjHom u = u := by
    have hinv : (↑u⁻¹ : A) = star (u : A) :=
      Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hu)
    refine Units.ext ?_
    rw [coe_unitsConjHom, Ring.inverse_unit, hinv, star_star]
  have hΘ : (fun l ↦ unitsConjHom (X l)) = X := funext fun l ↦ hfix _ (hU l)
  have hq : (1 + δ) ^ (2 * (Fintype.card ι * L) + 2 * L) ≤ 41 / 40 := by
    rwa [← mul_add]
  -- the loops are in the logarithm disc
  have hW : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖complexBlockLoop (Pi.single · 1) L X (torusBlockCenter L N' c.site) c.dir m - 1‖ < 1 ∧
        ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L X (torusBlockCenter L N' c.site) c.dir
          m)‖ < Real.log 2 := by
    intro m hm
    have h := norm_complexBlockLoop_sub_one_le_eleven_ninths (Pi.single · 1) L hX
      (fun Γ hΓ ↦ length_le_of_mem_contourFamily_blockOffsets hm hΓ) hq
      (torusBlockCenter L N' c.site) c.dir
    obtain ⟨W, hWd⟩ : ∃ W, W = complexBlockLoop (Pi.single · 1) L X
        (torusBlockCenter L N' c.site) c.dir m := ⟨_, rfl⟩
    rw [← hWd] at h ⊢
    have hr : ‖W - 1‖ ≤ 91 / 360 := h.trans (by linarith)
    have hr1 : ‖W - 1‖ < 1 := hr.trans_lt (by norm_num)
    refine ⟨hr1, (norm_seriesLog_le (𝕂 := ℂ) hr1).trans_lt ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.log_two_gt_d9, norm_nonneg (W - 1)]
  have key := complexBlockAverage_unitsConjHom X c hW
  rw [hΘ] at key
  obtain ⟨v, hv⟩ : ∃ v, v = complexBlockAverage L N' X c := ⟨_, rfl⟩
  rw [← hv] at key ⊢
  have hval : (v : A) = star (↑v⁻¹ : A) := by
    have h := congrArg Units.val key
    rwa [coe_unitsConjHom, Ring.inverse_unit] at h
  have hs : star (v : A) = ↑v⁻¹ := by rw [hval, star_star]
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [hs]
  · exact v.inv_mul
  · exact v.mul_inv

end Reality

/-! ### One step near the identity -/

section Step

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L]

/-- **The complex branch is covariant under a complex gauge near the identity** (YM3 L38806–38809:
"The accumulated factors `v_i` are sufficiently close to the identity that their conjugations
preserve the strict logarithm domains. On these domains, the series logarithm commutes with
conjugation"; I-3-55 for complex gauges): for a field `X` whose links and their inverses are within
`e^ρ - 1` of `1` and a gauge `v` within `e^s - 1` of `1`, `ρ, 2s ≤ r_*`, the field `X^v` lies in
`𝒪'_c` and `𝓜(X^v)(c) = v(c₋) 𝓜(X)(c) v(c₊)⁻¹` at the block centres; if `X^v` is unitary, so
is `𝓜(X^v)(c)` (`coe_complexBlockAverage_mem_unitary_of_norm_sub_one_le`). -/
theorem complexBlockAverage_gaugeTransform_of_norm_sub_one_le {N' : ℕ} [NeZero N']
    {X : LatticeLink (ι → ZMod (L * N')) ι → (Matrix n n ℂ)ˣ}
    {v : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ} {ρ s : ℝ} (hρ : 0 ≤ ρ)
    (hρr : ρ ≤ averageLogRadius (Fintype.card ι) L) (hs : 0 ≤ s)
    (hs2 : 2 * s ≤ averageLogRadius (Fintype.card ι) L)
    (hX : ∀ l, ‖(X l : Matrix n n ℂ) - 1‖ ≤ Real.exp ρ - 1 ∧
      ‖(↑(X l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp ρ - 1)
    (hv : ∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (c : LatticeLink (ι → ZMod N') ι) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v X ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N' c ∧
    complexBlockAverage L N' (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        v X) c =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (torusBlockCenter L N' y)) (complexBlockAverage L N' X) c ∧
    ((∀ l, ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v X l :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) →
      ((complexBlockAverage L N' (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v X) c : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∈
          unitary (Matrix n n ℂ)) := by
  have hq := exp_pow_le_of_le_averageLogRadius hρr hs2
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp ρ - 1 := ⟨_, rfl⟩
  obtain ⟨δX, hδX⟩ : ∃ δX, δX = Real.exp ρ * (1 + (Real.exp (2 * s) - 1)) - 1 := ⟨_, rfl⟩
  rw [← hδ] at hX
  rw [show Real.exp ρ * (1 + (Real.exp (2 * s) - 1)) = 1 + δX by rw [hδX]; ring] at hq
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith [Real.one_le_exp hρ]
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have he2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [two_mul, Real.exp_add]
  have hδδX : 1 + δ ≤ 1 + δX := by
    have h1 : 1 ≤ Real.exp s * Real.exp s := one_le_mul_of_one_le_of_one_le hes hes
    have h2 : Real.exp ρ ≤ Real.exp ρ * (1 + (Real.exp s * Real.exp s - 1)) := by
      rw [add_sub_cancel]
      exact le_mul_of_one_le_right (Real.exp_pos _).le h1
    rw [hδ, hδX, he2s]
    linarith
  have hδX0 : 0 ≤ δX := by linarith
  have hP1 : 1 ≤ 1 + δX := by linarith
  have hK : 1 ≤ 2 * (Fintype.card ι * L + L) := by
    have : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith
  have hXv (l : LatticeLink (ι → ZMod (L * N')) ι) :
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v X) l :
        Matrix n n ℂ) - 1‖ ≤ δX ∧
      ‖(↑((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v X) l)⁻¹ :
        Matrix n n ℂ) - 1‖ ≤ δX := by
    have hval : 1 + δX = Real.exp s * (1 + δ) * Real.exp s := by rw [hδX, hδ, he2s]; ring
    rw [gaugeTransform_apply, mul_inv_rev, mul_inv_rev, inv_inv]
    simp only [Units.val_mul]
    refine ⟨?_, ?_⟩
    · refine (norm_mul_sub_one_le_mul_one_add (norm_mul_sub_one_le_mul_one_add (hv l.site).1
        (hX l).1) (hv (LatticeLink.target (Pi.single · 1) l)).2).trans (le_of_eq ?_)
      linear_combination (-1 : ℝ) * hval
    · refine (norm_mul_sub_one_le_mul_one_add (hv (LatticeLink.target (Pi.single · 1) l)).1
        (norm_mul_sub_one_le_mul_one_add (hX l).2 (hv l.site).2)).trans (le_of_eq ?_)
      linear_combination (-1 : ℝ) * hval
  have hpow : (1 + δ) ^ (2 * (Fintype.card ι * L)) ≤ 1 + 1 / 10000 := by
    refine le_trans ?_ hq
    calc (1 + δ) ^ (2 * (Fintype.card ι * L)) ≤ (1 + δ) ^ (2 * (Fintype.card ι * L + L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (1 + δX) ^ (2 * (Fintype.card ι * L + L)) :=
          pow_le_pow_left₀ (by linarith) hδδX _
  have hdV (z : ι → ZMod (L * N')) {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
      {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m) (hΓ' : Γ' ∈ contourFamily m) :
      ‖((pathHolonomy (Pi.single · 1) X z Γ * (pathHolonomy (Pi.single · 1) X z Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤
        (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 := by
    refine (norm_coe_pathHolonomy_units_mul_inv_sub_one_le _ _ hX z Γ Γ').trans ?_
    have h1 := length_le_of_mem_contourFamily_blockOffsets hm hΓ
    have h2 := length_le_of_mem_contourFamily_blockOffsets hm hΓ'
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + δ)
      (show Γ.length + Γ'.length ≤ 2 * (Fintype.card ι * L) by omega)
    linarith
  have hnv (y : ι → ZMod (L * N')) :
      ‖(v y : Matrix n n ℂ)‖ * ‖(↑(v y)⁻¹ : Matrix n n ℂ)‖ ≤ Real.exp s * Real.exp s := by
    have h1 : ‖(v y : Matrix n n ℂ)‖ ≤ Real.exp s := by
      have := norm_le_norm_sub_add (v y : Matrix n n ℂ) 1
      rw [norm_one] at this
      linarith [(hv y).1]
    have h2 : ‖(↑(v y)⁻¹ : Matrix n n ℂ)‖ ≤ Real.exp s := by
      have := norm_le_norm_sub_add (↑(v y)⁻¹ : Matrix n n ℂ) 1
      rw [norm_one] at this
      linarith [(hv y).2]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hes2 : Real.exp s * Real.exp s ≤ 1 + 1 / 10000 := by
    refine le_trans ?_ hq
    calc Real.exp s * Real.exp s ≤ 1 + δX := by
          rw [hδX, he2s]
          nlinarith [Real.one_le_exp hρ]
      _ = (1 + δX) ^ 1 := (pow_one _).symm
      _ ≤ (1 + δX) ^ (2 * (Fintype.card ι * L + L)) := pow_le_pow_right₀ hP1 hK
  have hd40 : (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 ≤ 1 / 40 := by linarith
  have hcond (y : ι → ZMod (L * N')) : ‖(v y : Matrix n n ℂ)‖ * ‖(↑(v y)⁻¹ : Matrix n n ℂ)‖ *
      (4 * ((1 + δ) ^ (2 * (Fintype.card ι * L)) - 1)) ≤ 1 / 10 := by
    have h0 : 0 ≤ (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 := by
      linarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + δ) (n := 2 * (Fintype.card ι * L))]
    have h3 := hnv y
    have h4 : 0 ≤ ‖(v y : Matrix n n ℂ)‖ * ‖(↑(v y)⁻¹ : Matrix n n ℂ)‖ := by positivity
    nlinarith
  have hM : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ z ∈ ({torusBlockCenter L N' c.site,
      torusBlockCenter L N' c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N'))} :
        Set (ι → ZMod (L * N'))),
      complexContourMean (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) v X) z m =
        (v z : Matrix n n ℂ) * complexContourMean (Pi.single · 1) X z m *
          (↑(v (z + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N'))))⁻¹ : Matrix n n ℂ) :=
    fun m hm z _ ↦
    complexContourMean_gaugeTransform_units _ v _ z m hd40
      (fun Γ hΓ Γ' hΓ' ↦ hdV z hm hΓ hΓ')
      (fun Γ hΓ Γ' hΓ' ↦ (norm_contourFamily_mul_inv_sub_one_lt L hXv hδX0 hq z hm hΓ hΓ').le)
      (hcond z)
  have hu : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), IsUnit (complexContourMean (Pi.single · 1) X
      (torusBlockCenter L N' c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N'))) m) :=
    fun m _ ↦ isUnit_complexContourMean_of_units _ _ _ m
  refine ⟨mem_complexBlockAverageDomain_of_norm_sub_one_le hXv (by linarith) c, ?_,
    fun hU ↦ coe_complexBlockAverage_mem_unitary_of_norm_sub_one_le hXv (by linarith) hU c⟩
  rw [complexBlockAverage_gaugeTransform v _ c hM hu, gaugeTransform_apply, LatticeLink.target,
    torusBlockCenter_add_single]

/-- **The vertex factor at a base `e^{ib}`** (lem:one-step-straightening, YM3 L18877–18882;
`#n ≤ 3`): for `‖b‖_∞, ‖a‖_∞ < r_st`, `𝗏(e^{ib}, a)(y)` and its inverse are within
`e^{κ_st ‖a‖_∞} - 1` of `1` and `det 𝗏(e^{ib}, a)(y) = 1`. -/
theorem straighteningVertex_bounds (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {b a : Form ι n (ι → ZMod (L * N'))} (hb : ‖b‖ < straighteningRadius (Fintype.card ι) L)
    (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (y : ι → ZMod N') :
    (‖(straighteningVertex L N' (expField fun l ↦ (b l : Matrix n n ℂ)) a y : Matrix n n ℂ) - 1‖ ≤
        Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) - 1 ∧
      ‖(↑(straighteningVertex L N' (expField fun l ↦ (b l : Matrix n n ℂ)) a y)⁻¹ :
        Matrix n n ℂ) - 1‖ ≤ Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) - 1) ∧
    (straighteningVertex L N' (expField fun l ↦ (b l : Matrix n n ℂ)) a y : Matrix n n ℂ).det =
      1 := by
  have hζ := (oneStepStraightening_bounds L hb ha).2.1 y
  have hdet := (det_straighteningVertex_eq_one L hn hb ha y).1
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L * ‖a‖ := by
    have := (straighteningRadius_pos (Fintype.card ι) L).le
    unfold straighteningKappa; positivity
  have hZ := norm_inv_pow_smul_sum_blockOffsets_le hκ fun m hm ↦ (hζ m hm).trans (min_le_right _ _)
  have hn' : ‖Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      straighteningAngle L N' (expField fun l ↦ (b l : Matrix n n ℂ)) a y m)‖ ≤
        straighteningKappa (Fintype.card ι) L * ‖a‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]; exact hZ
  refine ⟨⟨?_, ?_⟩, hdet⟩
  · unfold straighteningVertex
    rw [coe_expUnit]
    exact (norm_exp_sub_one_le _).trans (by linarith [Real.exp_le_exp.2 hn'])
  · unfold straighteningVertex
    rw [coe_expUnit_inv]
    refine (norm_exp_sub_one_le _).trans ?_
    rw [norm_neg]
    linarith [Real.exp_le_exp.2 hn']

end Step

end LatticeGauge.LargeField
