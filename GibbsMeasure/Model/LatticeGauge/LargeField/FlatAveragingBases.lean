/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveraging
public import GibbsMeasure.Model.LatticeGauge.LargeField.ComplexTowerDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningFactorization
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexGauge

/-!
# The complex bases of prop:flat-complex-averaging

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging (i) (L18806–18812) and its proof
(L19076–19115): the complex averages `W_n = 𝓜^n 𝐔` of `𝐔 = e^{iηA'}` are the candidates
`X_n(b) = v_n(b₋) e^{ia'_n(b)} v_n(b₊)⁻¹`, where `a'_n` are the background averages
(`straightenedIterate` at the identity, `FlatAveraging`), `s_n = 𝗏(1, a'_n)` and
`v_0 = 1`, `v_{n+1} = v_n s_n` on the next coarser sites (`straighteningGauge`):

* `straighteningGauge`: the accumulated vertex gauge `v_n` (data);
* `complexBlockAverage_gaugeTransform_expField`: the one-step identity
  `𝓜((e^{ia'})^v) = (e^{i𝒬¹(1, a')})^{v'}`, `v'(y) = v(y_c) 𝗏(1, a')(y)` (`y_c` the centre of the
  block of `y`): the source's "straightening identity and gauge covariance" (L19100–19108),
  from eq:straightening-factorization at the identity and the covariance of the complex branch
  under the near-identity gauge `v` (`complexBlockAverage_gaugeTransform`), with the domain of
  `𝓜` at `(e^{ia'})^v`;
* `straighteningVertex_one_bounds`: `s = 𝗏(1, a')` is special and within `e^{κ_st ‖a'‖} - 1` of `1`;
* `complexLevelAverage_gaugeTransform_expField`: the induction over the tower ("`k` remaining
  steps from scale `θ`"): `𝓜^k ((e^{ia'})^v) = (e^{ia'_k})^{v_k}` on its domain, with the bounds
  of the accumulated gauge;
* `exists_form_expField_eq_of_det_eq_one`: `B = i⁻¹ log X` for a special field within `e^E - 1`
  of `1`, `‖B‖ ≤ 4E` (L19086–19090);
* `flatBaseConstant`, `flatBackgroundRadius`, `flatSharpRadius`, `flatAveragingRadius`: the
  printed `D`, `c₀`, `c_♯`, `c_av` (L19055–19060, eq:flat-averaging-radius), `c_av > 0`
  (defined in `StraighteningConstants`, read by the construction data);
* `flatComplexAveraging_bases`: prop:flat-complex-averaging (i) at the printed `D = 4(8κ_st + 2)`
  and `c_♯ = min {c₀, r_st/(16D)}`: `W_j` is defined, `W_j = e^{iB_j}`, `B_j = i⁻¹ log W_j`
  `𝔤ᶜ`-valued, `‖B_j‖_∞ ≤ D L^j η ‖A'‖_∞`.

Elsewhere: the holomorphy of `W_j` and `B_j` in `A'` (`FlatAveragingAnalytic`,
`flatComplexAveraging_bases_analyticOnNhd`), the second perturbation (ii) at the bases `W_j`
(`FlatAveragingIterates`), (iii) and (iv) (`FlatAveragingKernels`, `FlatAveragingDifferentiated`,
`FlatAveragingDifferences`). NOT proved (owed, lgt Divergences YM3-STEP-PROGRAMME
[FLAT-AVERAGING]): the third line of eq:flat-complex-linear-kernels, the support of the kernel in
`Y^{(0)}` and eq:flat-complex-scalar-transport.

The source proves the identity for real `A'` and continues it holomorphically; here it is proved
at every complex `A'` directly, the gauge `v` being close to `1`.
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section Gauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] (L N : ℕ)

/-- **The accumulated vertex gauge** (YM3 L19077–19079): `s_n = 𝗏(1, a'_n)`, `v_0 = v`,
`v_{n+1}(y) = v_n(y_c) s_n(y)` on the sites `y` of the next coarser level (`y_c` the centre of the
block of `y`), along the background averages `a'_{n+1} = 𝒬¹(1, a'_n)` from level `m + k` to level
`m`, finest step first (the recursion of `straightenedIterate`). The source's `v_n` is
`straighteningGauge L N m n (η A') 1`. The optional background, after the site argument,
defaults to `1`; at an arbitrary background it follows the plain averages of that field. -/
noncomputable def straighteningGauge (m k : ℕ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + k))))
    (v : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod (towerSize L N m))
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ := 1) :
    (Matrix n n ℂ)ˣ :=
  match k, a, v, U with
  | 0, _, v, _ => v y
  | k + 1, a, v, U => straighteningGauge m k
      (straighteningStep L (towerSize L N (m + k)) U a)
      (fun z ↦ v (torusBlockCenter L (towerSize L N (m + k)) z) *
        straighteningVertex L (towerSize L N (m + k)) U a z) y
      (complexBlockAverage L (towerSize L N (m + k)) U)

/-- The optional background retains the original flat recurrence at its default. -/
theorem straighteningGauge_succ_one (m k : ℕ)
    (a : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))))
    (v : (ι → ZMod (towerSize L N (m + (k + 1)))) → (Matrix n n ℂ)ˣ)
    (y : ι → ZMod (towerSize L N m)) :
    straighteningGauge L N m (k + 1) a v y =
      straighteningGauge L N m k
        (straighteningStep L (towerSize L N (m + k)) 1 a)
        (fun z ↦ v (torusBlockCenter L (towerSize L N (m + k)) z) *
          straighteningVertex L (towerSize L N (m + k)) 1 a z) y := by
  change straighteningGauge (n := n) L N m k _ _ y
    (complexBlockAverage (A := Matrix n n ℂ) L (towerSize L N (m + k)) 1) = _
  rw [complexBlockAverage_one_eq]
  rfl

/-- **Witness: the accumulated vertex gauge of `a = 0` from `v = 1` is `1`.** -/
theorem straighteningGauge_zero_one (m : ℕ) : ∀ k : ℕ,
    straighteningGauge (n := n) L N m k 0
      (1 : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ) = 1
  | 0 => rfl
  | k + 1 => by
    simp only [straighteningGauge_succ_one]
    change straighteningGauge L N m k (straighteningStep L (towerSize L N (m + k))
        (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) 0)
      (fun y ↦ (1 : (ι → ZMod (L * towerSize L N (m + k))) → (Matrix n n ℂ)ˣ)
          (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 0 y) = 1
    simp only [straighteningStep_one_zero, straighteningVertex_one_zero, Pi.one_apply, mul_one]
    exact straighteningGauge_zero_one m k

end Gauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  (L : ℕ) [NeZero L]

/-- **The one-step identity of the complex bases** (YM3 L19098–19108, "the straightening identity
and unitary gauge covariance give `𝓜((e^{ia'_n})^{v_n}) = (e^{ia'_{n+1}})^{v_n s_n}`"; `#n ≤ 3`):
for `‖a'‖_∞ < r_st` and a gauge `v` with `‖v(y)^{±1} - 1‖ ≤ e^s - 1`, `2s ≤ r_st`, the field
`(e^{ia'})^v` lies in `𝒪'_c` and
`𝓜((e^{ia'})^v)(c) = (e^{i𝒬¹(1, a')})^{v'}(c)`, `v'(y) = v(y_c) 𝗏(1, a')(y)`. -/
theorem complexBlockAverage_gaugeTransform_expField (hn : Fintype.card n < 4) {N' : ℕ}
    [NeZero N'] {a : Form ι n (ι → ZMod (L * N'))} {v : (ι → ZMod (L * N')) → (Matrix n n ℂ)ˣ}
    {s : ℝ} (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L) (hs : 0 ≤ s)
    (hs2 : 2 * s ≤ straighteningRadius (Fintype.card ι) L)
    (hv : ∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1)
    (c : LatticeLink (ι → ZMod N') ι) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ)) ∈
      complexBlockAverageDomain (Matrix n n ℂ) L N' c ∧
    complexBlockAverage L N' (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        v (expField fun l ↦ (a l : Matrix n n ℂ))) c =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (torusBlockCenter L N' y) * straighteningVertex L N' 1 a y)
        (expField fun l ↦ (straighteningStep L N' 1 a l : Matrix n n ℂ)) c := by
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hrr := (straighteningRadius_le_min (Fintype.card ι) L).1
  have hW := norm_coe_expField_sub_one_le (Z := fun l ↦ (a l : Matrix n n ℂ))
    (fun l ↦ norm_le_pi_norm a l)
  have hq := exp_pow_le_of_le_averageLogRadius (d := Fintype.card ι) (L := L)
    (ha.le.trans hrr) (hs2.trans hrr)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.exp ‖a‖ - 1 := ⟨_, rfl⟩
  obtain ⟨δX, hδX⟩ : ∃ δX, δX = Real.exp ‖a‖ * (1 + (Real.exp (2 * s) - 1)) - 1 := ⟨_, rfl⟩
  rw [← hδ] at hW
  rw [show Real.exp ‖a‖ * (1 + (Real.exp (2 * s) - 1)) = 1 + δX by rw [hδX]; ring] at hq
  have hδ0 : 0 ≤ δ := by rw [hδ]; linarith [Real.one_le_exp (norm_nonneg a)]
  have hes : 1 ≤ Real.exp s := Real.one_le_exp hs
  have he2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [two_mul, Real.exp_add]
  have hδδX : 1 + δ ≤ 1 + δX := by
    have h1 : 1 ≤ Real.exp s * Real.exp s := one_le_mul_of_one_le_of_one_le hes hes
    have h2 : Real.exp ‖a‖ ≤ Real.exp ‖a‖ * (1 + (Real.exp s * Real.exp s - 1)) := by
      rw [add_sub_cancel]
      exact le_mul_of_one_le_right (Real.exp_pos _).le h1
    rw [hδ, hδX, he2s]
    linarith
  have hδX0 : 0 ≤ δX := by linarith
  have hP1 : 1 ≤ 1 + δX := by linarith
  have hK : 1 ≤ 2 * (Fintype.card ι * L + L) := by
    have : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    nlinarith
  have hX (l : LatticeLink (ι → ZMod (L * N')) ι) :
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ))) l : Matrix n n ℂ) - 1‖ ≤ δX ∧
      ‖(↑((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ))) l)⁻¹ : Matrix n n ℂ) - 1‖ ≤ δX := by
    have hval : 1 + δX = Real.exp s * (1 + δ) * Real.exp s := by rw [hδX, hδ, he2s]; ring
    rw [gaugeTransform_apply, mul_inv_rev, mul_inv_rev, inv_inv]
    simp only [Units.val_mul]
    refine ⟨?_, ?_⟩
    · refine (norm_mul_sub_one_le_mul_one_add (norm_mul_sub_one_le_mul_one_add (hv l.site).1
        (hW l).1) (hv (LatticeLink.target (Pi.single · 1) l)).2).trans (le_of_eq ?_)
      linear_combination (-1 : ℝ) * hval
    · refine (norm_mul_sub_one_le_mul_one_add (hv (LatticeLink.target (Pi.single · 1) l)).1
        (norm_mul_sub_one_le_mul_one_add (hW l).2 (hv l.site).2)).trans (le_of_eq ?_)
      linear_combination (-1 : ℝ) * hval
  -- the relative distances of the contour families of `e^{ia'}`
  have hpow : (1 + δ) ^ (2 * (Fintype.card ι * L)) ≤ 1 + 1 / 10000 := by
    refine le_trans ?_ hq
    calc (1 + δ) ^ (2 * (Fintype.card ι * L)) ≤ (1 + δ) ^ (2 * (Fintype.card ι * L + L)) :=
          pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ (1 + δX) ^ (2 * (Fintype.card ι * L + L)) :=
          pow_le_pow_left₀ (by linarith) hδδX _
  have hdV (z : ι → ZMod (L * N')) {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ)))
      {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily m) (hΓ' : Γ' ∈ contourFamily m) :
      ‖((pathHolonomy (Pi.single · 1) (expField fun l ↦ (a l : Matrix n n ℂ)) z Γ *
        (pathHolonomy (Pi.single · 1) (expField fun l ↦ (a l : Matrix n n ℂ)) z Γ')⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ ≤ (1 + δ) ^ (2 * (Fintype.card ι * L)) - 1 := by
    refine (norm_coe_pathHolonomy_units_mul_inv_sub_one_le _ _ hW z Γ Γ').trans ?_
    have h1 := length_le_of_mem_contourFamily_blockOffsets hm hΓ
    have h2 := length_le_of_mem_contourFamily_blockOffsets hm hΓ'
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ 1 + δ)
      (show Γ.length + Γ'.length ≤ 2 * (Fintype.card ι * L) by omega)
    linarith
  -- the condition number of the gauge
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
          nlinarith [Real.one_le_exp (norm_nonneg a)]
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
          (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a l : Matrix n n ℂ))) z m =
        (v z : Matrix n n ℂ) *
          complexContourMean (Pi.single · 1) (expField fun l ↦ (a l : Matrix n n ℂ)) z m *
          (↑(v (z + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N'))))⁻¹ : Matrix n n ℂ) :=
    fun m hm z _ ↦
    complexContourMean_gaugeTransform_units _ v _ z m hd40
      (fun Γ hΓ Γ' hΓ' ↦ hdV z hm hΓ hΓ')
      (fun Γ hΓ Γ' hΓ' ↦ (norm_contourFamily_mul_inv_sub_one_lt L hX hδX0 hq z hm hΓ hΓ').le)
      (hcond z)
  have hu : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), IsUnit (complexContourMean (Pi.single · 1)
      (expField fun l ↦ (a l : Matrix n n ℂ))
        (torusBlockCenter L N' c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N'))) m) :=
    fun m _ ↦ isUnit_complexContourMean_of_units _ _ _ m
  refine ⟨mem_complexBlockAverageDomain_of_norm_sub_one_le hX (by linarith) c, ?_⟩
  rw [complexBlockAverage_gaugeTransform v _ c hM hu]
  have h1 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N'))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N') 1
  have hf := straightening_factorization L hn (b := 0) (a := a)
    (by rw [norm_zero]; exact hr0) ha c
  rw [h1, mul_one, complexBlockAverage_one_eq, Pi.one_apply, mul_one] at hf
  rw [hf, gaugeTransform_apply, LatticeLink.target, torusBlockCenter_add_single]
  simp only [expField, mul_inv_rev, mul_assoc]

/-- **The vertex factor at the identity** (lem:one-step-straightening at `W = 1`; `#n ≤ 3`): for
`‖a‖_∞ < r_st`, `s(y) = 𝗏(1, a)(y)` and its inverse are within `e^{κ_st ‖a‖_∞} - 1` of `1` and
`det s(y) = 1` (`s = e^{iσ}`, `‖σ‖ ≤ κ_st ‖a‖_∞`, YM3 L19078). -/
theorem straighteningVertex_one_bounds (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {a : Form ι n (ι → ZMod (L * N'))} (ha : ‖a‖ < straighteningRadius (Fintype.card ι) L)
    (y : ι → ZMod N') :
    (‖(straighteningVertex L N' 1 a y : Matrix n n ℂ) - 1‖ ≤
        Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) - 1 ∧
      ‖(↑(straighteningVertex L N' 1 a y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
        Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) - 1) ∧
    (straighteningVertex L N' 1 a y : Matrix n n ℂ).det = 1 := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have h1 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * N'))) l : Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := N') 1
  have hb : ‖(0 : Form ι n (ι → ZMod (L * N')))‖ < straighteningRadius (Fintype.card ι) L := by
    rw [norm_zero]; exact hr0
  have hζ := (oneStepStraightening_bounds L hb ha).2.1 y
  have hdet := (det_straighteningVertex_eq_one L hn hb ha y).1
  rw [h1] at hζ hdet
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L * ‖a‖ := by
    unfold straighteningKappa; positivity
  have hZ := norm_inv_pow_smul_sum_blockOffsets_le hκ fun m hm ↦ (hζ m hm).trans (min_le_right _ _)
  have hn' : ‖Complex.I • (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      straighteningAngle L N' 1 a y m)‖ ≤ straighteningKappa (Fintype.card ι) L * ‖a‖ := by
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

/-- **The complex bases along the tower** (YM3 L19076–19110: "If `W_n = X_n = e^{iB_n}`, its
restriction to every next-step double block lies in the domain of lem:one-step-straightening;
hence `W_{n+1}` is defined", with `𝓜((e^{ia'_n})^{v_n}) = X_{n+1}`), in the form "`k` remaining
steps from scale `θ`" (`#n ≤ 3`): for a background form `a` with `‖a‖_∞ ≤ θ u` and the induction
data of `straightenedIterate_one_bound_of_step`, and a special gauge `v` within `e^s - 1` of `1`
with `2 (s + κ_st · 2u₀ · θ ∑_{j<k} L^j) ≤ r_st`, the `k`-fold complex average of `(e^{ia})^v` is
defined at every link and equals `(e^{ia_k})^{v_k}`, `a_k` the straightened iterate at the
identity and `v_k` the accumulated vertex gauge, which is special and within
`e^{s + κ_st · 2u₀ · θ ∑_{j<k} L^j} - 1` of `1`. -/
theorem complexLevelAverage_gaugeTransform_expField (hn : Fintype.card n < 4) (N : ℕ) [NeZero N]
    (m : ℕ) {u₀ : ℝ} (hr : 2 * u₀ < straighteningRadius (Fintype.card ι) L) :
    ∀ (k : ℕ) (θ u c s : ℝ) (a : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (v : (ι → ZMod (towerSize L N (m + k))) → (Matrix n n ℂ)ˣ),
    0 ≤ θ → θ * L ^ k ≤ 1 → 0 ≤ u → ‖a‖ ≤ θ * u → u ≤ u₀ * Real.exp c →
    c + 2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * θ *
      ∑ j ∈ range k, (L : ℝ) ^ j ≤ Real.log 2 → 0 ≤ s →
    (∀ y, ‖(v y : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1 ∧
      ‖(↑(v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp s - 1) →
    (∀ y, (v y : Matrix n n ℂ).det = 1) →
    2 * (s + straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ *
      ∑ j ∈ range k, (L : ℝ) ^ j) ≤ straighteningRadius (Fintype.card ι) L →
    (∀ c', complexLevelAverageDefined (Matrix n n ℂ) L N m k
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (expField fun l ↦ (a l : Matrix n n ℂ))) c') ∧
    complexLevelAverage L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a l : Matrix n n ℂ))) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (straighteningGauge L N m k a v)
        (expField fun l ↦ (straightenedIterate L N m k 1 a l : Matrix n n ℂ)) ∧
    (∀ y, ‖(straighteningGauge L N m k a v y : Matrix n n ℂ) - 1‖ ≤ Real.exp (s +
        straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) - 1 ∧
      ‖(↑(straighteningGauge L N m k a v y)⁻¹ : Matrix n n ℂ) - 1‖ ≤ Real.exp (s +
        straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ * ∑ j ∈ range k, (L : ℝ) ^ j) -
          1) ∧
    (∀ y, (straighteningGauge L N m k a v y : Matrix n n ℂ).det = 1)
  | 0, θ, u, c, s, a, v, _, _, _, _, _, _, _, hv, hdet, _ => by
    refine ⟨fun _ ↦ trivial, rfl, fun y ↦ ?_, hdet⟩
    simp only [range_zero, sum_empty, mul_zero, add_zero]
    exact hv y
  | k + 1, θ, u, c, s, a, v, hθ, hθk, hu0, ha, hu, hc, hs, hv, hdet, hbud => by
    simp only [straighteningGauge_succ_one]
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    have hθ1 : θ ≤ 1 := by
      have : (1 : ℝ) ≤ (L : ℝ) ^ (k + 1) := one_le_pow₀ hL1
      nlinarith
    have hu₀ : 0 ≤ u₀ := by
      by_contra h
      have : u₀ * Real.exp c < 0 := mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos c)
      linarith
    have hH : 0 ≤ straighteningRemainderConstant (Fintype.card ι) L := by
      unfold straighteningRemainderConstant; positivity
    have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
      unfold straighteningKappa; exact inv_nonneg.2 (straighteningRadius_pos _ L).le
    have hsum0 : 0 ≤ ∑ j ∈ range (k + 1), (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hsumk : 0 ≤ ∑ j ∈ range k, (L : ℝ) ^ j := sum_nonneg fun j _ ↦ by positivity
    have hterm0 : 0 ≤ 2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * θ *
        ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
    have hexpc : Real.exp c ≤ 2 := by
      have := Real.exp_le_exp.2 (show c ≤ Real.log 2 by linarith)
      rwa [Real.exp_log two_pos] at this
    have hu2 : u ≤ 2 * u₀ := hu.trans (by nlinarith [Real.exp_pos c])
    have hnorm : ‖a‖ ≤ θ * (2 * u₀) := ha.trans (mul_le_mul_of_nonneg_left hu2 hθ)
    have hlt : ‖a‖ < straighteningRadius (Fintype.card ι) L := by nlinarith
    have hsplit : ∑ j ∈ range (k + 1), (L : ℝ) ^ j = 1 + L * ∑ j ∈ range k, (L : ℝ) ^ j := by
      rw [sum_range_succ', pow_zero, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ, mul_comm]
    have hS0 : 0 ≤ straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ *
        ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by positivity
    have hs2 : 2 * s ≤ straighteningRadius (Fintype.card ι) L := by linarith
    have hone (c' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :=
      complexBlockAverage_gaugeTransform_expField L hn (N' := towerSize L N (m + k)) (a := a)
        (v := v) hlt hs hs2 hv c'
    have hM : complexBlockAverage L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) v (expField fun l ↦ (a l : Matrix n n ℂ))) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a y)
        (expField fun l ↦ (straighteningStep L (towerSize L N (m + k)) 1 a l :
          Matrix n n ℂ)) :=
      funext fun c' ↦ (hone c').2
    -- the next background form
    obtain ⟨-, hstep1⟩ := straighteningStep_one_step L (N := N) (m + k) a hlt
    have hx : straighteningRemainderConstant (Fintype.card ι) L / L * θ * u ≤
        2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * θ := by
      have : straighteningRemainderConstant (Fintype.card ι) L / L * θ * u ≤
          straighteningRemainderConstant (Fintype.card ι) L / L * θ * (2 * u₀) :=
        mul_le_mul_of_nonneg_left hu2 (by positivity)
      calc straighteningRemainderConstant (Fintype.card ι) L / L * θ * u
          ≤ straighteningRemainderConstant (Fintype.card ι) L / L * θ * (2 * u₀) := this
        _ = 2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * θ := by ring
    have hstep' : ‖straighteningStep (n := n) L (towerSize L N (m + k)) 1 a‖ ≤
        (L * θ) * (u * Real.exp (2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ /
          L * θ)) := by
      refine hstep1.trans ?_
      have h1 : L * ‖a‖ + straighteningRemainderConstant (Fintype.card ι) L * ‖a‖ ^ 2 ≤
          L * (θ * u) + straighteningRemainderConstant (Fintype.card ι) L * (θ * u) ^ 2 := by
        have h2 : ‖a‖ ^ 2 ≤ (θ * u) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
        nlinarith
      refine h1.trans ?_
      have hexp := (Real.add_one_le_exp (straighteningRemainderConstant (Fintype.card ι) L /
        L * θ * u)).trans (Real.exp_le_exp.2 hx)
      have hLθu : 0 ≤ L * θ * u := by positivity
      have heq : (L : ℝ) * (θ * u) + straighteningRemainderConstant (Fintype.card ι) L *
          (θ * u) ^ 2 = (L * θ * u) * (straighteningRemainderConstant (Fintype.card ι) L / L *
            θ * u + 1) := by
        field_simp
        ring
      rw [heq]
      calc (L * θ * u) * (straighteningRemainderConstant (Fintype.card ι) L / L * θ * u + 1)
          ≤ (L * θ * u) * Real.exp (2 * straighteningRemainderConstant (Fintype.card ι) L *
            u₀ / L * θ) := mul_le_mul_of_nonneg_left hexp hLθu
        _ = (L * θ) * (u * Real.exp (2 * straighteningRemainderConstant (Fintype.card ι) L *
            u₀ / L * θ)) := by ring
    have hc' : c + 2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * θ +
        2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * (L * θ) *
          ∑ j ∈ range k, (L : ℝ) ^ j = c + 2 * straighteningRemainderConstant (Fintype.card ι) L *
            u₀ / L * θ * ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]
      ring
    have hs' : s + straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ +
        straighteningKappa (Fintype.card ι) L * (2 * u₀) * (L * θ) *
          ∑ j ∈ range k, (L : ℝ) ^ j = s + straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ *
            ∑ j ∈ range (k + 1), (L : ℝ) ^ j := by
      rw [hsplit]
      ring
    -- the next gauge
    have hκa : straighteningKappa (Fintype.card ι) L * ‖a‖ ≤
        straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ := by
      calc straighteningKappa (Fintype.card ι) L * ‖a‖
          ≤ straighteningKappa (Fintype.card ι) L * (θ * (2 * u₀)) :=
            mul_le_mul_of_nonneg_left hnorm hκ
        _ = straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ := by ring
    have hv' (y : ι → ZMod (towerSize L N (m + k))) :
        ‖((v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a y : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ) - 1‖ ≤ Real.exp (s + straighteningKappa (Fintype.card ι) L *
              (2 * u₀) * θ) - 1 ∧
        ‖(↑(v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a y)⁻¹ : Matrix n n ℂ) - 1‖ ≤
            Real.exp (s + straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ) - 1 := by
      obtain ⟨⟨h1, h2⟩, -⟩ := straighteningVertex_one_bounds L hn
        (N' := towerSize L N (m + k)) hlt y
      have he : Real.exp s * Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) ≤
          Real.exp (s + straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      rw [mul_inv_rev, Units.val_mul, Units.val_mul]
      refine ⟨(norm_mul_sub_one_le_mul_one_add (hv _).1 h1).trans ?_,
        (norm_mul_sub_one_le_mul_one_add h2 (hv _).2).trans ?_⟩
      · calc (1 + (Real.exp s - 1)) * (1 + (Real.exp (straighteningKappa (Fintype.card ι) L *
              ‖a‖) - 1)) - 1
            = Real.exp s * Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) - 1 := by ring
          _ ≤ _ := by linarith
      · calc (1 + (Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) - 1)) *
              (1 + (Real.exp s - 1)) - 1
            = Real.exp s * Real.exp (straighteningKappa (Fintype.card ι) L * ‖a‖) - 1 := by ring
          _ ≤ _ := by linarith
    have hdet' (y : ι → ZMod (towerSize L N (m + k))) :
        ((v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a y : (Matrix n n ℂ)ˣ) :
            Matrix n n ℂ).det = 1 := by
      rw [Units.val_mul, Matrix.det_mul,
        (straighteningVertex_one_bounds L hn (N' := towerSize L N (m + k)) hlt y).2, mul_one]
      exact hdet _
    obtain ⟨hdef, hid, hbd, hdt⟩ := complexLevelAverage_gaugeTransform_expField hn N m hr k
      (L * θ) (u * Real.exp (2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * θ))
      (c + 2 * straighteningRemainderConstant (Fintype.card ι) L * u₀ / L * θ)
      (s + straighteningKappa (Fintype.card ι) L * (2 * u₀) * θ)
      (straighteningStep L (towerSize L N (m + k)) 1 a)
      (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
        straighteningVertex L (towerSize L N (m + k)) 1 a y) (by positivity)
      (by calc (L : ℝ) * θ * L ^ k = θ * L ^ (k + 1) := by ring
            _ ≤ 1 := hθk) (by positivity) hstep'
      (by rw [Real.exp_add, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le)
      (by rw [hc']; exact hc) (by positivity) hv' hdet' (by rw [hs']; exact hbud)
    rw [hs'] at hbd
    refine ⟨fun c' ↦ (complexLevelAverageDefined_succ _ _ _ _).2
      ⟨fun l _ ↦ (hone l).1, (congrArg (fun U ↦ complexLevelAverageDefined (Matrix n n ℂ) L N m k
        U c') hM).mpr (hdef c')⟩, ?_, hbd, hdt⟩
    rw [complexLevelAverage_succ]
    refine (congrArg (complexLevelAverage L N m k) hM).trans (hid.trans ?_)
    change _ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (straighteningGauge L N m k (straighteningStep L (towerSize L N (m + k)) 1 a)
        (fun y ↦ v (torusBlockCenter L (towerSize L N (m + k)) y) *
          straighteningVertex L (towerSize L N (m + k)) 1 a y))
      (expField fun l ↦ (straightenedIterate L N m k
        (complexBlockAverage L (towerSize L N (m + k)) 1)
        (straighteningStep L (towerSize L N (m + k)) 1 a) l : Matrix n n ℂ))
    rw [complexBlockAverage_one_eq]

omit [Nonempty n] [NeZero L] in
/-- **The logarithm of a special unit field near `1`** (`#n ≤ 3`): if every link of `W` is special
and within `e^E - 1` of `1`, `0 ≤ E ≤ 1/4`, then `B = i⁻¹ log W` is a `𝔤ᶜ`-valued form,
`W = e^{iB}` and `‖B‖_∞ ≤ 4E` (YM3 L19086–19090: `|X - 1| ≤ e^E - 1 ≤ 2E < 1/2`,
`‖B‖ ≤ 4E`). -/
theorem exists_form_expField_eq_of_det_eq_one (hn : Fintype.card n < 4) {N' : ℕ} [NeZero N']
    {W : LatticeLink (ι → ZMod N') ι → (Matrix n n ℂ)ˣ} {E : ℝ} (hE0 : 0 ≤ E) (hE : E ≤ 1 / 4)
    (hW : ∀ l, ‖(W l : Matrix n n ℂ) - 1‖ ≤ Real.exp E - 1)
    (hdet : ∀ l, (W l : Matrix n n ℂ).det = 1) :
    ∃ B : Form ι n (ι → ZMod N'),
      (∀ l, (B l : Matrix n n ℂ) = (-Complex.I) • seriesLog ℂ (W l : Matrix n n ℂ)) ∧
      W = expField (fun l ↦ (B l : Matrix n n ℂ)) ∧ ‖B‖ ≤ 4 * E := by
  have he : Real.exp E - 1 ≤ 2 * E := by
    have h := Real.exp_bound_div_one_sub_of_interval hE0 (by linarith : E < 1)
    rw [le_div_iff₀ (by linarith)] at h
    have h' : Real.exp E ≤ 1 + 2 * E := by nlinarith [Real.exp_pos E]
    linarith
  have h1 (l : LatticeLink (ι → ZMod N') ι) : ‖(W l : Matrix n n ℂ) - 1‖ < 1 :=
    (hW l).trans_lt (by linarith)
  have htr (l : LatticeLink (ι → ZMod N') ι) :
      ((-Complex.I) • seriesLog ℂ (W l : Matrix n n ℂ)).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one (h1 l) (hdet l) hn,
      smul_zero]
  refine ⟨fun l ↦ ⟨(-Complex.I) • seriesLog ℂ (W l : Matrix n n ℂ), htr l⟩, fun l ↦ rfl, ?_, ?_⟩
  · funext l
    ext1
    rw [coe_expField]
    change (W l : Matrix n n ℂ) = exp (Complex.I • ((-Complex.I) • seriesLog ℂ
      (W l : Matrix n n ℂ)))
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, exp_seriesLog (h1 l)]
  · refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun l ↦ ?_
    change ‖(-Complex.I) • seriesLog ℂ (W l : Matrix n n ℂ)‖ ≤ 4 * E
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_seriesLog_le (𝕂 := ℂ) (h1 l)).trans ?_
    have h2 : ‖(W l : Matrix n n ℂ) - 1‖ ≤ 2 * E := (hW l).trans he
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg ((W l : Matrix n n ℂ) - 1)]

/-- **prop:flat-complex-averaging (i)** (YM3 L18806–18812, proof L19055–19110; `#n ≤ 3`, `L ≥ 2`):
with `D = 4 (8 κ_st + 2)` and `c_♯ = min {c₀, r_st/(16 D)}`, `c₀ = min {r_st/4, L² log 2/(8 H_st)}`
(L19055–19060, `flatBaseConstant`, `flatSharpRadius`), for a bare field `A'` on the
level-`(m + j)` torus with `‖A'‖_∞ < c_♯` and
`η = L^{-k}`, `j ≤ k`: the complex averages `W_j = 𝓜^j (e^{iηA'})` are defined at every link, and
`W_j = e^{iB_j}` with `B_j = i⁻¹ log W_j` a `𝔤ᶜ`-valued form and
`‖B_j‖_∞ ≤ D L^j η ‖A'‖_∞`. -/
theorem flatComplexAveraging_bases (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ) [NeZero N]
    (m j k : ℕ) (hjk : j ≤ k) {A : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    (hA : ‖A‖ < flatSharpRadius (Fintype.card ι) L) :
    (∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N m j
      (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ)) c) ∧
    ∃ B : Form ι n (ι → ZMod (towerSize L N m)),
      (∀ l, (B l : Matrix n n ℂ) = (-Complex.I) • seriesLog ℂ (complexLevelAverage L N m j
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ)) l : Matrix n n ℂ)) ∧
      complexLevelAverage L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ)) =
        expField (fun l ↦ (B l : Matrix n n ℂ)) ∧
      ‖B‖ ≤ flatBaseConstant (Fintype.card ι) L * L ^ j * ((L : ℝ) ^ k)⁻¹ * ‖A‖ := by
  replace hA : ‖A‖ < min (min (straighteningRadius (Fintype.card ι) L / 4)
      ((L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant (Fintype.card ι) L)))
      (straighteningRadius (Fintype.card ι) L /
        (16 * (4 * (8 * straighteningKappa (Fintype.card ι) L + 2)))) := hA
  have hr0 := straighteningRadius_pos (Fintype.card ι) L
  have hr16 : straighteningRadius (Fintype.card ι) L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  have hH : 0 < straighteningRemainderConstant (Fintype.card ι) L := by
    unfold straighteningRemainderConstant; positivity
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := by
    unfold straighteningKappa; exact inv_nonneg.2 hr0.le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hA1 : ‖A‖ ≤ straighteningRadius (Fintype.card ι) L / 4 :=
    (hA.le.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hA2 : ‖A‖ ≤ (L : ℝ) ^ 2 * Real.log 2 /
      (8 * straighteningRemainderConstant (Fintype.card ι) L) :=
    (hA.le.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hD : 0 < 4 * (8 * straighteningKappa (Fintype.card ι) L + 2) := by positivity
  have hA3 : ‖A‖ * (16 * (4 * (8 * straighteningKappa (Fintype.card ι) L + 2))) ≤
      straighteningRadius (Fintype.card ι) L := by
    have := hA.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at this
  have hu₀ : 0 ≤ ‖A‖ := norm_nonneg A
  have hr : 2 * ‖A‖ < straighteningRadius (Fintype.card ι) L := by linarith
  -- the scales
  have hθj : ((L : ℝ) ^ k)⁻¹ * L ^ j ≤ 1 := by
    rw [inv_mul_le_iff₀ hLk, mul_one]
    exact pow_le_pow_right₀ hL1 hjk
  have hgeo := sum_range_pow_le_of_two_le L hL j
  have hθsum : ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i ≤
      2 / L * (((L : ℝ) ^ k)⁻¹ * L ^ j) := by
    calc ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i
        ≤ ((L : ℝ) ^ k)⁻¹ * (2 / L * (L : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
      _ = 2 / L * (((L : ℝ) ^ k)⁻¹ * L ^ j) := by ring
  have hθsum1 : ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i ≤ 2 / L :=
    hθsum.trans (mul_le_of_le_one_right (by positivity) hθj)
  have hc : 0 + 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L *
      ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i ≤ Real.log 2 / 2 := by
    have h2 : 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L * (2 / L) ≤
        Real.log 2 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hA2
      rw [show 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L * (2 / L) =
        4 * (‖A‖ * (8 * straighteningRemainderConstant (Fintype.card ι) L)) / (8 * L ^ 2) by
          field_simp
          ring]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.log_pos one_lt_two]
    calc 0 + 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L *
          ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i
        = 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L *
          (((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i) := by ring
      _ ≤ 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L * (2 / L) :=
          mul_le_mul_of_nonneg_left hθsum1 (by positivity)
      _ ≤ Real.log 2 / 2 := h2
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hS : straighteningKappa (Fintype.card ι) L * (2 * ‖A‖) * ((L : ℝ) ^ k)⁻¹ *
      ∑ i ∈ range j, (L : ℝ) ^ i ≤ 4 * straighteningKappa (Fintype.card ι) L / L *
        (((L : ℝ) ^ k)⁻¹ * L ^ j) * ‖A‖ := by
    calc straighteningKappa (Fintype.card ι) L * (2 * ‖A‖) * ((L : ℝ) ^ k)⁻¹ *
          ∑ i ∈ range j, (L : ℝ) ^ i
        = straighteningKappa (Fintype.card ι) L * (2 * ‖A‖) *
          (((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i) := by ring
      _ ≤ straighteningKappa (Fintype.card ι) L * (2 * ‖A‖) *
          (2 / L * (((L : ℝ) ^ k)⁻¹ * L ^ j)) :=
          mul_le_mul_of_nonneg_left hθsum (by positivity)
      _ = 4 * straighteningKappa (Fintype.card ι) L / L * (((L : ℝ) ^ k)⁻¹ * L ^ j) * ‖A‖ := by
          ring
  have hθ0 : 0 ≤ ((L : ℝ) ^ k)⁻¹ * L ^ j := by positivity
  have hbud : 2 * (0 + straighteningKappa (Fintype.card ι) L * (2 * ‖A‖) * ((L : ℝ) ^ k)⁻¹ *
      ∑ i ∈ range j, (L : ℝ) ^ i) ≤ straighteningRadius (Fintype.card ι) L := by
    have h4 : 4 * straighteningKappa (Fintype.card ι) L / L * (((L : ℝ) ^ k)⁻¹ * L ^ j) * ‖A‖ ≤
        4 * straighteningKappa (Fintype.card ι) L * ‖A‖ := by
      have h5 : 4 * straighteningKappa (Fintype.card ι) L / L ≤
          4 * straighteningKappa (Fintype.card ι) L := div_le_self (by positivity) hL1
      have h6 : 4 * straighteningKappa (Fintype.card ι) L / L * (((L : ℝ) ^ k)⁻¹ * L ^ j) ≤
          4 * straighteningKappa (Fintype.card ι) L :=
        (mul_le_of_le_one_right (by positivity) hθj).trans h5
      exact mul_le_mul_of_nonneg_right h6 hu₀
    nlinarith
  -- the tower
  have hsm : ‖((L : ℝ) ^ k)⁻¹ • A‖ ≤ ((L : ℝ) ^ k)⁻¹ * ‖A‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  obtain ⟨hdef, hid, hbd, hdt⟩ := complexLevelAverage_gaugeTransform_expField L hn N m hr j
    ((L : ℝ) ^ k)⁻¹ ‖A‖ 0 0 (((L : ℝ) ^ k)⁻¹ • A) 1 (by positivity) hθj
    hu₀ hsm (by rw [Real.exp_zero, mul_one]) (by linarith) le_rfl
    (fun y ↦ by simp) (fun y ↦ by simp) hbud
  rw [gaugeTransform_one] at hdef hid
  obtain ⟨hdef1, hbd1⟩ := straightenedIterate_one_bound_of_step L m hH.le
    (fun i a ha ↦ straighteningStep_one_step L i a ha) hu₀ hr j ((L : ℝ) ^ k)⁻¹ ‖A‖ 0
    (((L : ℝ) ^ k)⁻¹ • A) (by positivity) hθj hu₀ hsm
    (by rw [Real.exp_zero, mul_one]) (by linarith)
  have hexp2 : Real.exp (0 + 2 * straighteningRemainderConstant (Fintype.card ι) L * ‖A‖ / L *
      ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i) ≤ 2 :=
    (Real.exp_le_exp.2 (show _ ≤ Real.log 2 by linarith)).trans_eq (Real.exp_log two_pos)
  have ha' : ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖ ≤
      2 * (((L : ℝ) ^ k)⁻¹ * L ^ j) * ‖A‖ := by
    refine hbd1.trans ?_
    have := mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hθ0 hu₀)
    nlinarith
  -- the exponent `E_j`
  obtain ⟨S, hSdef⟩ : ∃ S, S = 0 + straighteningKappa (Fintype.card ι) L * (2 * ‖A‖) *
      ((L : ℝ) ^ k)⁻¹ * ∑ i ∈ range j, (L : ℝ) ^ i := ⟨_, rfl⟩
  rw [← hSdef] at hbd
  have hS0 : 0 ≤ S := by rw [hSdef]; positivity
  have hE : 2 * S + ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖ ≤
      (8 * straighteningKappa (Fintype.card ι) L + 2) * (((L : ℝ) ^ k)⁻¹ * L ^ j) * ‖A‖ := by
    have h8 : 4 * straighteningKappa (Fintype.card ι) L / L ≤
        4 * straighteningKappa (Fintype.card ι) L := div_le_self (by positivity) hL1
    have h9 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8 hθ0) hu₀
    rw [hSdef, zero_add]
    nlinarith
  have hE4 : (8 * straighteningKappa (Fintype.card ι) L + 2) * (((L : ℝ) ^ k)⁻¹ * L ^ j) *
      ‖A‖ ≤ 1 / 4 := by
    have h1 : (8 * straighteningKappa (Fintype.card ι) L + 2) * (((L : ℝ) ^ k)⁻¹ * L ^ j) *
        ‖A‖ ≤ (8 * straighteningKappa (Fintype.card ι) L + 2) * ‖A‖ := by
      have := mul_le_of_le_one_right (by positivity :
        (0 : ℝ) ≤ 8 * straighteningKappa (Fintype.card ι) L + 2) hθj
      exact mul_le_mul_of_nonneg_right this hu₀
    nlinarith
  -- the links of `W_j`
  have hlink (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
      ‖(complexLevelAverage L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l :
        Matrix n n ℂ)) l : Matrix n n ℂ) - 1‖ ≤
        Real.exp (2 * S + ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖) - 1 := by
    rw [hid, gaugeTransform_apply]
    have he := (norm_coe_expField_sub_one_le
      (Z := fun l ↦ (straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ))
      (ρ := ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖)
      (fun l ↦ norm_le_pi_norm (straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)) l) l).1
    simp only [Units.val_mul]
    refine (norm_mul_sub_one_le_mul_one_add (norm_mul_sub_one_le_mul_one_add (hbd _).1 he)
      (hbd _).2).trans (le_of_eq ?_)
    rw [show 2 * S + ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖ =
      S + ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖ + S by ring, Real.exp_add,
      Real.exp_add]
    ring
  have hdetW (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
      (complexLevelAverage L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l :
        Matrix n n ℂ)) l : Matrix n n ℂ).det = 1 := by
    rw [hid, gaugeTransform_apply]
    simp only [Units.val_mul, Matrix.det_mul, hdt, det_coe_inv_eq_one (hdt _),
      det_coe_expField_eq_one (fun l ↦ (straightenedIterate L N m j 1
        (((L : ℝ) ^ k)⁻¹ • A) l).2), mul_one]
  have hE0 : 0 ≤ 2 * S + ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖ := by positivity
  obtain ⟨B, hB, hWB, hBn⟩ := exists_form_expField_eq_of_det_eq_one hn hE0 (by linarith) hlink
    hdetW
  refine ⟨hdef, B, hB, hWB, hBn.trans ?_⟩
  calc 4 * (2 * S + ‖straightenedIterate L N m j 1 (((L : ℝ) ^ k)⁻¹ • A)‖)
      ≤ 4 * ((8 * straighteningKappa (Fintype.card ι) L + 2) * (((L : ℝ) ^ k)⁻¹ * L ^ j) *
        ‖A‖) := mul_le_mul_of_nonneg_left hE (by norm_num)
    _ = flatBaseConstant (Fintype.card ι) L * L ^ j * ((L : ℝ) ^ k)⁻¹ * ‖A‖ := by
        unfold flatBaseConstant; ring

/-- The flat base estimate at the native finest complex tower, including its domain and
its actual logarithm. The remaining height is `K - i`; the bare scale may be finer. -/
theorem flatComplexAveraging_bases_finest (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (N : ℕ) [NeZero N] (K i k : ℕ) (hi : i ≤ K) (hik : K - i ≤ k)
    {A : Form ι n (ι → ZMod (towerSize L N K))}
    (hA : ‖A‖ < flatSharpRadius (Fintype.card ι) L) :
    let U := expField (fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ))
    (∀ c, finestComplexAverageDefined L N K i U c) ∧
      ∃ B : Form ι n (ι → ZMod (towerSize L N i)),
        (∀ l, (B l : Matrix n n ℂ) =
          (-Complex.I) • seriesLog ℂ (finestComplexAverage L N K i U l : Matrix n n ℂ)) ∧
        (fun l ↦ finestComplexAverage L N K i U l) =
          expField (fun l ↦ (B l : Matrix n n ℂ)) ∧
        ‖B‖ ≤ flatBaseConstant (Fintype.card ι) L * (L : ℝ) ^ (K - i) *
          ((L : ℝ) ^ k)⁻¹ * ‖A‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hjk : j ≤ k := by simpa only [Nat.add_sub_cancel_left] using hik
  have hd : (i + j - i) = j := Nat.add_sub_cancel_left i j
  have havg : (fun l ↦ finestComplexAverage L N (i + j) i
      (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ)) l) =
      complexLevelAverage L N i j
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ)) := by
    funext l
    unfold finestComplexAverage
    rw [dite_eq_left hi]
    exact congrFun (complexLevelAverage_congr_height hd (cast_heq _ _)) l
  obtain ⟨hdef, B, hB, hWB, hBn⟩ := flatComplexAveraging_bases L hn hL N i j k hjk hA
  refine ⟨?_, B, ?_, ?_, ?_⟩
  · intro c
    unfold finestComplexAverageDefined
    rw [dite_eq_left hi]
    have H (t : ℕ) (ht : t = j)
        (e : (LatticeLink (ι → ZMod (towerSize L N (i + j))) ι → (Matrix n n ℂ)ˣ) =
          (LatticeLink (ι → ZMod (towerSize L N (i + t))) ι → (Matrix n n ℂ)ˣ)) :
        complexLevelAverageDefined (Matrix n n ℂ) L N i t
          (cast e (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ))) c := by
      subst t
      exact hdef c
    exact H _ hd _
  · simpa only [← havg] using hB
  · exact havg.trans hWB
  · simpa only [hd] using hBn

end LatticeGauge.LargeField
