/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingDifferentiated

/-!
# The entrywise differences of the flat kernels

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging, the entrywise difference bounds by the
Schwarz estimate on complex lines: the second line of eq:flat-complex-differentiated-kernel
(iv), `|K_A(c, b) - Q_k(𝐔)(c, b)| ≤ C₂ η³ ‖A‖_∞` (proof L19225–19228: "For fixed `A'`, the
holomorphic map `A ↦ K_A - K_0` vanishes at zero and is bounded by `4 η³` on the ball of radius
`c_av`"), and the fourth line of eq:flat-complex-linear-kernels (iii),
`|(Q_k(𝐔) - Q_k(𝟏))(c, b)| ≤ C_av η³ a'` (L19151–19154).

* `norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd`: the Schwarz estimate for one kernel entry
  of a holomorphic family of maps of forms (`Complex.dist_le_div_mul_dist_of_mapsTo_ball` applied
  to `x ↦ T x (δ_b v)(c)`);
* `analyticOnNhd_fderiv_flatStraightenedIterate_apply`: the entries of `K_A` are holomorphic in
  `A` on `‖A‖_∞ < c_av`;
* `flatComplexAveraging_differentiatedKernel_sub`: the second line of
  eq:flat-complex-differentiated-kernel;
* `analyticOnNhd_flatLinearization_apply`: the entries of `Q_k(e^{iηA'})` are holomorphic in `A'`
  (a partial derivative of the jointly holomorphic iterates);
* `flatComplexAveraging_linearKernels_sub`: the fourth line of eq:flat-complex-linear-kernels;
* `straightenedIterate_congr`: the iterates on `c` read the form only on `𝖣_k(c)`;
* `flatComplexAveraging_linearKernel_eq_zero`: the kernel of `Q_k(𝐔)` is supported on the bonds
  of `Y^{(0)}`.

NOT here (owed, lgt Divergences YM3-STEP-PROGRAMME [FLAT-AVERAGING]): the third line of
eq:flat-complex-linear-kernels (the row sums of `Q_k(𝐔) - Q_k(𝟏)`, a Schwarz estimate in `ℓ¹`)
and eq:flat-complex-scalar-transport.

The source is at `d = 3` (`η³`); here `d = #ι ≤ 3` with `η^d`.
-/

@[expose] public section

open NormedSpace Finset Metric Set

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
/-- An entry of the unit-weight kernel of a map of forms, applied to `v`, is the value at `c` of
the image of `δ_b v`. -/
theorem measuredKernelOfCLM_one_restrictScalars_apply {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (T : Form ι n (ι → ZMod N₁) →L[ℂ] Form ι n (ι → ZMod N₂))
    (c : LatticeLink (ι → ZMod N₂) ι) (b : LatticeLink (ι → ZMod N₁) ι)
    (v : tracelessSubmodule n) :
    Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) (T.restrictScalars ℝ) c b v =
      T (Pi.single b v) c := by
  rw [Matrix.measuredKernelOfCLM_apply, inv_one, one_smul]
  rfl

omit [Nonempty n] in
/-- **The Schwarz estimate for a kernel entry** (YM3 L19152–19154 and L19225–19228, "the Schwarz
estimate on each complex line"): for a family `T` of maps of forms whose entries
`x ↦ T x (δ_b v)(c)` are holomorphic on the ball `‖x‖ < R` of a complex normed space, with
`‖K(T x)(c, b)‖ ≤ M` there, `‖K(T x)(c, b) - K(T 0)(c, b)‖ ≤ 2M ‖x‖ / R`. -/
theorem norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {N₁ N₂ : ℕ} [NeZero N₁] [NeZero N₂]
    (T : E → Form ι n (ι → ZMod N₁) →L[ℂ] Form ι n (ι → ZMod N₂))
    (c : LatticeLink (ι → ZMod N₂) ι) (b : LatticeLink (ι → ZMod N₁) ι) {R M : ℝ}
    (hT : ∀ v : tracelessSubmodule n,
      AnalyticOnNhd ℂ (fun x ↦ (T x (Pi.single b v) c : Matrix n n ℂ)) (ball 0 R))
    (hM : ∀ x ∈ ball (0 : E) R,
      ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b‖ ≤ M)
    {x : E} (hx : x ∈ ball (0 : E) R) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T x).restrictScalars ℝ) c b -
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T 0).restrictScalars ℝ) c b‖ ≤
        2 * M / R * ‖x‖ := by
  have hR : 0 < R := pos_of_mem_ball hx
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_ball_self hR))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hval (y : E) (hy : y ∈ ball (0 : E) R) :
      ‖(T y (Pi.single b v) c : Matrix n n ℂ)‖ ≤ M * ‖v‖ := by
    have h := (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) ((T y).restrictScalars ℝ) c
      b).le_opNorm v
    rw [measuredKernelOfCLM_one_restrictScalars_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hM y hy) (norm_nonneg v))
  have hmaps : MapsTo (fun y ↦ (T y (Pi.single b v) c : Matrix n n ℂ)) (ball 0 R)
      (closedBall ((T 0 (Pi.single b v) c : Matrix n n ℂ)) (2 * M * ‖v‖)) := fun y hy ↦ by
    rw [mem_closedBall, dist_eq_norm]
    calc ‖(T y (Pi.single b v) c : Matrix n n ℂ) - (T 0 (Pi.single b v) c : Matrix n n ℂ)‖
        ≤ ‖(T y (Pi.single b v) c : Matrix n n ℂ)‖ + ‖(T 0 (Pi.single b v) c : Matrix n n ℂ)‖ :=
          norm_sub_le _ _
      _ ≤ M * ‖v‖ + M * ‖v‖ := add_le_add (hval y hy) (hval 0 (mem_ball_self hR))
      _ = 2 * M * ‖v‖ := by ring
  have hS := Complex.dist_le_div_mul_dist_of_mapsTo_ball (hT v).differentiableOn hmaps hx
  rw [dist_eq_norm, dist_zero_right] at hS
  rw [_root_.sub_apply, measuredKernelOfCLM_one_restrictScalars_apply,
    measuredKernelOfCLM_one_restrictScalars_apply]
  have hcoe : ‖T x (Pi.single b v) c - T 0 (Pi.single b v) c‖ =
      ‖(T x (Pi.single b v) c : Matrix n n ℂ) - (T 0 (Pi.single b v) c : Matrix n n ℂ)‖ := rfl
  rw [hcoe]
  refine hS.trans (le_of_eq ?_)
  ring

section Locality

variable {L N : ℕ} [NeZero L] [NeZero N]

omit [Nonempty n] in
/-- **The determining sets along the tower**: a fine link read by the block average on a link
`l'` of `𝖣_k(c)` (`blockAverageReadLinks`) lies in `𝖣_{k+1}(c)`. -/
theorem mem_determiningLinks_succ_of_mem_blockAverageReadLinks (m k : ℕ)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    {l' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι}
    (hl' : l' ∈ determiningLinks L N m k c)
    {l : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι}
    (hl : l ∈ blockAverageReadLinks L (towerSize L N (m + k)) l') :
    l ∈ determiningLinks L N m (k + 1) c := by
  have key (y : ι → ZMod (towerSize L N (m + (k + 1)))) : towerIndex L N (m + (k + 1)) m y =
      towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) y) :=
    towerIndex_succ_eq_towerIndex_torusBlockIndex (t := m) (i := m + k) (Nat.le_add_right m k) y
  obtain ⟨h₁, h₂⟩ := hl'
  obtain ⟨g₁, g₂⟩ := torusBlockIndex_mem_of_mem_blockAverageReadLinks hl
  refine mem_determiningLinks.2 ⟨?_, ?_⟩
  · rw [key]
    rcases g₁ with g | g
    · have e := congrArg (towerIndex L N (m + k) m) g
      exact h₁.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
    · have e := congrArg (towerIndex L N (m + k) m) g
      exact h₂.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
  · rw [key]
    rcases g₂ with g | g
    · have e := congrArg (towerIndex L N (m + k) m) g
      exact h₁.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
    · have e := congrArg (towerIndex L N (m + k) m) g
      exact h₂.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'

omit [Nonempty n] in
/-- **Locality of the straightened iterates in the form** (YM3 L19111–19118: "the restriction
uses only `A'` in `Y^{(0)}`. The same argument applies to all subsequent recursions"; "All maps
are determined by the indicated local data"): forms agreeing on `𝖣_k(c)` have the same `k`-fold
straightened iterate on `c`. -/
theorem straightenedIterate_congr (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    {a a' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    (∀ l ∈ determiningLinks L N m k c, a l = a' l) →
    straightenedIterate L N m k U a c = straightenedIterate L N m k U a' c
  | 0, _, _, _, c, h => h c (mem_determiningLinks.2 ⟨Or.inl (towerIndex_self (k := m) c.site),
      Or.inr (towerIndex_self (k := m) _)⟩)
  | k + 1, U, _, _, _, h =>
    straightenedIterate_congr m k (complexBlockAverage L (towerSize L N (m + k)) U)
      fun _ hl' ↦ straighteningStep_congr L U fun l hl ↦
        h l (mem_determiningLinks_succ_of_mem_blockAverageReadLinks m k hl' hl)

end Locality

section Flat

variable (L : ℕ) [NeZero L]

/-- **The entries of `K_A` are holomorphic in `A`** (YM3 L19225–19226, "the holomorphic map
`A ↦ K_A - K_0`"; `#n ≤ 3`, `L ≥ 2`): at fixed `‖A'‖_∞ < c_av`, `𝐔 = e^{iηA'}`, `η = L^{-k}`, for
every form `w` and link `c`, `A ↦ (d_A 𝒬_k(𝐔; A) w)(c)` is holomorphic on `‖A‖_∞ < c_av`. -/
theorem analyticOnNhd_fderiv_flatStraightenedIterate_apply (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (N : ℕ) [NeZero N] (m k : ℕ) {A' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (w : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
    AnalyticOnNhd ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      ((fderiv ℂ (fun Y : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • Y)) X w) c : Matrix n n ℂ))
      (ball 0 (flatAveragingRadius (Fintype.card ι) L)) := by
  intro X₀ hX₀
  have hdef (X : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (hX : X ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
        (flatAveragingRadius (Fintype.card ι) L)) :=
    (flatComplexAveraging_iterates L hn hL N m k k le_rfl hA' (mem_ball_zero_iff.1 hX)).1
  have hG (X : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (hX : X ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
        (flatAveragingRadius (Fintype.card ι) L)) :
      AnalyticAt ℂ (fun Y : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        (straightenedIterate L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
            (((L : ℝ) ^ k)⁻¹ • Y) c : Matrix n n ℂ)) X :=
    analyticAt_coe_straightenedIterate m k
      (fun _ : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
      (fun Y : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦ ((L : ℝ) ^ k)⁻¹ • Y)
      (fun _ ↦ analyticAt_const) (fun l ↦ analyticAt_coe_smul_self ((L : ℝ) ^ k)⁻¹ l X)
      (hdef X hX) c
  have hcoord (X : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (hX : X ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
        (flatAveragingRadius (Fintype.card ι) L)) :
      fderiv ℂ (fun Y : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        (straightenedIterate L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
            (((L : ℝ) ^ k)⁻¹ • Y) c : Matrix n n ℂ)) X w =
      ((fderiv ℂ (fun Y : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • Y)) X w) c : Matrix n n ℂ) := by
    have hd := (differentiableAt_straightenedIterate m k _ _ (hdef X hX)).comp X
      ((differentiableAt_id (𝕜 := ℂ) (x := X)).const_smul ((L : ℝ) ^ k)⁻¹)
    have h := (((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ tracelessSubmodule n)
        c)).hasFDerivAt.comp X hd.hasFDerivAt).fderiv
    exact congrArg (fun T ↦ T w) h
  refine (((ContinuousLinearMap.apply ℂ (Matrix n n ℂ) w).analyticAt _).comp
    (hG X₀ hX₀).fderiv).congr ?_
  filter_upwards [isOpen_ball.mem_nhds hX₀] with X hX
  exact hcoord X hX

/-- **prop:flat-complex-averaging (iv), second line of eq:flat-complex-differentiated-kernel**
(YM3 L18846–18848, proof L19225–19228; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `‖A'‖_∞, ‖A‖_∞ <
c_av`, `η = L^{-k}`, `𝐔 = e^{iηA'}`, the kernel of `K_A = d_A 𝒬_k(𝐔; A)` and that of
`Q_k(𝐔) = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)` (`= K_0`, `hasFDerivAt_flatStraightenedIterate_zero`) satisfy
`|K_A(c, b) - Q_k(𝐔)(c, b)| ≤ η^d C₂ ‖A‖_∞` (the printed `C₂ η³ ‖A‖_∞` at `d = 3`). -/
theorem flatComplexAveraging_differentiatedKernel_sub (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L) (N : ℕ) [NeZero N] (m k : ℕ)
    {A' A : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (hA : ‖A‖ < flatAveragingRadius (Fintype.card ι) L)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((fderiv ℂ (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • X)) A).restrictScalars ℝ) c b -
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ) c b‖ ≤
      (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * (flatDerivativeConstant (Fintype.card ι) L * ‖A‖) := by
  have hQ := (hasFDerivAt_flatStraightenedIterate_zero L hn hL N m k k le_rfl hA').fderiv
  rw [← hQ]
  have hc := (norm_nonneg A).trans_lt hA
  have hη0 : 0 ≤ ((L : ℝ) ^ k)⁻¹ := by positivity
  have h := norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd
    (fun X : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      fderiv ℂ (fun Y : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        straightenedIterate L N m k (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • Y)) X) c b
    (R := flatAveragingRadius (Fintype.card ι) L) (M := (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * 2)
    (fun v ↦ analyticOnNhd_fderiv_flatStraightenedIterate_apply L hn hL N m k hA' c
      (Pi.single b v))
    (fun X hX ↦ (flatComplexAveraging_differentiatedKernel L hn hd hL N m k hA'
      (mem_ball_zero_iff.1 hX) c b).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
    (mem_ball_zero_iff.2 hA)
  refine h.trans ?_
  have hC : 4 / flatAveragingRadius (Fintype.card ι) L ≤
      flatDerivativeConstant (Fintype.card ι) L := le_max_right _ _
  have hdη : 0 ≤ (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι := by positivity
  calc 2 * ((((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * 2) / flatAveragingRadius (Fintype.card ι) L *
        ‖A‖ = (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * (4 / flatAveragingRadius (Fintype.card ι) L) *
          ‖A‖ := by ring
    _ ≤ (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * flatDerivativeConstant (Fintype.card ι) L * ‖A‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hdη) (norm_nonneg A)
    _ = _ := by ring

/-- **The entries of `Q_k(𝐔)` are holomorphic in `A'`** (YM3 L19152–19153, "Their holomorphic
differences from the value at `A' = 0`"; `#n ≤ 3`, `L ≥ 2`): for every form `w` and link `c`,
`A' ↦ (Q_k(e^{iηA'}) w)(c)`, `Q_k = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)`, is holomorphic on `‖A'‖_∞ < c_av`
(the partial derivative at `A = 0` of the jointly holomorphic `(A', A) ↦ 𝒬_k(e^{iηA'}; A)`). -/
theorem analyticOnNhd_flatLinearization_apply (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ)
    [NeZero N] (m k : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (w : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
    AnalyticOnNhd ℂ (fun A' : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      (((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) w) c : Matrix n n ℂ))
      (ball 0 (flatAveragingRadius (Fintype.card ι) L)) := by
  intro A₀ hA₀
  have hcpos : 0 < flatAveragingRadius (Fintype.card ι) L := pos_of_mem_ball hA₀
  have hGa (A' : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (hA' : A' ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
        (flatAveragingRadius (Fintype.card ι) L)) :=
    flatComplexAveraging_iterates_analyticOnNhd L hn hL N m k k le_rfl c (A', 0)
      ⟨hA', mem_ball_self hcpos⟩
  have hpart (A' : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (hA' : A' ∈ ball (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
        (flatAveragingRadius (Fintype.card ι) L)) :
      fderiv ℂ (fun p : Form ι n (ι → ZMod (towerSize L N (m + k))) ×
          Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
        (straightenedIterate L N m k
          (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • p.1) l : Matrix n n ℂ))
            (((L : ℝ) ^ k)⁻¹ • p.2) c : Matrix n n ℂ)) (A', 0) (0, w) =
      (((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) w) c : Matrix n n ℂ) := by
    have hT := (hasFDerivAt_flatStraightenedIterate_zero L hn hL N m k k le_rfl
      (mem_ball_zero_iff.1 hA')).fderiv
    rw [← hT]
    have hdef0 := (flatComplexAveraging_iterates L hn hL N m k k le_rfl (mem_ball_zero_iff.1 hA')
      (A := 0) (by rw [norm_zero]; exact hcpos)).1
    have hd0 := (differentiableAt_straightenedIterate m k _ _ hdef0).comp
      (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
      ((differentiableAt_id (𝕜 := ℂ) (x := (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))))
        |>.const_smul ((L : ℝ) ^ k)⁻¹)
    have hπ := (((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ tracelessSubmodule n)
        c)).hasFDerivAt.comp (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
          hd0.hasFDerivAt).fderiv
    have hchain := ((hGa A' hA').differentiableAt.hasFDerivAt.comp
      (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) A' (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))))
        |>.fderiv
    have e1 := congrArg (fun T ↦ T w) hchain
    have e2 := congrArg (fun T ↦ T w) hπ
    exact e1.symm.trans e2
  have hin : AnalyticAt ℂ (fun A' : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      (A', (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))))) A₀ :=
    analyticAt_id.prod analyticAt_const
  refine ((((ContinuousLinearMap.apply ℂ (Matrix n n ℂ)
    ((0 : Form ι n (ι → ZMod (towerSize L N (m + k)))), w)).analyticAt _).comp
      ((hGa A₀ hA₀).fderiv.comp_of_eq hin rfl)).congr ?_)
  filter_upwards [isOpen_ball.mem_nhds hA₀] with A' hA'
  exact hpart A' hA'

/-- **prop:flat-complex-averaging (iii), the fourth line of eq:flat-complex-linear-kernels**
(YM3 L18827–18828, proof L19151–19154; `#n ≤ 3`, `d = #ι ≤ 3`, `L ≥ 2`): for `a' = ‖A'‖_∞ <
c_av`, `η = L^{-k}`, `|(Q_k(𝐔) - Q_k(𝟏))(c, b)| ≤ η^d C_av a'` (the printed `C_av η³ a'` at
`d = 3`; `Q_k(𝟏)` is `Q_k` at `A' = 0`, i.e. at the flat field `e^{iη·0} = 𝟏`). -/
theorem flatComplexAveraging_linearKernels_sub (hn : Fintype.card n < 4)
    (hd : Fintype.card ι ≤ 3) (hL : 2 ≤ L) (N : ℕ) [NeZero N] (m k : ℕ)
    {A' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
    ‖Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ) c b -
      Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))))
          l : Matrix n n ℂ))).restrictScalars ℝ) c b‖ ≤
      (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι *
        (flatAveragingKernelConstant (Fintype.card ι) L * ‖A'‖) := by
  have h := norm_measuredKernelOfCLM_sub_le_of_analyticOnNhd
    (fun A'' : Form ι n (ι → ZMod (towerSize L N (m + k))) ↦
      ((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A'') l : Matrix n n ℂ))) c b
    (R := flatAveragingRadius (Fintype.card ι) L) (M := (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * 2)
    (fun v ↦ analyticOnNhd_flatLinearization_apply L hn hL N m k c (Pi.single b v))
    (fun X hX ↦ ((flatComplexAveraging_linearKernels L hn hd hL N m k
      (mem_ball_zero_iff.1 hX)).2 c b).trans
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)))
    (mem_ball_zero_iff.2 hA')
  refine h.trans ?_
  have hC : 4 / flatAveragingRadius (Fintype.card ι) L ≤
      flatAveragingKernelConstant (Fintype.card ι) L :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hdη : 0 ≤ (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι := by positivity
  calc 2 * ((((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * 2) / flatAveragingRadius (Fintype.card ι) L *
        ‖A'‖ = (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι *
          (4 / flatAveragingRadius (Fintype.card ι) L) * ‖A'‖ := by ring
    _ ≤ (((L : ℝ) ^ k)⁻¹) ^ Fintype.card ι * flatAveragingKernelConstant (Fintype.card ι) L *
          ‖A'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hdη) (norm_nonneg A')
    _ = _ := by ring

/-- **prop:flat-complex-averaging (iii): the kernel of `Q_k(𝐔)` is supported on the bare bonds in
`Y^{(0)}`** (YM3 L18819–18820; `Y^{(0)} = B^k(c₋) ∪ B^k(c₊)` with its bonds `𝖣_k(c)`,
`determiningLinks`; `#n ≤ 3`, `L ≥ 2`): for `‖A'‖_∞ < c_av` and a bare bond `b ∉ 𝖣_k(c)`,
`Q_k(𝐔)(c, b) = 0`. -/
theorem flatComplexAveraging_linearKernel_eq_zero (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (N : ℕ) [NeZero N] (m k : ℕ) {A' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L)
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    {b : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι}
    (hb : b ∉ determiningLinks L N m k c) :
    Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))).restrictScalars ℝ) c b =
      0 := by
  rw [← (hasFDerivAt_flatStraightenedIterate_zero L hn hL N m k k le_rfl hA').fderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [_root_.zero_apply, measuredKernelOfCLM_one_restrictScalars_apply]
  have hdef0 := (flatComplexAveraging_iterates L hn hL N m k k le_rfl hA' (A := 0)
    (by rw [norm_zero]; exact (norm_nonneg A').trans_lt hA')).1
  have hd := (differentiableAt_straightenedIterate m k _ _ hdef0).comp
    (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))
    ((differentiableAt_id (𝕜 := ℂ) (x := (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))))
      |>.const_smul ((L : ℝ) ^ k)⁻¹)
  have hc := (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N m)) ι ↦ tracelessSubmodule n)
      c).hasFDerivAt.comp (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) hd.hasFDerivAt
  have hline : HasDerivAt (fun t : ℂ ↦ t • (Pi.single b v :
      Form ι n (ι → ZMod (towerSize L N (m + k))))) (Pi.single b v) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const
      (Pi.single b v : Form ι n (ι → ZMod (towerSize L N (m + k))))
  have h := hc.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hconst : ((fun X ↦ straightenedIterate L N m k
      (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)) (((L : ℝ) ^ k)⁻¹ • X) c) ∘
        fun t : ℂ ↦ t • (Pi.single b v : Form ι n (ι → ZMod (towerSize L N (m + k))))) =
      fun _ ↦ straightenedIterate L N m k
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
          (((L : ℝ) ^ k)⁻¹ • (0 : Form ι n (ι → ZMod (towerSize L N (m + k))))) c := by
    funext t
    refine straightenedIterate_congr m k _ fun l hl ↦ ?_
    have hle : l ≠ b := fun hle ↦ hb (hle ▸ hl)
    simp [hle]
  have h' := h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ (congrFun hconst t).symm)
  exact h'.unique (hasDerivAt_const _ _)

end Flat

end LatticeGauge.LargeField
