/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingIterates

/-!
# Holomorphy of the complex bases and of the straightened iterates

YM3/YM3_main.tex @5d883a6, prop:flat-complex-averaging (i)–(ii) (L18806–18817): the holomorphy
clauses ("They are holomorphic in `A'`", "`B_n` is holomorphic", "defined and jointly
holomorphic") and `d_A 𝒬_k(𝐔; 0) = Q_k(𝐔)` with `Q_k(𝐔) = η 𝐐(W_{k-1}) ⋯ 𝐐(W_0)`,
`𝐐(W) = d_a 𝒬¹(W, 0)` (eq:flat-averaging-products L18785–18797, L18752; proof L19107–19110,
L19197–19200):

* `mem_determiningLinks_towerIndex`: every link of level `m + k` is a determining link of the
  link of level `m` at the block of its initial site, in its direction;
* `analyticAt_coe_complexLevelAverage`: along holomorphic families of unit fields, the `k`-fold
  complex average is holomorphic at every point where it is defined at every link (each step is
  I-3-55's holomorphy, `analyticAt_coe_complexBlockAverage`);
* `analyticAt_coe_straightenedIterate`: the same for the straightened iterates in `(U, a)` (each
  step is lem:one-step-straightening's joint holomorphy, `analyticAt_straighteningStep`);
* `straightenedLinearization`: the ordered product `𝐐(W_{k-1}) ⋯ 𝐐(W_0)` along `W_n = 𝓜^n 𝐔`
  (data), and `hasFDerivAt_straightenedIterate`: the chain rule at `a = 0` (`𝒬¹(W, 0) = 0`);
* `flatComplexAveraging_bases_analyticOnNhd`: (i), `W_j` and `B_j = i⁻¹ log W_j` are holomorphic
  in `A'` on `‖A'‖_∞ < c_♯`;
* `analyticOnNhd_smul_straighteningStep_of_flatAverage`: joint analyticity and a geometric
  normalized defect at the actual varying flat backgrounds;
* `flatComplexAveraging_iterates_analyticOnNhd`: (ii), the iterates are jointly holomorphic in
  `(A', A)` on `‖A'‖_∞, ‖A‖_∞ < c_av`, from the shared host sequence theorem;
* `hasFDerivAt_flatStraightenedIterate_zero`: (ii), `d_A 𝒬_j(𝐔; 0) = η 𝐐(W_{j-1}) ⋯ 𝐐(W_0)`
  at `𝐔 = e^{iηA'}`, `‖A'‖_∞ < c_av`.

As in `FlatAveragingBases` and `FlatAveragingIterates`: `#n ≤ 3`, `L ≥ 2`, `A', A` on the
level-`(m + j)` torus, `η = L^{-k}`, `j ≤ k`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

section Tower

variable {ι A : Type*} [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N]

/-- **The determining sets cover the links** (YM3 L1196–1199): a link `l` of level `m + k` lies in
`𝖣_k(c)` for the link `c` of level `m` at the block of `l₋`, in the direction of `l` (a step of
the finer torus moves the block by at most one step, `towerIndex_add_single_eq_or`). -/
theorem mem_determiningLinks_towerIndex (m k : ℕ)
    (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
    l ∈ determiningLinks L N m k ⟨towerIndex L N (m + k) m l.site, l.dir⟩ :=
  mem_determiningLinks.2 ⟨Or.inl rfl,
    towerIndex_add_single_eq_or (Nat.le_add_right m k) l.site l.dir⟩

variable [Fintype ι] [CStarAlgebra A] [Nontrivial A] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **The `k`-fold complex average is holomorphic** (YM3 L1219–1230 with I-3-55's holomorphy at
every step): along a family of unit fields holomorphic at `p`, at a point `p` where the iterate
is defined at every link of level `m`. -/
theorem analyticAt_coe_complexLevelAverage (m : ℕ) : ∀ (k : ℕ)
    (U : E → LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ) {p : E},
    (∀ l, AnalyticAt ℂ (fun q ↦ (U q l : A)) p) →
    (∀ c, complexLevelAverageDefined A L N m k (U p) c) →
    ∀ c, AnalyticAt ℂ (fun q ↦ (complexLevelAverage L N m k (U q) c : A)) p
  | 0, _, _, hU, _, c => hU c
  | k + 1, U, _, hU, hdef, c =>
    analyticAt_coe_complexLevelAverage m k
      (fun q ↦ complexBlockAverage L (towerSize L N (m + k)) (U q))
      (fun l ↦ analyticAt_coe_complexBlockAverage (N := towerSize L N (m + k)) U hU
        (((complexLevelAverageDefined_succ m k _ _).1
          (hdef ⟨towerIndex L N (m + k) m l.site, l.dir⟩)).1 l
            (mem_determiningLinks_towerIndex m k l)))
      (fun c' ↦ ((complexLevelAverageDefined_succ m k _ _).1 (hdef c')).2) c

end Tower

namespace LargeField

open scoped Matrix.Norms.L2Operator

section Linearization

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] (L N : ℕ)

/-- **The linearized straightened iterates** `𝐐(W_{k-1}) ⋯ 𝐐(W_0)` (eq:flat-averaging-products,
YM3 L18785–18793; `𝐐(W) = d_a 𝒬¹(W, 0)`, L18752) along the complex averages `W_n = 𝓜^n 𝐔`, from
level `m + k` to level `m`, finest step first (the recursion of `straightenedIterate`); YM3's
`Q_k(𝐔)` is `η` times it. -/
noncomputable def straightenedLinearization (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) →
      Form ι n (ι → ZMod (towerSize L N (m + k))) →L[ℂ] Form ι n (ι → ZMod (towerSize L N m))
  | 0 => fun _ ↦ ContinuousLinearMap.id ℂ _
  | k + 1 => fun U ↦ (straightenedLinearization m k
      (complexBlockAverage L (towerSize L N (m + k)) U)).comp
        (fderiv ℂ (straighteningStep L (towerSize L N (m + k)) U) 0)

end Linearization

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [Nonempty n] in
/-- The coordinates of a form are holomorphic (continuous linear) functions of the form. -/
theorem analyticAt_coe_apply {N' : ℕ} [NeZero N'] (l : LatticeLink (ι → ZMod N') ι)
    (p : Form ι n (ι → ZMod N')) :
    AnalyticAt ℂ (fun q : Form ι n (ι → ZMod N') ↦ (q l : Matrix n n ℂ)) p :=
  ((tracelessSubmodule n).subtypeL.comp (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : LatticeLink (ι → ZMod N') ι ↦ tracelessSubmodule n) l)).analyticAt p

omit [Nonempty n] in
/-- The coordinates of a real multiple of a form are holomorphic functions of the form. -/
theorem analyticAt_coe_smul_self {N' : ℕ} [NeZero N'] (η : ℝ) (l : LatticeLink (ι → ZMod N') ι)
    (p : Form ι n (ι → ZMod N')) :
    AnalyticAt ℂ (fun q : Form ι n (ι → ZMod N') ↦ ((η • q) l : Matrix n n ℂ)) p := by
  refine ((analyticAt_coe_apply l p).fun_const_smul (c := (η : ℂ))).congr
    (Filter.Eventually.of_forall fun q ↦ ?_)
  simp [Complex.coe_smul]

omit [Fintype ι] [LinearOrder ι] [Nonempty n] in
/-- Along a family of forms with holomorphic coordinates, the links of the exponential field are
holomorphic. -/
theorem analyticAt_coe_expField_of {X : Type*} (G : E → LatticeLink X ι → Matrix n n ℂ)
    {p : E} (hG : ∀ l, AnalyticAt ℂ (fun q ↦ G q l) p) (l : LatticeLink X ι) :
    AnalyticAt ℂ (fun q ↦ (expField (G q) l : Matrix n n ℂ)) p := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have h1 : AnalyticAt ℂ (fun q ↦ exp (Complex.I • G q l)) p :=
    (exp_analytic (𝕂 := ℂ) _).comp ((hG l).fun_const_smul (c := Complex.I))
  exact h1.congr (Filter.Eventually.of_forall fun q ↦ (coe_expField (G q) l).symm)

omit [Nonempty n] in
/-- The links of `e^{iηA}` are holomorphic functions of the form `A`. -/
theorem analyticAt_coe_expField_smul_self {N' : ℕ} [NeZero N'] (η : ℝ)
    (l : LatticeLink (ι → ZMod N') ι) (p : Form ι n (ι → ZMod N')) :
    AnalyticAt ℂ (fun q : Form ι n (ι → ZMod N') ↦
      (expField (fun l ↦ ((η • q) l : Matrix n n ℂ)) l : Matrix n n ℂ)) p :=
  analyticAt_coe_expField_of (fun (q : Form ι n (ι → ZMod N')) (l : LatticeLink (ι → ZMod N') ι) ↦
    ((η • q) l : Matrix n n ℂ))
    (fun l' ↦ analyticAt_coe_smul_self η l' p) l

omit [Nonempty n] in
/-- The links of `e^{iηA'}` are holomorphic functions of the pair `(A', A)`. -/
theorem analyticAt_coe_expField_smul_fst {N' : ℕ} [NeZero N'] (η : ℝ)
    (l : LatticeLink (ι → ZMod N') ι) (p : Form ι n (ι → ZMod N') × Form ι n (ι → ZMod N')) :
    AnalyticAt ℂ (fun q : Form ι n (ι → ZMod N') × Form ι n (ι → ZMod N') ↦
      (expField (fun l ↦ ((η • q.1) l : Matrix n n ℂ)) l : Matrix n n ℂ)) p :=
  analyticAt_coe_expField_of
    (fun (q : Form ι n (ι → ZMod N') × Form ι n (ι → ZMod N')) (l : LatticeLink (ι → ZMod N') ι) ↦
      ((η • q.1) l : Matrix n n ℂ))
    (fun l' ↦ (analyticAt_coe_smul_self η l' p.1).comp analyticAt_fst) l

omit [Nonempty n] in
/-- The coordinates of `η A` are holomorphic functions of the pair `(A', A)`. -/
theorem analyticAt_coe_smul_snd {N' : ℕ} [NeZero N'] (η : ℝ)
    (l : LatticeLink (ι → ZMod N') ι) (p : Form ι n (ι → ZMod N') × Form ι n (ι → ZMod N')) :
    AnalyticAt ℂ (fun q : Form ι n (ι → ZMod N') × Form ι n (ι → ZMod N') ↦
      ((η • q.2) l : Matrix n n ℂ)) p :=
  (analyticAt_coe_smul_self η l p.2).comp analyticAt_snd

section Generic

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straightened iterates are jointly holomorphic** (YM3 L18780–18784 with
lem:one-step-straightening's joint holomorphy and I-3-55's at every step): along families of unit
fields `U` and forms `a` holomorphic at `p`, at a point where the iterates are defined at every
link of level `m`. -/
theorem analyticAt_coe_straightenedIterate (m : ℕ) : ∀ (k : ℕ)
    (U : E → LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (a : E → Form ι n (ι → ZMod (towerSize L N (m + k)))) {p : E},
    (∀ l, AnalyticAt ℂ (fun q ↦ (U q l : Matrix n n ℂ)) p) →
    (∀ l, AnalyticAt ℂ (fun q ↦ (a q l : Matrix n n ℂ)) p) →
    (∀ c, straightenedIterateDefined L N m k (U p) (a p) c) →
    ∀ c, AnalyticAt ℂ (fun q ↦ (straightenedIterate L N m k (U q) (a q) c : Matrix n n ℂ)) p
  | 0, _, _, _, _, ha, _, c => ha c
  | k + 1, U, a, p, hU, ha, hdef, c => by
    have hstep (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
        straighteningStepDefined L (towerSize L N (m + k)) (U p) (a p) l :=
      (hdef ⟨towerIndex L N (m + k) m l.site, l.dir⟩).1 l (mem_determiningLinks_towerIndex m k l)
    exact analyticAt_coe_straightenedIterate m k
      (fun q ↦ complexBlockAverage L (towerSize L N (m + k)) (U q))
      (fun q ↦ straighteningStep L (towerSize L N (m + k)) (U q) (a q))
      (fun l ↦ analyticAt_coe_complexBlockAverage (N := towerSize L N (m + k)) U hU (hstep l).1)
      (fun l ↦ ((tracelessSubmodule n).subtypeL.analyticAt _).comp
        (analyticAt_straighteningStep L U a hU ha (hstep l)))
      (fun c' ↦ (hdef c').2) c

/-- **The chain rule of the straightened iterates at `a = 0`** (YM3 L19197–19200: "Since
`a_n = 0` at `A = 0`, the chain rule gives eq:flat-averaging-products"): where the iterates of
`a = 0` are defined at every link of level `m`, `a ↦ 𝒬_k(U; a)` has derivative
`𝐐(W_{k-1}) ⋯ 𝐐(W_0)` at `0`. -/
theorem hasFDerivAt_straightenedIterate (m : ℕ) : ∀ (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ),
    (∀ c, straightenedIterateDefined L N m k U 0 c) →
    HasFDerivAt (straightenedIterate L N m k U) (straightenedLinearization L N m k U) 0
  | 0, _, _ => hasFDerivAt_id 0
  | k + 1, U, hdef => by
    have hstep (l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :
        straighteningStepDefined L (towerSize L N (m + k)) U 0 l :=
      (hdef ⟨towerIndex L N (m + k) m l.site, l.dir⟩).1 l (mem_determiningLinks_towerIndex m k l)
    have h0 : straighteningStep L (towerSize L N (m + k)) U 0 = 0 :=
      funext fun l ↦ straighteningStep_zero L U l
    have hd : DifferentiableAt ℂ (straighteningStep L (towerSize L N (m + k)) U) 0 :=
      differentiableAt_pi.2 fun l ↦ (analyticAt_straighteningStep L
        (fun _ : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))) ↦ U) id
        (fun _ ↦ analyticAt_const)
        (fun l' ↦ analyticAt_coe_apply (n := n) l'
          (0 : Form ι n (ι → ZMod (towerSize L N (m + (k + 1)))))) (hstep l)).differentiableAt
    have ih := hasFDerivAt_straightenedIterate m k
      (complexBlockAverage L (towerSize L N (m + k)) U) fun c ↦
        (congrArg (fun a ↦ straightenedIterateDefined L N m k
          (complexBlockAverage L (towerSize L N (m + k)) U) a c) h0).mp (hdef c).2
    have ih' : HasFDerivAt (straightenedIterate L N m k
        (complexBlockAverage L (towerSize L N (m + k)) U))
        (straightenedLinearization L N m k (complexBlockAverage L (towerSize L N (m + k)) U))
        (straighteningStep L (towerSize L N (m + k)) U 0) := by
      rw [h0]; exact ih
    exact ih'.comp (0 : Form ι n (ι → ZMod (towerSize L N (m + (k + 1))))) hd.hasFDerivAt

end Generic

section Flat

variable (L : ℕ) [NeZero L]

/-- **prop:flat-complex-averaging (i), holomorphy** (YM3 L18807–18809, proof L19092–19110;
`#n ≤ 3`, `L ≥ 2`): on `‖A'‖_∞ < c_♯` (`flatSharpRadius`), with `η = L^{-k}`, `j ≤ k`, the
complex averages `W_j = 𝓜^j (e^{iηA'})` and their logarithms `B_j = i⁻¹ log W_j`
(`flatComplexAveraging_bases`) are holomorphic in `A'` at every link. -/
theorem flatComplexAveraging_bases_analyticOnNhd (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ)
    [NeZero N] (m j k : ℕ) (hjk : j ≤ k) (l : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    AnalyticOnNhd ℂ (fun A : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (complexLevelAverage L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ))
        l : Matrix n n ℂ)) (Metric.ball 0 (flatSharpRadius (Fintype.card ι) L)) ∧
    AnalyticOnNhd ℂ (fun A : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (-Complex.I) • seriesLog ℂ (complexLevelAverage L N m j
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ)) l : Matrix n n ℂ))
      (Metric.ball 0 (flatSharpRadius (Fintype.card ι) L)) := by
  have hW : AnalyticOnNhd ℂ (fun A : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (complexLevelAverage L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ))
        l : Matrix n n ℂ)) (Metric.ball 0 (flatSharpRadius (Fintype.card ι) L)) :=
    fun A₀ hA₀ ↦ analyticAt_coe_complexLevelAverage m j
      (fun A : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
        expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A) l : Matrix n n ℂ))
      (fun l' ↦ analyticAt_coe_expField_smul_self ((L : ℝ) ^ k)⁻¹ l' A₀)
      (flatComplexAveraging_bases L hn hL N m j k hjk (mem_ball_zero_iff.1 hA₀)).1 l
  refine ⟨hW, fun A₀ hA₀ ↦ ?_⟩
  obtain ⟨-, B, -, hWB, hB⟩ :=
    flatComplexAveraging_bases L hn hL N m j k hjk (mem_ball_zero_iff.1 hA₀)
  have hr16 : straighteningRadius (Fintype.card ι) L ≤ 1 / 16 :=
    (straighteningRadius_le_min _ L).1.trans (averageLogRadius_le _ L)
  have hD := flatBaseConstant_pos (Fintype.card ι) L
  have hA₁ : ‖A₀‖ < straighteningRadius (Fintype.card ι) L /
      (16 * flatBaseConstant (Fintype.card ι) L) :=
    (mem_ball_zero_iff.1 hA₀).trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hA₁
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hθ : ((L : ℝ) ^ k)⁻¹ * L ^ j ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact pow_le_pow_right₀ hL1 hjk
  have hB' : ‖B‖ < Real.log 2 := by
    have h1 : flatBaseConstant (Fintype.card ι) L * L ^ j * ((L : ℝ) ^ k)⁻¹ * ‖A₀‖ ≤
        flatBaseConstant (Fintype.card ι) L * ‖A₀‖ := by
      have := mul_le_mul_of_nonneg_left hθ (mul_nonneg hD.le (norm_nonneg A₀))
      linarith only [this, show flatBaseConstant (Fintype.card ι) L * L ^ j * ((L : ℝ) ^ k)⁻¹ *
        ‖A₀‖ = flatBaseConstant (Fintype.card ι) L * ‖A₀‖ * (((L : ℝ) ^ k)⁻¹ * L ^ j) by ring]
    linarith [Real.log_two_gt_d9]
  have hlt : ‖(complexLevelAverage L N m j
      (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A₀) l : Matrix n n ℂ)) l : Matrix n n ℂ) - 1‖ < 1 := by
    rw [hWB]
    refine (norm_coe_expField_sub_one_le (Z := fun l ↦ (B l : Matrix n n ℂ)) (ρ := ‖B‖)
      (fun l ↦ norm_le_pi_norm B l) l).1.trans_lt ?_
    have := (Real.exp_lt_exp.2 hB').trans_eq (Real.exp_log two_pos)
    linarith
  exact ((analyticOnNhd_seriesLog ℂ _ (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt)).comp
    (hW A₀ hA₀)).fun_const_smul (c := -Complex.I)

/-- The normalized straightening step at a varying flat complex average. The bare
background parameter is retained, and the defect decays geometrically in the level. -/
theorem analyticOnNhd_smul_straighteningStep_of_flatAverage
    (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ) [NeZero N]
    (m j k s : ℕ) (hjk : j ≤ k) (hs : s < j) {r : ℝ} (hr : 0 < r)
    (hsharp : r ≤ flatSharpRadius (Fintype.card ι) L) :
    let η := ((L : ℝ) ^ k)⁻¹
    let θ := fun t : ℕ ↦ η * (L : ℝ) ^ (j - t)
    let c := (straighteningKernelConstant (Fintype.card ι) L *
      flatBaseConstant (Fintype.card ι) L +
      straighteningRemainderConstant (Fintype.card ι) L) * r / L
    let U' := fun A' : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      cast (by rw [show m + s + 1 + (j - (s + 1)) = m + j by omega])
        (expField fun l ↦ ((η • A') l : Matrix n n ℂ))
    let f := fun p : Form ι n (ι → ZMod (towerSize L N (m + j))) ×
        Form ι n (ι → ZMod (towerSize L N (m + s + 1))) ↦
      (p.1, (θ s)⁻¹ • straighteningStep L (towerSize L N (m + s))
        (complexLevelAverage L N (m + s + 1) (j - (s + 1)) (U' p.1)) (θ (s + 1) • p.2))
    AnalyticOnNhd ℂ f (Metric.ball 0 r) ∧
      ∀ p ∈ Metric.ball 0 r, ‖f p‖ ≤ (1 + c * ((L : ℝ)⁻¹) ^ (s + 1)) * ‖p‖ := by
  intro η θ c U' f
  let S := Form ι n (ι → ZMod (towerSize L N (m + j))) ×
    Form ι n (ι → ZMod (towerSize L N (m + s + 1)))
  let D := flatBaseConstant (Fintype.card ι) L
  let H := straighteningRemainderConstant (Fintype.card ι) L
  let Q := straighteningKernelConstant (Fintype.card ι) L
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hD : 0 < D := flatBaseConstant_pos _ L
  have hQ : 0 ≤ Q := by dsimp only [Q, straighteningKernelConstant]; positivity
  have hH : 0 ≤ H := by dsimp only [H, straighteningRemainderConstant]; positivity
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hθ : 0 < θ (s + 1) := by dsimp only [θ, η]; positivity
  have hθe : θ (s + 1) ≤ ((L : ℝ)⁻¹) ^ (s + 1) := by
    rw [inv_pow, ← one_div]
    apply (le_div_iff₀ (pow_pos hL0 _)).2
    calc θ (s + 1) * L ^ (s + 1) = η * L ^ j := by
          dsimp only [θ]
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
      _ ≤ 1 := by
        dsimp only [η]
        rw [inv_mul_le_iff₀ (pow_pos hL0 k), mul_one]
        exact pow_le_pow_right₀ hL1 hjk
  have hθle : θ (s + 1) ≤ 1 := hθe.trans
    (pow_le_one₀ (inv_nonneg.2 hL0.le) (inv_le_one_of_one_le₀ hL1))
  have hrec : L * θ (s + 1) = θ s := by
    dsimp only [θ]
    rw [show j - s = j - (s + 1) + 1 by omega, pow_succ]
    ring
  have hrst : r < straighteningRadius (Fintype.card ι) L := by
    have hb := hsharp.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hp := straighteningRadius_pos (Fintype.card ι) L
    linarith
  have hcast_norm {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
      (A : Form ι n (ι → ZMod a)) :
      ‖cast (congrArg (fun q ↦ Form ι n (ι → ZMod q)) h) A‖ = ‖A‖ := by
    subst b
    rfl
  have hcast_exp {a b : ℕ} (h : a = b) (A : Form ι n (ι → ZMod a)) :
      cast (congrArg (fun q ↦ LatticeLink (ι → ZMod q) ι → (Matrix n n ℂ)ˣ) h)
        (expField fun l ↦ ((η • A) l : Matrix n n ℂ)) =
      expField (fun l ↦ ((η • cast (congrArg (fun q ↦ Form ι n (ι → ZMod q)) h) A) l :
        Matrix n n ℂ)) := by
    subst b
    rfl
  have hcast_analytic {a b : ℕ} [NeZero a] [NeZero b] (h : a = b)
      (A : S → Form ι n (ι → ZMod a)) {p : S} (hA : AnalyticAt ℂ A p) :
      AnalyticAt ℂ (fun q ↦ cast (congrArg (fun t ↦ Form ι n (ι → ZMod t)) h) (A q)) p := by
    subst b
    exact hA
  have ht : towerSize L N (m + j) = towerSize L N (m + s + 1 + (j - (s + 1))) := by
    congr 1
    omega
  let At := fun A' : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
    cast (congrArg (fun q ↦ Form ι n (ι → ZMod q)) ht) A'
  have hAt (A') : ‖At A'‖ = ‖A'‖ := hcast_norm ht A'
  have he (A') : U' A' = expField (fun l ↦ ((η • At A') l : Matrix n n ℂ)) :=
    hcast_exp ht A'
  have HB (A' : Form ι n (ι → ZMod (towerSize L N (m + j)))) (hA' : ‖A'‖ < r) :=
    flatComplexAveraging_bases L hn hL N (m + s + 1) (j - (s + 1)) k (by omega)
      (A := At A') (by rw [hAt]; exact hA'.trans_le hsharp)
  have HP (p : Form ι n (ι → ZMod (towerSize L N (m + j))) ×
      Form ι n (ι → ZMod (towerSize L N (m + s + 1))))
      (hp : p ∈ Metric.ball 0 r) :
      ‖p.1‖ < r ∧ ‖p.2‖ < r := by
    have hh := mem_ball_zero_iff.1 hp
    rw [Prod.norm_def] at hh
    exact max_lt_iff.1 hh
  have Hstep (p : Form ι n (ι → ZMod (towerSize L N (m + j))) ×
      Form ι n (ι → ZMod (towerSize L N (m + s + 1)))) (hp : p ∈ Metric.ball 0 r) :
      ∃ B : Form ι n (ι → ZMod (towerSize L N (m + s + 1))),
        complexLevelAverage L N (m + s + 1) (j - (s + 1)) (U' p.1) =
          expField (fun l ↦ (B l : Matrix n n ℂ)) ∧
        ‖B‖ ≤ D * θ (s + 1) * ‖p.1‖ ∧
        ‖B‖ < straighteningRadius (Fintype.card ι) L := by
    obtain ⟨_, B, _, hB, hBn⟩ := HB p.1 (HP p hp).1
    have hBn' : ‖B‖ ≤ D * θ (s + 1) * ‖p.1‖ := by
      rw [hAt] at hBn
      exact hBn.trans_eq (by dsimp only [D, θ]; ring)
    refine ⟨B, (congrArg (complexLevelAverage L N (m + s + 1) (j - (s + 1)))
      (he p.1)).trans hB, hBn', ?_⟩
    have hb := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hθle hD.le) (norm_nonneg p.1)
    have hsmall := (HP p hp).1.trans_le (hsharp.trans (min_le_right _ _))
    change ‖p.1‖ < straighteningRadius (Fintype.card ι) L / (16 * D) at hsmall
    rw [lt_div_iff₀ (by positivity)] at hsmall
    nlinarith only [hBn', hb, hsmall, mul_nonneg hD.le (norm_nonneg p.1)]
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · refine AnalyticAt.prod ?_ ?_
    · exact analyticAt_fst
    · apply AnalyticAt.fun_const_smul
      refine analyticAt_pi_iff.2 fun l ↦ ?_
      have hAt' : AnalyticAt ℂ (fun q : S ↦ At q.1) p :=
        hcast_analytic ht (fun q : S ↦ q.1) analyticAt_fst
      have hU (l') : AnalyticAt ℂ (fun q ↦ (U' q.1 l' : Matrix n n ℂ)) p := by
        have hh := analyticAt_coe_expField_of
          (fun (q : S) l ↦ ((η • At q.1) l : Matrix n n ℂ))
          (fun l ↦ (analyticAt_coe_smul_self η l (At p.1)).comp
            (f := fun q : S ↦ At q.1) hAt') l'
        exact hh.congr (Filter.Eventually.of_forall fun q ↦
          (congrArg (fun V ↦ (V l' : Matrix n n ℂ)) (he q.1)).symm)
      have hd := (HB p.1 (HP p hp).1).1
      have hd' : ∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N (m + s + 1)
          (j - (s + 1)) (U' p.1) c := by
        exact (congrArg (fun V ↦ ∀ c, complexLevelAverageDefined (Matrix n n ℂ) L N
          (m + s + 1) (j - (s + 1)) V c) (he p.1)).mpr hd
      have hW (l') := analyticAt_coe_complexLevelAverage (m + s + 1) (j - (s + 1))
        (fun q : S ↦ U' q.1) hU hd' l'
      obtain ⟨B, hB, _, hBr⟩ := Hstep p hp
      have hnorm : ‖θ (s + 1) • p.2‖ < straighteningRadius (Fintype.card ι) L := by
        rw [norm_smul, Real.norm_of_nonneg hθ.le]
        exact ((mul_le_of_le_one_left (norm_nonneg p.2) hθle).trans_lt (HP p hp).2).trans hrst
      apply analyticAt_straighteningStep L
        (fun q : S ↦ complexLevelAverage L N (m + s + 1) (j - (s + 1)) (U' q.1))
        (fun q : S ↦ θ (s + 1) • q.2) hW
        (fun l' ↦ (analyticAt_coe_smul_self (θ (s + 1)) l' p.2).comp analyticAt_snd)
      exact (congrArg (fun V ↦ straighteningStepDefined L (towerSize L N (m + s)) V
        (θ (s + 1) • p.2) l) hB).mpr ((oneStepStraightening_bounds L hBr hnorm).1 l)
  · obtain ⟨B, hB, hBn, hBr⟩ := Hstep p hp
    have hscale : θ (s + 1) * r ≤ straighteningRadius (Fintype.card ι) L :=
      (mul_le_of_le_one_left hr.le hθle).trans hrst.le
    have hb := (analyticOnNhd_smul_straighteningStep_of_expField L B hBr hθ hscale).2
      p.2 (mem_ball_zero_iff.2 (HP p hp).2)
    have hdefect : Q * ‖B‖ + H * θ (s + 1) * r ≤ (Q * D + H) * r * θ (s + 1) := by
      have hh := mul_le_mul_of_nonneg_left hBn hQ
      have hh' := mul_le_mul_of_nonneg_left (HP p hp).1.le
        (mul_nonneg (mul_nonneg hQ hD.le) hθ.le)
      dsimp only [Q, H] at hh hh' ⊢
      nlinarith only [hh, hh']
    have hd₀ : (Q * ‖B‖ + H * θ (s + 1) * r) / L ≤ c * θ (s + 1) :=
      (div_le_div_of_nonneg_right hdefect hL0.le).trans_eq
        (by dsimp only [c, Q, D, H]; ring)
    have hd := hd₀.trans (mul_le_mul_of_nonneg_left hθe hc)
    change max ‖p.1‖ ‖(θ s)⁻¹ • straighteningStep L (towerSize L N (m + s))
      (complexLevelAverage L N (m + s + 1) (j - (s + 1)) (U' p.1)) (θ (s + 1) • p.2)‖ ≤ _
    refine max_le ?_ ?_
    · have heps : 0 ≤ ((L : ℝ)⁻¹) ^ (s + 1) := by positivity
      exact (le_max_left ‖p.1‖ ‖p.2‖).trans
        (le_mul_of_one_le_left (norm_nonneg p) (le_add_of_nonneg_right (mul_nonneg hc heps)))
    · rw [hB, ← hrec]
      exact hb.trans ((mul_le_mul_of_nonneg_right (add_le_add le_rfl hd)
        (norm_nonneg p.2)).trans (mul_le_mul_of_nonneg_left
          (le_max_right ‖p.1‖ ‖p.2‖) (by positivity)))

/-- **prop:flat-complex-averaging (ii), joint holomorphy** (YM3 L18813–18814, proof L19197–19198;
`#n ≤ 3`, `L ≥ 2`): on `‖A'‖_∞, ‖A‖_∞ < c_av` (`flatAveragingRadius`), with `η = L^{-k}`,
`j ≤ k`, the straightened iterates `𝒬_j(e^{iηA'}; A)` (`a_0 = η A`, at the bases `W_n`) are
jointly holomorphic in `(A', A)` at every link. -/
theorem flatComplexAveraging_iterates_analyticOnNhd (hn : Fintype.card n < 4) (hL : 2 ≤ L)
    (N : ℕ) [NeZero N] (m j k : ℕ) (hjk : j ≤ k) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    AnalyticOnNhd ℂ (fun p : Form ι n (ι → ZMod (towerSize L N (m + j))) ×
        Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      (straightenedIterate L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • p.1) l : Matrix n n ℂ))
        (((L : ℝ) ^ k)⁻¹ • p.2) c : Matrix n n ℂ))
      (Metric.ball 0 (flatAveragingRadius (Fintype.card ι) L) ×ˢ
        Metric.ball 0 (flatAveragingRadius (Fintype.card ι) L)) := by
  intro p hp
  let r₀ := flatAveragingRadius (Fintype.card ι) L
  have hpn : ‖p‖ < r₀ := by
    rw [Prod.norm_def]
    exact max_lt (mem_ball_zero_iff.1 hp.1) (mem_ball_zero_iff.1 hp.2)
  let x := (‖p‖ + r₀) / 2
  let R := 2 * x
  have hr₀ : 0 < r₀ := (norm_nonneg p).trans_lt hpn
  have hx : x < r₀ := by dsimp only [x]; linarith
  have hpx : ‖p‖ < x := by dsimp only [x]; linarith
  have hx₀ : 0 < x := (norm_nonneg p).trans_lt hpx
  have hR : 0 < R := by dsimp only [R]; positivity
  have hRsharp : R ≤ flatSharpRadius (Fintype.card ι) L := by
    have hb : r₀ ≤ flatSharpRadius (Fintype.card ι) L / 4 :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [R]
    linarith
  let D := flatBaseConstant (Fintype.card ι) L
  let Q := straighteningKernelConstant (Fintype.card ι) L
  let H := straighteningRemainderConstant (Fintype.card ι) L
  let η := ((L : ℝ) ^ k)⁻¹
  let θ := fun s : ℕ ↦ η * (L : ℝ) ^ (j - s)
  let ε := fun s : ℕ ↦ ((L : ℝ)⁻¹) ^ (s + 1)
  let γ := (Q * D + H) * R / L
  let U := fun A' : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
    expField (fun l ↦ ((η • A') l : Matrix n n ℂ))
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hc : 0 ≤ γ := by
    dsimp only [γ, Q, D, H, straighteningKernelConstant, straighteningRemainderConstant]
    have := (flatBaseConstant_pos (Fintype.card ι) L).le
    positivity
  have hθ (s : ℕ) : 0 < θ s := by dsimp only [θ, η]; positivity
  have hε₀ (s : ℕ) : 0 ≤ ε s := by dsimp only [ε]; positivity
  have hgeom : (L : ℝ)⁻¹ < 1 := (inv_lt_one₀ hL0).2 (by linarith)
  have hε : Summable ε :=
    (summable_geometric_of_lt_one (inv_nonneg.2 hL0.le) hgeom).comp_injective
      (fun a b h ↦ Nat.add_right_cancel h)
  have hsum : ∑' s, ε s = (L - 1 : ℝ)⁻¹ := by
    dsimp only [ε]
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (inv_nonneg.2 hL0.le) hgeom]
    field_simp
  have hcsmall : γ < Real.log 2 := by
    obtain ⟨_, _, hQ, hH⟩ := flatAveragingRadius_facts (L := L) hx
    change x * (8 * Q * D * L) ≤ Real.log 2 at hQ
    change x * (96 * H * L) ≤ Real.log 2 at hH
    dsimp only [γ, R]
    rw [div_lt_iff₀ hL0]
    by_contra hh
    have hh' : Real.log 2 * L ≤ (Q * D + H) * (2 * x) := not_lt.1 hh
    have hbud : 48 * L * ((Q * D + H) * (2 * x)) ≤ 13 * Real.log 2 := by
      nlinarith only [hQ, hH]
    have hm := (mul_le_mul_of_nonneg_left hh'
      (show 0 ≤ 48 * (L : ℝ) by positivity)).trans hbud
    have hsq : 4 ≤ (L : ℝ) ^ 2 := by nlinarith only [hL2]
    have hlog := Real.log_pos one_lt_two
    have hprod := mul_le_mul_of_nonneg_left hsq hlog.le
    nlinarith only [hm, hprod, hlog]
  have hC : Real.exp (γ * ∑' s, ε s) < 2 := by
    have hsumle : ∑' s, ε s ≤ 1 := by
      rw [hsum]
      exact inv_le_one_of_one_le₀ (by linarith)
    exact (Real.exp_lt_exp.2
      ((mul_le_of_le_one_right hc hsumle).trans_lt hcsmall)).trans_eq (Real.exp_log two_pos)
  have hball : p ∈ Metric.ball 0 (R / Real.exp (γ * ∑' s, ε s)) := by
    rw [mem_ball_zero_iff, lt_div_iff₀ (Real.exp_pos _)]
    have hh := mul_le_mul_of_nonneg_left hC.le (norm_nonneg p)
    dsimp only [R]
    nlinarith only [hh, hpx]
  have HF := analyticOnNhd_smul_straightenedIterate_family (𝕜 := ℂ) (ι := ι) (n := n) (K := j)
    (r := R) (c := γ) m U θ (fun s _ ↦ hθ s) hR hc hε₀ hε (by
      intro s hs
      exact analyticOnNhd_smul_straighteningStep_of_flatAverage L hn hL N m j k s hjk hs
        hR hRsharp)
  have han := (HF 0 (by omega)).1 p hball
  simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self, pow_zero, mul_one, cast_eq,
    θ] at han
  have han' := han.fun_const_smul (c := η * (L : ℝ) ^ j)
  have hη : η * (L : ℝ) ^ j ≠ 0 := (hθ 0).ne'
  simp only [smul_inv_smul₀ hη] at han'
  exact (analyticAt_coe_apply c (straightenedIterate L N m j (U p.1) (η • p.2))).comp
    (f := fun q : Form ι n (ι → ZMod (towerSize L N (m + j))) ×
      Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
        straightenedIterate L N m j (U q.1) (η • q.2)) han'

/-- **prop:flat-complex-averaging (ii), `d_A 𝒬_k(𝐔; 0) = Q_k(𝐔)`** (YM3 L18816–18817, proof
L19197–19200, eq:flat-averaging-products; `#n ≤ 3`, `L ≥ 2`): for `‖A'‖_∞ < c_av`,
`𝐔 = e^{iηA'}`, `η = L^{-k}`, `j ≤ k`, the map `A ↦ 𝒬_j(𝐔; A)` has derivative
`Q_j(𝐔) = η 𝐐(W_{j-1}) ⋯ 𝐐(W_0)` at `A = 0`. -/
theorem hasFDerivAt_flatStraightenedIterate_zero (hn : Fintype.card n < 4) (hL : 2 ≤ L) (N : ℕ)
    [NeZero N] (m j k : ℕ) (hjk : j ≤ k) {A' : Form ι n (ι → ZMod (towerSize L N (m + j)))}
    (hA' : ‖A'‖ < flatAveragingRadius (Fintype.card ι) L) :
    HasFDerivAt (fun A : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      straightenedIterate L N m j (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))
        (((L : ℝ) ^ k)⁻¹ • A))
      (((L : ℝ) ^ k)⁻¹ • straightenedLinearization L N m j
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ))) 0 := by
  have hdef := (flatComplexAveraging_iterates L hn hL N m j k hjk hA' (A := 0)
    (by rw [norm_zero]; exact (norm_nonneg A').trans_lt hA')).1
  rw [smul_zero] at hdef
  have hf : HasFDerivAt (fun A : Form ι n (ι → ZMod (towerSize L N (m + j))) ↦
      ((L : ℝ) ^ k)⁻¹ • A) (((L : ℝ) ^ k)⁻¹ •
        ContinuousLinearMap.id ℂ (Form ι n (ι → ZMod (towerSize L N (m + j))))) 0 :=
    (hasFDerivAt_id (𝕜 := ℂ) (0 : Form ι n (ι → ZMod (towerSize L N (m + j))))).fun_const_smul
      ((L : ℝ) ^ k)⁻¹
  have hg : HasFDerivAt (straightenedIterate L N m j
      (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)))
      (straightenedLinearization L N m j
        (expField fun l ↦ ((((L : ℝ) ^ k)⁻¹ • A') l : Matrix n n ℂ)))
      (((L : ℝ) ^ k)⁻¹ • (0 : Form ι n (ι → ZMod (towerSize L N (m + j))))) := by
    rw [smul_zero]; exact hasFDerivAt_straightenedIterate m j _ hdef
  have h := hg.comp (0 : Form ι n (ι → ZMod (towerSize L N (m + j)))) hf
  refine h.congr_fderiv ?_
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]

end Flat

end LargeField

end LatticeGauge
