/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.TowerLinear
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LocalConstraint
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.UniformDecay

/-!
# The `k`-step background field, uniformly in the volume

T. Bałaban, CMP 102 (1985), Theorem 1 for the `(K + 1)`-fold block average `M^{K+1}` at the flat
field, on the tower of tori `(ℤ/L^{K+1} N)^ι → ⋯ → (ℤ/N)^ι` of `BackgroundField/Tower.lean`, with
constants independent of the volume: the quantitative implicit function theorem for local
constraints (`BackgroundField/LocalConstraint.lean`) applied with the linearised inverse of
`BackgroundField/TowerLinear.lean`.

**The constraint** (`towerConstraintC`): `-i log M^{K+1}(exp (i Z))` on the coarse links
(`iterCoarseLogC`) and the linearised averages of `Z` on the axial trees of the intermediate
levels on the gauge rows (the row matrix `towerRowMatrix`). It vanishes at `0`
(`towerConstraintC_zero`); its linearisation on the axial fields is the constraint matrix
`towerConstraintMatrix` (`fderiv_towerConstraintC_zero_axialEmbed`, through the real coordinates
`map_iterLinearAverageC`, `iterLinearAverageC_eq_matrixAct`); it has range `ρ_K` about the
positions of its rows (`towerRadius`: `ρ_0 = 2 d L + 2 L`, `ρ_{K+1} = ρ_0 + L ρ_K`;
`towerRowMatrix_eq_zero_of_lt`, `iterCoarseLogC_add_single_of_lt`,
`towerConstraintC_add_single_of_lt`); and it is analytic and bounded by `1` on a ball of radius
independent of the volume (`exists_ball_iterCoarseLogC`, by induction on `K` from the one-step
ball and the Cauchy estimate; `exists_ball_towerConstraintC`). The gauge rows vanish exactly on
the tower axial gauge (`forall_towerGauge_eq_zero_iff`, `towerConstraintC_eq_sumElim_iff`): data
`b` on the coarse links and `0` on the gauge rows is the constraint `-i log M^{K+1}(exp (i Z)) = b`
in `towerAxialFields`.

**Counting and inverse.** At most `(K + 1) d e^ρ (2 / (1 - e^{-1}))^d` rows lie within `ρ` of a
site (`card_filter_towerRowPos_le`); the saddle form and the propagator are invertible
(`isUnit_det_towerSaddle`), and the inverse of the linearised equations is bounded in sup norms
uniformly in the volume (`exists_norm_towerSaddleInv_le`, the row sums of the kernels of
`exists_abs_towerSaddle_apply_le`).

**Theorems.** `exists_uniform_towerBackgroundField`: there are `ε, r > 0` and `C ≥ 0`, depending on
`d`, `L`, `K`, `A` and `τ` only, such that on every tower the equations with data `B` on the rows,
`‖B‖ < ε`, have an analytic solution `ξ B` with `‖ξ B‖ ≤ C ‖B‖`, `‖ξ B - K⁻¹ (B, 0)‖ ≤ C ‖B‖²`,
unique in the closed ball of radius `r`. `exists_uniform_towerBackgroundField_axial`: for coarse
data `b` the field `E Y` lies in the tower axial gauge and satisfies the `(K + 1)`-step
constraint `-i log M^{K+1}(exp (i E Y)) = b`.

**Dependence on `K`.** All constants depend on `K`: the coercivity and decay constants of
`TowerLinear` degrade geometrically, the range `ρ_K` grows like `L^K` in the distance of the
finest torus, and the counting bound is exponential in `ρ_K`. Constants uniform in `K` are a
statement in Bałaban's scaled norms (distances in units of `L^K`) and need the multiscale
propagator bounds of CMP 95–96; they are not proved here. The decay of the derivative of `ξ`
at every `B` in the ball is `exists_uniform_towerBackgroundField_decay`
(`BackgroundField/TowerDecay.lean`).
-/

@[expose] public section

open Finset Filter Topology Metric Matrix

universe u

namespace LatticeGauge

variable {ι : Type u} [Fintype ι] [LinearOrder ι]

/-! ### The real coordinates of the linearised `k`-step constraint -/

section Coordinates

variable {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

omit [NeZero L] [NeZero N] in
/-- The real coordinates of the linearised `S`-step average are the real `S`-step average of the
coordinates. -/
theorem map_iterLinearAverageC (φ : A →L[ℝ] ℝ) (S : ℕ)
    (h : LatticeLink (ι → ZMod (towerSize L N S)) ι → A) (c : LatticeLink (ι → ZMod N) ι) :
    φ (iterLinearAverageC A L N S h c) = towerAverage L N S (fun l ↦ φ (h l)) c := by
  induction S with
  | zero => rfl
  | succ S ih =>
    change φ (iterLinearAverageC A L N S (linearAverageC L (towerSize L N S) h) c) =
      towerAverage L N S (Abelian.torusBlockAverage L (towerSize L N S) fun l ↦ φ (h l)) c
    rw [ih]
    exact congrArg (fun F ↦ towerAverage L N S F c) (funext fun c' ↦ map_linearAverageC φ h c')

variable (L N o) in
/-- The row matrix of the tower on the fields of the finest level, written over `L n_K`. -/
noncomputable abbrev towerRowMatrixL (K : ℕ) :
    Matrix (towerRows L N o K) (LatticeLink (ι → ZMod (L * towerSize L N K)) ι) ℝ :=
  towerRowMatrix L N o K

variable (A L N) in
/-- The `(K + 1)`-step constraint on the fields of the finest level, written over `L n_K`. -/
noncomputable abbrev iterCoarseLogCL (K : ℕ) :
    (LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A) → LatticeLink (ι → ZMod N) ι → A :=
  iterCoarseLogC A L N (K + 1)

/-- **The linearised `(K + 1)`-step average is the coarse part of the row matrix.** -/
theorem iterLinearAverageC_eq_matrixAct (K : ℕ)
    (h : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A) (c : LatticeLink (ι → ZMod N) ι) :
    iterLinearAverageC A L N (K + 1) h c = matrixAct (towerRowMatrixL L N o K) h (Sum.inl c) := by
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  have hφ : φ (iterLinearAverageC A L N (K + 1) h c) =
      towerAverage L N (K + 1) (fun l ↦ φ (h l)) c := map_iterLinearAverageC φ (K + 1) h c
  rw [map_sub, hφ, matrixAct_apply, map_sum]
  have e : towerAverage L N (K + 1) (fun l ↦ φ (h l)) c =
      towerRowMap L N o K (fun l ↦ φ (h l)) (Sum.inl c) := rfl
  rw [e, towerRowMap_apply_eq_sum, sub_eq_zero]
  exact sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]

/-- On the axial fields, the row matrix acts as the constraint matrix. -/
theorem matrixAct_towerRowMatrixL_axialEmbed (K : ℕ)
    (y : Abelian.AxialLink L (towerSize L N K) o → A) (r : towerRows L N o K) :
    matrixAct (towerRowMatrixL L N o K) (axialEmbed A L (towerSize L N K) o y) r =
      matrixAct (towerConstraintMatrix L N o K) y r := by
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [map_sub, matrixAct_apply, matrixAct_apply, map_sum, map_sum, sub_eq_zero]
  simp only [map_smul, smul_eq_mul]
  have e : (fun l ↦ φ (axialEmbed A L (towerSize L N K) o y l)) =
      Abelian.axialExtend L (towerSize L N K) o (fun a ↦ φ (y a)) := map_axialEmbed φ y
  have h := sum_axialExtend_eq (o := o) K (fun l v ↦ towerRowMatrixL L N o K r l * v)
    (fun _ ↦ mul_zero _) (fun a ↦ φ (y a))
  refine Eq.trans ?_ h
  exact sum_congr rfl fun l _ ↦ by rw [← e]

end Coordinates

/-! ### The `k`-step constraint with the gauge rows -/

section Constraint

variable {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (A L N o) in
/-- **The constraint of the `(K + 1)`-step background field**: `-i log M^{K+1}(exp (i Z))` on the
coarse links and the linear gauge conditions of the tower on the gauge rows. -/
noncomputable def towerConstraintC (K : ℕ)
    (Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A) : towerRows L N o K → A :=
  Sum.elim (iterCoarseLogCL A L N K Z) (fun r ↦ matrixAct (towerRowMatrixL L N o K) Z (Sum.inr r))

theorem towerConstraintC_zero (K : ℕ) : towerConstraintC A L N o K 0 = 0 := by
  funext r
  rcases r with c | r
  · exact congrFun (iterCoarseLogC_zero_apply (A := A) (L := L) (N := N) (K + 1)) c
  · change matrixAct (towerRowMatrixL L N o K) 0 (Sum.inr r) = 0
    rw [matrixAct_zero]
    rfl

theorem analyticAt_iterCoarseLogCL_zero (K : ℕ) :
    AnalyticAt ℂ (iterCoarseLogCL (ι := ι) A L N K) 0 :=
  analyticAt_iterCoarseLogC_zero (K + 1)

theorem analyticAt_towerConstraintC_apply_zero (K : ℕ) (r : towerRows L N o K) :
    AnalyticAt ℂ (fun Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A ↦
      towerConstraintC A L N o K Z r) 0 := by
  rcases r with c | r
  · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ A)
      c).analyticAt _ |>.comp (analyticAt_iterCoarseLogCL_zero K)
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : towerRows L N o K ↦ A)
      (Sum.inr r)).comp (matrixActCLM ℂ (towerRowMatrixL L N o K))).analyticAt 0

/-- **The linearisation of the constraint on the axial fields is the constraint matrix.** -/
theorem fderiv_towerConstraintC_zero_axialEmbed (K : ℕ)
    (y : Abelian.AxialLink L (towerSize L N K) o → A) :
    fderiv ℂ (towerConstraintC A L N o K) 0 (axialEmbed A L (towerSize L N K) o y) =
      matrixAct (towerConstraintMatrix L N o K) y := by
  have hd : ∀ r, DifferentiableAt ℂ (fun Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A ↦
      towerConstraintC A L N o K Z r) 0 := fun r ↦
    (analyticAt_towerConstraintC_apply_zero K r).differentiableAt
  have hG : towerConstraintC A L N o K = fun Z r ↦ towerConstraintC A L N o K Z r := rfl
  rw [hG, fderiv_pi hd]
  funext r
  rw [ContinuousLinearMap.pi_apply, ← matrixAct_towerRowMatrixL_axialEmbed]
  rcases r with c | r
  · have h₁ := fderiv_apply (analyticAt_iterCoarseLogCL_zero (A := A) (L := L) (N := N)
      K).differentiableAt c
    change fderiv ℂ (fun Z ↦ iterCoarseLogCL A L N K Z c) 0 _ = _
    rw [h₁, ContinuousLinearMap.comp_apply]
    have h₂ : fderiv ℂ (iterCoarseLogCL A L N K) 0 (axialEmbed A L (towerSize L N K) o y) =
        iterLinearAverageC A L N (K + 1) (axialEmbed A L (towerSize L N K) o y) :=
      fderiv_iterCoarseLogC_zero_apply (K + 1) _
    rw [h₂, ContinuousLinearMap.proj_apply, iterLinearAverageC_eq_matrixAct]
  · have hl : (fun Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A ↦
        towerConstraintC A L N o K Z (Sum.inr r)) =
        ⇑((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : towerRows L N o K ↦ A)
          (Sum.inr r)).comp (matrixActCLM ℂ (towerRowMatrixL L N o K))) := rfl
    rw [hl, ContinuousLinearMap.fderiv]
    rfl

end Constraint

/-! ### Locality of the `k`-step constraint -/

section Locality

variable {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (L) in
/-- **The range of the `(K + 1)`-step constraint**: `ρ₀ = 2 d L + 2 L`, `ρ_{K+1} = ρ₀ + L ρ_K`. -/
noncomputable def towerRadius (d : ℕ) : ℕ → ℝ
  | 0 => 2 * d * L + 2 * L
  | K + 1 => (2 * d * L + 2 * L) + L * towerRadius d K

omit [NeZero L] in
theorem towerRadius_nonneg (d K : ℕ) : 0 ≤ towerRadius L d K := by
  induction K with
  | zero => simp only [towerRadius]; positivity
  | succ K ih => simp only [towerRadius]; positivity

omit [NeZero L] in
/-- **The range of the tower in closed form**: `(L - 1) ρ_K = (2 d + 2) L (L^{K+1} - 1)`, i.e.
`ρ_K = (2 d + 2) L (1 + L + ⋯ + L^K)`. -/
theorem sub_one_mul_towerRadius (d K : ℕ) :
    ((L : ℝ) - 1) * towerRadius L d K = (2 * d + 2) * L * ((L : ℝ) ^ (K + 1) - 1) := by
  induction K with
  | zero => simp only [towerRadius]; ring
  | succ K ih =>
    simp only [towerRadius]
    linear_combination (L : ℝ) * ih

omit [NeZero L] in
/-- **The range of the tower in coarse units is bounded uniformly in the depth**: for `L ≥ 2`,
`ρ_K ≤ (2 d + 2) L / (L - 1) · L^{K+1}` (`sub_one_mul_towerRadius`), so `ρ_K / L^{K+1}`, the range
in units of the coarsest lattice, is at most `(2 d + 2) L / (L - 1)` for every `K`. -/
theorem towerRadius_le (hL : 2 ≤ L) (d K : ℕ) :
    towerRadius L d K ≤ (2 * d + 2) * L / (L - 1) * (L : ℝ) ^ (K + 1) := by
  have hL1 : (0 : ℝ) < L - 1 := by
    have : (2 : ℝ) ≤ L := by exact_mod_cast hL
    linarith
  have h := sub_one_mul_towerRadius (L := L) d K
  rw [div_mul_eq_mul_div, le_div_iff₀ hL1, mul_comm, h]
  have : (0 : ℝ) ≤ (2 * d + 2) * L := by positivity
  nlinarith

/-- **The constraint of the tower has finite range** `ρ_K` about the positions of its rows. -/
theorem towerRowMatrix_eq_zero_of_lt (K : ℕ) (r : towerRows L N o K)
    (l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι)
    (h : towerRadius L (Fintype.card ι) K < torusDist (towerRowPos L N o K r) l.site) :
    towerRowMatrix L N o K r l = 0 := by
  induction K with
  | zero =>
    rcases r with c | r
    · rw [towerRowMatrix_apply]
      by_contra hne
      have := torusDist_le_of_torusBlockAverage_single_ne_zero (L := L) (M := N) hne
      rw [torusDist_comm] at this
      exact absurd h (not_lt.2 this)
    · exact r.elim
  | succ K ih =>
    rcases towerRows_succ_cases K r with ⟨r₀, rfl⟩ | ⟨t, rfl⟩
    · rw [towerRowMatrix_succ_towerRowSucc]
      refine sum_eq_zero fun l' _ ↦ ?_
      by_contra hne
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hne
      have e₁ : torusDist (towerRowPos L N o K r₀) l'.site ≤ towerRadius L (Fintype.card ι) K :=
        not_lt.1 fun hlt ↦ h₁ (ih r₀ l' hlt)
      rw [towerStepMatrix_apply] at h₂
      have e₂ := torusDist_le_of_torusBlockAverage_single_ne_zero (L := L)
        (M := towerSize L N (K + 1)) h₂
      have e₃ := torusDist_torusBlockCenter_le (L := L) (towerRowPos L N o K r₀) l'.site
      have e₄ := torusDist_triangle
        (torusBlockCenter L (towerSize L N (K + 1)) (towerRowPos L N o K r₀))
        (torusBlockCenter L (towerSize L N (K + 1)) l'.site) l.site
      rw [towerRowPos_towerRowSucc] at h
      have hh : 2 * Fintype.card ι * L + 2 * L + L * towerRadius L (Fintype.card ι) K <
          torusDist (M := L * towerSize L N (K + 1))
            (torusBlockCenter L (towerSize L N (K + 1)) (towerRowPos L N o K r₀)) l.site := h
      have e₂' : torusDist (M := L * towerSize L N (K + 1))
          (torusBlockCenter L (towerSize L N (K + 1)) l'.site) l.site ≤
          2 * Fintype.card ι * L + 2 * L := (torusDist_comm _ _).trans_le e₂
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have e₅ : (L : ℝ) * torusDist (towerRowPos L N o K r₀) l'.site ≤
          L * towerRadius L (Fintype.card ι) K := mul_le_mul_of_nonneg_left e₁ hL
      linarith
    · rw [towerRowMatrix_towerRowNew]
      by_contra hne
      have hne' : towerStep L N (K + 1) (Pi.single l 1) t.1 ≠ 0 := fun h0 ↦
        hne ((towerStepMatrix_apply (K + 1) t.1 l).trans h0)
      have e₂ := torusDist_le_of_torusBlockAverage_single_ne_zero (L := L)
        (M := towerSize L N (K + 1)) hne'
      rw [towerRowPos_towerRowNew] at h
      have h' : 2 * Fintype.card ι * L + 2 * L + L * towerRadius L (Fintype.card ι) K <
          torusDist (M := L * towerSize L N (K + 1)) l.site
            (torusBlockCenter L (towerSize L N (K + 1)) t.1.site) :=
        h.trans_eq (torusDist_comm _ _)
      have := towerRadius_nonneg (L := L) (Fintype.card ι) K
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      nlinarith

omit [NeZero L] [NeZero N] in
theorem iterCoarseLogC_succ_apply (K : ℕ)
    (Z : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → A) :
    iterCoarseLogC A L N (K + 1) Z = iterCoarseLogC A L N K (coarseLogC L (towerSize L N K) Z) :=
  rfl

/-- **The `(K + 1)`-step constraint is blind to the links farther than `ρ_K` from the centre of
the coarse block.** -/
theorem iterCoarseLogC_add_single_of_lt (K : ℕ)
    (Z : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → A) (c : LatticeLink (ι → ZMod N) ι)
    {l : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι} (a : A)
    (h : towerRadius L (Fintype.card ι) K < torusDist l.site (towerCenter L N K c.site)) :
    iterCoarseLogC A L N (K + 1) (Z + Pi.single l a) c = iterCoarseLogC A L N (K + 1) Z c := by
  induction K generalizing a with
  | zero => exact coarseLogC_add_single_of_lt (L := L) (N := N) Z c a h
  | succ K ih =>
    rw [iterCoarseLogC_succ_apply, iterCoarseLogC_succ_apply]
    have hagree : ∀ l' ∈ {l' : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι |
        torusDist l'.site (towerCenter L N K c.site) ≤ towerRadius L (Fintype.card ι) K},
        coarseLogC L (towerSize L N (K + 1)) (Z + Pi.single l a) l' =
          coarseLogC L (towerSize L N (K + 1)) Z l' := fun l' hl' ↦ by
      change torusDist l'.site (towerCenter L N K c.site) ≤ towerRadius L (Fintype.card ι) K at hl'
      refine coarseLogC_add_single_of_lt (L := L) (N := towerSize L N (K + 1)) Z l' a ?_
      have e₃ := torusDist_torusBlockCenter_le (L := L) l'.site (towerCenter L N K c.site)
      have e₄ := torusDist_triangle (M := L * towerSize L N (K + 1)) l.site
        (torusBlockCenter L (towerSize L N (K + 1)) l'.site)
        (torusBlockCenter L (towerSize L N (K + 1)) (towerCenter L N K c.site))
      have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have e₅ : (L : ℝ) * torusDist l'.site (towerCenter L N K c.site) ≤
          L * towerRadius L (Fintype.card ι) K := mul_le_mul_of_nonneg_left hl' hL
      have hh : 2 * Fintype.card ι * L + 2 * L + L * towerRadius L (Fintype.card ι) K <
          torusDist (M := L * towerSize L N (K + 1)) l.site
            (torusBlockCenter L (towerSize L N (K + 1)) (towerCenter L N K c.site)) := h
      have e₃' : torusDist (M := L * towerSize L N (K + 1))
          (torusBlockCenter L (towerSize L N (K + 1)) l'.site)
          (torusBlockCenter L (towerSize L N (K + 1)) (towerCenter L N K c.site)) ≤
          L * torusDist l'.site (towerCenter L N K c.site) := e₃
      linarith
    exact eq_of_forall_add_single (g := fun W ↦ iterCoarseLogC A L N (K + 1) W c)
      (fun W l' b hl' ↦ ih W (l := l') b (not_le.1 hl')) hagree

/-- **The constraint of the tower is local**, with range `ρ_K` about the positions of its rows. -/
theorem towerConstraintC_add_single_of_lt (K : ℕ)
    (Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A) (r : towerRows L N o K)
    (l : LatticeLink (ι → ZMod (L * towerSize L N K)) ι) (a : A)
    (h : towerRadius L (Fintype.card ι) K < torusDist l.site (towerRowPos L N o K r)) :
    towerConstraintC A L N o K (Z + Pi.single l a) r = towerConstraintC A L N o K Z r := by
  rcases r with c | r
  · exact iterCoarseLogC_add_single_of_lt K Z c a h
  · change matrixAct (towerRowMatrixL L N o K) (Z + Pi.single l a) (Sum.inr r) =
      matrixAct (towerRowMatrixL L N o K) Z (Sum.inr r)
    rw [matrixAct_add, Pi.add_apply, matrixAct_single, add_eq_left]
    have h0 : towerRowMatrixL L N o K (Sum.inr r) l = 0 :=
      towerRowMatrix_eq_zero_of_lt K _ l (h.trans_eq (torusDist_comm _ _))
    change towerRowMatrixL L N o K (Sum.inr r) l • a = 0
    rw [h0, zero_smul]

end Locality

/-! ### The `k`-step constraint on a uniform ball -/

section Ball

variable {A : Type*} [CStarAlgebra A]

/-- **The `k`-step constraint on a uniform ball.** There is `R > 0`, depending on `d`, `L`, `k` and
`A` only, such that on every torus and on every coarse link `c`, `Z ↦ -i log M^k(exp (i Z))(c)`
is analytic on the ball of radius `R` and bounded by `1` there: by induction on `k` from the
one-step ball (`exists_ball_coarseLogC`) and the Cauchy estimate of the one-step constraint
(`norm_sub_le_of_ball_zero`). -/
theorem exists_ball_iterCoarseLogC (L : ℕ) [NeZero L] (k : ℕ) :
    ∃ R > 0, ∀ (N : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod N) ι),
      AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A ↦
        iterCoarseLogC A L N k Z c) (ball 0 R) ∧
      ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) R,
        ‖iterCoarseLogC A L N k Z c‖ ≤ 1 := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun N _ c ↦ ⟨?_, fun Z hZ ↦ ?_⟩⟩
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ A)
        c).analyticOnNhd _
    · exact (norm_le_pi_norm Z c).trans (mem_ball_zero_iff.1 hZ).le
  | succ k ih =>
    obtain ⟨Rk, hRk, hk⟩ := ih
    obtain ⟨R, hR, hC⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
    refine ⟨min (R / 2) (R * Rk / 4), by positivity, fun N _ c ↦ ?_⟩
    have hmaps : Set.MapsTo (coarseLogC (A := A) (ι := ι) L (towerSize L N k))
        (ball 0 (min (R / 2) (R * Rk / 4))) (ball 0 Rk) := fun Z hZ ↦ by
      rw [mem_ball_zero_iff] at hZ ⊢
      refine (pi_norm_lt_iff hRk).2 fun c' ↦ ?_
      have h := norm_sub_le_of_ball_zero hR (hC (towerSize L N k) c').1 (hC (towerSize L N k) c').2
        (x := Z) (y := 0) (hZ.le.trans (min_le_left _ _)) (by rw [norm_zero]; positivity)
      rw [coarseLogC_zero, Pi.zero_apply, sub_zero, sub_zero] at h
      have hZ' : ‖Z‖ < R * Rk / 4 := hZ.trans_le (min_le_right _ _)
      have e : 2 * 1 / R * ‖Z‖ < Rk := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hR]
        nlinarith
      exact h.trans_lt e
    have han : AnalyticOnNhd ℂ (coarseLogC (A := A) (ι := ι) L (towerSize L N k))
        (ball 0 (min (R / 2) (R * Rk / 4))) := fun Z hZ ↦
      AnalyticAt.pi fun c' ↦ (hC (towerSize L N k) c').1 Z
        (ball_subset_ball ((min_le_left _ _).trans (by linarith)) hZ)
    refine ⟨(hk N c).1.comp han hmaps, fun Z hZ ↦ ?_⟩
    exact (hk N c).2 _ (hmaps hZ)

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (L o) in
/-- **The rows of the constraint matrix of the tower are bounded**, uniformly in the volume. -/
theorem exists_sum_abs_towerRowMatrix_le (K : ℕ) : ∃ κ : ℝ, 0 ≤ κ ∧
    ∀ (N : ℕ) [NeZero N] (r : towerRows L N o K), ∑ l, |towerRowMatrix L N o K r l| ≤ κ := by
  obtain ⟨a, α, ha, hα, h⟩ := exists_abs_towerRowMatrix_apply_le L o K
  refine ⟨a * (Fintype.card ι * torusExpSum (Fintype.card ι) α),
    mul_nonneg ha (mul_nonneg (Nat.cast_nonneg _) (torusExpSum_nonneg _ _)), fun N _ r ↦ ?_⟩
  refine sum_abs_apply_le_of_abs_apply_le _ ha (h N) (fun r ↦ ?_) r
  rw [sum_latticeLink_site_eq (M := towerSize L N (K + 1))
    (fun y ↦ Real.exp (-(α * torusDist (towerRowPos L N o K r) y)))]
  exact mul_le_mul_of_nonneg_left (sum_exp_le_torusExpSum _ hα) (Nat.cast_nonneg _)

variable (A L o) in
/-- **The constraint of the tower on a uniform ball**: there is `R > 0`, depending on `d`, `L`,
`K` and `A` only, such that on every torus every component of the `(K + 1)`-step constraint with
its gauge rows is analytic on the ball of radius `R` and bounded by `1` there. -/
theorem exists_ball_towerConstraintC (K : ℕ) :
    ∃ R > 0, ∀ (N : ℕ) [NeZero N] (r : towerRows L N o K),
      AnalyticOnNhd ℂ (fun Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A ↦
        towerConstraintC A L N o K Z r) (ball 0 R) ∧
      ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A) R,
        ‖towerConstraintC A L N o K Z r‖ ≤ 1 := by
  obtain ⟨R₁, hR₁, h₁⟩ := exists_ball_iterCoarseLogC (ι := ι) (A := A) L (K + 1)
  obtain ⟨κ, hκ, h₂⟩ := exists_sum_abs_towerRowMatrix_le L o K
  refine ⟨min R₁ (1 / (κ + 1)), by positivity, fun N _ r ↦ ?_⟩
  rcases r with c | t
  · refine ⟨((h₁ N c).1).mono (ball_subset_ball (min_le_left _ _)), fun Z hZ ↦ ?_⟩
    exact (h₁ N c).2 Z (ball_subset_ball (min_le_left _ _) hZ)
  · refine ⟨((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : towerRows L N o K ↦ A)
      (Sum.inr t)).comp (matrixActCLM ℂ (towerRowMatrixL L N o K))).analyticOnNhd _,
      fun Z hZ ↦ ?_⟩
    change ‖matrixAct (towerRowMatrixL L N o K) Z (Sum.inr t)‖ ≤ 1
    have hZ' : ‖Z‖ < 1 / (κ + 1) := (mem_ball_zero_iff.1 hZ).trans_le (min_le_right _ _)
    refine (norm_matrixAct_apply_le _ Z _).trans ?_
    have hr : ∑ l, |towerRowMatrixL L N o K (Sum.inr t) l| ≤ κ := h₂ N (Sum.inr t)
    rw [lt_div_iff₀ (by positivity)] at hZ'
    nlinarith [norm_nonneg Z]

end Ball

/-! ### Counting the rows of the tower -/

section Counting

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- **At most `(K + 1) d e^ρ (2 / (1 - e^{-1}))^d` rows of the tower sit within `ρ` of a site.** -/
theorem card_filter_towerRowPos_le (K : ℕ) (y : ι → ZMod (towerSize L N (K + 1))) (ρ : ℝ) :
    ((Finset.univ.filter fun r : towerRows L N o K ↦
      torusDist y (towerRowPos L N o K r) ≤ ρ).card : ℝ) ≤
      ((K + 1) * Fintype.card ι) *
        (Real.exp ρ * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι) := by
  rw [Finset.natCast_card_filter]
  set f : (ι → ZMod (towerSize L N (K + 1))) → ℝ := fun y' ↦ if torusDist y y' ≤ ρ then 1 else 0
  have hf : ∀ y', 0 ≤ f y' := fun y' ↦ by simp only [f]; split_ifs <;> norm_num
  refine (sum_towerRowPos_le (o := o) K f hf).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have e : ∑ y', f y' = ((Finset.univ.filter fun y' ↦ torusDist y y' ≤ ρ).card : ℝ) := by
    rw [Finset.natCast_card_filter]
  rw [e]
  exact card_filter_torusDist_le y ρ

end Counting

/-! ### The inverse of the linearised `k`-step equations is bounded, uniformly in the volume -/

section Inverse

variable {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (A L o) in
/-- **The inverse of the linearised `(K + 1)`-step equations is bounded in sup norms, uniformly in
the volume**: the row sums of the decaying kernels of `exists_abs_towerSaddle_apply_le`. -/
theorem exists_norm_towerSaddleInv_le (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ) :
    ∃ CK : ℝ, 0 < CK ∧ ∀ (N : ℕ) [NeZero N],
      ‖constraintSaddleInv A L (towerSize L N K) o (towerConstraintMatrix L N o K)‖ ≤ CK := by
  obtain ⟨Kc, ε, hKc, hε, h⟩ := exists_abs_towerSaddle_apply_le L o ho ho' K
  set d := Fintype.card ι
  set κX : ℝ := d * (2 / (1 - Real.exp (-ε))) ^ d
  set κY : ℝ := ((K + 1) * d) * (2 / (1 - Real.exp (-ε))) ^ d
  have hp : 0 < 2 / (1 - Real.exp (-ε)) := two_div_one_sub_exp_pos hε
  have hκX : 0 ≤ κX := by positivity
  have hκY : 0 ≤ κY := by positivity
  refine ⟨Kc * (κX + κY) + 1, by positivity, fun N _ ↦ ?_⟩
  obtain ⟨hH, hG, hΛ, hG'⟩ := h N
  have hsX : ∀ s : ι → ZMod (L * towerSize L N K),
      ∑ b : Abelian.AxialLink L (towerSize L N K) o,
        Real.exp (-(ε * torusDist s b.1.site)) ≤ κX := fun s ↦
    Abelian.sum_exp_neg_mul_torusDist_axialLink_le s hε
  have hsY : ∀ s : ι → ZMod (towerSize L N (K + 1)),
      ∑ r, Real.exp (-(ε * torusDist s (towerRowPos L N o K r))) ≤ κY := fun s ↦
    (sum_towerRowPos_le K (fun y ↦ Real.exp (-(ε * torusDist s y)))
      fun _ ↦ (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left (sum_exp_neg_mul_torusDist_le s hε) (by positivity))
  set E := (axialCurlMatrix L (towerSize L N K) o)ᵀ * axialCurlMatrix L (towerSize L N K) o
  set C := towerConstraintMatrix L N o K
  have rH : ∀ a, ∑ r, |saddleMinimizer E C a r| ≤ Kc * κY :=
    sum_abs_apply_le_of_abs_apply_le _ hKc hH fun a ↦ hsY _
  have rG : ∀ a, ∑ b, |saddleGreen E C a b| ≤ Kc * κX :=
    sum_abs_apply_le_of_abs_apply_le _ hKc hG fun a ↦ hsX _
  have rΛ : ∀ r, ∑ r', |saddleMultiplier E C r r'| ≤ Kc * κY :=
    sum_abs_apply_le_of_abs_apply_le _ hKc hΛ fun r ↦ hsY _
  have rG' : ∀ r, ∑ a, |saddleGreenMultiplier E C r a| ≤ Kc * κX :=
    sum_abs_apply_le_of_abs_apply_le _ hKc hG' fun r ↦ hsX _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have h1 := norm_fst_le z
  have h2 := norm_snd_le z
  have hz := norm_nonneg z
  rw [constraintSaddleInv_apply, Prod.norm_def]
  refine max_le ((norm_add_le _ _).trans ?_) ((norm_add_le _ _).trans ?_)
  · have e1 := norm_matrixAct_le (mul_nonneg hKc hκY) rH z.1
    have e2 := norm_matrixAct_le (mul_nonneg hKc hκX) rG z.2
    have : 0 ≤ Kc * κY := mul_nonneg hKc hκY
    have : 0 ≤ Kc * κX := mul_nonneg hKc hκX
    nlinarith
  · have e1 := norm_matrixAct_le (mul_nonneg hKc hκY) rΛ z.1
    have e2 := norm_matrixAct_le (mul_nonneg hKc hκX) rG' z.2
    have : 0 ≤ Kc * κY := mul_nonneg hKc hκY
    have : 0 ≤ Kc * κX := mul_nonneg hKc hκX
    nlinarith

variable (L o) in
/-- The saddle form and the propagator of the linearised tower problem are invertible. -/
theorem isUnit_det_towerSaddle (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ) (N : ℕ) [NeZero N] :
    IsUnit (saddleForm ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
        axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K)).det ∧
      IsUnit (saddlePropagator ((axialCurlMatrix L (towerSize L N K) o)ᵀ *
        axialCurlMatrix L (towerSize L N K) o) (towerConstraintMatrix L N o K)).det := by
  obtain ⟨γ, hγ, hcoer⟩ := exists_mul_dotProduct_le_towerSaddleForm L o ho ho' K
  obtain ⟨m, hm, hmM⟩ := exists_dotProduct_towerSaddleForm_le L o K
  obtain ⟨rr, hrr, hR⟩ := exists_dotProduct_towerRightInvMatrix_le L o K
  refine ⟨isUnit_det_of_mul_dotProduct_le hγ (hcoer N),
    isUnit_det_of_mul_dotProduct_le (by positivity : 0 < (m * rr)⁻¹) ?_⟩
  exact inv_mul_dotProduct_le_dotProduct_saddlePropagator_mulVec
    (towerConstraintMatrix_mul_towerRightInvMatrix K) (by rw [transpose_mul, transpose_transpose])
    hγ (hcoer N) (hmM N) (hR N) (by positivity)

end Inverse

/-! ### The gauge rows are the tower axial gauge -/

section Gauge

variable {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

omit [NeZero L] [NeZero N] in
/-- The real coordinates of the linearised average are the real block averages of the
coordinates. -/
theorem towerStep_comp_eq (K : ℕ) (φ : A →L[ℝ] ℝ)
    (W : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → A) :
    towerStep L N K (fun l ↦ φ (W l)) = fun l ↦ φ (linearAverageC L (towerSize L N K) W l) :=
  funext fun l ↦ (map_linearAverageC φ W l).symm

/-- **The gauge rows vanish exactly on the tower axial gauge**: for a field `W` of level `K + 1`,
the linearised averages of `W` vanish on the axial trees of the intermediate levels iff the
linearised average of `W` lies in the tower axial gauge of level `K` (`towerAxialFields`). -/
theorem forall_towerGauge_eq_zero_iff (K : ℕ)
    (W : LatticeLink (ι → ZMod (towerSize L N (K + 1))) ι → A) :
    (∀ (φ : A →L[ℝ] ℝ) (r : towerTreeRows L N o K),
        towerGauge L N o K (fun l ↦ φ (W l)) r = 0) ↔
      linearAverageC L (towerSize L N K) W ∈ towerAxialFields A L N o K := by
  induction K with
  | zero =>
    have : IsEmpty (towerTreeRows L N o 0) := inferInstanceAs (IsEmpty PEmpty)
    exact iff_of_true (fun _ r ↦ isEmptyElim r) trivial
  | succ K ih =>
    set h : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A :=
      linearAverageC L (towerSize L N (K + 1)) W
    refine Iff.trans ?_ mem_towerAxialFields_succ.symm
    rw [← ih h]
    constructor
    · intro H
      refine ⟨fun l hl ↦ ?_, fun φ r ↦ ?_⟩
      · have hl' : l ∈ Abelian.treeLinks L (towerSize L N K) o :=
          mem_axialLinks_iff_mem_treeLinks.1 hl
        refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
        have := H φ (Sum.inr ⟨l, hl'⟩)
        rw [towerGauge_succ_inr, towerStep_comp_eq] at this
        exact this
      · have := H φ (Sum.inl r)
        rw [towerGauge_succ_inl, towerStep_comp_eq] at this
        exact this
    · rintro ⟨H₁, H₂⟩ φ r
      rcases r with r | t
      · rw [towerGauge_succ_inl, towerStep_comp_eq]
        exact H₂ φ r
      · rw [towerGauge_succ_inr, towerStep_comp_eq]
        change φ (h t.1) = 0
        rw [H₁ t.1 (mem_axialLinks_iff_mem_treeLinks.2 t.2), map_zero]

/-- The real coordinates of the gauge rows of the constraint are the gauge conditions. -/
theorem map_matrixAct_towerRowMatrixL_inr (K : ℕ) (φ : A →L[ℝ] ℝ)
    (Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A) (r : towerTreeRows L N o K) :
    φ (matrixAct (towerRowMatrixL L N o K) Z (Sum.inr r)) =
      towerGauge L N o K (fun l ↦ φ (Z l)) r := by
  have e : towerGauge L N o K (fun l ↦ φ (Z l)) r =
      towerRowMap L N o K (fun l ↦ φ (Z l)) (Sum.inr r) := rfl
  rw [e, towerRowMap_apply_eq_sum, matrixAct_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [map_smul, smul_eq_mul]

/-- **The constraint of the tower in the tower axial gauge**: for a field in the axial gauge of
the finest blocks, the constraint takes the value `b` on the coarse links and `0` on the gauge
rows iff `-i log M^{K+1}(exp (i Z)) = b` and `Z` lies in the tower axial gauge
(`towerAxialFields` of `BackgroundField/Tower.lean`). -/
theorem towerConstraintC_eq_sumElim_iff (K : ℕ)
    {Z : LatticeLink (ι → ZMod (L * towerSize L N K)) ι → A}
    (hZ : Z ∈ axialFields A L (towerSize L N K) o) (b : LatticeLink (ι → ZMod N) ι → A) :
    towerConstraintC A L N o K Z = Sum.elim b 0 ↔
      iterCoarseLogC A L N (K + 1) Z = b ∧ Z ∈ towerAxialFields A L N o (K + 1) := by
  have hg : (∀ r : towerTreeRows L N o K,
      matrixAct (towerRowMatrixL L N o K) Z (Sum.inr r) = 0) ↔
        Z ∈ towerAxialFields A L N o (K + 1) := by
    refine Iff.trans ?_ (mem_towerAxialFields_succ.trans (and_iff_right hZ)).symm
    refine Iff.trans ?_ (forall_towerGauge_eq_zero_iff K Z)
    constructor
    · intro H φ r
      rw [← map_matrixAct_towerRowMatrixL_inr, H r, map_zero]
    · intro H r
      refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
      rw [map_matrixAct_towerRowMatrixL_inr]
      exact H φ r
  rw [← hg]
  constructor
  · intro H
    exact ⟨funext fun c ↦ congrFun H (Sum.inl c), fun r ↦ congrFun H (Sum.inr r)⟩
  · rintro ⟨H₁, H₂⟩
    funext r
    rcases r with c | r
    · exact congrFun H₁ c
    · exact H₂ r

end Gauge

/-! ### The `k`-step background field, uniformly in the volume -/

section Main

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] {o : List ι}

variable (L) in
/-- **The volume-uniform `(K + 1)`-step background field** (T. Bałaban, CMP 102 (1985), Theorem 1
for `M^{K+1}` with the bounds (189)–(190), on the tower of tori). For a faithful trace `τ` on a
finite-dimensional C⋆-algebra `A` (`A = M_n(ℂ)`, `τ = Tr`: the gauge group `U(n)`), an ordering
`o` of all directions and `K` there are `ε, r > 0` and `C ≥ 0`, depending on `d`, `L`, `K`, `A`
and `τ` only, such that on every tower `(ℤ/L^{K+1} N)^ι → ⋯ → (ℤ/N)^ι` there is `ξ = (Y, μ)`,
analytic on the ball of radius `ε` of the data `B` on the rows of the tower (the coarse links and
the gauge rows) in the supremum norm, with: for every `‖B‖ < ε`, `ξ B` solves the equations
(`IsConstraintCriticalEq`: `-i log M^{K+1}(exp (i E Y)) = B` on the coarse links, the linearised
averages of `E Y` equal to `B` on the axial trees of the intermediate levels, and criticality of
the holomorphic Wilson action along every axial link with the multiplier pairing `m_μ`),
`‖ξ B‖ ≤ C ‖B‖`, `‖ξ B - K⁻¹ (B, 0)‖ ≤ C ‖B‖²` (`constraintSaddleInv`, the inverse of the
linearised equations, whose kernels decay by `exists_abs_towerSaddle_apply_le`), and `ξ B` is the
only solution in the closed ball of radius `r`. -/
theorem exists_uniform_towerBackgroundField (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ε r C : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ ξ : (towerRows L N o K → A) →
          (Abelian.AxialLink L (towerSize L N K) o → A) × (towerRows L N o K → A),
        AnalyticOnNhd ℂ ξ (ball 0 ε) ∧ ∀ B ∈ ball (0 : towerRows L N o K → A) ε,
          IsConstraintCriticalEq A L (towerSize L N K) o (towerConstraintC A L N o K) τ B (ξ B) ∧
          ‖ξ B‖ ≤ C * ‖B‖ ∧
          ‖ξ B - constraintSaddleInv A L (towerSize L N K) o (towerConstraintMatrix L N o K)
            (B, 0)‖ ≤ C * ‖B‖ ^ 2 ∧
          ∀ x ∈ closedBall (0 : (Abelian.AxialLink L (towerSize L N K) o → A) ×
              (towerRows L N o K → A)) r,
            IsConstraintCriticalEq A L (towerSize L N K) o (towerConstraintC A L N o K) τ B x →
              x = ξ B := by
  set d := Fintype.card ι
  obtain ⟨CK, hCK, hK⟩ := exists_norm_towerSaddleInv_le A L o ho ho' K
  obtain ⟨R, hR, hball⟩ := exists_ball_towerConstraintC A L o K
  set MW : ℝ := (d * d * (d + 1) : ℝ) * (‖τ‖ * (1 + Real.exp (4 * R)))
  set Cnt : ℝ := ((K + 1) * d) * (Real.exp (towerRadius L d K) * (2 / (1 - Real.exp (-1))) ^ d)
  set CN : ℝ := max (8 / R ^ 2) (‖traceRiesz τ‖ * (8 * (2 * MW / R) / (R / 2) ^ 2 +
    Cnt * ‖τ‖ * (16 / R ^ 2)))
  have hCN0 : 0 ≤ CN := le_max_of_le_left (by positivity)
  set ε := min (R / 4 / (4 * CK)) (1 / (4 * CK ^ 2 * (CN + 1)))
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε, 2 * CK * ε, max (2 * CK) (4 * CK ^ 3 * CN), hε0, by positivity,
    le_max_of_le_left (by positivity), fun N _ ↦ ?_⟩
  obtain ⟨hM, hS⟩ := isUnit_det_towerSaddle L o ho ho' K N
  obtain ⟨ξ, hξan, hξ⟩ := exists_constraintCritical_of_local (L := L) (N := towerSize L N K)
    (o := o) (G := towerConstraintC A L N o K) (C := towerConstraintMatrix L N o K)
    (pos := towerRowPos L N o K) (rG := towerRadius L d K) hτ hfaith (R := R) (MW := MW)
    (Cnt := Cnt) (CK := CK) (CN := CN) hR hCK (by positivity) (towerConstraintC_zero K)
    (fderiv_towerConstraintC_zero_axialEmbed K)
    (fun Z c l a h ↦ towerConstraintC_add_single_of_lt K Z c l a h)
    (fun c ↦ (hball N c).1) (fun c ↦ (hball N c).2)
    (fun l Z hZ ↦ by
      have hr : ∀ l', ‖Z l'‖ ≤ R := fun l' ↦
        (norm_le_pi_norm Z l').trans (mem_ball_zero_iff.1 hZ).le
      refine (norm_localWilson_le _ τ l Z hr).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact_mod_cast card_plaquettesAt_le l)
    (fun y ↦ card_filter_towerRowPos_le K y _) hM hS (hK N) le_rfl
  refine ⟨ξ, hξan, fun B hB ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hξ B hB
  exact ⟨h₁, h₂.trans (by gcongr; exact le_max_left _ _),
    h₃.trans (by gcongr; exact le_max_right _ _), h₄⟩

omit [FiniteDimensional ℂ A] [NeZero L] in
theorem norm_sumElim_zero_le {N : ℕ} [NeZero N] {Y : Type*} [Fintype Y]
    (b : LatticeLink (ι → ZMod N) ι → A) :
    ‖(Sum.elim b 0 : LatticeLink (ι → ZMod N) ι ⊕ Y → A)‖ ≤ ‖b‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun r ↦ by
    rcases r with c | y
    · exact norm_le_pi_norm b c
    · rw [Sum.elim_inr, Pi.zero_apply, norm_zero]
      exact norm_nonneg b

variable (L) in
/-- **The volume-uniform `(K + 1)`-step background field in the tower axial gauge.** With the
constants of `exists_uniform_towerBackgroundField`, for coarse data `b` with `‖b‖ < ε` the field
`Z = E Y`, `(Y, μ) = ξ b`, lies in the tower axial gauge (`towerAxialFields`), satisfies
`-i log M^{K+1}(exp (i Z)) = b`, is critical for the holomorphic Wilson action along every axial
link with the multiplier pairing of `μ`, and `‖ξ b‖ ≤ C ‖b‖`; `ξ` is analytic. -/
theorem exists_uniform_towerBackgroundField_axial (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (K : ℕ)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ ξ : (LatticeLink (ι → ZMod N) ι → A) →
          (Abelian.AxialLink L (towerSize L N K) o → A) × (towerRows L N o K → A),
        AnalyticOnNhd ℂ ξ (ball 0 ε) ∧ ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
          iterCoarseLogC A L N (K + 1) (axialEmbed A L (towerSize L N K) o (ξ b).1) = b ∧
          axialEmbed A L (towerSize L N K) o (ξ b).1 ∈ towerAxialFields A L N o (K + 1) ∧
          IsConstraintCriticalEq A L (towerSize L N K) o (towerConstraintC A L N o K) τ
            (Sum.elim b 0) (ξ b) ∧ ‖ξ b‖ ≤ C * ‖b‖ := by
  obtain ⟨ε, r, C, hε, -, hC, h⟩ := exists_uniform_towerBackgroundField L ho ho' K τ hτ hfaith
  refine ⟨ε, C, hε, hC, fun N _ ↦ ?_⟩
  obtain ⟨ξ, hξan, hξ⟩ := h N
  have hmaps : Set.MapsTo (fun b : LatticeLink (ι → ZMod N) ι → A ↦
      (Sum.elim b 0 : towerRows L N o K → A)) (ball 0 ε) (ball 0 ε) := fun b hb ↦
    mem_ball_zero_iff.2 ((norm_sumElim_zero_le b).trans_lt (mem_ball_zero_iff.1 hb))
  have han : AnalyticOnNhd ℂ (fun b : LatticeLink (ι → ZMod N) ι → A ↦
      (Sum.elim b 0 : towerRows L N o K → A)) (ball 0 ε) := by
    refine AnalyticOnNhd.pi (f := fun r b ↦ (Sum.elim b 0 : towerRows L N o K → A) r)
      fun r ↦ ?_
    rcases r with c | t
    · exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod N) ι ↦ A)
        c).analyticOnNhd _
    · exact analyticOnNhd_const
  refine ⟨fun b ↦ ξ (Sum.elim b 0), hξan.comp han hmaps, fun b hb ↦ ?_⟩
  obtain ⟨h₁, h₂, -, -⟩ := hξ _ (hmaps hb)
  obtain ⟨h₃, -⟩ := (towerConstraintC_eq_sumElim_iff K (axialEmbed_mem_axialFields _) b).1 h₁.1
  exact ⟨h₃, ((towerConstraintC_eq_sumElim_iff K (axialEmbed_mem_axialFields _) b).1 h₁.1).2,
    h₁, h₂.trans (mul_le_mul_of_nonneg_left (norm_sumElim_zero_le b) hC)⟩

end Main

end LatticeGauge
