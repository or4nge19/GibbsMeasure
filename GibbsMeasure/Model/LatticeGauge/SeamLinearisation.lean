/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LinearisedAverage
public import GibbsMeasure.Model.LatticeGauge.BlockLoopAxis
public import Mathlib.Analysis.Calculus.Deriv.Star
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion

/-!
# The linearised block average in the direction of a seam

The linearised transport `h_w(Y)` (`pathHolonomyDeriv`) is the right-trivialised derivative of the
transport of the twisted field `exp (i t Y) W` along `w`. It is therefore read off from any
derivative of that transport:

* `pathHolonomyDeriv_eq_of_hasDerivAt`: `h_w(Y) = -i D U(w)⋆` for a derivative `D` at `0`;
* `pathHolonomyDeriv_eq_zero_of_forall_eq_one`: a path whose transport is `1` for every field has
  `h_w = 0`.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddGroup X] (e : ι → X)
  (W : LatticeLink X ι → unitary A)

/-- **The linearised transport from a derivative of the transport**: if the transport of the
twisted field `exp (i t Y) W` along `w` has the derivative `D` at `0`, then
`h_w(Y) = -i D U(w)⋆` (`hasDerivAt_pathHolonomy_twistField` and uniqueness). -/
theorem pathHolonomyDeriv_eq_of_hasDerivAt (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) {D : A}
    (hD : HasDerivAt (fun t : ℝ ↦ ((pathHolonomy e (twistField W (t • Y)) x w : unitary A) : A))
      D 0) :
    pathHolonomyDeriv W e Y x w =
      -(I • (D * star ((pathHolonomy e W x w : unitary A) : A))) := by
  have h := (hasDerivAt_pathHolonomy_twistField W e Y x w).unique hD
  rw [← h, mul_assoc, Unitary.mul_star_self_of_mem (pathHolonomy e W x w).2, mul_one, smul_smul,
    I_mul_I, neg_one_smul, neg_neg]

/-- **A path whose transport is `1` for every field has zero linearisation**: e.g. the loops of
the double-contour average along one line (`pathHolonomy_blockLoopWord_eq_one`). -/
theorem pathHolonomyDeriv_eq_zero_of_forall_eq_one (Y : LatticeLink X ι → selfAdjoint A) (x : X)
    (w : List (ι × Bool)) (h1 : ∀ V : LatticeLink X ι → unitary A, pathHolonomy e V x w = 1) :
    pathHolonomyDeriv W e Y x w = 0 := by
  have hD : HasDerivAt
      (fun t : ℝ ↦ ((pathHolonomy e (twistField W (t • Y)) x w : unitary A) : A)) 0 0 := by
    simpa [h1] using hasDerivAt_const (0 : ℝ) (1 : A)
  rw [pathHolonomyDeriv_eq_of_hasDerivAt e W Y x w hD, zero_mul, smul_zero, neg_zero]

/-- The derivative of `t ↦ exp (i t X)` at `0` is `i X`. -/
theorem hasDerivAt_coe_expUnitary_smul_zero (Xb : selfAdjoint A) :
    HasDerivAt (fun t : ℝ ↦ ((selfAdjoint.expUnitary (t • Xb) : unitary A) : A))
      (I • (Xb : A)) 0 := by
  refine (hasDerivAt_exp_smul_zero (A := A) (I • (Xb : A))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  beta_reduce
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul]
  exact congrArg NormedSpace.exp (smul_comm I t (Xb : A))

omit [AddGroup X] in
variable [DecidableEq X] [DecidableEq ι] in
/-- **The twisted field in the direction of one link** is the field updated on that link. -/
theorem twistField_smul_single (b : LatticeLink X ι) (Xb : selfAdjoint A) (t : ℝ) :
    twistField W (t • Pi.single b Xb) =
      Function.update W b (selfAdjoint.expUnitary (t • Xb) * W b) := by
  funext l
  by_cases hl : l = b
  · subst hl
    simp [twistField]
  · simp [twistField, hl, selfAdjoint.expUnitary_zero]

variable [DecidableEq X] [DecidableEq ι] in
/-- **The linearised transport in the direction of a link traversed once**: if the path from `x`
along `w` traverses `b` exactly once, the linearised transport in the direction `Y = X_b δ_b` is
`± Ad(g) X_b` for a unitary `g` (the transport up to `b`, times `W(b)⁻¹` if `b` is traversed
backwards; `exists_pathHolonomy_eq_mul_mul_of_count_eq_one`). -/
theorem exists_pathHolonomyDeriv_single_eq_of_count_eq_one {x : X} {w : List (ι × Bool)}
    {b : LatticeLink X ι} (hb : (pathLinks e x w).count b = 1) (Xb : selfAdjoint A) :
    ∃ g : unitary A, pathHolonomyDeriv W e (Pi.single b Xb) x w = unitaryConj g Xb ∨
      pathHolonomyDeriv W e (Pi.single b Xb) x w = -unitaryConj g Xb := by
  obtain ⟨Af, Bf, ε, hAB, hupd⟩ :=
    exists_pathHolonomy_eq_mul_mul_of_count_eq_one (e := e) (G := unitary A) hb
  have key (v : unitary A) (z : A) : (v : A) * (star (v : A) * z) = z := by
    rw [← mul_assoc, Unitary.mul_star_self_of_mem v.2, one_mul]
  have hT (t : ℝ) : pathHolonomy e (twistField W (t • Pi.single b Xb)) x w =
      Af W * (if ε then selfAdjoint.expUnitary (t • Xb) * W b
        else (selfAdjoint.expUnitary (t • Xb) * W b)⁻¹) * Bf W := by
    rw [twistField_smul_single, hAB, (hupd W _).1, (hupd W _).2, Function.update_self]
  cases ε with
  | true =>
    have hT' (t : ℝ) : pathHolonomy e (twistField W (t • Pi.single b Xb)) x w =
        Af W * (selfAdjoint.expUnitary (t • Xb) * W b) * Bf W := hT t
    have hU : pathHolonomy e W x w = Af W * W b * Bf W := hAB W
    have hD : HasDerivAt (fun t : ℝ ↦
        ((pathHolonomy e (twistField W (t • Pi.single b Xb)) x w : unitary A) : A))
        ((Af W : A) * ((I • (Xb : A)) * (W b : A)) * (Bf W : A)) 0 := by
      refine ((((hasDerivAt_coe_expUnitary_smul_zero Xb).mul_const (W b : A)).const_mul
        (Af W : A)).mul_const (Bf W : A)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [hT', Submonoid.coe_mul]
    refine ⟨Af W, Or.inl ?_⟩
    rw [pathHolonomyDeriv_eq_of_hasDerivAt e W _ x w hD, hU]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc, key, unitaryConj_apply, smul_mul_assoc,
      mul_smul_comm, smul_smul, I_mul_I, neg_one_smul, neg_neg]
  | false =>
    have hinv (u : unitary A) : ((u⁻¹ : unitary A) : A) = star (u : A) := by
      rw [← Unitary.star_eq_inv, Unitary.coe_star]
    have hT' (t : ℝ) : pathHolonomy e (twistField W (t • Pi.single b Xb)) x w =
        Af W * (selfAdjoint.expUnitary (t • Xb) * W b)⁻¹ * Bf W := hT t
    have hU : pathHolonomy e W x w = Af W * (W b)⁻¹ * Bf W := hAB W
    have hX : star (Xb : A) = Xb := selfAdjoint.star_val_eq
    have hD : HasDerivAt (fun t : ℝ ↦
        ((pathHolonomy e (twistField W (t • Pi.single b Xb)) x w : unitary A) : A))
        ((Af W : A) * (star (W b : A) * star (I • (Xb : A))) * (Bf W : A)) 0 := by
      refine ((((hasDerivAt_coe_expUnitary_smul_zero Xb).star.const_mul
        (star (W b : A))).const_mul (Af W : A)).mul_const (Bf W : A)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [hT', Submonoid.coe_mul, mul_inv_rev, hinv]
    refine ⟨Af W * (W b)⁻¹, Or.inr ?_⟩
    rw [pathHolonomyDeriv_eq_of_hasDerivAt e W _ x w hD, hU]
    simp only [Submonoid.coe_mul, hinv, star_mul, star_star, mul_assoc, key, unitaryConj_apply,
      star_smul, hX, Complex.star_def, Complex.conj_I, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_neg, I_mul_I, neg_neg, one_smul]

end LatticeGauge

namespace LatticeGauge

section Loop

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype ι] [DecidableEq ι]
  (e : ι → X) (W : LatticeLink X ι → unitary A)

/-- **A loop whose head avoids the direction moves against the straight transport** (row.tex: the
loop is its head `Γ μ^L Γ'⁻¹` followed by `S⁻¹`): if `Y` vanishes on the links of the head of a loop
of the double-contour average, the linearised transport around the loop is `-Ad(U(loop)) h_S(Y)`,
`S = μ^L` the straight path. -/
theorem pathHolonomyDeriv_blockLoopWord_eq_neg_unitaryConj {L : ℕ} {μ : ι} {n : ι → ℤ}
    {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n)
    (Y : LatticeLink X ι → selfAdjoint A) (y : X)
    (hY : ∀ l ∈ pathLinks e y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ'),
      Y l = 0) :
    pathHolonomyDeriv W e Y y (blockLoopWord L μ Γ Γ') =
      -unitaryConj (pathHolonomy e W y (blockLoopWord L μ Γ Γ'))
        (pathHolonomyDeriv W e Y y (List.replicate L (μ, true))) := by
  have hend : pathEnd e y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') =
      pathEnd e y (List.replicate L (μ, true)) := by
    have h₁ := pathEnd_of_mem_contourFamily (e := e) hΓ' (y + L • e μ)
    simp only [pathEnd_append, pathEnd_of_mem_contourFamily hΓ, pathEnd_replicate]
    rw [show y + ∑ μ, n μ • e μ + L • e μ = pathEnd e (y + L • e μ) Γ' by rw [h₁]; abel,
      pathEnd_invRev]
  have hfac (V : LatticeLink X ι → unitary A) : pathHolonomy e V y (blockLoopWord L μ Γ Γ') =
      pathHolonomy e V y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') *
        (pathHolonomy e V y (List.replicate L (μ, true)))⁻¹ :=
    pathHolonomy_append_invRev V hend
  have hhead (τ : ℝ) : pathHolonomy e (twistField W (τ • Y)) y
      (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') =
      pathHolonomy e W y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') :=
    pathHolonomy_congr fun l hl ↦ by
      simp [twistField, hY l hl, selfAdjoint.expUnitary_zero]
  have hinv (u : unitary A) : ((u⁻¹ : unitary A) : A) = star (u : A) := by
    rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have hsa := (isSelfAdjoint_pathHolonomyDeriv e W Y y (List.replicate L (μ, true))).star_eq
  have hD : HasDerivAt (fun τ : ℝ ↦
      ((pathHolonomy e (twistField W (τ • Y)) y (blockLoopWord L μ Γ Γ') : unitary A) : A))
      (((pathHolonomy e W y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ') :
        unitary A) : A) *
        star ((I • pathHolonomyDeriv W e Y y (List.replicate L (μ, true))) *
          ((pathHolonomy e W y (List.replicate L (μ, true)) : unitary A) : A))) 0 := by
    refine ((hasDerivAt_pathHolonomy_twistField W e Y y _).star.const_mul _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ ?_)
    simp only [hfac, hhead, Submonoid.coe_mul, hinv]
  rw [pathHolonomyDeriv_eq_of_hasDerivAt e W Y y _ hD, hfac W]
  simp only [Submonoid.coe_mul, hinv, star_mul, star_star, star_smul, hsa, Complex.star_def,
    Complex.conj_I, unitaryConj_apply, mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    mul_neg, I_mul_I, neg_neg, one_smul]

end Loop

section Seam

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N]

/-- **A loop with a transverse offset reads the seam only on its closing straight path**: in the
direction `X δ_s` of the seam `s` of `c`, the linearised transport around a loop of `c` whose
offset `n` has `n ν ≠ 0` for some `ν ≠ μ` is `-Ad(U(loop)) h_S` (row.tex, the head avoids the
seam: `seamLink_notMem_pathLinks_loopHead`). -/
theorem pathHolonomyDeriv_blockLoopWord_seamLink (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
    (c : LatticeLink (ι → ZMod N) ι) (X : selfAdjoint A)
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) {ν : ι}
    (hν : ν ≠ c.dir) (htν : t.1 ν ≠ 0) :
    pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
      -unitaryConj (pathHolonomy (Pi.single · 1) W (torusBlockCenter L N c.site)
          (blockLoopWord L c.dir t.2.1 t.2.2))
        (pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
          (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))) := by
  obtain ⟨hn, hΓ, hΓ'⟩ : t.1 ∈ blockOffsets L ∧ t.2.1 ∈ contourFamily t.1 ∧
      t.2.2 ∈ contourFamily t.1 := by
    simpa [loopIndex, Finset.mem_sigma, Finset.mem_product] using ht
  refine pathHolonomyDeriv_blockLoopWord_eq_neg_unitaryConj _ W hΓ hΓ' _ _ fun l hl ↦ ?_
  have hne : l ≠ seamLink L N c := fun h ↦
    seamLink_notMem_pathLinks_loopHead c hn hν htν hΓ hΓ' (by rw [← h]; exact hl)
  exact Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint A) hne X

/-- A weighted sum of `h - Ad(u_t) h` with weights of total mass at most `1` and unitaries within
`b` of `1` has norm at most `2 b ‖h‖` (`norm_unitaryConj_sub_le`). -/
theorem norm_sum_smul_sub_unitaryConj_le {T : Type*} (F : Finset T) (w : T → ℝ)
    (u : T → unitary A) (h : A) {b : ℝ} (hb : 0 ≤ b) (hw : ∀ t ∈ F, 0 ≤ w t)
    (hw1 : ∑ t ∈ F, w t ≤ 1) (hu : ∀ t ∈ F, ‖(u t : A) - 1‖ ≤ b) :
    ‖∑ t ∈ F, w t • (h - unitaryConj (u t) h)‖ ≤ 2 * b * ‖h‖ := by
  calc ‖∑ t ∈ F, w t • (h - unitaryConj (u t) h)‖
      ≤ ∑ t ∈ F, ‖w t • (h - unitaryConj (u t) h)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ F, w t * (2 * b * ‖h‖) := Finset.sum_le_sum fun t ht ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw t ht)]
        refine mul_le_mul_of_nonneg_left ?_ (hw t ht)
        rw [norm_sub_rev]
        refine (norm_unitaryConj_sub_le _ _).trans ?_
        have := hu t ht
        gcongr
    _ = (∑ t ∈ F, w t) * (2 * b * ‖h‖) := (Finset.sum_mul _ _ _).symm
    _ ≤ 1 * (2 * b * ‖h‖) := mul_le_mul_of_nonneg_right hw1 (by positivity)
    _ = 2 * b * ‖h‖ := one_mul _

/-- **The linearised average in the direction of the seam is `p h_S` up to the loops** (row.tex,
the seam row): with `p` the weight of the loops along the axis (offsets vanishing off `μ`, whose
transport is `1`) and loops within `b` of `1`, the linearised average `∑ₜ wₜ h_{loop t} + h_S` in
the direction `X δ_s` is within `2 b ‖h_S‖` of `p h_S`; every other loop contributes
`-Ad(U(loop)) h_S`. -/
theorem norm_linearisedBlockAverage_seamLink_sub_le
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (c : LatticeLink (ι → ZMod N) ι)
    (X : selfAdjoint A) {b : ℝ} (hb : 0 ≤ b)
    (hloop : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L N c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ b) :
    ‖linearisedBlockAverage (Pi.single · 1) W L (torusBlockCenter L N c.site) c.dir
        (Pi.single (seamLink L N c) X) -
      (∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0),
        loopWeight L t) • pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
          (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))‖ ≤
      2 * b * ‖pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))‖ := by
  have hL : 0 < L := NeZero.pos L
  obtain ⟨h, hh⟩ : ∃ h, h = pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
      (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) := ⟨_, rfl⟩
  have hsplit := Finset.sum_filter_add_sum_filter_not (loopIndex (ι := ι) L)
    (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0) fun t ↦ loopWeight L t •
      pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2)
  have hw := Finset.sum_filter_add_sum_filter_not (loopIndex (ι := ι) L)
    (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0) (loopWeight L)
  rw [sum_loopWeight hL] at hw
  have hP : ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0),
      loopWeight L t • pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2) = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    obtain ⟨ht, hPt⟩ := Finset.mem_filter.1 ht
    obtain ⟨-, hΓ, hΓ'⟩ : t.1 ∈ blockOffsets L ∧ t.2.1 ∈ contourFamily t.1 ∧
        t.2.2 ∈ contourFamily t.1 := by
      simpa [loopIndex, Finset.mem_sigma, Finset.mem_product] using ht
    rw [pathHolonomyDeriv_eq_zero_of_forall_eq_one _ W _ _ _
      fun V ↦ pathHolonomy_blockLoopWord_eq_one hPt hΓ hΓ' V _, smul_zero]
  have hNP : ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ¬∀ ν, ν ≠ c.dir → t.1 ν = 0),
      loopWeight L t • pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L N c) X)
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2) =
      ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ¬∀ ν, ν ≠ c.dir → t.1 ν = 0),
        loopWeight L t • -unitaryConj (pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) h := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨ht, hPt⟩ := Finset.mem_filter.1 ht
    obtain ⟨ν, hν, htν⟩ : ∃ ν, ν ≠ c.dir ∧ t.1 ν ≠ 0 := by
      simpa only [not_forall, exists_prop] using hPt
    rw [pathHolonomyDeriv_blockLoopWord_seamLink W c X ht hν htν, hh]
  have hp : (∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0),
      loopWeight L t) = 1 - ∑ t ∈ (loopIndex (ι := ι) L).filter
        (fun t ↦ ¬∀ ν, ν ≠ c.dir → t.1 ν = 0), loopWeight L t := by
    linarith
  have hq1 : ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ¬∀ ν, ν ≠ c.dir → t.1 ν = 0),
      loopWeight L t ≤ 1 := by
    have : 0 ≤ ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0),
        loopWeight L t := Finset.sum_nonneg fun t _ ↦ (loopWeight_pos hL t).le
    linarith
  rw [← hh, linearisedBlockAverage, ← hh, ← hsplit, hP, hNP, zero_add, hp, sub_smul, one_smul,
    Finset.sum_smul]
  have key : ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ¬∀ ν, ν ≠ c.dir → t.1 ν = 0),
        loopWeight L t • -unitaryConj (pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) h + h -
      (h - ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ¬∀ ν, ν ≠ c.dir → t.1 ν = 0),
        loopWeight L t • h) =
      ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ¬∀ ν, ν ≠ c.dir → t.1 ν = 0),
        loopWeight L t • (h - unitaryConj (pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L N c.site) (blockLoopWord L c.dir t.2.1 t.2.2)) h) := by
    simp only [smul_sub, smul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    abel
  rw [key]
  exact norm_sum_smul_sub_unitaryConj_le _ _ _ h hb (fun t _ ↦ (loopWeight_pos hL t).le) hq1
    fun t ht ↦ hloop t (Finset.mem_filter.1 ht).1

/-- **The loops along the axis carry at least the weight of the zero offset**, a positive number
independent of the link. -/
theorem loopWeight_zero_le_sum_loopWeight_filter (μ : ι) :
    loopWeight L ⟨(0 : ι → ℤ), ([], [])⟩ ≤
      ∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ∀ ν, ν ≠ μ → t.1 ν = 0), loopWeight L t := by
  have hL : 0 < L := NeZero.pos L
  have h0 : ([] : List (ι × Bool)) ∈ contourFamily (0 : ι → ℤ) := by
    simpa using axialWord_mem_contourFamily (ι := ι) 0
  refine Finset.single_le_sum (f := loopWeight L) (fun t _ ↦ (loopWeight_pos hL t).le) ?_
  exact Finset.mem_filter.2 ⟨Finset.mem_sigma.2 ⟨zero_mem_blockOffsets,
    Finset.mem_product.2 ⟨h0, h0⟩⟩, fun _ _ ↦ rfl⟩

/-- **The one-step linearised average is the transported abelian one up to the loops, on every
torus**: there are `C ≥ 0` and `ρ > 0` (depending on `d`, `L` and `A` only) such that on every
torus `(ℤ/LM)^ι`, on every coarse link `c` whose loops are within `b < ρ` of `1`, the row of `c` is
analytic at `0` and `‖q(W) Y (c) - linearisedBlockAverage‖ ≤ C b η` for `‖Y(l)‖ ≤ η`
(`exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField_of_loop` applied once on `ℤ^ι` and
pulled back, as in `exists_norm_stepAverageDeriv_sub_linearAverageC_le`). -/
theorem exists_norm_stepAverageDeriv_sub_linearisedBlockAverage_le :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (M : ℕ) [NeZero M]
      (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι) {b : ℝ},
      0 ≤ b → b < ρ →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ b) →
      AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 ∧
      ∀ (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) {η : ℝ}, (∀ l, ‖Y l‖ ≤ η) →
        ‖(stepAverageDeriv L M W Y c : A) -
          linearisedBlockAverage (Pi.single · 1) W L (torusBlockCenter L M c.site) c.dir Y‖ ≤
            C * b * η := by
  have hL : 0 < L := NeZero.pos L
  classical
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, H₁⟩ := exists_hasDerivAt_argSelfAdjoint_blockAverage_twistField_of_loop
    (X := ι → ℤ) (ι := ι) (A := A) (Pi.single · 1) hL
  obtain ⟨r, hr, Harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨C₁, min ρ₁ r, hC₁, lt_min hρ₁ hr, fun M _ W c b hb hbρ hloop ↦ ?_⟩
  have hS : AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 :=
    analyticAt_stepCoord_apply hr (fun hf h₀ ↦ Harg hf h₀) W c fun t ht ↦
      (hloop t ht).trans_lt (hbρ.trans_le (min_le_right _ _))
  refine ⟨hS, fun Y η hY ↦ ?_⟩
  set y := torusBlockCenter L M c.site with hydef
  set π := ZMod.torusCast (ι := ι) (L * M) with hπdef
  have hπ : ∀ ν, π (Pi.single ν 1) = Pi.single ν 1 := fun ν ↦ ZMod.torusCast_single (L * M) ν
  set ŷ : ι → ℤ := fun ν ↦ ((L * (c.site ν).val + L / 2 : ℕ) : ℤ) with hŷdef
  have hŷ : π ŷ = y := by
    funext ν
    simp only [π, ŷ, y, ZMod.torusCast_apply, torusBlockCenter, Int.cast_natCast]
  set Ŵ : LatticeLink (ι → ℤ) ι → unitary A := fun l ↦ W ⟨π l.site, l.dir⟩ with hŴdef
  set Ŷ : LatticeLink (ι → ℤ) ι → selfAdjoint A := fun l ↦ Y ⟨π l.site, l.dir⟩ with hŶdef
  have hŴ : ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1) Ŵ ŷ (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) :
        A) - 1‖ ≤ b := fun t ht ↦ by
    rw [hŴdef, pathHolonomy_comp_map π hπ, hŷ]
    exact hloop t ht
  obtain ⟨q, hq, hqb⟩ := H₁ Ŵ hb (hbρ.trans_le (min_le_left _ _)) ŷ c.dir hŴ Ŷ
    (fun l ↦ hY _)
  have hfun : (fun τ : ℝ ↦ (Unitary.argSelfAdjoint
      (blockAverage (Pi.single · 1) L (twistField Ŵ (τ • Ŷ)) ŷ c.dir *
        (blockAverage (Pi.single · 1) L Ŵ ŷ c.dir)⁻¹) : A)) = fun τ : ℝ ↦
      ((stepCoord L M W (τ • Y) c : selfAdjoint A) : A) := by
    funext τ
    have e₁ : twistField Ŵ (τ • Ŷ) = fun l ↦ twistField W (τ • Y) ⟨π l.site, l.dir⟩ := rfl
    rw [e₁, hŴdef, blockAverage_comp_map π hπ, blockAverage_comp_map π hπ, hŷ]
    rfl
  rw [hfun] at hq
  have hqe : ((stepAverageDeriv L M W Y c : selfAdjoint A) : A) = q :=
    (hasDerivAt_coe_stepCoord_smul W c hS.differentiableAt Y).unique hq
  rw [linearisedBlockAverage_comp_map π hπ, hŷ] at hqb
  rw [hqe]
  exact hqb

/-- **The one-step linearised average in the direction of the seam is `p Ad(g)` up to the loops,
on every torus** (row.tex, `Ad(p id + E)` with `‖E‖ = O(max ‖loop - 1‖)`): there are `C ≥ 0` and
`ρ > 0` (depending on `d`, `L` and `A` only) such that on every coarse link whose loops are within
`b < ρ` of `1`, `‖q(W)(X δ_s)(c) - p h_S‖ ≤ C b ‖X‖`, `p` the weight of the loops along the axis
and `h_S = ± Ad(g) X` of norm `‖X‖` (the straight path reads the seam once). -/
theorem exists_norm_stepAverageDeriv_seamLink_sub_le :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (M : ℕ) [NeZero M]
      (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι) {b : ℝ},
      0 ≤ b → b < ρ →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ b) →
      AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 ∧ ∀ X : selfAdjoint A,
        ‖(stepAverageDeriv L M W (Pi.single (seamLink L M c) X) c : A) -
          (∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0),
            loopWeight L t) • pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L M c) X)
              (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))‖ ≤ C * b * ‖X‖ ∧
        ‖pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L M c) X)
          (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))‖ = ‖X‖ := by
  obtain ⟨C, ρ, hC, hρ, H⟩ :=
    exists_norm_stepAverageDeriv_sub_linearisedBlockAverage_le (ι := ι) (A := A) (L := L)
  refine ⟨C + 2, ρ, by positivity, hρ, fun M _ W c b hb hbρ hloop ↦
    ⟨(H M W c hb hbρ hloop).1, fun X ↦ ?_⟩⟩
  have hhS : ‖pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L M c) X)
      (torusBlockCenter L M c.site) (List.replicate L (c.dir, true))‖ = ‖X‖ := by
    obtain ⟨g, hg | hg⟩ := exists_pathHolonomyDeriv_single_eq_of_count_eq_one (Pi.single · 1) W
      (count_seamLink_pathLinks_replicate c) X
    · exact (congrArg norm hg).trans (norm_unitaryConj_apply _ _)
    · exact (congrArg norm hg).trans ((norm_neg _).trans (norm_unitaryConj_apply _ _))
  refine ⟨?_, hhS⟩
  have hY : ∀ l, ‖(Pi.single (seamLink L M c) X :
      LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) l‖ ≤ ‖X‖ := fun l ↦ by
    by_cases hl : l = seamLink L M c
    · exact le_of_eq (by rw [hl, Pi.single_eq_same])
    · rw [Pi.single_eq_of_ne hl, norm_zero]
      exact norm_nonneg _
  have h1 := (H M W c hb hbρ hloop).2 _ hY
  have h2 := norm_linearisedBlockAverage_seamLink_sub_le W c X hb hloop
  rw [hhS] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (linearisedBlockAverage (Pi.single · 1) W L
    (torusBlockCenter L M c.site) c.dir (Pi.single (seamLink L M c) X)) _).trans
      ((add_le_add h1 h2).trans_eq (by ring))

/-- **The seam row of the one-step linearised average is injective, uniformly** (the seam
derivative `Ad(p id + E)` is invertible for small loops): there are `κ > 0` and `ρ > 0`
(depending on `d`, `L` and `A` only) such that on every torus and every coarse link whose loops
are within `b < ρ` of `1`, `κ ‖X‖ ≤ ‖q(W)(X δ_s)(c)‖`. -/
theorem exists_mul_norm_le_norm_stepAverageDeriv_seamLink :
    ∃ κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ ∀ (M : ℕ) [NeZero M]
      (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (c : LatticeLink (ι → ZMod M) ι) {b : ℝ},
      0 ≤ b → b < ρ →
      (∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) W (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ ≤ b) →
      AnalyticAt ℝ (fun Y ↦ stepCoord L M W Y c) 0 ∧ ∀ X : selfAdjoint A,
        κ * ‖X‖ ≤ ‖(stepAverageDeriv L M W (Pi.single (seamLink L M c) X) c : A)‖ := by
  have hL : 0 < L := NeZero.pos L
  obtain ⟨C, ρ, hC, hρ, H⟩ :=
    exists_norm_stepAverageDeriv_seamLink_sub_le (ι := ι) (A := A) (L := L)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = loopWeight (ι := ι) L ⟨0, ([], [])⟩ := ⟨_, rfl⟩
  have hw₀p : 0 < w₀ := by
    rw [hw₀]
    exact loopWeight_pos hL _
  refine ⟨w₀ / 2, min ρ (w₀ / (2 * (C + 1))), by positivity, lt_min hρ (by positivity),
    fun M _ W c b hb hbρ hloop ↦ ?_⟩
  obtain ⟨hS, H'⟩ := H M W c hb (hbρ.trans_le (min_le_left _ _)) hloop
  refine ⟨hS, fun X ↦ ?_⟩
  obtain ⟨h1, h2⟩ := H' X
  have hp := loopWeight_zero_le_sum_loopWeight_filter (ι := ι) (L := L) c.dir
  rw [← hw₀] at hp
  have hb' : b < w₀ / (2 * (C + 1)) := hbρ.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at hb'
  have hb'' : 2 * (C * b) + 2 * b < w₀ := by
    linarith [hb', show b * (2 * (C + 1)) = 2 * (C * b) + 2 * b by ring]
  generalize ((stepAverageDeriv L M W (Pi.single (seamLink L M c) X) c : selfAdjoint A) : A) = q
    at h1 ⊢
  generalize pathHolonomyDeriv W (Pi.single · 1) (Pi.single (seamLink L M c) X)
    (torusBlockCenter L M c.site) (List.replicate L (c.dir, true)) = hS' at h1 h2
  generalize (∑ t ∈ (loopIndex (ι := ι) L).filter (fun t ↦ ∀ ν, ν ≠ c.dir → t.1 ν = 0),
    loopWeight L t) = p at h1 hp
  have hp0 : 0 ≤ p := hw₀p.le.trans hp
  have h3 : ‖p • hS'‖ - ‖q‖ ≤ C * b * ‖X‖ := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [norm_sub_rev]
    exact h1
  rw [norm_smul, Real.norm_of_nonneg hp0, h2] at h3
  have h4 : w₀ * ‖X‖ ≤ p * ‖X‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have h5 : C * b ≤ w₀ / 2 := by linarith
  have h6 : C * b * ‖X‖ ≤ w₀ / 2 * ‖X‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
  linarith

end Seam

end LatticeGauge


/-! ### Axiom guards -/

/-- info:
'LatticeGauge.pathHolonomyDeriv_eq_of_hasDerivAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomyDeriv_eq_of_hasDerivAt

/-- info:
'LatticeGauge.pathHolonomyDeriv_eq_zero_of_forall_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomyDeriv_eq_zero_of_forall_eq_one

/-- info:
'LatticeGauge.hasDerivAt_coe_expUnitary_smul_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_coe_expUnitary_smul_zero

/-- info:
'LatticeGauge.twistField_smul_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.twistField_smul_single

/-- info:
'LatticeGauge.exists_pathHolonomyDeriv_single_eq_of_count_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_pathHolonomyDeriv_single_eq_of_count_eq_one

/-- info:
'LatticeGauge.pathHolonomyDeriv_blockLoopWord_eq_neg_unitaryConj'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomyDeriv_blockLoopWord_eq_neg_unitaryConj

/-- info:
'LatticeGauge.pathHolonomyDeriv_blockLoopWord_seamLink'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.pathHolonomyDeriv_blockLoopWord_seamLink

/-- info:
'LatticeGauge.norm_sum_smul_sub_unitaryConj_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_smul_sub_unitaryConj_le

/-- info:
'LatticeGauge.norm_linearisedBlockAverage_seamLink_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_linearisedBlockAverage_seamLink_sub_le

/-- info:
'LatticeGauge.loopWeight_zero_le_sum_loopWeight_filter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.loopWeight_zero_le_sum_loopWeight_filter

/-- info:
'LatticeGauge.exists_norm_stepAverageDeriv_sub_linearisedBlockAverage_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_stepAverageDeriv_sub_linearisedBlockAverage_le

/-- info:
'LatticeGauge.exists_norm_stepAverageDeriv_seamLink_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_stepAverageDeriv_seamLink_sub_le

/-- info:
'LatticeGauge.exists_mul_norm_le_norm_stepAverageDeriv_seamLink'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mul_norm_le_norm_stepAverageDeriv_seamLink
