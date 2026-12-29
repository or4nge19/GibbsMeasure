/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.SpecialUnitaryUniform
public import GibbsMeasure.Mathlib.Analysis.Analytic.ConjSemilinear

/-!
# The real structure of the constraint on the uniform ball

T. Bałaban, CMP 102 (1985), the volume-uniform background field (`exists_uniform_
specialUnitaryBackgroundField`): its data are Hermitian for real gauge fields, and the uniform
lift through one averaging step needs the background of Hermitian data to be Hermitian on a
ball whose radius does not depend on the volume. The fixed-volume statements
(`eventually_coarseLogC_star`, `eventually_axialStar_backgroundField`) hold on neighbourhoods
that may depend on the torus.

* `exists_ball_coarseLogC_fieldStar`: **the constraint of the adjoint field on the uniform
  ball**, `-i log M(Z⋆) = (-i log M(Z))⋆` for every fine field with `‖Z‖ < R`, `R` depending on
  `d`, `L` and `A` only. For every continuous linear functional `φ`, the function
  `Z ↦ φ (-i log M(Z) - (-i log M(Z⋆))⋆)` is analytic on the uniform ball of analyticity
  `exists_ball_coarseLogC` (the second term through `AnalyticAt.conj_comp_of_norm_map`). It
  vanishes near `0` (`eventually_coarseLogC_star`), so it vanishes on the connected ball, and the
  functionals separate the points of `A`.
* `axialEmbed_fieldStar`, `pairing_fieldStar`: the axial embedding commutes with the adjoint, and
  the multiplier pairing of the adjoints is the conjugate, `τ (μ⋆ w⋆) = conj τ (μ w)` for a cyclic
  trace with `τ (a⋆) = conj (τ a)`.
* `fderiv_wilsonActionC_fieldStar`, `fderiv_coarseLogC_fieldStar`: the derivatives of the
  holomorphic Wilson action and of the constraint at the adjoint, in the adjoint direction, are the
  conjugate and the adjoint of the derivatives (the latter on a ball where the constraint is
  analytic and real).
* `isSpecialUnitaryBackgroundFieldEq_fieldStar`: **the adjoint of a solution of the `SU(n)`
  background equations for `b` solves them for `b⋆`**, on such a ball.
* `exists_uniform_specialUnitaryBackgroundField_star`: **the volume-uniform `SU(n)` background
  field of Hermitian data is Hermitian**: `exists_uniform_specialUnitaryBackgroundField` on a
  smaller ball, with `(ξ b).1⋆ = (ξ b).1` and `(ξ b).2⋆ = (ξ b).2` for Hermitian traceless `b`
  (the adjoint of `ξ b` is a traceless solution in the ball of uniqueness).
-/

@[expose] public section

open Filter Topology Metric
open scoped ComplexConjugate

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The constraint of the adjoint field on the uniform ball**: there is `R > 0`, depending on
`d`, `L` and `A` only, such that on every torus `-i log M(Z⋆) = (-i log M(Z))⋆` for every fine
field with `‖Z‖ < R` (the fixed-volume form is `eventually_coarseLogC_star`). -/
theorem exists_ball_coarseLogC_fieldStar (L : ℕ) [NeZero L] :
    ∃ R > 0, ∀ (N : ℕ) [NeZero N],
      ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R,
        coarseLogC L N (fieldStar Z) = fieldStar (coarseLogC L N Z) := by
  obtain ⟨R, hR, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  refine ⟨R, hR, fun N _ Z hZ ↦ ?_⟩
  funext c
  have hσ : ∀ W ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → A) R, fieldStar W ∈ ball 0 R :=
    fun W hW ↦ by
      rw [mem_ball_zero_iff] at hW ⊢
      rwa [norm_fieldStar]
  set F : (LatticeLink (ι → ZMod (L * N)) ι → A) → A :=
    fun W ↦ coarseLogC L N W c - star (coarseLogC L N (fieldStar W) c) with hF
  have hF0 : ∀ᶠ W in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), F W = 0 := by
    filter_upwards [eventually_coarseLogC_star (A := A) (ι := ι) (L := L) (N := N)] with W hW
    have h := congrFun hW c
    simp only [hF]
    change coarseLogC L N W c - star (coarseLogC L N (fun l ↦ star (W l)) c) = 0
    rw [h, star_star, sub_self]
  have hFZ : F Z = 0 := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun φ ↦ ?_
    let ψ : StrongDual ℂ A :=
      { toFun := fun x ↦ conj (φ (star x))
        map_add' := fun x y ↦ by simp [star_add]
        map_smul' := fun a x ↦ by simp [star_smul]
        cont := Complex.continuous_conj.comp (φ.continuous.comp continuous_star) }
    have hψ (y : A) : φ (star y) = conj (ψ y) := by simp [ψ]
    have han : AnalyticOnNhd ℂ (fun W ↦ φ (F W)) (ball 0 R) := by
      intro W hW
      have h1 : AnalyticAt ℂ (fun W ↦ φ (coarseLogC L N W c)) W :=
        φ.analyticAt _ |>.comp ((hball N c).1 W hW)
      have h2 : AnalyticAt ℂ (fun W ↦ conj (ψ (coarseLogC L N (fieldStar W) c))) W := by
        refine AnalyticAt.conj_comp_of_norm_map (f := fun V ↦ ψ (coarseLogC L N V c))
          (fun x y ↦ map_add fieldStar x y) (fun a x ↦ fieldStar_smul a x) norm_fieldStar ?_
        exact ψ.analyticAt _ |>.comp ((hball N c).1 _ (hσ W hW))
      refine (h1.sub h2).congr (Eventually.of_forall fun V ↦ ?_)
      simp only [hF, map_sub, hψ, Pi.sub_apply]
    have hEq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self hR) (by
        filter_upwards [hF0] with W hW
        simp [hW])
    simpa using hEq hZ
  rw [fieldStar_apply, sub_eq_zero.1 hFZ, star_star]

section Adjoint

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- The axial embedding commutes with the adjoint. -/
theorem axialEmbed_fieldStar (Y : Abelian.AxialLink L N o → A) :
    axialEmbed A L N o (fieldStar Y) = fieldStar (axialEmbed A L N o Y) := by
  funext l
  by_cases h : l ∈ Abelian.treeLinks L N o <;> simp [axialEmbed, h]

/-- **The pairing of the adjoints is the conjugate pairing**, `Σ τ (μ⋆ w⋆) = conj Σ τ (μ w)`, for a
cyclic `τ` with `τ (a⋆) = conj (τ a)`. -/
theorem pairing_fieldStar [FiniteDimensional ℂ A] (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hτstar : ∀ a, τ (star a) = conj (τ a))
    (μ w : LatticeLink (ι → ZMod N) ι → A) :
    pairing N τ (fieldStar μ) (fieldStar w) = conj (pairing N τ μ w) := by
  simp only [pairing_apply, fieldStar_apply, map_sum, ← star_mul, hτstar, hτ (w _)]

end Adjoint

section SpecialUnitary

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

/-- **The derivative of the holomorphic Wilson action at the adjoint**:
`f′(Z⋆) Y⋆ = conj (f′(Z) Y)` (`wilsonActionC_star`, `τ = Tr`). -/
theorem fderiv_wilsonActionC_fieldStar (Z Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :
    fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1)
        (fieldStar Z) (fieldStar Y) =
      conj (fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1)
        (traceCLM n) 1) Z Y) := by
  have hτstar := map_star_of_forall_mul_star_nonneg (traceCLM n) traceCLM_mul_star_nonneg
  have h := fderiv_apply_map_of_eventually_eq_real fieldStar (Complex.conjCLE : ℂ →L[ℝ] ℂ)
    (analyticAt_wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
      Z).differentiableAt
    (analyticAt_wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1
      _).differentiableAt
    (Eventually.of_forall fun W ↦ by
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
      exact wilsonActionC_star _ _ hτstar W) Y
  simpa using h

/-- **The derivative of the constraint at the adjoint**: on a ball where `-i log M` is analytic and
`-i log M(Z⋆) = (-i log M(Z))⋆` (`exists_ball_coarseLogC`, `exists_ball_coarseLogC_fieldStar`),
its derivative satisfies `(-i log M)′(Z⋆) Y⋆ = ((-i log M)′(Z) Y)⋆`. -/
theorem fderiv_coarseLogC_fieldStar {R : ℝ}
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ coarseLogC L N Z c) (ball 0 R))
    (hstar : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) R,
      coarseLogC L N (fieldStar Z) = fieldStar (coarseLogC L N Z))
    {Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ} (hZ : Z ∈ ball 0 R)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) :
    fderiv ℂ (coarseLogC L N) (fieldStar Z) (fieldStar Y) =
      fieldStar (fderiv ℂ (coarseLogC L N) Z Y) := by
  have hZ' : fieldStar Z ∈ ball 0 R := by
    rw [mem_ball_zero_iff, norm_fieldStar]
    exact mem_ball_zero_iff.1 hZ
  have hd : DifferentiableAt ℂ (coarseLogC L N) Z :=
    (analyticAt_pi_iff.2 fun c ↦ (hC c) Z hZ).differentiableAt
  have hd' : DifferentiableAt ℂ (coarseLogC L N) (fieldStar Z) :=
    (analyticAt_pi_iff.2 fun c ↦ (hC c) _ hZ').differentiableAt
  have hev : ∀ᶠ W in 𝓝 Z, coarseLogC L N (fieldStar W) = fieldStar (coarseLogC L N W) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hZ) fun W hW ↦ hstar W hW
  exact fderiv_apply_map_of_eventually_eq_real fieldStar fieldStar hd hd'
    (hev.mono fun W hW ↦ by exact hW) Y

/-- **The adjoint of a solution of the `SU(n)` background equations** (step H3 of the uniform
Hermiticity): on a ball of radius `R` where `-i log M` is analytic and real, if `x = (Y, μ)` solves
`IsSpecialUnitaryBackgroundFieldEq` for `b` with `‖Y‖ < R`, then `(Y⋆, μ⋆)` solves it for `b⋆`. -/
theorem isSpecialUnitaryBackgroundFieldEq_fieldStar {R : ℝ}
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦ coarseLogC L N Z c) (ball 0 R))
    (hstar : ∀ Z ∈ ball (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ) R,
      coarseLogC L N (fieldStar Z) = fieldStar (coarseLogC L N Z))
    {b : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ}
    {x : (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)}
    (hx : IsSpecialUnitaryBackgroundFieldEq n L N o b x) (hxR : ‖x.1‖ < R) :
    IsSpecialUnitaryBackgroundFieldEq n L N o (fieldStar b) (fieldStar x.1, fieldStar x.2) := by
  have hτstar := map_star_of_forall_mul_star_nonneg (traceCLM n) traceCLM_mul_star_nonneg
  have hZ : axialEmbed (Matrix n n ℂ) L N o x.1 ∈ ball 0 R :=
    mem_ball_zero_iff.2 ((norm_axialEmbed_le _).trans_lt hxR)
  refine ⟨?_, fun a v hv ↦ ?_⟩
  · change coarseLogC L N (axialEmbed (Matrix n n ℂ) L N o (fieldStar x.1)) = fieldStar b
    rw [axialEmbed_fieldStar, hstar _ hZ, hx.1]
  have hv' : (star v).trace = 0 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, hv, star_zero]
  have hs : Pi.single a.1 v =
      fieldStar (Pi.single a.1 (star v) : LatticeLink (ι → ZMod (L * N)) ι → _) := by
    funext l
    by_cases h : l = a.1
    · subst h
      simp
    · simp [h]
  change fderiv ℂ (wilsonActionC (Γ := unitary (Matrix n n ℂ)) (Pi.single · 1) (traceCLM n) 1)
      (axialEmbed (Matrix n n ℂ) L N o (fieldStar x.1)) (Pi.single a.1 v) =
    pairing N (traceCLM n) (fieldStar x.2) (fderiv ℂ (coarseLogC L N)
      (axialEmbed (Matrix n n ℂ) L N o (fieldStar x.1)) (Pi.single a.1 v))
  rw [axialEmbed_fieldStar, hs, fderiv_wilsonActionC_fieldStar,
    fderiv_coarseLogC_fieldStar hC hstar hZ, hx.2 a (star v) hv',
    pairing_fieldStar _ traceCLM_mul_comm hτstar]

/-- **The volume-uniform `SU(n)` background field of Hermitian data is Hermitian** (T. Bałaban,
CMP 102 (1985), the background field of Theorem 1 for real gauge fields; the uniform form of
`eventually_axialStar_backgroundField`): the clauses of
`exists_uniform_specialUnitaryBackgroundField` on a ball of radius `ε` depending on `d`, `L` and
`n` only, and for traceless `b` with `b⋆ = b` the solution `ξ b = (Y, μ)` has `Y⋆ = Y` and
`μ⋆ = μ`: `(Y⋆, μ⋆)` is a traceless solution for `b⋆ = b`
(`isSpecialUnitaryBackgroundFieldEq_fieldStar`) in the ball of uniqueness. -/
theorem exists_uniform_specialUnitaryBackgroundField_star (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ ε r C : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N],
      ∃ ξ : (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) →
          (Abelian.AxialLink L N o → Matrix n n ℂ) × (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ),
        AnalyticOnNhd ℂ ξ (ball 0 ε) ∧
        ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → Matrix n n ℂ) ε,
          ‖ξ b‖ ≤ C * ‖b‖ ∧ ‖ξ b - borderedInv (Matrix n n ℂ) L N o (b, 0)‖ ≤ C * ‖b‖ ^ 2 ∧
          (b ∈ tracelessFields n _ →
            (ξ b).1 ∈ tracelessFields n _ ∧ (ξ b).2 ∈ tracelessFields n _ ∧
            IsSpecialUnitaryBackgroundFieldEq n L N o b (ξ b) ∧
            (∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → Matrix n n ℂ) ×
                (LatticeLink (ι → ZMod N) ι → Matrix n n ℂ)) r,
              x.1 ∈ tracelessFields n _ → x.2 ∈ tracelessFields n _ →
                IsSpecialUnitaryBackgroundFieldEq n L N o b x → x = ξ b) ∧
            (fieldStar b = b → fieldStar (ξ b).1 = (ξ b).1 ∧ fieldStar (ξ b).2 = (ξ b).2)) := by
  obtain ⟨ε, r, C, hε, hr, hC, h⟩ := exists_uniform_specialUnitaryBackgroundField (n := n) L ho ho'
  obtain ⟨R₁, hR₁, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := Matrix n n ℂ) L
  obtain ⟨R₂, hR₂, hstar⟩ := exists_ball_coarseLogC_fieldStar (ι := ι) (A := Matrix n n ℂ) L
  set R := min R₁ R₂ with hR
  have hR0 : 0 < R := lt_min hR₁ hR₂
  set ε' := min ε (min (r / (C + 1)) (R / (C + 1))) with hε'
  have hε'0 : 0 < ε' := lt_min hε (lt_min (by positivity) (by positivity))
  refine ⟨ε', r, C, hε'0, hr, hC, fun N _ ↦ ?_⟩
  obtain ⟨ξ, han, hξ⟩ := h N
  refine ⟨ξ, han.mono (ball_subset_ball (min_le_left _ _)), fun b hb ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hξ b (ball_subset_ball (min_le_left _ _) hb)
  refine ⟨h₁, h₂, fun hbt ↦ ?_⟩
  obtain ⟨t₁, t₂, heq, huniq⟩ := h₃ hbt
  refine ⟨t₁, t₂, heq, huniq, fun hbs ↦ ?_⟩
  have hb' : ‖b‖ < ε' := mem_ball_zero_iff.1 hb
  have hCb (s : ℝ) (hs : ε' ≤ s / (C + 1)) : ‖ξ b‖ < s := by
    have hC1 : 0 < C + 1 := by linarith
    calc ‖ξ b‖ ≤ C * ‖b‖ := h₁
      _ ≤ (C + 1) * ‖b‖ := by nlinarith [norm_nonneg b]
      _ < (C + 1) * (s / (C + 1)) := by gcongr; exact hb'.trans_le hs
      _ = s := by field_simp
  have hξr : ‖ξ b‖ < r := hCb r ((min_le_right _ _).trans (min_le_left _ _))
  have hξR : ‖(ξ b).1‖ < R :=
    (norm_fst_le _).trans_lt (hCb R ((min_le_right _ _).trans (min_le_right _ _)))
  have key := isSpecialUnitaryBackgroundFieldEq_fieldStar (o := o) (R := R)
    (fun c ↦ (hball N c).1.mono (ball_subset_ball (min_le_left _ _)))
    (fun Z hZ ↦ hstar N Z (ball_subset_ball (min_le_right _ _) hZ)) heq hξR
  rw [hbs] at key
  have hx := huniq (fieldStar (ξ b).1, fieldStar (ξ b).2) (by
      rw [mem_closedBall_zero_iff, Prod.norm_def, norm_fieldStar, norm_fieldStar,
        ← Prod.norm_def]
      exact hξr.le)
    (fieldStar_mem_tracelessFields t₁) (fieldStar_mem_tracelessFields t₂) key
  exact ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩

end SpecialUnitary

end LatticeGauge
