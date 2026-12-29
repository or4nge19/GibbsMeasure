/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureFrame
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Translation

/-!
# The translates of the constant curvature backgrounds

The real field `T = torusCurvatureField M θ c κ` of the constant curvature field of the torus
`(ℤ/M)^ι` reads the lifts of the sites to `[0, M)^ι`. This file proves that, under link
quantization, the translates of `exp (i T t₀)`, and so of the backgrounds
`U_s = curvatureBackground L N K t₀ θ c s` of the tower, are its gauge transforms by gauge
functions valued in the one-parameter group of `t₀`.

* `IsLinkQuantizedAlong M θ t₀`: **link quantization along `t₀`**,
  `exp (i θ(M v, w) t₀) = 1` and `exp (i θ(w, M v) t₀) = 1` for all `v, w`. For `A = ℂ` and
  `t₀ = 1` it is the condition `MagneticKernel.IsTorusQuantized` of the scalar phases
  (`isLinkQuantizedAlong_one_iff`). It implies the flux quantization
  `IsFluxQuantizedAlong` of the tower identities, in which both arguments are in `M ℤ^ι`
  (`IsLinkQuantizedAlong.isFluxQuantizedAlong`).
* `fieldShift_lineField_torusCurvatureField`: **the translate by `u` of `exp (i T t₀)` is its
  gauge transform by `x ↦ exp (-i θ(ũ, x̃) t₀)`**, under link quantization of `θ` and
  `exp (i κ(M v) t₀) = 1` for the seam phase `κ`. In the proof the difference of the two real
  fields on a link is a sum of six values of `θ` and `κ`, each with an argument in `M ℤ^ι`.
* `fieldShift_curvatureBackground`: **the twisted covariance of `U_s`**,
  `U_s(· + u) = g_u · U_s`, `g_u(x) = exp (-i s θ(ũ, x̃) t₀)`, when `s θ` is link quantized.
* `expUnitary_intCast_mul_smul_eq_one`, `isLinkQuantizedAlong_smul_intPhase`: integral link
  fluxes `M s Θ_{ab} ∈ 2πℤ` are link quantized along every `t₀` with `exp (2πi t₀) = 1`;
  `fieldShift_curvatureBackground_intPhase`: the joint witness at `t₀ = 1`, for every integer
  matrix of fluxes.

No statement about the Hessian, the linearised averages or the axial slices at `U_s` is made
here.

## References

* G. 't Hooft, *A property of electric and magnetic flux in non-Abelian gauge theories*,
  Nuclear Phys. B 153 (1979), 141–160: constant curvature fields on the torus with transition
  functions.
* J. Zak, *Magnetic translation group*, Phys. Rev. 134 (1964), A1602–A1606: translations
  composed with gauge transformations.
-/

@[expose] public section

namespace LatticeGauge

/-! ### Link quantization and the translates of the torus field -/

/-- **The periods of the one-parameter group `r ↦ exp (i r t₀)` are closed under the integer
multiples**: if `exp (i r t₀) = 1`, then `exp (i k r t₀) = 1` for every integer `k`. -/
theorem expUnitary_intCast_mul_smul_eq_one {A : Type*} [CStarAlgebra A] {t₀ : selfAdjoint A}
    {r : ℝ} (h : selfAdjoint.expUnitary (r • t₀) = 1) (k : ℤ) :
    selfAdjoint.expUnitary (((k : ℝ) * r) • t₀) = 1 := by
  have h₁ := map_zpow (expLine t₀) (Multiplicative.ofAdd r) k
  rw [← ofAdd_zsmul, expLine_ofAdd, expLine_ofAdd, h, one_zpow, zsmul_eq_mul] at h₁
  exact h₁

section Background

variable {A : Type*} [CStarAlgebra A] {ι : Type*}

/-- **Link quantization along the generator `t₀`** on the torus `(ℤ/M)^ι`:
`exp (i θ(M v, w) t₀) = 1` and `exp (i θ(w, M v) t₀) = 1` for all `v, w`. For `A = ℂ` and
`t₀ = 1` it is the condition `MagneticKernel.IsTorusQuantized` of the scalar phases
(`isLinkQuantizedAlong_one_iff`). It implies the flux quantization
`IsFluxQuantizedAlong` of the torus field (`IsLinkQuantizedAlong.isFluxQuantizedAlong`), in
which both arguments are in `M ℤ^ι`. -/
def IsLinkQuantizedAlong (M : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (t₀ : selfAdjoint A) : Prop :=
  ∀ v w : ι → ℤ, selfAdjoint.expUnitary (θ ((M : ℤ) • v) w • t₀) = 1 ∧
    selfAdjoint.expUnitary (θ w ((M : ℤ) • v) • t₀) = 1

variable [DecidableEq ι]

/-- **The translates of the torus field are its gauge transforms**: under link quantization along
`t₀` of the form `θ`, and `exp (i κ(M v) t₀) = 1` for the seam phase `κ`, the translate by `u` of
`exp (i T t₀)`, `T = torusCurvatureField M θ c κ`, is its gauge transform by
`x ↦ exp (-i θ(ũ, x̃) t₀)`, `ũ` and `x̃` the lifts to `[0, M)^ι`. -/
theorem fieldShift_lineField_torusCurvatureField {M : ℕ} [NeZero M]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} (hq : IsLinkQuantizedAlong M θ t₀)
    (c : ι → ℝ) {κ : (ι → ℤ) →+ ℝ}
    (hκ : ∀ v : ι → ℤ, selfAdjoint.expUnitary (κ ((M : ℤ) • v) • t₀) = 1) (u : ι → ZMod M) :
    fieldShift u (lineField t₀ (torusCurvatureField M θ c κ)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ selfAdjoint.expUnitary ((-θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀))
        (lineField t₀ (torusCurvatureField M θ c κ)) := by
  funext l
  obtain ⟨x, μ⟩ := l
  have hadd : ∀ {r r' : ℝ}, selfAdjoint.expUnitary (r • t₀) = 1 →
      selfAdjoint.expUnitary (r' • t₀) = 1 → selfAdjoint.expUnitary ((r + r') • t₀) = 1 :=
    fun h h' ↦ by rw [expUnitary_smul_add, h, h', mul_one]
  have hneg : ∀ {r : ℝ}, selfAdjoint.expUnitary (r • t₀) = 1 →
      selfAdjoint.expUnitary ((-r) • t₀) = 1 := fun h ↦ by
    rw [neg_smul, ← expUnitary_inv, h, inv_one]
  obtain ⟨a, ha⟩ : ∃ a : ι → ℤ, ZMod.torusLift x + ZMod.torusLift u =
      ZMod.torusLift (x + u) + (M : ℤ) • a := by
    have h := ZMod.eq_torusLift_torusCast_add_smul M (ZMod.torusLift x + ZMod.torusLift u)
    rw [map_add, ZMod.torusCast_torusLift, ZMod.torusCast_torusLift] at h
    exact ⟨_, h⟩
  have hstep (y : ι → ZMod M) : ∃ q : ι → ℤ, ZMod.torusLift y + Pi.single μ 1 =
      ZMod.torusLift (y + Pi.single μ 1) + (M : ℤ) • q := by
    have h := ZMod.eq_torusLift_torusCast_add_smul M (ZMod.torusLift y + Pi.single μ 1)
    rw [map_add, ZMod.torusCast_torusLift, ZMod.torusCast_single] at h
    exact ⟨_, h⟩
  obtain ⟨q, hq₁⟩ := hstep x
  obtain ⟨q', hq₂⟩ := hstep (x + u)
  have hw : ZMod.torusLift x + Pi.single μ 1 - ZMod.torusLift (x + Pi.single μ 1) =
      (M : ℤ) • q := by rw [hq₁, add_sub_cancel_left]
  have hw' : ZMod.torusLift (x + u) + Pi.single μ 1 -
      ZMod.torusLift (x + u + Pi.single μ 1) = (M : ℤ) • q' := by
    rw [hq₂, add_sub_cancel_left]
  have e₁ : θ (ZMod.torusLift (x + u)) (Pi.single μ 1) =
      θ (ZMod.torusLift x) (Pi.single μ 1) + θ (ZMod.torusLift u) (Pi.single μ 1) -
        θ ((M : ℤ) • a) (Pi.single μ 1) := by
    have h := congrArg (fun z ↦ θ z (Pi.single μ 1)) ha
    simp only [map_add, AddMonoidHom.add_apply] at h
    linarith
  have e₂ : θ (ZMod.torusLift u) (ZMod.torusLift (x + Pi.single μ 1)) =
      θ (ZMod.torusLift u) (ZMod.torusLift x) + θ (ZMod.torusLift u) (Pi.single μ 1) -
        θ (ZMod.torusLift u) ((M : ℤ) • q) := by
    have h := congrArg (θ (ZMod.torusLift u)) hq₁
    simp only [map_add] at h
    linarith
  have hT (y : ι → ZMod M) : torusCurvatureField M θ c κ ⟨y, μ⟩ =
      θ (ZMod.torusLift y) (Pi.single μ 1) + c μ -
        (θ (ZMod.torusLift y + Pi.single μ 1 - ZMod.torusLift (y + Pi.single μ 1))
            (ZMod.torusLift (y + Pi.single μ 1)) +
          κ (ZMod.torusLift y + Pi.single μ 1 - ZMod.torusLift (y + Pi.single μ 1))) :=
    rfl
  have key : torusCurvatureField M θ c κ ⟨x + u, μ⟩ =
      -θ (ZMod.torusLift u) (ZMod.torusLift x) + torusCurvatureField M θ c κ ⟨x, μ⟩ +
        θ (ZMod.torusLift u) (ZMod.torusLift (x + Pi.single μ 1)) +
        (-θ ((M : ℤ) • a) (Pi.single μ 1) +
          -θ ((M : ℤ) • q') (ZMod.torusLift (x + u + Pi.single μ 1)) + -κ ((M : ℤ) • q') +
          θ ((M : ℤ) • q) (ZMod.torusLift (x + Pi.single μ 1)) + κ ((M : ℤ) • q) +
          θ (ZMod.torusLift u) ((M : ℤ) • q)) := by
    rw [hT, hT, hw, hw']
    linarith
  have hP := hadd (hadd (hadd (hadd (hadd (hneg (hq a (Pi.single μ 1)).1)
    (hneg (hq q' (ZMod.torusLift (x + u + Pi.single μ 1))).1)) (hneg (hκ q')))
    (hq q (ZMod.torusLift (x + Pi.single μ 1))).1) (hκ q)) (hq q (ZMod.torusLift u)).2
  rw [fieldShift_apply, gaugeTransform_apply]
  change selfAdjoint.expUnitary (torusCurvatureField M θ c κ ⟨x + u, μ⟩ • t₀) =
    selfAdjoint.expUnitary ((-θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀) *
      selfAdjoint.expUnitary (torusCurvatureField M θ c κ ⟨x, μ⟩ • t₀) *
      (selfAdjoint.expUnitary
        ((-θ (ZMod.torusLift u) (ZMod.torusLift (x + Pi.single μ 1))) • t₀))⁻¹
  rw [key, expUnitary_inv, ← neg_smul, neg_neg, expUnitary_smul_add, expUnitary_smul_add,
    expUnitary_smul_add, hP, mul_one]

omit [DecidableEq ι] in
/-- **Link quantization implies flux quantization** along `t₀` (`IsFluxQuantizedAlong`, both
arguments in `M ℤ^ι`): the hypothesis of the tower identities at the constant curvature
backgrounds holds on the link quantized tori. -/
theorem IsLinkQuantizedAlong.isFluxQuantizedAlong {M : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {t₀ : selfAdjoint A} (h : IsLinkQuantizedAlong M θ t₀) : IsFluxQuantizedAlong M θ t₀ :=
  fun v w ↦ (h v ((M : ℤ) • w)).1

omit [DecidableEq ι] in
/-- For `A = ℂ` and `t₀ = 1`, the torus quantization of the phase `e^{iθ}` of `MagneticTorus`
(`MagneticKernel.IsTorusQuantized`) gives link quantization along `1`. -/
theorem _root_.MagneticKernel.IsTorusQuantized.isLinkQuantizedAlong_one {M : ℕ}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (h : MagneticKernel.IsTorusQuantized M θ) :
    IsLinkQuantizedAlong M θ (1 : selfAdjoint ℂ) := by
  have key : ∀ x y : ι → ℤ, MagneticKernel.phase θ x y = 1 →
      selfAdjoint.expUnitary (θ x y • (1 : selfAdjoint ℂ)) = 1 := by
    intro x y h₁
    apply Subtype.ext
    rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, selfAdjoint.val_one, ←
      Complex.exp_eq_exp_ℂ]
    simp only [MagneticKernel.phase] at h₁
    simpa [mul_comm] using h₁
  exact fun v w ↦ ⟨key _ _ (h w v).2, key _ _ (h w v).1⟩

omit [DecidableEq ι] in
/-- **At `A = ℂ` and `t₀ = 1`, link quantization is the torus quantization of the scalar
phases** (`MagneticKernel.IsTorusQuantized`): with the converse of
`MagneticKernel.IsTorusQuantized.isLinkQuantizedAlong_one`. -/
theorem isLinkQuantizedAlong_one_iff {M : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} :
    IsLinkQuantizedAlong M θ (1 : selfAdjoint ℂ) ↔ MagneticKernel.IsTorusQuantized M θ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isLinkQuantizedAlong_one⟩
  have key : ∀ x y : ι → ℤ, selfAdjoint.expUnitary (θ x y • (1 : selfAdjoint ℂ)) = 1 →
      MagneticKernel.phase θ x y = 1 := by
    intro x y h₁
    have h₂ := congrArg (fun u : unitary ℂ ↦ (u : ℂ)) h₁
    simp only [selfAdjoint.coe_expUnitary_smul_one, OneMemClass.coe_one] at h₂
    simpa [MagneticKernel.phase] using h₂
  exact fun v w ↦ ⟨key _ _ (h w v).2, key _ _ (h w v).1⟩

omit [DecidableEq ι] in
/-- **Integral link fluxes are link quantized** along a generator with `exp (2πi t₀) = 1`: if
`M s Θ_{ab} ∈ 2πℤ` for all `a, b`, then `s · intPhase Θ`, `(v, w) ↦ s ∑_{a,b} Θ_{ab} v_a w_b`, is
link quantized along `t₀` on `(ℤ/M)^ι`. The scalar condition is that of
`MagneticKernel.isTorusQuantized_smul_intPhase_iff`; for `t₀ = 1` the period condition is
`selfAdjoint.expUnitary_intCast_mul_two_pi_smul_one`. -/
theorem isLinkQuantizedAlong_smul_intPhase [Fintype ι] (M : ℕ) {s : ℝ} {Θ : ι → ι → ℝ}
    (k : ι → ι → ℤ) (hk : ∀ a b, (M : ℝ) * (s * Θ a b) = k a b * (2 * Real.pi))
    {t₀ : selfAdjoint A} (ht₀ : selfAdjoint.expUnitary ((2 * Real.pi) • t₀) = 1) :
    IsLinkQuantizedAlong M (s • MagneticKernel.intPhase Θ) t₀ := by
  intro v w
  have e₁ : (s • MagneticKernel.intPhase Θ) ((M : ℤ) • v) w =
      ((∑ a, ∑ b, k a b * v a * w b : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [AddMonoidHom.smul_apply, MagneticKernel.intPhase_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination ((v a : ℝ) * (w b : ℝ)) * hk a b
  have e₂ : (s • MagneticKernel.intPhase Θ) w ((M : ℤ) • v) =
      ((∑ a, ∑ b, k a b * w a * v b : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [AddMonoidHom.smul_apply, MagneticKernel.intPhase_apply, Pi.smul_apply,
      smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination ((w a : ℝ) * (v b : ℝ)) * hk a b
  rw [e₁, e₂]
  exact ⟨expUnitary_intCast_mul_smul_eq_one ht₀ _, expUnitary_intCast_mul_smul_eq_one ht₀ _⟩

end Background

/-! ### The translates of the constant curvature background -/

section Curvature

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

omit [Fintype ι] in
/-- **The translates of the constant curvature background are its gauge transforms** (the
twisted covariance of `U_s`): if `s θ` is link quantized along `t₀` on the finest torus, then
`U_s(· + u) = g_u · U_s` with the abelian gauge function `g_u(x) = exp (-i s θ(ũ, x̃) t₀)`,
`ũ` and `x̃` the lifts to `[0, M)^ι`, `M = L^K N`. -/
theorem fieldShift_curvatureBackground {t₀ : selfAdjoint A} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {s : ℝ} (hq : IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀) (c : ι → ℝ)
    (u : ι → ZMod (towerSize L N K)) :
    fieldShift u (curvatureBackground L N K t₀ θ c s) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ selfAdjoint.expUnitary
          ((s * -θ (ZMod.torusLift u) (ZMod.torusLift x)) • t₀))
        (curvatureBackground L N K t₀ θ c s) := by
  have h := fieldShift_lineField_torusCurvatureField hq (s • c) (κ := 0)
    (fun v ↦ by simp [selfAdjoint.expUnitary_zero]) u
  simp only [AddMonoidHom.smul_apply, smul_eq_mul, ← mul_neg] at h
  exact h


/-- **Joint witness of `fieldShift_curvatureBackground`**: for every integer matrix `k`, the
constant curvature background of the integral link fluxes `Θ_{ab} = 2π k_{ab} / M`, `M = L^K N`,
along `t₀ = 1`, at `s = 1`, is link quantized, so its translates are its gauge transforms. The
generator `1` is central; no instance at a noncentral generator is proved here. -/
theorem fieldShift_curvatureBackground_intPhase (k : ι → ι → ℤ) (c : ι → ℝ)
    (u : ι → ZMod (towerSize L N K)) :
    fieldShift u (curvatureBackground L N K (1 : selfAdjoint A)
        (MagneticKernel.intPhase fun a b ↦ k a b * (2 * Real.pi) / (towerSize L N K : ℝ)) c 1) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun x ↦ selfAdjoint.expUnitary
          ((1 * -MagneticKernel.intPhase
            (fun a b ↦ k a b * (2 * Real.pi) / (towerSize L N K : ℝ))
            (ZMod.torusLift u) (ZMod.torusLift x)) • (1 : selfAdjoint A)))
        (curvatureBackground L N K (1 : selfAdjoint A)
          (MagneticKernel.intPhase fun a b ↦ k a b * (2 * Real.pi) / (towerSize L N K : ℝ))
          c 1) := by
  have hM : (towerSize L N K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  refine fieldShift_curvatureBackground (isLinkQuantizedAlong_smul_intPhase _ k
    (fun a b ↦ by field_simp) ?_) c u
  simpa using selfAdjoint.expUnitary_intCast_mul_two_pi_smul_one (A := A) 1

end Curvature

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.IsLinkQuantizedAlong' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsLinkQuantizedAlong

/-- info:
'LatticeGauge.fieldShift_lineField_torusCurvatureField' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fieldShift_lineField_torusCurvatureField

/-- info:
'LatticeGauge.fieldShift_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fieldShift_curvatureBackground

/-- info:
'LatticeGauge.IsLinkQuantizedAlong.isFluxQuantizedAlong' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsLinkQuantizedAlong.isFluxQuantizedAlong

/-- info:
'MagneticKernel.IsTorusQuantized.isLinkQuantizedAlong_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isLinkQuantizedAlong_one

/-- info:
'LatticeGauge.expUnitary_intCast_mul_smul_eq_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.expUnitary_intCast_mul_smul_eq_one

/-- info:
'LatticeGauge.isLinkQuantizedAlong_smul_intPhase' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isLinkQuantizedAlong_smul_intPhase

/-- info:
'LatticeGauge.fieldShift_curvatureBackground_intPhase' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fieldShift_curvatureBackground_intPhase

/-- info:
'LatticeGauge.isLinkQuantizedAlong_one_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isLinkQuantizedAlong_one_iff
