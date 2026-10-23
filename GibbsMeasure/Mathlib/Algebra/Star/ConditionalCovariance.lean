/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.NoncommRing

/-!
# Conditional covariances in a ring with involution

All spaces are embedded in one ambient space, so every morphism is an element of a ring `R`
with involution `star`. The identity of a space is a star projection `p`
(`IsStarProjection p`), a morphism into the space of `p` is an element `A` with `p * A = A`,
and a morphism out of it is an element `A` with `A * p = A`. A trace is an additive map
`τ : R →+ M` with `τ (a * b) = τ (b * a)`. Inverses are inverses on a corner
(`IsCornerInverse`) and are always hypotheses: no existence of an inverse is proved here.

This file owns the purely algebraic part of the conditional-covariance calculus of [CA, §10.6]
(*Theorem 0 complete account*).

## Main definitions

* `IsCornerInverse p x y`: `y` inverts `x` on the corner of `p`.
* `IsConditionalCovariance p H D Q Ξ G`: `G` is a conditional covariance for the Hessian `H`,
  gauge map `D`, averaging map `Q` and coarse gauge map `Ξ` ([CA] Definition
  conditional-covariance).
* `constrainedExtension K Q M = K * star Q * M` and
  `constrainedCovariance K Q M = K - K * star Q * M * Q * K`.
* `IsConstrainedStep`: the hypotheses of one constrained Gaussian step.
* `towerExtension`, `towerAverage`, `towerGauge`, `towerCovariance` and `IsConstrainedTower`:
  the composites and the hypotheses of a tower of constrained steps.
* `complementProjection pC G' Q' M' = pC - G' * star Q' * M' * Q' * G'` and
  `IsRegulatedPropagator`: the data of the regulated (gauge-fixed) propagator.

## Main results

* `IsConditionalCovariance.trace_mul_eq`: two conditional covariances for the same data have
  the same trace against every `P` with `P * D = 0` and `star D * P = 0` ([CA] Lemma
  trace-unique).
* `IsConstrainedStep.isConditionalCovariance` and its companions: the identities (f1)–(f4) of
  one step ([CA] Lemma one-step-identities).
* `IsConditionalCovariance.add_mul_mul_star`: composition of conditional covariances.
* `IsConstrainedTower.isConditionalCovariance` and its companions: (t1)–(t3) of [CA] Lemma
  gaussian-tower, for every `j` (including `j = 0`).
* `IsRegulatedPropagator.isConditionalCovariance` and its companions: [CA] Lemma
  representation-covariance.
* `trace_constrainedCovariance_mul`: the split `τ (G_B O) = τ (G O) - τ (𝖬 (Q G O G Q†))`.
* `trace_towerCovariance_mul_eq_sum`: the second equality of [CA] (bare-trace-1),
  `∑_{i<k} τ (𝒢_P^(i) (N_(i)† O N_(i))) = τ (𝒢^(≤ k) O)`, by cyclicity.
* `IsConstrainedTower.trace_towerCovariance_mul_eq`: `τ (𝒢^(≤ k) O) = τ (𝒢_B O)` by trace
  uniqueness, for `O` with `O D₀ = 0` and `D₀† O = 0`.
* `IsConstrainedTower.sum_trace_covariance_mul`: the algebraic core of [CA] Proposition
  bare-trace, namely the second equality of (bare-trace-1), the replacement of `𝒢^(≤ k)` by
  `𝒢_B`, and the second line of (bare-trace-a):
  `∑_{i<k} τ (𝒢_P^(i) (N_(i)† O N_(i))) = τ (G O) - τ (𝖬 (Q G O G Q†))`.

## Not in this file

The first equality of [CA] Proposition bare-trace (its passage from the cut-free numbers
through the half-trace lemma, the truncated product and scale invariance to the tower trace)
is not in this file, nor is the existence of any of the inverses, which [CA] takes from the
flat bounds of Bałaban's papers.
-/

@[expose] public section

variable {R : Type*} [Ring R] [StarRing R]

/-! ### Corner inverses -/

/-- `y` inverts `x` on the corner of `p`: `y * x = p`, `x * y = p`, `y * p = y`, `p * y = y`. -/
def IsCornerInverse (p x y : R) : Prop :=
  y * x = p ∧ x * y = p ∧ y * p = y ∧ p * y = y

omit [StarRing R] in
/-- The corner inverse of `x` on `p` is unique. -/
theorem IsCornerInverse.eq {p x y y' : R} (h : IsCornerInverse p x y)
    (h' : IsCornerInverse p x y') : y = y' := by
  obtain ⟨h1, -, h3, -⟩ := h
  obtain ⟨-, h2', -, h4'⟩ := h'
  calc y = y * p := h3.symm
    _ = y * (x * y') := by rw [h2']
    _ = y * x * y' := (mul_assoc _ _ _).symm
    _ = y' := by rw [h1, h4']

/-- If `y` inverts `x` on `p`, then `star y` inverts `star x` on `star p`. -/
theorem IsCornerInverse.star {p x y : R} (h : IsCornerInverse p x y) :
    IsCornerInverse (star p) (star x) (star y) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨by rw [← star_mul, h2], by rw [← star_mul, h1], by rw [← star_mul, h4],
    by rw [← star_mul, h3]⟩

/-- The corner inverse of a self-adjoint element on a self-adjoint `p` is self-adjoint. -/
theorem IsCornerInverse.isSelfAdjoint {p x y : R} (h : IsCornerInverse p x y)
    (hp : IsSelfAdjoint p) (hx : IsSelfAdjoint x) : IsSelfAdjoint y := by
  have h' := h.star
  rw [hp.star_eq, hx.star_eq] at h'
  exact isSelfAdjoint_iff.2 (h'.eq h)

/-! ### Conditional covariances -/

/-- `G` is a conditional covariance for `(H, D, Q, Ξ)` on the space of `p`
([CA] Definition conditional-covariance): `G` is a self-adjoint morphism on the space of `p`,
(c1) `Q * G = Ξ * Ψ` for some `Ψ`, and (c2) for every morphism `A` into the space of `p` with
`Q * A = Ξ * Ψ` for some `Ψ` there is `Γ` with `G * H * A = A + D * Γ`. -/
structure IsConditionalCovariance (p H D Q Ξ G : R) : Prop where
  isSelfAdjoint : IsSelfAdjoint G
  mul_proj : G * p = G
  proj_mul : p * G = G
  c1 : ∃ Ψ, Q * G = Ξ * Ψ
  c2 : ∀ A Ψ, p * A = A → Q * A = Ξ * Ψ → ∃ Γ, G * H * A = A + D * Γ

/-- **Uniqueness of the trace** ([CA] Lemma trace-unique). If `H` is self-adjoint and `G₁`, `G₂`
are conditional covariances for the same `(p, H, D, Q, Ξ)`, then `τ (G₁ * P) = τ (G₂ * P)` for
every trace `τ` and every `P` with `P * D = 0` and `star D * P = 0`. -/
theorem IsConditionalCovariance.trace_mul_eq {M : Type*} [AddCommGroup M] (τ : R →+ M)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) {p H D Q Ξ G₁ G₂ P : R} (hH : IsSelfAdjoint H)
    (h₁ : IsConditionalCovariance p H D Q Ξ G₁) (h₂ : IsConditionalCovariance p H D Q Ξ G₂)
    (hPD : P * D = 0) (hDP : star D * P = 0) : τ (G₁ * P) = τ (G₂ * P) := by
  obtain ⟨Ψ₁, hΨ₁⟩ := h₁.c1
  obtain ⟨Ψ₂, hΨ₂⟩ := h₂.c1
  obtain ⟨Y, hY⟩ := h₁.c2 G₂ Ψ₂ h₂.proj_mul hΨ₂
  obtain ⟨Y', hY'⟩ := h₂.c2 G₁ Ψ₁ h₁.proj_mul hΨ₁
  have hstar : G₁ * H * G₂ = G₁ + star Y' * star D := by
    have h := congrArg star hY'
    simp only [star_mul, star_add, h₁.isSelfAdjoint.star_eq, h₂.isSelfAdjoint.star_eq,
      hH.star_eq] at h
    rw [← h, mul_assoc]
  have hdiff : G₁ = G₂ + D * Y - star Y' * star D := by
    rw [← hY, hstar]
    abel
  have e1 : τ (D * Y * P) = 0 := by
    rw [mul_assoc, hτ, mul_assoc, hPD, mul_zero, map_zero]
  have e2 : τ (star Y' * star D * P) = 0 := by
    rw [mul_assoc, hDP, mul_zero, map_zero]
  rw [hdiff, sub_mul, add_mul, map_sub, map_add, e1, e2, add_zero, sub_zero]

/-! ### Constrained covariances -/

/-- The extension `K * star Q * M` of a constrained step: with `K = (F + Q† Q)⁻¹` and
`M = (Q K Q†)⁻¹` it is `N_{j+1}` of [CA] (one-step-identities-1). -/
def constrainedExtension (K Q M : R) : R := K * star Q * M

/-- The constrained covariance `K - K * star Q * M * Q * K`: with `K = (F + Q† Q)⁻¹` and
`M = (Q K Q†)⁻¹` it is `𝒢_P^{(j+1)}` of [CA] (one-step-identities-1); with `K = G` and
`M = 𝖬` it is `𝒢_B` of [CA] (representation-covariance-1). -/
def constrainedCovariance (K Q M : R) : R := K - K * star Q * M * Q * K

theorem isSelfAdjoint_constrainedCovariance {K Q M : R} (hK : IsSelfAdjoint K)
    (hM : IsSelfAdjoint M) : IsSelfAdjoint (constrainedCovariance K Q M) :=
  isSelfAdjoint_iff.2 (by
    simp only [constrainedCovariance, star_sub, star_mul, star_star, hK.star_eq, hM.star_eq,
      mul_assoc])

theorem constrainedCovariance_mul_proj {p K Q M : R} (hK : K * p = K) :
    constrainedCovariance K Q M * p = constrainedCovariance K Q M := by
  rw [constrainedCovariance, sub_mul, mul_assoc (K * star Q * M * Q), hK]

theorem proj_mul_constrainedCovariance {p K Q M : R} (hK : p * K = K) :
    p * constrainedCovariance K Q M = constrainedCovariance K Q M := by
  simp only [constrainedCovariance, mul_sub, ← mul_assoc, hK]

/-- If `M` inverts `Q * K * star Q` from the right onto `p'` and `p' * Q = Q`, then
`Q * constrainedCovariance K Q M = 0`. -/
theorem mul_constrainedCovariance_eq_zero {p' K Q M : R} (hM : Q * K * star Q * M = p')
    (hp' : p' * Q = Q) : Q * constrainedCovariance K Q M = 0 := by
  calc Q * constrainedCovariance K Q M = Q * K - Q * K * star Q * M * (Q * K) := by
        simp only [constrainedCovariance, mul_sub, mul_assoc]
    _ = 0 := by rw [hM, ← mul_assoc, hp', sub_self]

/-- **The split** (second line of [CA] (bare-trace-a)): for every trace `τ`,
`τ (constrainedCovariance G Q Mb * O) = τ (G * O) - τ (Mb * (Q * G * O * G * star Q))`. -/
theorem trace_constrainedCovariance_mul {M : Type*} [AddCommGroup M] (τ : R →+ M)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (G Q Mb O : R) :
    τ (constrainedCovariance G Q Mb * O) = τ (G * O) - τ (Mb * (Q * G * O * G * star Q)) := by
  have h : τ (G * star Q * Mb * Q * G * O) = τ (Mb * (Q * G * O * G * star Q)) := by
    calc τ (G * star Q * Mb * Q * G * O) = τ (G * star Q * (Mb * (Q * G * O))) := by
          simp only [mul_assoc]
      _ = τ (Mb * (Q * G * O) * (G * star Q)) := hτ _ _
      _ = τ (Mb * (Q * G * O * G * star Q)) := by simp only [mul_assoc]
  rw [constrainedCovariance, sub_mul, map_sub, h]

/-! ### One constrained step -/

/-- The hypotheses of one constrained Gaussian step ([CA] Lemma one-step-identities, the weight
`c` absorbed into `s`). The fine space is the space of `p`, the coarse space that of `p'`, and
`pS` is the identity of the range of the contour map `s`. The Hessian is `H`, the gauge maps
are `D` (fine) and `D'` (coarse), `Q` is the averaging map, `ι` and `e` are the lift and the
extension of gauge parameters, `K` inverts `H + star s * s + star Q * Q` on `p` and `Mi`
inverts `Q * K * star Q` on `p'`. -/
structure IsConstrainedStep (p p' pS H s Q D D' e ι K Mi : R) : Prop where
  isStarProjection_p : IsStarProjection p
  isStarProjection_p' : IsStarProjection p'
  isStarProjection_pS : IsStarProjection pS
  p_mul_D : p * D = D
  p'_mul_D' : p' * D' = D'
  Q_mul_p : Q * p = Q
  p'_mul_Q : p' * Q = Q
  pS_mul_s : pS * s = s
  s_D_ι : s * D * ι = pS
  s_D_e : s * D * e = 0
  Q_D_ι : Q * D * ι = 0
  Q_D_e : Q * D * e = D'
  isCornerInverse_K : IsCornerInverse p (H + star s * s + star Q * Q) K
  isCornerInverse_Mi : IsCornerInverse p' (Q * K * star Q) Mi

namespace IsConstrainedStep

variable {p p' pS H s Q D D' e ι K Mi : R}

theorem star_p (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) : star p = p :=
  h.isStarProjection_p.isSelfAdjoint.star_eq

theorem p_mul_p (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) : p * p = p :=
  h.isStarProjection_p.isIdempotentElem.eq

theorem star_p' (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) : star p' = p' :=
  h.isStarProjection_p'.isSelfAdjoint.star_eq

theorem p'_mul_p' (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) : p' * p' = p' :=
  h.isStarProjection_p'.isIdempotentElem.eq

theorem p_mul_star_Q (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) :
    p * star Q = star Q := by
  rw [← h.star_p, ← star_mul, h.Q_mul_p]

/-- `K` is self-adjoint. -/
theorem isSelfAdjoint_K (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hH : IsSelfAdjoint H) : IsSelfAdjoint K :=
  h.isCornerInverse_K.isSelfAdjoint h.isStarProjection_p.isSelfAdjoint
    ((hH.add (IsSelfAdjoint.star_mul_self s)).add (IsSelfAdjoint.star_mul_self Q))

/-- `Mi` is self-adjoint. -/
theorem isSelfAdjoint_Mi (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hH : IsSelfAdjoint H) : IsSelfAdjoint Mi :=
  h.isCornerInverse_Mi.isSelfAdjoint h.isStarProjection_p'.isSelfAdjoint
    ((h.isSelfAdjoint_K hH).conjugate Q)

/-- The next Hessian `Mi - p'` is self-adjoint. -/
theorem isSelfAdjoint_next (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hH : IsSelfAdjoint H) : IsSelfAdjoint (Mi - p') :=
  (h.isSelfAdjoint_Mi hH).sub h.isStarProjection_p'.isSelfAdjoint

/-- (f1) `Q N = p'`. -/
theorem Q_mul_extension (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) :
    Q * constrainedExtension K Q Mi = p' := by
  rw [constrainedExtension, ← h.isCornerInverse_Mi.2.1]
  simp only [mul_assoc]

/-- (f1) `Q 𝒢_P = 0`. -/
theorem Q_mul_covariance (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) :
    Q * constrainedCovariance K Q Mi = 0 :=
  mul_constrainedCovariance_eq_zero h.isCornerInverse_Mi.2.1 h.p'_mul_Q

/-- (f1) `𝒢_P F = p - N Q`, where `F = H + star s * s`. -/
theorem covariance_mul (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) :
    constrainedCovariance K Q Mi * (H + star s * s) = p - constrainedExtension K Q Mi * Q := by
  have hKF : K * (H + star s * s) = p - K * star Q * Q := by
    rw [eq_sub_iff_add_eq, mul_assoc, ← mul_add, h.isCornerInverse_K.1]
  calc constrainedCovariance K Q Mi * (H + star s * s)
      = K * (H + star s * s) - K * star Q * Mi * Q * (K * (H + star s * s)) := by
        rw [constrainedCovariance, sub_mul, mul_assoc (K * star Q * Mi * Q)]
    _ = p - K * star Q * Q - K * star Q * Mi * (Q * p)
          + K * star Q * (Mi * (Q * K * star Q)) * Q := by
        rw [hKF]
        noncomm_ring
    _ = p - constrainedExtension K Q Mi * Q := by
        rw [h.Q_mul_p, h.isCornerInverse_Mi.1, mul_assoc (K * star Q) p' Q, h.p'_mul_Q,
          constrainedExtension]
        abel

/-- (f1) `F N = Q† H'`, where `F = H + star s * s` and `H' = Mi - p'`. -/
theorem mul_extension (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) :
    (H + star s * s) * constrainedExtension K Q Mi = star Q * (Mi - p') := by
  have hx : (H + star s * s + star Q * Q) * constrainedExtension K Q Mi = star Q * Mi := by
    rw [constrainedExtension, ← mul_assoc, ← mul_assoc, h.isCornerInverse_K.2.1,
      h.p_mul_star_Q]
  calc (H + star s * s) * constrainedExtension K Q Mi
      = (H + star s * s + star Q * Q) * constrainedExtension K Q Mi
        - star Q * (Q * constrainedExtension K Q Mi) := by noncomm_ring
    _ = star Q * (Mi - p') := by rw [hx, h.Q_mul_extension, mul_sub]

/-- (f2) `s N = 0`. -/
theorem s_mul_extension (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hH : IsSelfAdjoint H) (hHD : H * D = 0) : s * constrainedExtension K Q Mi = 0 := by
  have e1 : star ι * star D * H = 0 := by
    rw [← hH.star_eq, ← star_mul, ← star_mul, ← mul_assoc, hHD, zero_mul, star_zero]
  have e2 : star ι * star D * star s = pS := by
    rw [← star_mul, ← star_mul, ← mul_assoc, h.s_D_ι, h.isStarProjection_pS.isSelfAdjoint.star_eq]
  have e3 : star ι * star D * star Q = 0 := by
    rw [← star_mul, ← star_mul, ← mul_assoc, h.Q_D_ι, star_zero]
  calc s * constrainedExtension K Q Mi = pS * s * constrainedExtension K Q Mi := by
        rw [h.pS_mul_s]
    _ = star ι * star D * H * constrainedExtension K Q Mi
          + star ι * star D * star s * s * constrainedExtension K Q Mi := by
        rw [e1, e2, zero_mul, zero_add]
    _ = star ι * star D * ((H + star s * s) * constrainedExtension K Q Mi) := by noncomm_ring
    _ = star ι * star D * star Q * (Mi - p') := by
        rw [h.mul_extension]
        simp only [mul_assoc]
    _ = 0 := by rw [e3, zero_mul]

/-- (f2) `H N = Q† H'`, where `H' = Mi - p'`. -/
theorem H_mul_extension (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hH : IsSelfAdjoint H) (hHD : H * D = 0) :
    H * constrainedExtension K Q Mi = star Q * (Mi - p') := by
  calc H * constrainedExtension K Q Mi
      = (H + star s * s) * constrainedExtension K Q Mi
        - star s * (s * constrainedExtension K Q Mi) := by noncomm_ring
    _ = star Q * (Mi - p') := by
        rw [h.mul_extension, h.s_mul_extension hH hHD, mul_zero, sub_zero]

/-- (f2) `N† H N = H'`, where `H' = Mi - p'`. -/
theorem star_extension_mul_H_mul_extension (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hH : IsSelfAdjoint H) (hHD : H * D = 0) :
    star (constrainedExtension K Q Mi) * H * constrainedExtension K Q Mi = Mi - p' := by
  rw [mul_assoc, h.H_mul_extension hH hHD, ← mul_assoc, ← star_mul, h.Q_mul_extension,
    h.star_p', mul_sub, h.isCornerInverse_Mi.2.2.2, h.p'_mul_p']

/-- `Mi D' = D'`. -/
theorem Mi_mul_D' (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) (hHD : H * D = 0) :
    Mi * D' = D' := by
  have hA : (H + star s * s + star Q * Q) * (D * e) = star Q * D' := by
    have h' : (H + star s * s + star Q * Q) * (D * e)
        = H * D * e + star s * (s * D * e) + star Q * (Q * D * e) := by noncomm_ring
    rw [h', hHD, h.s_D_e, h.Q_D_e, zero_mul, mul_zero, zero_add, zero_add]
  have hDe : D * e = K * star Q * D' := by
    calc D * e = p * D * e := by rw [h.p_mul_D]
      _ = K * (H + star s * s + star Q * Q) * (D * e) := by
          rw [h.isCornerInverse_K.1, mul_assoc]
      _ = K * star Q * D' := by rw [mul_assoc K, hA, ← mul_assoc]
  have hD' : D' = Q * K * star Q * D' := by
    calc D' = Q * (D * e) := by rw [← mul_assoc, h.Q_D_e]
      _ = Q * K * star Q * D' := by rw [hDe]; simp only [mul_assoc]
  calc Mi * D' = Mi * (Q * K * star Q) * D' := by rw [mul_assoc Mi, ← hD']
    _ = D' := by rw [h.isCornerInverse_Mi.1, h.p'_mul_D']

/-- (f3) `N D' = D e`. -/
theorem extension_mul_D' (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hHD : H * D = 0) : constrainedExtension K Q Mi * D' = D * e := by
  have hA : (H + star s * s + star Q * Q) * (D * e) = star Q * D' := by
    have h' : (H + star s * s + star Q * Q) * (D * e)
        = H * D * e + star s * (s * D * e) + star Q * (Q * D * e) := by noncomm_ring
    rw [h', hHD, h.s_D_e, h.Q_D_e, zero_mul, mul_zero, zero_add, zero_add]
  have hDe : D * e = K * star Q * D' := by
    calc D * e = p * D * e := by rw [h.p_mul_D]
      _ = K * (H + star s * s + star Q * Q) * (D * e) := by
          rw [h.isCornerInverse_K.1, mul_assoc]
      _ = K * star Q * D' := by rw [mul_assoc K, hA, ← mul_assoc]
  rw [constrainedExtension, mul_assoc, h.Mi_mul_D' hHD, hDe]

/-- (f3) `H' D' = 0`, where `H' = Mi - p'`. -/
theorem next_mul_D' (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi) (hHD : H * D = 0) :
    (Mi - p') * D' = 0 := by
  rw [sub_mul, h.Mi_mul_D' hHD, h.p'_mul_D', sub_self]

/-- (f4) `𝒢_P` is a conditional covariance for `(H, D, Q, D')` on the space of `p`. -/
theorem isConditionalCovariance (h : IsConstrainedStep p p' pS H s Q D D' e ι K Mi)
    (hH : IsSelfAdjoint H) (hHD : H * D = 0) :
    IsConditionalCovariance p H D Q D' (constrainedCovariance K Q Mi) where
  isSelfAdjoint :=
    isSelfAdjoint_constrainedCovariance (h.isSelfAdjoint_K hH) (h.isSelfAdjoint_Mi hH)
  mul_proj := constrainedCovariance_mul_proj h.isCornerInverse_K.2.2.1
  proj_mul := proj_mul_constrainedCovariance h.isCornerInverse_K.2.2.2
  c1 := ⟨0, by rw [mul_zero, h.Q_mul_covariance]⟩
  c2 A X hA hQA := by
    refine ⟨-(e * X + ι * (s * (A - D * e * X))), ?_⟩
    have hQ1 : Q * (A - D * e * X - D * ι * (s * (A - D * e * X))) = 0 := by
      have h' : Q * (A - D * e * X - D * ι * (s * (A - D * e * X)))
          = Q * A - Q * D * e * X - Q * D * ι * (s * (A - D * e * X)) := by noncomm_ring
      rw [h', hQA, h.Q_D_e, h.Q_D_ι, zero_mul, sub_zero, sub_self]
    have hs1 : s * (A - D * e * X - D * ι * (s * (A - D * e * X))) = 0 := by
      have h' : s * (A - D * e * X - D * ι * (s * (A - D * e * X)))
          = s * A - s * D * e * X - s * D * ι * s * A + s * D * ι * s * D * e * X := by
        noncomm_ring
      rw [h', h.s_D_ι, h.pS_mul_s, h.s_D_e]
      simp only [zero_mul, sub_zero, add_zero, sub_self]
    have hp1 : p * (A - D * e * X - D * ι * (s * (A - D * e * X)))
        = A - D * e * X - D * ι * (s * (A - D * e * X)) := by
      simp only [mul_sub, ← mul_assoc, h.p_mul_D, hA]
    calc constrainedCovariance K Q Mi * H * A
        = constrainedCovariance K Q Mi * (H + star s * s)
            * (A - D * e * X - D * ι * (s * (A - D * e * X)))
          - constrainedCovariance K Q Mi * star s
            * (s * (A - D * e * X - D * ι * (s * (A - D * e * X))))
          + constrainedCovariance K Q Mi * (H * D) * (e * X + ι * (s * (A - D * e * X))) := by
          noncomm_ring
      _ = (p - constrainedExtension K Q Mi * Q)
            * (A - D * e * X - D * ι * (s * (A - D * e * X))) := by
          rw [hs1, hHD, h.covariance_mul]
          simp only [mul_zero, zero_mul, sub_zero, add_zero]
      _ = A - D * e * X - D * ι * (s * (A - D * e * X)) := by
          rw [sub_mul, hp1, mul_assoc (constrainedExtension K Q Mi) Q, hQ1, mul_zero, sub_zero]
      _ = A + D * -(e * X + ι * (s * (A - D * e * X))) := by noncomm_ring

end IsConstrainedStep

/-! ### Composition of conditional covariances -/

omit [StarRing R] in
theorem IsConditionalCovariance.zero_mul_eq {p H D A Ψ : R} (hA : p * A = A)
    (hpA : p * A = D * Ψ) : 0 * H * A = A + D * -Ψ := by
  rw [zero_mul, zero_mul, mul_neg, ← hpA, hA, add_neg_cancel]

/-- `0` is a conditional covariance for `(H, D, p, D)` on the space of `p`: a morphism `A` into
the space of `p` with `p * A = D * Ψ` lies in the range of `D`. -/
theorem IsConditionalCovariance.zero (p H D : R) : IsConditionalCovariance p H D p D 0 where
  isSelfAdjoint := .zero _
  mul_proj := zero_mul _
  proj_mul := mul_zero _
  c1 := ⟨0, by rw [mul_zero, mul_zero]⟩
  c2 _ Ψ hA hpA := ⟨-Ψ, IsConditionalCovariance.zero_mul_eq hA hpA⟩

/-- **Composition of conditional covariances** ([CA] Lemma gaussian-tower, induction step).
Let `G` be a conditional covariance for `(H₀, D₀, QQ, Dj)` on the space of `p₀` with
`QQ * G = 0`, and `GP` one for `(H, Dj, Q, D')` on the space of `p` with `Q * GP = 0`. Let `NN`
be a morphism into the space of `p₀` with `QQ * NN = p`, `H₀ * NN = star QQ * H` and
`NN * Dj = D₀ * E`, and let `p * QQ = QQ`. If `p₀`, `H₀` and `H` are self-adjoint, then
`G + NN * GP * star NN` is a conditional covariance for `(H₀, D₀, Q * QQ, D')` on the space
of `p₀`. -/
theorem IsConditionalCovariance.add_mul_mul_star {p₀ H₀ D₀ QQ Dj G p H Q D' GP NN E : R}
    (hp₀ : IsSelfAdjoint p₀) (hH₀ : IsSelfAdjoint H₀) (hH : IsSelfAdjoint H)
    (hG : IsConditionalCovariance p₀ H₀ D₀ QQ Dj G) (hQG : QQ * G = 0)
    (hGP : IsConditionalCovariance p H Dj Q D' GP) (hQGP : Q * GP = 0)
    (hpN : p₀ * NN = NN) (hQN : QQ * NN = p) (hHN : H₀ * NN = star QQ * H)
    (hND : NN * Dj = D₀ * E) (hpQQ : p * QQ = QQ) :
    IsConditionalCovariance p₀ H₀ D₀ (Q * QQ) D' (G + NN * GP * star NN) where
  isSelfAdjoint := hG.isSelfAdjoint.add (hGP.isSelfAdjoint.conjugate NN)
  mul_proj := by
    have hNp : star NN * p₀ = star NN := by
      calc star NN * p₀ = star NN * star p₀ := by rw [hp₀.star_eq]
        _ = star NN := by rw [← star_mul, hpN]
    rw [add_mul, hG.mul_proj, mul_assoc (NN * GP), hNp]
  proj_mul := by simp only [mul_add, hG.proj_mul, ← mul_assoc, hpN]
  c1 := by
    refine ⟨0, ?_⟩
    calc Q * QQ * (G + NN * GP * star NN)
        = Q * (QQ * G) + Q * (QQ * NN) * GP * star NN := by noncomm_ring
      _ = D' * 0 := by
        rw [hQG, hQN, mul_assoc Q p GP, hGP.proj_mul, hQGP]
        simp only [mul_zero, zero_mul, add_zero]
  c2 A X hA hQA := by
    have hpB : p * (QQ * A) = QQ * A := by rw [← mul_assoc, hpQQ]
    have hQA' : QQ * (A - NN * (QQ * A)) = 0 := by
      rw [mul_sub, ← mul_assoc QQ NN, hQN, hpB, sub_self]
    have hpA' : p₀ * (A - NN * (QQ * A)) = A - NN * (QQ * A) := by
      rw [mul_sub, hA, ← mul_assoc, hpN]
    obtain ⟨Y, hY⟩ := hG.c2 _ 0 hpA' (by rw [hQA', mul_zero])
    obtain ⟨Y', hY'⟩ := hGP.c2 (QQ * A) X hpB (by rw [← mul_assoc, hQA])
    have hGQ : G * star QQ = 0 := by
      rw [← hG.isSelfAdjoint.star_eq, ← star_mul, hQG, star_zero]
    have hNH : star NN * H₀ = H * QQ := by
      rw [← hH₀.star_eq, ← star_mul, hHN, star_mul, star_star, hH.star_eq]
    refine ⟨Y + E * Y', ?_⟩
    calc (G + NN * GP * star NN) * H₀ * A
        = G * H₀ * (A - NN * (QQ * A)) + G * (H₀ * NN) * (QQ * A)
          + NN * GP * (star NN * H₀) * (A - NN * (QQ * A))
          + NN * GP * (star NN * H₀) * NN * (QQ * A) := by noncomm_ring
      _ = G * H₀ * (A - NN * (QQ * A)) + G * star QQ * H * (QQ * A)
          + NN * GP * H * (QQ * (A - NN * (QQ * A)))
          + NN * (GP * H * (QQ * NN * (QQ * A))) := by
          rw [hHN, hNH]
          noncomm_ring
      _ = A - NN * (QQ * A) + D₀ * Y + NN * (QQ * A + Dj * Y') := by
          rw [hY, hGQ, hQA', hQN, hpB, hY']
          noncomm_ring
      _ = A + D₀ * (Y + E * Y') := by
          rw [mul_add NN, ← mul_assoc NN Dj, hND]
          noncomm_ring

/-! ### The Gaussian tower -/

/-- The composite extension `N_(j) = N_0 * ⋯ * N_(j-1)` of a tower, with `N_(0) = p 0`
([CA] Lemma gaussian-tower). -/
def towerExtension (p K Q Mi : ℕ → R) : ℕ → R
  | 0 => p 0
  | j + 1 => towerExtension p K Q Mi j * constrainedExtension (K j) (Q j) (Mi j)

/-- The composite averaging map `Q (j-1) * ⋯ * Q 0` of a tower, with value `p 0` at `0`. -/
def towerAverage (p Q : ℕ → R) : ℕ → R
  | 0 => p 0
  | j + 1 => Q j * towerAverage p Q j

/-- The composite gauge extension `e 0 * ⋯ * e (j-1)` of a tower, with value `1` at `0`. -/
def towerGauge (e : ℕ → R) : ℕ → R
  | 0 => 1
  | j + 1 => towerGauge e j * e j

/-- The tower covariance `∑_{i < j} N_(i) * 𝒢_P^(i) * star N_(i)` ([CA] Lemma
gaussian-tower). -/
def towerCovariance (p K Q Mi : ℕ → R) (j : ℕ) : R :=
  ∑ i ∈ Finset.range j, towerExtension p K Q Mi i * constrainedCovariance (K i) (Q i) (Mi i)
    * star (towerExtension p K Q Mi i)

section TowerDefs

variable (p K Q Mi e : ℕ → R) (j : ℕ)

@[simp] theorem towerExtension_zero : towerExtension p K Q Mi 0 = p 0 := rfl

@[simp] theorem towerExtension_succ : towerExtension p K Q Mi (j + 1)
    = towerExtension p K Q Mi j * constrainedExtension (K j) (Q j) (Mi j) := rfl

omit [StarRing R] in
@[simp] theorem towerAverage_zero : towerAverage p Q 0 = p 0 := rfl

omit [StarRing R] in
@[simp] theorem towerAverage_succ :
    towerAverage p Q (j + 1) = Q j * towerAverage p Q j := rfl

omit [StarRing R] in
@[simp] theorem towerGauge_zero : towerGauge e 0 = 1 := rfl

omit [StarRing R] in
@[simp] theorem towerGauge_succ : towerGauge e (j + 1) = towerGauge e j * e j := rfl

@[simp] theorem towerCovariance_zero : towerCovariance p K Q Mi 0 = 0 :=
  Finset.sum_range_zero _

theorem towerCovariance_succ : towerCovariance p K Q Mi (j + 1)
    = towerCovariance p K Q Mi j + towerExtension p K Q Mi j
      * constrainedCovariance (K j) (Q j) (Mi j) * star (towerExtension p K Q Mi j) :=
  Finset.sum_range_succ _ _

end TowerDefs

/-- The hypotheses of a tower of constrained steps ([CA] Lemma gaussian-tower): every level `i`
is a constrained step from the space of `p i` to that of `p (i + 1)` with gauge maps `D i` and
`D (i + 1)`, the next Hessian is `H (i + 1) = Mi i - p (i + 1)`, and the bare Hessian `H 0` is
a self-adjoint operator on the space of `p 0` with `H 0 * D 0 = 0`. -/
structure IsConstrainedTower (p pS H s Q D e ι K Mi : ℕ → R) : Prop where
  step : ∀ i, IsConstrainedStep (p i) (p (i + 1)) (pS i) (H i) (s i) (Q i) (D i) (D (i + 1))
    (e i) (ι i) (K i) (Mi i)
  H_succ : ∀ i, H (i + 1) = Mi i - p (i + 1)
  isSelfAdjoint_H_zero : IsSelfAdjoint (H 0)
  H_zero_mul_D_zero : H 0 * D 0 = 0
  p_zero_mul_H_zero : p 0 * H 0 = H 0

namespace IsConstrainedTower

variable {p pS H s Q D e ι K Mi : ℕ → R}

/-- Every Hessian of the tower is self-adjoint and annihilates the gauge directions
([CA] Lemma gaussian-tower, first paragraph of the proof). -/
theorem isSelfAdjoint_H_and_H_mul_D (h : IsConstrainedTower p pS H s Q D e ι K Mi) (i : ℕ) :
    IsSelfAdjoint (H i) ∧ H i * D i = 0 := by
  induction i with
  | zero => exact ⟨h.isSelfAdjoint_H_zero, h.H_zero_mul_D_zero⟩
  | succ i ih =>
    rw [h.H_succ]
    exact ⟨(h.step i).isSelfAdjoint_next ih.1, (h.step i).next_mul_D' ih.2⟩

theorem isSelfAdjoint_H (h : IsConstrainedTower p pS H s Q D e ι K Mi) (i : ℕ) :
    IsSelfAdjoint (H i) :=
  (h.isSelfAdjoint_H_and_H_mul_D i).1

theorem H_mul_D (h : IsConstrainedTower p pS H s Q D e ι K Mi) (i : ℕ) : H i * D i = 0 :=
  (h.isSelfAdjoint_H_and_H_mul_D i).2

theorem p_zero_mul_towerExtension (h : IsConstrainedTower p pS H s Q D e ι K Mi) (j : ℕ) :
    p 0 * towerExtension p K Q Mi j = towerExtension p K Q Mi j := by
  induction j with
  | zero => exact (h.step 0).p_mul_p
  | succ j ih => rw [towerExtension_succ, ← mul_assoc, ih]

theorem p_mul_towerAverage (h : IsConstrainedTower p pS H s Q D e ι K Mi) (j : ℕ) :
    p j * towerAverage p Q j = towerAverage p Q j := by
  induction j with
  | zero => exact (h.step 0).p_mul_p
  | succ j _ => rw [towerAverage_succ, ← mul_assoc, (h.step j).p'_mul_Q]

/-- (t3) `Q_(j) * N_(j) = p j`. -/
theorem towerAverage_mul_towerExtension (h : IsConstrainedTower p pS H s Q D e ι K Mi)
    (j : ℕ) : towerAverage p Q j * towerExtension p K Q Mi j = p j := by
  induction j with
  | zero => exact (h.step 0).p_mul_p
  | succ j ih =>
    calc towerAverage p Q (j + 1) * towerExtension p K Q Mi (j + 1)
        = Q j * (towerAverage p Q j * towerExtension p K Q Mi j)
          * constrainedExtension (K j) (Q j) (Mi j) := by
          simp only [towerAverage_succ, towerExtension_succ, mul_assoc]
      _ = p (j + 1) := by rw [ih, (h.step j).Q_mul_p, (h.step j).Q_mul_extension]

/-- (t3) `H 0 * N_(j) = star Q_(j) * H j`. -/
theorem H_zero_mul_towerExtension (h : IsConstrainedTower p pS H s Q D e ι K Mi) (j : ℕ) :
    H 0 * towerExtension p K Q Mi j = star (towerAverage p Q j) * H j := by
  induction j with
  | zero =>
    calc H 0 * towerExtension p K Q Mi 0 = star (p 0 * H 0) := by
          rw [towerExtension_zero, star_mul, h.isSelfAdjoint_H_zero.star_eq, (h.step 0).star_p]
      _ = star (towerAverage p Q 0) * H 0 := by
          rw [h.p_zero_mul_H_zero, h.isSelfAdjoint_H_zero.star_eq, towerAverage_zero,
            (h.step 0).star_p, h.p_zero_mul_H_zero]
  | succ j ih =>
    calc H 0 * towerExtension p K Q Mi (j + 1)
        = H 0 * towerExtension p K Q Mi j * constrainedExtension (K j) (Q j) (Mi j) := by
          rw [towerExtension_succ, mul_assoc]
      _ = star (towerAverage p Q j) * (star (Q j) * (Mi j - p (j + 1))) := by
          rw [ih, mul_assoc, (h.step j).H_mul_extension (h.isSelfAdjoint_H j) (h.H_mul_D j)]
      _ = star (towerAverage p Q (j + 1)) * H (j + 1) := by
          rw [h.H_succ, towerAverage_succ, star_mul, mul_assoc]

/-- (t3) `N_(j) * D j = D 0 * e_(j)`. -/
theorem towerExtension_mul_D (h : IsConstrainedTower p pS H s Q D e ι K Mi) (j : ℕ) :
    towerExtension p K Q Mi j * D j = D 0 * towerGauge e j := by
  induction j with
  | zero => rw [towerExtension_zero, towerGauge_zero, mul_one, (h.step 0).p_mul_D]
  | succ j ih =>
    rw [towerExtension_succ, towerGauge_succ, mul_assoc,
      (h.step j).extension_mul_D' (h.H_mul_D j), ← mul_assoc, ih, mul_assoc]

/-- (t1) `Q_(j) * 𝒢^(≤ j) = 0`. -/
theorem towerAverage_mul_towerCovariance (h : IsConstrainedTower p pS H s Q D e ι K Mi)
    (j : ℕ) : towerAverage p Q j * towerCovariance p K Q Mi j = 0 := by
  induction j with
  | zero => rw [towerCovariance_zero, mul_zero]
  | succ j ih =>
    calc towerAverage p Q (j + 1) * towerCovariance p K Q Mi (j + 1)
        = Q j * (towerAverage p Q j * towerCovariance p K Q Mi j)
          + Q j * (towerAverage p Q j * towerExtension p K Q Mi j)
            * constrainedCovariance (K j) (Q j) (Mi j) * star (towerExtension p K Q Mi j) := by
          rw [towerAverage_succ, towerCovariance_succ]
          noncomm_ring
      _ = 0 := by
          rw [ih, h.towerAverage_mul_towerExtension, (h.step j).Q_mul_p,
            (h.step j).Q_mul_covariance]
          simp only [mul_zero, zero_mul, add_zero]

/-- (t2) The tower covariance `𝒢^(≤ j)` is a conditional covariance for
`(H 0, D 0, Q_(j), D j)` on the space of `p 0` ([CA] Lemma gaussian-tower). It holds for every
`j`, the case `j = 0` being `IsConditionalCovariance.zero`. -/
theorem isConditionalCovariance (h : IsConstrainedTower p pS H s Q D e ι K Mi) (j : ℕ) :
    IsConditionalCovariance (p 0) (H 0) (D 0) (towerAverage p Q j) (D j)
      (towerCovariance p K Q Mi j) := by
  induction j with
  | zero =>
    rw [towerCovariance_zero, towerAverage_zero]
    exact IsConditionalCovariance.zero _ _ _
  | succ j ih =>
    rw [towerCovariance_succ, towerAverage_succ]
    exact ih.add_mul_mul_star (h.step 0).isStarProjection_p.isSelfAdjoint
      h.isSelfAdjoint_H_zero (h.isSelfAdjoint_H j) (h.towerAverage_mul_towerCovariance j)
      ((h.step j).isConditionalCovariance (h.isSelfAdjoint_H j) (h.H_mul_D j))
      (h.step j).Q_mul_covariance (h.p_zero_mul_towerExtension j)
      (h.towerAverage_mul_towerExtension j) (h.H_zero_mul_towerExtension j)
      (h.towerExtension_mul_D j) (h.p_mul_towerAverage j)

end IsConstrainedTower

/-! ### The regulated propagator -/

/-- The complement `pC - G' * star Q' * M' * Q' * G'` (the operator `R` of [CA]
(representation-covariance-1), with the corner unit `pC` in place of `1`). -/
def complementProjection (pC G' Q' M' : R) : R := pC - G' * star Q' * M' * Q' * G'

/-- The data of the regulated propagator ([CA] Lemma representation-covariance), stated
algebraically. The spaces are those of `pX` (fields), `pC` (gauge parameters), `pC'` (coarse
gauge parameters) and `pY` (averages). The gauge map is `D₀`, the averaging map `Q`, the coarse
averaging of gauge parameters `Q'` and the coarse gauge map `Dk`, with `Q * D₀ = Dk * Q'`.
`G'` inverts `star D₀ * D₀ + star Q' * Q'` on `pC`, `M'` inverts `Q' * G' * G' * star Q'` on
`pC'`, `G` inverts `H₀ + D₀ * R * star D₀ + star Q * Q` on `pX` with
`R = complementProjection pC G' Q' M'`, `Mb` inverts `Q * G * star Q` on `pY`, and `Λ` inverts
`Q' * star Q'` on `pC'`.

The invertibility is a hypothesis. [CA] obtains it, in the flat case, from the bounds of
[B-CMP95] Proposition 1.1, (1.89)–(1.90), (1.42)–(1.45) and (1.99)–(1.101); this file proves
none of them. -/
structure IsRegulatedPropagator (pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ : R) : Prop where
  isStarProjection_pX : IsStarProjection pX
  isStarProjection_pC : IsStarProjection pC
  isStarProjection_pC' : IsStarProjection pC'
  isStarProjection_pY : IsStarProjection pY
  Q_mul_D₀ : Q * D₀ = Dk * Q'
  pX_mul_D₀ : pX * D₀ = D₀
  Q_mul_pX : Q * pX = Q
  pY_mul_Q : pY * Q = Q
  pC'_mul_Q' : pC' * Q' = Q'
  Dk_mul_pC' : Dk * pC' = Dk
  isCornerInverse_G' : IsCornerInverse pC (star D₀ * D₀ + star Q' * Q') G'
  isCornerInverse_M' : IsCornerInverse pC' (Q' * G' * G' * star Q') M'
  isCornerInverse_G :
    IsCornerInverse pX (H₀ + D₀ * complementProjection pC G' Q' M' * star D₀ + star Q * Q) G
  isCornerInverse_Mb : IsCornerInverse pY (Q * G * star Q) Mb
  isCornerInverse_Λ : IsCornerInverse pC' (Q' * star Q') Λ

namespace IsRegulatedPropagator

variable {pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ : R}

theorem isSelfAdjoint_G'
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) : IsSelfAdjoint G' :=
  h.isCornerInverse_G'.isSelfAdjoint h.isStarProjection_pC.isSelfAdjoint
    ((IsSelfAdjoint.star_mul_self D₀).add (IsSelfAdjoint.star_mul_self Q'))

theorem isSelfAdjoint_M'
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) : IsSelfAdjoint M' :=
  h.isCornerInverse_M'.isSelfAdjoint h.isStarProjection_pC'.isSelfAdjoint
    (isSelfAdjoint_iff.2 (by
      simp only [star_mul, star_star, h.isSelfAdjoint_G'.star_eq, mul_assoc]))

/-- (i) `R` is a star projection: `R = star R = R * R`. -/
theorem isStarProjection_complementProjection
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) :
    IsStarProjection (complementProjection pC G' Q' M') := by
  have hG' := h.isCornerInverse_G'
  have hM' := h.isCornerInverse_M'
  have hpP : pC * (G' * star Q' * M' * Q' * G') = G' * star Q' * M' * Q' * G' := by
    simp only [← mul_assoc, hG'.2.2.2]
  have hPp : G' * star Q' * M' * Q' * G' * pC = G' * star Q' * M' * Q' * G' := by
    rw [mul_assoc _ G' pC, hG'.2.2.1]
  have hPP : G' * star Q' * M' * Q' * G' * (G' * star Q' * M' * Q' * G')
      = G' * star Q' * M' * Q' * G' := by
    calc G' * star Q' * M' * Q' * G' * (G' * star Q' * M' * Q' * G')
        = G' * star Q' * (M' * (Q' * G' * G' * star Q')) * M' * Q' * G' := by
          simp only [mul_assoc]
      _ = G' * star Q' * M' * Q' * G' := by
          rw [hM'.1, mul_assoc (G' * star Q') pC' M', hM'.2.2.2]
  refine isStarProjection_iff'.2 ⟨?_, ?_⟩
  · rw [complementProjection, sub_mul, mul_sub, mul_sub,
      h.isStarProjection_pC.isIdempotentElem.eq, hpP, hPp, hPP]
    abel
  · simp only [complementProjection, star_sub, star_mul, star_star,
      h.isStarProjection_pC.isSelfAdjoint.star_eq, h.isSelfAdjoint_G'.star_eq,
      h.isSelfAdjoint_M'.star_eq, mul_assoc]

/-- (ii) `Q' G' R = 0`. -/
theorem Q'_G'_complementProjection
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) :
    Q' * G' * complementProjection pC G' Q' M' = 0 := by
  calc Q' * G' * complementProjection pC G' Q' M'
      = Q' * (G' * pC) - Q' * G' * G' * star Q' * M' * (Q' * G') := by
        rw [complementProjection]
        noncomm_ring
    _ = 0 := by
        rw [h.isCornerInverse_G'.2.2.1, h.isCornerInverse_M'.2.1, ← mul_assoc, h.pC'_mul_Q',
          sub_self]

/-- `Δ_s G' R = R`, where `Δ_s = star D₀ * D₀`. -/
theorem laplacian_G'_complementProjection
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) :
    star D₀ * D₀ * G' * complementProjection pC G' Q' M' = complementProjection pC G' Q' M' := by
  have hpR : pC * complementProjection pC G' Q' M' = complementProjection pC G' Q' M' := by
    rw [complementProjection, mul_sub, h.isStarProjection_pC.isIdempotentElem.eq]
    simp only [← mul_assoc, h.isCornerInverse_G'.2.2.2]
  calc star D₀ * D₀ * G' * complementProjection pC G' Q' M'
      = (star D₀ * D₀ + star Q' * Q') * G' * complementProjection pC G' Q' M'
        - star Q' * (Q' * G' * complementProjection pC G' Q' M') := by noncomm_ring
    _ = complementProjection pC G' Q' M' := by
        rw [h.isCornerInverse_G'.2.1, hpR, h.Q'_G'_complementProjection, mul_zero, sub_zero]

/-- (iii) `G D₀ R = D₀ G' R` (the analogue of [B-CMP95] (1.95), (1.97)). -/
theorem G_D₀_complementProjection
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) (hH₀D₀ : H₀ * D₀ = 0) :
    G * D₀ * complementProjection pC G' Q' M' = D₀ * G' * complementProjection pC G' Q' M' := by
  have hG := h.isCornerInverse_G
  have hRR := h.isStarProjection_complementProjection.isIdempotentElem.eq
  have hQ'R := h.Q'_G'_complementProjection
  have hΔR := h.laplacian_G'_complementProjection
  generalize complementProjection pC G' Q' M' = Rc at hG hRR hQ'R hΔR ⊢
  have hy : (H₀ + D₀ * Rc * star D₀ + star Q * Q) * (D₀ * G' * Rc) = D₀ * Rc := by
    calc (H₀ + D₀ * Rc * star D₀ + star Q * Q) * (D₀ * G' * Rc)
        = H₀ * D₀ * (G' * Rc) + D₀ * Rc * (star D₀ * D₀ * G' * Rc)
          + star Q * (Q * D₀) * (G' * Rc) := by noncomm_ring
      _ = D₀ * (Rc * Rc) + star Q * Dk * (Q' * G' * Rc) := by
          rw [hH₀D₀, hΔR, h.Q_mul_D₀]
          noncomm_ring
      _ = D₀ * Rc := by rw [hRR, hQ'R, mul_zero, add_zero]
  calc G * D₀ * Rc = G * ((H₀ + D₀ * Rc * star D₀ + star Q * Q) * (D₀ * G' * Rc)) := by
        rw [hy, mul_assoc]
    _ = pX * D₀ * G' * Rc := by
        rw [← mul_assoc, hG.1]
        simp only [mul_assoc]
    _ = D₀ * G' * Rc := by rw [h.pX_mul_D₀]

theorem isSelfAdjoint_G (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ)
    (hH₀ : IsSelfAdjoint H₀) : IsSelfAdjoint G :=
  h.isCornerInverse_G.isSelfAdjoint h.isStarProjection_pX.isSelfAdjoint
    ((hH₀.add (h.isStarProjection_complementProjection.isSelfAdjoint.conjugate D₀)).add
      (IsSelfAdjoint.star_mul_self Q))

theorem isSelfAdjoint_Mb (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ)
    (hH₀ : IsSelfAdjoint H₀) : IsSelfAdjoint Mb :=
  h.isCornerInverse_Mb.isSelfAdjoint h.isStarProjection_pY.isSelfAdjoint
    ((h.isSelfAdjoint_G hH₀).conjugate Q)

/-- `Q 𝒢_B = 0`. -/
theorem Q_mul_constrainedCovariance
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) :
    Q * constrainedCovariance G Q Mb = 0 :=
  mul_constrainedCovariance_eq_zero h.isCornerInverse_Mb.2.1 h.pY_mul_Q

/-- (iv) `𝒢_B D₀ R = D₀ G' R`. -/
theorem constrainedCovariance_D₀_complementProjection
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ) (hH₀D₀ : H₀ * D₀ = 0) :
    constrainedCovariance G Q Mb * D₀ * complementProjection pC G' Q' M'
      = D₀ * G' * complementProjection pC G' Q' M' := by
  have hGD := h.G_D₀_complementProjection hH₀D₀
  have hQ'R := h.Q'_G'_complementProjection
  generalize complementProjection pC G' Q' M' = Rc at hGD hQ'R ⊢
  calc constrainedCovariance G Q Mb * D₀ * Rc
      = G * D₀ * Rc - G * star Q * Mb * Q * (G * D₀ * Rc) := by
        rw [constrainedCovariance]
        noncomm_ring
    _ = D₀ * G' * Rc - G * star Q * Mb * (Q * D₀) * G' * Rc := by
        rw [hGD]
        noncomm_ring
    _ = D₀ * G' * Rc - G * star Q * Mb * Dk * (Q' * G' * Rc) := by
        rw [h.Q_mul_D₀]
        noncomm_ring
    _ = D₀ * G' * Rc := by rw [hQ'R, mul_zero, sub_zero]

/-- (v) **The regulated propagator as a conditional covariance** ([CA] Lemma
representation-covariance). If `H₀` is self-adjoint with `H₀ * D₀ = 0` and
`Q = Qt + Dk * σ`, then `𝒢_B = G - G * star Q * Mb * Q * G` is a conditional covariance for
`(H₀, D₀, Qt, Dk)` on the space of `pX`. -/
theorem isConditionalCovariance
    (h : IsRegulatedPropagator pX pC pC' pY H₀ D₀ Q Q' Dk G' M' G Mb Λ)
    (hH₀ : IsSelfAdjoint H₀) (hH₀D₀ : H₀ * D₀ = 0) {Qt σ : R} (hQt : Q = Qt + Dk * σ) :
    IsConditionalCovariance pX H₀ D₀ Qt Dk (constrainedCovariance G Q Mb) where
  isSelfAdjoint :=
    isSelfAdjoint_constrainedCovariance (h.isSelfAdjoint_G hH₀) (h.isSelfAdjoint_Mb hH₀)
  mul_proj := constrainedCovariance_mul_proj h.isCornerInverse_G.2.2.1
  proj_mul := proj_mul_constrainedCovariance h.isCornerInverse_G.2.2.2
  c1 := by
    refine ⟨-(σ * constrainedCovariance G Q Mb), ?_⟩
    rw [eq_sub_of_add_eq hQt.symm, sub_mul, h.Q_mul_constrainedCovariance, zero_sub, mul_neg,
      mul_assoc]
  c2 A X hA hQA := by
    have hG := h.isCornerInverse_G
    have hGBD := h.constrainedCovariance_D₀_complementProjection hH₀D₀
    generalize complementProjection pC G' Q' M' = Rc at hG hGBD
    have hQA1 : Q * A = Dk * (X + σ * A) := by
      rw [hQt, add_mul, hQA, mul_add, mul_assoc]
    have hQA0 : Q * (A - D₀ * (star Q' * Λ * (X + σ * A))) = 0 := by
      calc Q * (A - D₀ * (star Q' * Λ * (X + σ * A)))
          = Q * A - Q * D₀ * (star Q' * Λ * (X + σ * A)) := by noncomm_ring
        _ = Dk * (X + σ * A) - Dk * (Q' * star Q' * Λ) * (X + σ * A) := by
            rw [hQA1, h.Q_mul_D₀]
            noncomm_ring
        _ = 0 := by rw [h.isCornerInverse_Λ.2.1, h.Dk_mul_pC', sub_self]
    have hpA0 : pX * (A - D₀ * (star Q' * Λ * (X + σ * A)))
        = A - D₀ * (star Q' * Λ * (X + σ * A)) := by
      rw [mul_sub, hA, ← mul_assoc, h.pX_mul_D₀]
    have hGBy : constrainedCovariance G Q Mb * (H₀ + D₀ * Rc * star D₀ + star Q * Q)
        = pX - G * star Q * Mb * Q := by
      rw [constrainedCovariance, sub_mul, mul_assoc (G * star Q * Mb * Q) G, hG.1,
        mul_assoc (G * star Q * Mb) Q pX, h.Q_mul_pX]
    refine ⟨-(star Q' * Λ * (X + σ * A))
      - G' * Rc * (star D₀ * (A - D₀ * (star Q' * Λ * (X + σ * A)))), ?_⟩
    calc constrainedCovariance G Q Mb * H₀ * A
        = constrainedCovariance G Q Mb * (H₀ + D₀ * Rc * star D₀ + star Q * Q)
            * (A - D₀ * (star Q' * Λ * (X + σ * A)))
          - constrainedCovariance G Q Mb * D₀ * Rc
            * (star D₀ * (A - D₀ * (star Q' * Λ * (X + σ * A))))
          - constrainedCovariance G Q Mb * star Q
            * (Q * (A - D₀ * (star Q' * Λ * (X + σ * A))))
          + constrainedCovariance G Q Mb * (H₀ * D₀) * (star Q' * Λ * (X + σ * A)) := by
          noncomm_ring
      _ = (pX - G * star Q * Mb * Q) * (A - D₀ * (star Q' * Λ * (X + σ * A)))
          - D₀ * G' * Rc * (star D₀ * (A - D₀ * (star Q' * Λ * (X + σ * A)))) := by
          rw [hGBy, hGBD, hQA0, hH₀D₀]
          simp only [mul_zero, zero_mul, sub_zero, add_zero]
      _ = A - D₀ * (star Q' * Λ * (X + σ * A))
          - D₀ * G' * Rc * (star D₀ * (A - D₀ * (star Q' * Λ * (X + σ * A)))) := by
          rw [sub_mul pX, hpA0, mul_assoc (G * star Q * Mb) Q, hQA0, mul_zero, sub_zero]
      _ = A + D₀ * (-(star Q' * Λ * (X + σ * A))
          - G' * Rc * (star D₀ * (A - D₀ * (star Q' * Λ * (X + σ * A))))) := by
          noncomm_ring

end IsRegulatedPropagator

/-! ### The tower trace as one bare trace -/

/-- The second equality of [CA] (bare-trace-1): by cyclicity of `τ`, the trace of the tower
covariance against `O` is the sum over the levels `i < k` of the traces of `𝒢_P^(i)` against
the transported `star N_(i) * O * N_(i)`. -/
theorem trace_towerCovariance_mul_eq_sum {M : Type*} [AddCommGroup M] (τ : R →+ M)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (p K Q Mi : ℕ → R) (O : R) (k : ℕ) :
    τ (towerCovariance p K Q Mi k * O) = ∑ i ∈ Finset.range k,
      τ (constrainedCovariance (K i) (Q i) (Mi i)
        * (star (towerExtension p K Q Mi i) * O * towerExtension p K Q Mi i)) := by
  rw [towerCovariance, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc (towerExtension p K Q Mi i), mul_assoc (towerExtension p K Q Mi i), hτ]
  simp only [mul_assoc]

namespace IsConstrainedTower

variable {p pS H s Q D e ι K Mi : ℕ → R}

/-- The tower covariance and the regulated propagator have the same trace against every `O`
with `O * D 0 = 0` and `star (D 0) * O = 0`, when the composite averaging map `Q_(k)` is the
`Qt` of `Qf = Qt + D k * σ` ([CA] Proposition bare-trace, the replacement of `𝒢^(≤ k)` by
`𝒢_B`: `IsConditionalCovariance.trace_mul_eq` applied to (t2) and to
`IsRegulatedPropagator.isConditionalCovariance`). -/
theorem trace_towerCovariance_mul_eq {M : Type*} [AddCommGroup M] (τ : R →+ M)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h : IsConstrainedTower p pS H s Q D e ι K Mi)
    {k : ℕ} {pC pC' pY Qf Q' G' M' G Mb Λ σ O : R}
    (hG : IsRegulatedPropagator (p 0) pC pC' pY (H 0) (D 0) Qf Q' (D k) G' M' G Mb Λ)
    (hQf : Qf = towerAverage p Q k + D k * σ) (hOD : O * D 0 = 0)
    (hDO : star (D 0) * O = 0) :
    τ (towerCovariance p K Q Mi k * O) = τ (constrainedCovariance G Qf Mb * O) :=
  IsConditionalCovariance.trace_mul_eq τ hτ h.isSelfAdjoint_H_zero (h.isConditionalCovariance k)
    (hG.isConditionalCovariance h.isSelfAdjoint_H_zero h.H_zero_mul_D_zero hQf) hOD hDO

/-- **The tower trace as one bare trace** (the algebraic core of [CA] Proposition bare-trace:
the second equality of (bare-trace-1) followed by the second line of (bare-trace-a)). For every
trace `τ` and every `O` with `O * D 0 = 0` and `star (D 0) * O = 0`,
`τ (𝒢^(≤ k) * O) = τ (G * O) - τ (Mb * (Qf * G * O * G * star Qf))`, when the composite
averaging map `Q_(k)` is the `Qt` of `Qf = Qt + D k * σ`. -/
theorem trace_towerCovariance_mul {M : Type*} [AddCommGroup M] (τ : R →+ M)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h : IsConstrainedTower p pS H s Q D e ι K Mi)
    {k : ℕ} {pC pC' pY Qf Q' G' M' G Mb Λ σ O : R}
    (hG : IsRegulatedPropagator (p 0) pC pC' pY (H 0) (D 0) Qf Q' (D k) G' M' G Mb Λ)
    (hQf : Qf = towerAverage p Q k + D k * σ) (hOD : O * D 0 = 0)
    (hDO : star (D 0) * O = 0) :
    τ (towerCovariance p K Q Mi k * O) = τ (G * O) - τ (Mb * (Qf * G * O * G * star Qf)) := by
  rw [h.trace_towerCovariance_mul_eq τ hτ hG hQf hOD hDO, trace_constrainedCovariance_mul τ hτ]

/-- **The level sum as one bare trace** (the algebraic core of [CA] Proposition bare-trace: the
second equality of (bare-trace-1), the replacement of `𝒢^(≤ k)` by `𝒢_B`, and the second line
of (bare-trace-a)). For every trace `τ` and every `O` with `O * D 0 = 0` and
`star (D 0) * O = 0`, the sum over `i < k` of `τ (𝒢_P^(i) * (star N_(i) * O * N_(i)))` equals
`τ (G * O) - τ (Mb * (Qf * G * O * G * star Qf))`, when the composite averaging map `Q_(k)` is
the `Qt` of `Qf = Qt + D k * σ`. -/
theorem sum_trace_covariance_mul {M : Type*} [AddCommGroup M] (τ : R →+ M)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (h : IsConstrainedTower p pS H s Q D e ι K Mi)
    {k : ℕ} {pC pC' pY Qf Q' G' M' G Mb Λ σ O : R}
    (hG : IsRegulatedPropagator (p 0) pC pC' pY (H 0) (D 0) Qf Q' (D k) G' M' G Mb Λ)
    (hQf : Qf = towerAverage p Q k + D k * σ) (hOD : O * D 0 = 0)
    (hDO : star (D 0) * O = 0) :
    ∑ i ∈ Finset.range k, τ (constrainedCovariance (K i) (Q i) (Mi i)
        * (star (towerExtension p K Q Mi i) * O * towerExtension p K Q Mi i))
      = τ (G * O) - τ (Mb * (Qf * G * O * G * star Qf)) := by
  rw [← trace_towerCovariance_mul_eq_sum τ hτ, h.trace_towerCovariance_mul τ hτ hG hQf hOD hDO]

end IsConstrainedTower
