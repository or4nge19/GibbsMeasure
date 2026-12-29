/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Module

/-!
# The second derivative of the exponential at `0`

In a complete normed `ℝ`-algebra, `D² exp(0)[h, k] = (h k + k h) / 2`
(`NormedSpace.fderiv_fderiv_exp_zero_apply`), from the diagonal `D² exp(0)[a, a] = a²`
(`NormedSpace.fderiv_fderiv_exp_zero_apply_self`; the diagonal of a second derivative is the second
derivative along the line, `AnalyticAt.deriv_deriv_line_eq_fderiv_fderiv`) and the symmetry of
second derivatives; off the diagonal, `AnalyticAt.deriv_deriv_plane_eq_fderiv_fderiv`. A local
inverse `ℓ` of `exp` near `1` (a local logarithm) has
`D²ℓ(1)[h, k] = -(h k + k h) / 2` (`NormedSpace.fderiv_fderiv_apply_of_exp_eq`), and the
second-order Baker–Campbell–Hausdorff term: `∂ₛ ∂ₜ ℓ (exp (s h) exp (t k))` at `0` is
`(h k - k h) / 2` (`NormedSpace.hasDerivAt_deriv_exp_smul_mul_exp_smul_of_exp_eq`).
-/

@[expose] public section

open Filter Topology

/-- **The second derivative on the diagonal is the second derivative along the line**: for `F`
analytic at `x`, `D²F(x)[v, v]` is the second derivative of `τ ↦ F (x + τ v)` at `0`. -/
theorem AnalyticAt.deriv_deriv_line_eq_fderiv_fderiv {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : E → G}
    {x : E} (hF : AnalyticAt ℝ F x) (v : E) :
    deriv (fun τ : ℝ ↦ deriv (fun σ : ℝ ↦ F (x + σ • v)) τ) 0 = fderiv ℝ (fderiv ℝ F) x v v := by
  have hline (τ : ℝ) : HasDerivAt (fun σ : ℝ ↦ x + σ • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add x
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), AnalyticAt ℝ F (x + τ • v) := by
    have ht := ((hline 0).continuousAt).tendsto
    simp only [zero_smul, add_zero] at ht
    exact ht.eventually hF.eventually_analyticAt
  have hd : (fun τ : ℝ ↦ deriv (fun σ : ℝ ↦ F (x + σ • v)) τ) =ᶠ[𝓝 0]
      fun τ ↦ fderiv ℝ F (x + τ • v) v := by
    filter_upwards [hev] with τ hτ
    exact (hτ.differentiableAt.hasFDerivAt.comp_hasDerivAt τ (hline τ)).deriv
  rw [hd.deriv_eq]
  have hdd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    hF.fderiv.differentiableAt.hasFDerivAt
  have hc := hdd.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
  have h2 := hc.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simp only [Function.comp_apply, map_zero, add_zero] at h2
  exact h2.deriv

/-- **The mixed second derivative along a plane**: for `F` analytic at `x`, `D²F(x)[v, w]` is the
derivative at `0` of `s ↦ ∂ₜ F (x + s v + t w)|_{t = 0}`. -/
theorem AnalyticAt.deriv_deriv_plane_eq_fderiv_fderiv {E G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {F : E → G}
    {x : E} (hF : AnalyticAt ℝ F x) (v w : E) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ F (x + s • v + t • w)) 0) 0 =
      fderiv ℝ (fderiv ℝ F) x v w := by
  have hline (s : ℝ) : HasDerivAt (fun σ : ℝ ↦ x + σ • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add x
  have hlinet (s t : ℝ) : HasDerivAt (fun τ : ℝ ↦ x + s • v + τ • w) w t := by
    simpa using ((hasDerivAt_id t).smul_const w).const_add (x + s • v)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), AnalyticAt ℝ F (x + s • v) := by
    have ht := ((hline 0).continuousAt).tendsto
    simp only [zero_smul, add_zero] at ht
    exact ht.eventually hF.eventually_analyticAt
  have hd : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ F (x + s • v + t • w)) 0) =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ F (x + s • v) w := by
    filter_upwards [hev] with s hs
    exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hlinet s 0)
      (by simp)).deriv
  rw [hd.deriv_eq]
  have hdd : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) x) x :=
    hF.fderiv.differentiableAt.hasFDerivAt
  have hc := hdd.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
  have h2 := hc.clm_apply (hasDerivAt_const (0 : ℝ) w)
  simp only [Function.comp_apply, map_zero, add_zero] at h2
  exact h2.deriv

namespace NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **The second derivative of `exp` at `0` on the diagonal**: `D² exp(0)[a, a] = a²`. -/
theorem fderiv_fderiv_exp_zero_apply_self (a : 𝔸) :
    fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 a a = a * a := by
  rw [← (exp_analytic (𝕂 := ℝ) (0 : 𝔸)).deriv_deriv_line_eq_fderiv_fderiv a]
  have h1 : (fun τ : ℝ ↦ deriv (fun σ : ℝ ↦ exp ((0 : 𝔸) + σ • a)) τ) =
      fun τ ↦ a * exp (τ • a) := by
    funext τ
    simpa using (hasDerivAt_exp_smul_const' (𝕂 := ℝ) a τ).deriv
  rw [h1]
  simpa using ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) a (0 : ℝ)).const_mul a).deriv

/-- **The second derivative of `exp` at `0`**: `D² exp(0)[h, k] = (h k + k h) / 2`. -/
theorem fderiv_fderiv_exp_zero_apply (h k : 𝔸) :
    fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k = (1 / 2 : ℝ) • (h * k + k * h) := by
  have hs : IsSymmSndFDerivAt ℝ (exp : 𝔸 → 𝔸) 0 :=
    (exp_analytic (𝕂 := ℝ) (0 : 𝔸)).contDiffAt.isSymmSndFDerivAt_of_omega
  have hsum := fderiv_fderiv_exp_zero_apply_self (h + k)
  simp only [map_add, _root_.add_apply] at hsum
  rw [fderiv_fderiv_exp_zero_apply_self, fderiv_fderiv_exp_zero_apply_self, hs k h] at hsum
  have he : h * h + fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k +
      (fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k + k * k) = (h + k) * (h + k) := hsum
  have hXX : fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k + fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k =
      h * k + k * h := by
    calc fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k + fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k
        = (h * h + fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k +
            (fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k + k * k)) - h * h - k * k := by abel
      _ = (h + k) * (h + k) - h * h - k * k := by rw [he]
      _ = h * k + k * h := by noncomm_ring
  rw [← hXX, ← two_smul ℝ (fderiv ℝ (fderiv ℝ (exp : 𝔸 → 𝔸)) 0 h k), smul_smul]
  norm_num

/-- **The second derivative at `1` of a local inverse of `exp`, on the diagonal**: if `ℓ` is
analytic at `1` and `ℓ (exp x) = x` near `0`, then `D²ℓ(1)[a, a] = -a²`. -/
theorem fderiv_fderiv_apply_self_of_exp_eq {ℓ : 𝔸 → 𝔸} (hℓ : AnalyticAt ℝ ℓ 1)
    (hinv : ∀ᶠ x in 𝓝 (0 : 𝔸), ℓ (exp x) = x) (a : 𝔸) :
    fderiv ℝ (fderiv ℝ ℓ) 1 a a = -(a * a) := by
  have hcurve (b : 𝔸) (τ : ℝ) : HasDerivAt (fun σ : ℝ ↦ exp (σ • b)) (b * exp (τ • b)) τ :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) b τ
  have htend (b : 𝔸) : Tendsto (fun σ : ℝ ↦ σ • b) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ • b).tendsto' 0 0 (zero_smul ℝ b)
  have htend1 (b : 𝔸) : Tendsto (fun σ : ℝ ↦ exp (σ • b)) (𝓝 0) (𝓝 1) := by
    simpa using (hcurve b 0).continuousAt.tendsto
  have hg (b : 𝔸) : (fun σ : ℝ ↦ ℓ (exp (σ • b))) =ᶠ[𝓝 0] fun σ ↦ σ • b :=
    (htend b).eventually hinv
  have hk (b : 𝔸) : (deriv fun σ : ℝ ↦ ℓ (exp (σ • b))) =ᶠ[𝓝 0]
      fun τ ↦ fderiv ℝ ℓ (exp (τ • b)) (b * exp (τ • b)) := by
    filter_upwards [(htend1 b).eventually hℓ.eventually_analyticAt] with τ hτ
    exact (hτ.differentiableAt.hasFDerivAt.comp_hasDerivAt τ (hcurve b τ)).deriv
  have hl (b : 𝔸) : deriv (fun σ : ℝ ↦ σ • b) = fun _ ↦ b := by
    funext τ
    simpa using ((hasDerivAt_id τ).smul_const b).deriv
  have hid (b : 𝔸) : fderiv ℝ ℓ 1 b = b := by
    have h1 : deriv (fun σ : ℝ ↦ ℓ (exp (σ • b))) 0 = b := by
      rw [(hg b).deriv_eq, hl]
    have h2 := (hk b).eq_of_nhds
    simp only [zero_smul, exp_zero, mul_one] at h2
    rw [← h2, h1]
  have hdd : HasFDerivAt (fderiv ℝ ℓ) (fderiv ℝ (fderiv ℝ ℓ) 1) 1 :=
    hℓ.fderiv.differentiableAt.hasFDerivAt
  have hc := hdd.comp_hasDerivAt_of_eq (0 : ℝ) (hcurve a 0) (by simp)
  have h3 : HasDerivAt (fun τ : ℝ ↦ fderiv ℝ ℓ (exp (τ • a)) (a * exp (τ • a)))
      (fderiv ℝ (fderiv ℝ ℓ) 1 a a + a * a) 0 := by
    convert hc.clm_apply ((hcurve a 0).const_mul a) using 1
    all_goals simp [hid]
  have hdd0 : deriv (deriv fun σ : ℝ ↦ ℓ (exp (σ • a))) 0 = 0 := by
    rw [(hg a).deriv.deriv_eq, hl, deriv_const]
  have hval : deriv (deriv fun σ : ℝ ↦ ℓ (exp (σ • a))) 0 =
      fderiv ℝ (fderiv ℝ ℓ) 1 a a + a * a := by
    rw [(hk a).deriv_eq]
    exact h3.deriv
  rw [eq_neg_iff_add_eq_zero]
  exact hval.symm.trans hdd0

/-- **The second derivative at `1` of a local inverse of `exp`**: if `ℓ` is analytic at `1` and
`ℓ (exp x) = x` near `0`, then `D²ℓ(1)[h, k] = -(h k + k h) / 2`. -/
theorem fderiv_fderiv_apply_of_exp_eq {ℓ : 𝔸 → 𝔸} (hℓ : AnalyticAt ℝ ℓ 1)
    (hinv : ∀ᶠ x in 𝓝 (0 : 𝔸), ℓ (exp x) = x) (h k : 𝔸) :
    fderiv ℝ (fderiv ℝ ℓ) 1 h k = -((1 / 2 : ℝ) • (h * k + k * h)) := by
  have hs : IsSymmSndFDerivAt ℝ ℓ 1 := hℓ.contDiffAt.isSymmSndFDerivAt_of_omega
  have hsum := fderiv_fderiv_apply_self_of_exp_eq hℓ hinv (h + k)
  simp only [map_add, _root_.add_apply] at hsum
  rw [fderiv_fderiv_apply_self_of_exp_eq hℓ hinv, fderiv_fderiv_apply_self_of_exp_eq hℓ hinv,
    hs k h] at hsum
  have he : -(h * h) + fderiv ℝ (fderiv ℝ ℓ) 1 h k + (fderiv ℝ (fderiv ℝ ℓ) 1 h k + -(k * k)) =
      -((h + k) * (h + k)) := hsum
  have hXX : fderiv ℝ (fderiv ℝ ℓ) 1 h k + fderiv ℝ (fderiv ℝ ℓ) 1 h k = -(h * k + k * h) := by
    calc fderiv ℝ (fderiv ℝ ℓ) 1 h k + fderiv ℝ (fderiv ℝ ℓ) 1 h k
        = (-(h * h) + fderiv ℝ (fderiv ℝ ℓ) 1 h k +
            (fderiv ℝ (fderiv ℝ ℓ) 1 h k + -(k * k))) + h * h + k * k := by abel
      _ = -((h + k) * (h + k)) + h * h + k * k := by rw [he]
      _ = -(h * k + k * h) := by noncomm_ring
  rw [← smul_neg, ← hXX, ← two_smul ℝ (fderiv ℝ (fderiv ℝ ℓ) 1 h k), smul_smul]
  norm_num

/-- **The derivative at `1` of a local inverse of `exp` is the identity**: if `ℓ` is
differentiable at `1` and `ℓ (exp x) = x` near `0`, then `Dℓ(1) b = b`. -/
theorem fderiv_apply_of_exp_eq {ℓ : 𝔸 → 𝔸} (hℓ : DifferentiableAt ℝ ℓ 1)
    (hinv : ∀ᶠ x in 𝓝 (0 : 𝔸), ℓ (exp x) = x) (b : 𝔸) : fderiv ℝ ℓ 1 b = b := by
  have hcurve : HasDerivAt (fun σ : ℝ ↦ exp (σ • b)) b 0 := by
    simpa using hasDerivAt_exp_smul_const' (𝕂 := ℝ) b (0 : ℝ)
  have htend : Tendsto (fun σ : ℝ ↦ σ • b) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun σ : ℝ ↦ σ • b).tendsto' 0 0 (zero_smul ℝ b)
  have hg : (fun σ : ℝ ↦ ℓ (exp (σ • b))) =ᶠ[𝓝 0] fun σ ↦ σ • b := htend.eventually hinv
  have hline : HasDerivAt (fun σ : ℝ ↦ σ • b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
  exact (hℓ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hcurve (by simp)).unique
    (hline.congr_of_eventuallyEq hg)

/-- **The second-order Baker–Campbell–Hausdorff term**: if `ℓ` is analytic at `1` and
`ℓ (exp x) = x` near `0`, then `s ↦ ∂ₜ ℓ (exp (s h) exp (t k))|_{t = 0}` has derivative
`(h k - k h) / 2` at `0`. -/
theorem hasDerivAt_deriv_exp_smul_mul_exp_smul_of_exp_eq {ℓ : 𝔸 → 𝔸} (hℓ : AnalyticAt ℝ ℓ 1)
    (hinv : ∀ᶠ x in 𝓝 (0 : 𝔸), ℓ (exp x) = x) (h k : 𝔸) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ ℓ (exp (s • h) * exp (t • k))) 0)
      ((1 / 2 : ℝ) • (h * k - k * h)) 0 := by
  have hcurve (b : 𝔸) (τ : ℝ) : HasDerivAt (fun σ : ℝ ↦ exp (σ • b)) (b * exp (τ • b)) τ :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) b τ
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), AnalyticAt ℝ ℓ (exp (s • h)) := by
    have ht : Tendsto (fun σ : ℝ ↦ exp (σ • h)) (𝓝 0) (𝓝 1) := by
      simpa using (hcurve h 0).continuousAt.tendsto
    exact ht.eventually hℓ.eventually_analyticAt
  have hk : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ ℓ (exp (s • h) * exp (t • k))) 0) =ᶠ[𝓝 0]
      fun s ↦ fderiv ℝ ℓ (exp (s • h)) (exp (s • h) * k) := by
    filter_upwards [hev] with s hs
    have hc : HasDerivAt (fun t : ℝ ↦ exp (s • h) * exp (t • k)) (exp (s • h) * k) 0 := by
      simpa using (hcurve k 0).const_mul (exp (s • h))
    exact (hs.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)).deriv
  have hdd : HasFDerivAt (fderiv ℝ ℓ) (fderiv ℝ (fderiv ℝ ℓ) 1) 1 :=
    hℓ.fderiv.differentiableAt.hasFDerivAt
  have hc := hdd.comp_hasDerivAt_of_eq (0 : ℝ) (hcurve h 0) (by simp)
  have h3 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ ℓ (exp (s • h)) (exp (s • h) * k))
      (fderiv ℝ (fderiv ℝ ℓ) 1 h k + h * k) 0 := by
    convert hc.clm_apply ((hcurve h 0).mul_const k) using 1
    all_goals simp [Function.comp_apply, fderiv_apply_of_exp_eq hℓ.differentiableAt hinv]
  refine (h3.congr_of_eventuallyEq hk).congr_deriv ?_
  rw [fderiv_fderiv_apply_of_exp_eq hℓ hinv]
  module

/-- **The second-order Baker–Campbell–Hausdorff term**, as a mixed second derivative:
`∂ₛ ∂ₜ ℓ (exp (s h) exp (t k))|_{0} = (h k - k h) / 2`. -/
theorem deriv_deriv_exp_smul_mul_exp_smul_of_exp_eq {ℓ : 𝔸 → 𝔸} (hℓ : AnalyticAt ℝ ℓ 1)
    (hinv : ∀ᶠ x in 𝓝 (0 : 𝔸), ℓ (exp x) = x) (h k : 𝔸) :
    deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ ℓ (exp (s • h) * exp (t • k))) 0) 0 =
      (1 / 2 : ℝ) • (h * k - k * h) :=
  (hasDerivAt_deriv_exp_smul_mul_exp_smul_of_exp_eq hℓ hinv h k).deriv

end NormedSpace

/-- info:
'NormedSpace.fderiv_fderiv_exp_zero_apply_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.fderiv_fderiv_exp_zero_apply_self

/-- info:
'NormedSpace.fderiv_fderiv_exp_zero_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.fderiv_fderiv_exp_zero_apply

/-- info:
'AnalyticAt.deriv_deriv_plane_eq_fderiv_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticAt.deriv_deriv_plane_eq_fderiv_fderiv

/-- info:
'AnalyticAt.deriv_deriv_line_eq_fderiv_fderiv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AnalyticAt.deriv_deriv_line_eq_fderiv_fderiv

/-- info:
'NormedSpace.fderiv_fderiv_apply_self_of_exp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.fderiv_fderiv_apply_self_of_exp_eq

/-- info:
'NormedSpace.fderiv_fderiv_apply_of_exp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.fderiv_fderiv_apply_of_exp_eq

/-- info:
'NormedSpace.fderiv_apply_of_exp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.fderiv_apply_of_exp_eq

/-- info:
'NormedSpace.hasDerivAt_deriv_exp_smul_mul_exp_smul_of_exp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.hasDerivAt_deriv_exp_smul_mul_exp_smul_of_exp_eq

/-- info:
'NormedSpace.deriv_deriv_exp_smul_mul_exp_smul_of_exp_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms NormedSpace.deriv_deriv_exp_smul_mul_exp_smul_of_exp_eq
