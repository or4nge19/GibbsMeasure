/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTwistedJacobi
public import GibbsMeasure.Mathlib.Analysis.Calculus.Deriv.Det
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# The magnetic torus

The magnetic periodization of reduced kernels to the torus `(ℤ/N)^ι`, under flux quantization,
and the identification of the Jacobi integral of `HasTwistedJet.exists_jacobi_expansion` with the
per-site log-determinant difference on the torus, up to an exponentially small wrapping error.

The twisted convolution `(k ⋆_θ l)(u) = ∑_v e^{iθ(v, u - v)} k(v) l(u - v)` is the composition of
the operators with matrix elements `e^{iθ(x - y, y)} k(x - y)` on `ℤ^ι` (the gauge `θ(x - y, y)`,
for which `θ(x - y, y) + θ(y - z, z) - θ(x - z, z) = θ(x - y, y - z)`). In this gauge the phase
descends to the torus iff it is `N`-periodic in both arguments (`IsTorusQuantized`); for
`θ = s • intPhase Θ` this is `s Θ_{ab} N ∈ 2π ℤ` for all `a, b`
(`isTorusQuantized_smul_intPhase_iff`), with no condition of antisymmetry on `Θ`. The weaker
quantization of the total flux `N² s (Θ_{ab} - Θ_{ba}) ∈ 2π ℤ` needs a gauge that is not
periodic (magnetic translations) and is not covered here.

## Main results

* `torusFold`, `magneticPeriodize`: the fold `k̄(u) = ∑_{v ≡ u} k(v)` of a summable kernel onto
  the torus, and the periodization `T_N(k)((x, i), (y, j)) = e^{iθ(x̃ - ỹ, ỹ)} k̄(x - y)_{ij}`.
* `IsTorusQuantized.torusFold_tconv`, `IsTorusQuantized.magneticPeriodize_tconv`,
  `magneticPeriodize_single_zero_one`: **the periodization is an algebra homomorphism**:
  `T_N(k ⋆_θ l) = T_N(k) T_N(l)`, `T_N(δ₀) = 1`; `TwistedL1.torusHom`: the ring homomorphism from
  the weighted twisted algebra; `TwistedL1.torusHom_ringInverse`: units periodize to invertible
  matrices and `T_N(x⁻¹) = T_N(x)⁻¹`.
* `trace_magneticPeriodize`, `trace_magneticPeriodize_eq_add`, `torusFold_zero_sub_eq`,
  `norm_torusFold_zero_sub_le_tsum`, `norm_torusFold_zero_sub_le`: **the trace per site**:
  `N^{-d} tr T_N(k) = tr k(0) + tr ∑_{v ≡ 0, v ≠ 0} k(v)`, the wrapping term bounded by
  `∑_{v ≡ 0, v ≠ 0} ‖k(v)‖ ≤ e^{-εN} ∑_v e^{ε|v|₁} ‖k(v)‖`.
* `Matrix.det_eq_det_mul_exp_integral_trace`: **Jacobi's formula along a segment of invertible
  matrices**, `det M₁ = det M₀ · exp ∫₀¹ tr (M_t⁻¹ (M₁ - M₀)) dt`, with no branch of the
  logarithm.
* `TwistedL1.det_torusHom_eq`: Jacobi's formula on the torus for a segment of units of the
  weighted twisted algebra, with the wrapping term `|W| ≤ |n| e^{-εN} Y`.
* `HasTwistedJet.exists_torus_det_expansion`: **the per-site torus log-determinant difference is
  the Jacobi integral**: `det T_N(h₁(s)) = det T_N(h₀(s)) · exp (N^d (Λ(s) + W_N(s)))`,
  `|W_N(s)| ≤ K e^{-ε' N}`, for every `N` with `s Θ` quantized, and
  `Λ(s) = ∑_{j ≤ 2} s^j (…) + s² regulatorTransgression + O(|s|³)`.

Searched: Mathlib at the pin (no magnetic or twisted periodization; `Matrix.det` has no
derivative, `Complex.exp_eq_one_iff`, `NormedRing.inverse_continuousAt`, `Units.isOpen`,
`intervalIntegral.integral_hasDerivAt_right`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`
used); carrier: `periodize`, `blochSymbol_periodize_eq_sum` (the case `θ = 0`, finite supports,
`FiniteAbelian/Bloch`), `HasDerivAt.matrix_det_of_isUnit` (`Calculus/Deriv/Det`), `TwistedL1`,
`tconv`, `phase`, `intPhase` (`MagneticTwistedInverse`, `MagneticKernel`),
`HasTwistedJet.exists_jacobi_expansion` (`MagneticTwistedJacobi`).
-/

@[expose] public section

open Complex Finset Filter Topology MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace MagneticKernel

/-! ### Flux quantization -/

section Quantization

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- The image `v mod N` of a point of `ℤ^ι` in the torus `(ℤ/N)^ι`. -/
def toTorus (N : ℕ) (v : ι → ℤ) : ι → ZMod N :=
  fun a ↦ (v a : ZMod N)

omit [Fintype ι] in
theorem toTorus_add (v w : ι → ℤ) : toTorus N (v + w) = toTorus N v + toTorus N w := by
  funext a
  simp [toTorus]

omit [Fintype ι] in
theorem toTorus_zero : toTorus N (0 : ι → ℤ) = 0 := by
  funext a
  simp [toTorus]

omit [Fintype ι] in
/-- The integer lift `ZMod.torusLift` is a section of the reduction `toTorus`. -/
theorem toTorus_torusLift [NeZero N] (x : ι → ZMod N) : toTorus N (ZMod.torusLift x) = x :=
  ZMod.intCast_comp_torusLift x

omit [Fintype ι] in
theorem exists_eq_add_smul_of_toTorus_eq {v v' : ι → ℤ} (h : toTorus N v = toTorus N v') :
    ∃ m : ι → ℤ, v' = v + (N : ℤ) • m := by
  have hd (a : ι) : (N : ℤ) ∣ v' a - v a :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun h a)
  refine ⟨fun a ↦ (v' a - v a) / N, funext fun a ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Int.mul_ediv_cancel' (hd a)]
  ring

section Phase

variable {G : Type*} [AddCommGroup G]

theorem phase_add_left (θ : G →+ G →+ ℝ) (v v' w : G) :
    phase θ (v + v') w = phase θ v w * phase θ v' w := by
  rw [phase, phase, phase, map_add, AddMonoidHom.add_apply, ofReal_add, add_mul, Complex.exp_add]

theorem phase_add_right (θ : G →+ G →+ ℝ) (v w w' : G) :
    phase θ v (w + w') = phase θ v w * phase θ v w' := by
  rw [phase, phase, phase, map_add, ofReal_add, add_mul, Complex.exp_add]

theorem phase_eq_one_iff (θ : G →+ G →+ ℝ) (v w : G) :
    phase θ v w = 1 ↔ ∃ z : ℤ, θ v w = 2 * Real.pi * z := by
  rw [phase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    have h : ((θ v w : ℝ) : ℂ) * I = ((2 * Real.pi * z : ℝ) : ℂ) * I := by
      rw [hz]
      push_cast
      ring
    exact_mod_cast mul_right_cancel₀ I_ne_zero h
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hz]
    push_cast
    ring

end Phase

/-- **Flux quantization on the torus** `(ℤ/N)^ι`: the magnetic phase `e^{iθ}` is `N`-periodic in
each argument. It is the condition under which the phase descends to the torus. -/
def IsTorusQuantized (N : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) : Prop :=
  ∀ v w : ι → ℤ, phase θ v ((N : ℤ) • w) = 1 ∧ phase θ ((N : ℤ) • w) v = 1

variable {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

omit [Fintype ι] in
/-- Under flux quantization the phase depends only on the classes modulo `N`. -/
theorem IsTorusQuantized.phase_eq (hq : IsTorusQuantized N θ) {v v' w w' : ι → ℤ}
    (hv : toTorus N v = toTorus N v') (hw : toTorus N w = toTorus N w') :
    phase θ v' w' = phase θ v w := by
  obtain ⟨m, rfl⟩ := exists_eq_add_smul_of_toTorus_eq hv
  obtain ⟨m', rfl⟩ := exists_eq_add_smul_of_toTorus_eq hw
  rw [phase_add_left, phase_add_right, phase_add_right, (hq v m').1, (hq w m).2,
    (hq ((N : ℤ) • m) m').1]
  ring

/-- **The quantization condition for the phase `s Θ`**: `e^{isθ}` is `N`-periodic iff
`s Θ_{ab} N ∈ 2π ℤ` for all `a, b`. -/
theorem isTorusQuantized_smul_intPhase_iff {s : ℝ} {Θ : ι → ι → ℝ} :
    IsTorusQuantized N (s • intPhase Θ) ↔ ∀ a b, ∃ z : ℤ, s * Θ a b * N = 2 * Real.pi * z := by
  classical
  constructor
  · intro hq a b
    obtain ⟨z, hz⟩ := (phase_eq_one_iff _ _ _).1 (hq (Pi.single a 1) (Pi.single b 1)).1
    refine ⟨z, ?_⟩
    rw [← hz]
    simp only [AddMonoidHom.smul_apply, intPhase_apply, smul_eq_mul, Pi.smul_apply,
      Pi.single_apply]
    simp [Finset.sum_ite_eq', mul_comm]
    ring
  · intro hz v w
    choose z hz using hz
    have key (x y : ι → ℤ) : (s • intPhase Θ) x ((N : ℤ) • y) =
        2 * Real.pi * ((∑ a, ∑ b, z a b * x a * y b : ℤ) : ℝ) := by
      simp only [AddMonoidHom.smul_apply, intPhase_apply, smul_eq_mul, Pi.smul_apply]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h := hz a b
      linear_combination (x a : ℝ) * y b * h
    have key' (x y : ι → ℤ) : (s • intPhase Θ) ((N : ℤ) • y) x =
        2 * Real.pi * ((∑ a, ∑ b, z a b * y a * x b : ℤ) : ℝ) := by
      simp only [AddMonoidHom.smul_apply, intPhase_apply, smul_eq_mul, Pi.smul_apply]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have h := hz a b
      linear_combination (y a : ℝ) * x b * h
    exact ⟨(phase_eq_one_iff _ _ _).2 ⟨_, key v w⟩, (phase_eq_one_iff _ _ _).2 ⟨_, key' v w⟩⟩

/-- **The phase on the torus** `e^{iθ(x̃, ỹ)}`, `x̃, ỹ` the representatives in `[0, N)^ι`. -/
noncomputable def torusPhase (N : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (x y : ι → ZMod N) : ℂ :=
  phase θ (ZMod.torusLift x) (ZMod.torusLift y)

variable [NeZero N]

omit [Fintype ι] in
theorem IsTorusQuantized.torusPhase_toTorus (hq : IsTorusQuantized N θ) (v w : ι → ℤ) :
    torusPhase N θ (toTorus N v) (toTorus N w) = phase θ v w :=
  hq.phase_eq (toTorus_torusLift _).symm (toTorus_torusLift _).symm

omit [Fintype ι] [NeZero N] in
theorem torusPhase_zero_left (y : ι → ZMod N) : torusPhase N θ 0 y = 1 := by
  rw [torusPhase, ZMod.torusLift_zero, phase_zero_left]

omit [Fintype ι] in
theorem IsTorusQuantized.torusPhase_add_left (hq : IsTorusQuantized N θ) (x x' y : ι → ZMod N) :
    torusPhase N θ (x + x') y = torusPhase N θ x y * torusPhase N θ x' y := by
  rw [torusPhase, torusPhase, torusPhase, ← phase_add_left]
  refine hq.phase_eq ?_ rfl
  rw [toTorus_add, toTorus_torusLift, toTorus_torusLift, toTorus_torusLift]

omit [Fintype ι] in
theorem IsTorusQuantized.torusPhase_add_right (hq : IsTorusQuantized N θ) (x y y' : ι → ZMod N) :
    torusPhase N θ x (y + y') = torusPhase N θ x y * torusPhase N θ x y' := by
  rw [torusPhase, torusPhase, torusPhase, ← phase_add_right]
  refine hq.phase_eq rfl ?_
  rw [toTorus_add, toTorus_torusLift, toTorus_torusLift, toTorus_torusLift]

omit [Fintype ι] in
/-- The cocycle identity of the torus phase in the gauge `θ(x - y, y)`. -/
theorem IsTorusQuantized.torusPhase_cocycle (hq : IsTorusQuantized N θ) (x y z : ι → ZMod N) :
    torusPhase N θ (x - z) z * torusPhase N θ (x - y) (y - z) =
      torusPhase N θ (x - y) y * torusPhase N θ (y - z) z := by
  have e1 : x - z = (x - y) + (y - z) := by abel
  have e2 : y = z + (y - z) := by abel
  rw [e1, hq.torusPhase_add_left]
  conv_rhs => rw [e2, hq.torusPhase_add_right]
  rw [← e2]
  ring

end Quantization

/-! ### Folding a summable kernel onto the torus -/

section Fold

variable {ι : Type*} [Fintype ι] {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  {k l : (ι → ℤ) → Matrix n n ℂ}

/-- **The fold of a kernel onto the torus**: `k̄(u) = ∑_{v ≡ u mod N} k(v)`. -/
noncomputable def torusFold (N : ℕ) (k : (ι → ℤ) → Matrix n n ℂ) (u : ι → ZMod N) :
    Matrix n n ℂ :=
  ∑' v, if toTorus N v = u then k v else 0

omit [Fintype ι] in
theorem summable_ite_of_summable_norm (hk : Summable fun v ↦ ‖k v‖) (P : (ι → ℤ) → Prop)
    [DecidablePred P] : Summable fun v ↦ if P v then k v else 0 :=
  Summable.of_norm_bounded hk fun v ↦ by split_ifs <;> simp

omit [Fintype ι] in
theorem summable_norm_ite_of_summable_norm (hk : Summable fun v ↦ ‖k v‖) (P : (ι → ℤ) → Prop)
    [DecidablePred P] : Summable fun v ↦ ‖if P v then k v else 0‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun v ↦ by split_ifs <;> simp) hk

theorem torusFold_add (hk : Summable fun v ↦ ‖k v‖) (hl : Summable fun v ↦ ‖l v‖)
    (u : ι → ZMod N) : torusFold N (k + l) u = torusFold N k u + torusFold N l u := by
  unfold torusFold
  rw [← (summable_ite_of_summable_norm hk _).tsum_add (summable_ite_of_summable_norm hl _)]
  refine tsum_congr fun v ↦ ?_
  split_ifs <;> simp

omit [Fintype n] [DecidableEq n] in
theorem torusFold_smul (c : ℂ) (k : (ι → ℤ) → Matrix n n ℂ) (u : ι → ZMod N) :
    torusFold N (c • k) u = c • torusFold N k u := by
  unfold torusFold
  rw [← tsum_const_smul'']
  refine tsum_congr fun v ↦ ?_
  split_ifs <;> simp

theorem norm_torusFold_le (hk : Summable fun v ↦ ‖k v‖) (u : ι → ZMod N) :
    ‖torusFold N k u‖ ≤ ∑' v, ‖k v‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_ite_of_summable_norm hk _)).trans
    (Summable.tsum_le_tsum (fun v ↦ by split_ifs <;> simp)
      (summable_norm_ite_of_summable_norm hk _) hk)

omit [Fintype n] in
theorem torusFold_single_zero_one [NeZero N] (u : ι → ZMod N) :
    torusFold N ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) u = if u = 0 then 1 else 0 := by
  unfold torusFold
  rw [tsum_eq_single 0 fun v hv ↦ by simp [Ne.symm hv]]
  simp only [toTorus_zero, Finsupp.single_eq_same]
  split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1.symm h2 | exact absurd h2.symm h1

variable {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} [NeZero N]

/-- **The fold of a twisted convolution**: under flux quantization,
`(k ⋆_θ l)‾(u) = ∑_y e^{iθ(u - y, y)} k̄(u - y) l̄(y)`, the twisted convolution on the torus. -/
theorem IsTorusQuantized.torusFold_tconv [DecidableEq ι] (hq : IsTorusQuantized N θ)
    (hk : Summable fun v ↦ ‖k v‖) (hl : Summable fun v ↦ ‖l v‖) (u : ι → ZMod N) :
    torusFold N (tconv (phase θ) k l) u =
      ∑ y, torusPhase N θ (u - y) y • (torusFold N k (u - y) * torusFold N l y) := by
  obtain ⟨F, hF⟩ : ∃ F : (ι → ℤ) × (ι → ℤ) → Matrix n n ℂ,
      F = fun q ↦ phase θ q.1 q.2 • (k q.1 * l q.2) := ⟨_, rfl⟩
  have hFn (q : (ι → ℤ) × (ι → ℤ)) : ‖F q‖ ≤ ‖k q.1‖ * ‖l q.2‖ := by
    rw [hF, norm_smul, norm_phase, one_mul]
    exact norm_mul_le _ _
  have hkl : Summable fun q : (ι → ℤ) × (ι → ℤ) ↦ ‖k q.1‖ * ‖l q.2‖ :=
    summable_mul_of_summable_norm (f := fun v ↦ ‖k v‖) (g := fun w ↦ ‖l w‖)
      (by simpa using hk) (by simpa using hl)
  have hFs : Summable fun q ↦ ‖F q‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hFn hkl
  -- the fold as a sum over pairs
  obtain ⟨G, hG⟩ : ∃ G : (ι → ℤ) × (ι → ℤ) → Matrix n n ℂ,
      G = fun q ↦ if toTorus N (q.1 + q.2) = u then F q else 0 := ⟨_, rfl⟩
  have hGs : Summable G :=
    Summable.of_norm_bounded hFs fun q ↦ by rw [hG]; dsimp only; split_ifs <;> simp
  have hGe : Summable fun c ↦ G (antidiagEquiv (ι → ℤ) c) :=
    (antidiagEquiv _).summable_iff.2 hGs
  have hA : torusFold N (tconv (phase θ) k l) u = ∑' q, G q := by
    rw [← (antidiagEquiv (ι → ℤ)).tsum_eq, hGe.tsum_prod]
    unfold torusFold
    refine tsum_congr fun u' ↦ ?_
    have e (b : ι → ℤ) : G (antidiagEquiv (ι → ℤ) (u', b)) =
        if toTorus N u' = u then phase θ b (u' - b) • (k b * l (u' - b)) else 0 := by
      rw [hG, hF]
      simp only [antidiagEquiv, Equiv.coe_fn_mk, add_sub_cancel]
    simp only [e]
    split_ifs
    · rfl
    · simp
  -- splitting by the class of the second variable
  obtain ⟨H, hH⟩ : ∃ H : (ι → ZMod N) → (ι → ℤ) × (ι → ℤ) → Matrix n n ℂ, H = fun y q ↦
      if toTorus N q.2 = y then (if toTorus N q.1 = u - y then F q else 0) else 0 :=
    ⟨_, rfl⟩
  have hHs (y : ι → ZMod N) : Summable (H y) :=
    Summable.of_norm_bounded hFs fun q ↦ by rw [hH]; dsimp only; split_ifs <;> simp
  have hGH (q : (ι → ℤ) × (ι → ℤ)) : G q = ∑ y, H y q := by
    rw [hG, hH]
    dsimp only
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true, toTorus_add]
    exact if_congr eq_sub_iff_add_eq.symm rfl rfl
  -- each class
  have hY (y : ι → ZMod N) : ∑' q, H y q =
      torusPhase N θ (u - y) y • (torusFold N k (u - y) * torusFold N l y) := by
    have hpt (q : (ι → ℤ) × (ι → ℤ)) : H y q = torusPhase N θ (u - y) y •
        ((if toTorus N q.1 = u - y then k q.1 else 0) *
          (if toTorus N q.2 = y then l q.2 else 0)) := by
      rw [hH]
      dsimp only
      by_cases h2 : toTorus N q.2 = y
      · by_cases h1 : toTorus N q.1 = u - y
        · rw [ite_eq_left h2, ite_eq_left h1, ite_eq_left h1, ite_eq_left h2, hF]
          dsimp only
          rw [← hq.torusPhase_toTorus, h1, h2]
        · rw [ite_eq_left h2, ite_eq_right h1, ite_eq_right h1, zero_mul, smul_zero]
      · rw [ite_eq_right h2, ite_eq_right h2, mul_zero, smul_zero]
    rw [tsum_congr hpt, tsum_const_smul'',
      ← tsum_mul_tsum_of_summable_norm (f := fun v ↦ if toTorus N v = u - y then k v else 0)
        (g := fun w ↦ if toTorus N w = y then l w else 0)
        (summable_norm_ite_of_summable_norm hk _) (summable_norm_ite_of_summable_norm hl _)]
    rfl
  rw [hA, tsum_congr hGH, Summable.tsum_finsetSum fun y _ ↦ hHs y]
  exact Finset.sum_congr rfl fun y _ ↦ hY y

end Fold

/-! ### The magnetic periodization -/

section Periodize

variable {ι : Type*} [Fintype ι] {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  {k l : (ι → ℤ) → Matrix n n ℂ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

/-- **The magnetic periodization** of a summable kernel to the torus `(ℤ/N)^ι`, in the gauge of
the twisted convolution: the matrix `T_N(k)((x, i), (y, j)) = (e^{iθ(x - y, y)} k̄(x - y))_{ij}`,
`k̄` the fold of `k` onto the torus (`torusFold`). -/
noncomputable def magneticPeriodize (N : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (k : (ι → ℤ) → Matrix n n ℂ) : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n) ℂ :=
  Matrix.of fun xi yj ↦
    (torusPhase N θ (xi.1 - yj.1) yj.1 • torusFold N k (xi.1 - yj.1)) xi.2 yj.2

omit [Fintype n] [DecidableEq n] in
theorem magneticPeriodize_apply (x y : ι → ZMod N) (i j : n) :
    magneticPeriodize N θ k (x, i) (y, j) =
      torusPhase N θ (x - y) y * torusFold N k (x - y) i j :=
  rfl

theorem magneticPeriodize_add (hk : Summable fun v ↦ ‖k v‖) (hl : Summable fun v ↦ ‖l v‖) :
    magneticPeriodize N θ (k + l) = magneticPeriodize N θ k + magneticPeriodize N θ l := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [magneticPeriodize_apply, Matrix.add_apply, torusFold_add hk hl, mul_add]

omit [Fintype n] [DecidableEq n] in
theorem magneticPeriodize_smul (c : ℂ) (k : (ι → ℤ) → Matrix n n ℂ) :
    magneticPeriodize N θ (c • k) = c • magneticPeriodize N θ k := by
  ext ⟨x, i⟩ ⟨y, j⟩
  simp only [magneticPeriodize_apply, Matrix.smul_apply, torusFold_smul, smul_eq_mul]
  ring

omit [Fintype n] [DecidableEq n] in
theorem magneticPeriodize_zero : magneticPeriodize N θ (0 : (ι → ℤ) → Matrix n n ℂ) = 0 := by
  have h := magneticPeriodize_smul (N := N) (θ := θ) (0 : ℂ) (0 : (ι → ℤ) → Matrix n n ℂ)
  simpa using h

variable [NeZero N]

omit [Fintype n] in
theorem magneticPeriodize_single_zero_one :
    magneticPeriodize N θ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix n n ℂ)) = 1 := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [magneticPeriodize_apply, torusFold_single_zero_one, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [torusPhase_zero_left, Matrix.one_apply]
  · have h : x - y ≠ 0 := sub_ne_zero.2 hxy
    simp [h, hxy]

/-- **The magnetic periodization is multiplicative** under flux quantization:
`T_N(k ⋆_θ l) = T_N(k) T_N(l)`. -/
theorem IsTorusQuantized.magneticPeriodize_tconv [DecidableEq ι] (hq : IsTorusQuantized N θ)
    (hk : Summable fun v ↦ ‖k v‖) (hl : Summable fun v ↦ ‖l v‖) :
    magneticPeriodize N θ (tconv (phase θ) k l) =
      magneticPeriodize N θ k * magneticPeriodize N θ l := by
  ext ⟨x, i⟩ ⟨z, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, magneticPeriodize_apply,
    hq.torusFold_tconv hk hl, Matrix.sum_apply, Finset.mul_sum,
    ← (Equiv.subRight z).sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_sub_sub_cancel_right, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum, magneticPeriodize_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  linear_combination (torusFold N k (x - y) i m * torusFold N l (y - z) m j) *
    hq.torusPhase_cocycle x y z

end Periodize

/-! ### The periodization as a ring homomorphism -/

section TorusHom

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} [NeZero N] {n : Type*} [Fintype n]
  [DecidableEq n] {ω : SubmulWeight (ι → ℤ)} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

omit [Fintype ι] [DecidableEq ι] [NeZero N] in
theorem TwistedL1.summable_norm_kernel (x : TwistedL1 ω θ n) :
    Summable fun v ↦ ‖x.kernel v‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun v ↦ le_mul_of_one_le_left (norm_nonneg _) (ω.one_le v)) x.wSummable.summable

/-- **The magnetic periodization as a ring homomorphism** from the weighted twisted algebra of
phase `θ` to the matrices on the torus `(ℤ/N)^ι`, under flux quantization. -/
noncomputable def TwistedL1.torusHom (hq : IsTorusQuantized N θ) :
    TwistedL1 ω θ n →+* Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n) ℂ where
  toFun x := magneticPeriodize N θ x.kernel
  map_one' := by
    rw [TwistedL1.kernel_one]
    exact magneticPeriodize_single_zero_one
  map_mul' x y := by
    rw [TwistedL1.kernel_mul]
    exact hq.magneticPeriodize_tconv x.summable_norm_kernel y.summable_norm_kernel
  map_zero' := by
    rw [TwistedL1.kernel_zero]
    exact magneticPeriodize_zero
  map_add' x y := by
    rw [TwistedL1.kernel_add]
    exact magneticPeriodize_add x.summable_norm_kernel y.summable_norm_kernel

theorem TwistedL1.torusHom_apply (hq : IsTorusQuantized N θ) (x : TwistedL1 ω θ n) :
    TwistedL1.torusHom hq x = magneticPeriodize N θ x.kernel :=
  rfl

theorem TwistedL1.torusHom_ofKernel (hq : IsTorusQuantized N θ) {k : (ι → ℤ) → Matrix n n ℂ}
    (hk : WSummable ω k) :
    TwistedL1.torusHom hq (TwistedL1.ofKernel k : TwistedL1 ω θ n) = magneticPeriodize N θ k := by
  rw [TwistedL1.torusHom_apply, TwistedL1.kernel_ofKernel hk]

/-- **Units periodize to invertible matrices**, and the periodization of the inverse is the
inverse of the periodization. -/
theorem TwistedL1.torusHom_ringInverse (hq : IsTorusQuantized N θ) {x : TwistedL1 ω θ n}
    (hx : IsUnit x) :
    IsUnit (TwistedL1.torusHom hq x) ∧
      TwistedL1.torusHom hq (Ring.inverse x) = Ring.inverse (TwistedL1.torusHom hq x) := by
  have hfx : IsUnit (TwistedL1.torusHom hq x) := hx.map _
  refine ⟨hfx, ?_⟩
  have h1 : TwistedL1.torusHom hq (Ring.inverse x) * TwistedL1.torusHom hq x = 1 := by
    rw [← map_mul, Ring.inverse_mul_cancel x hx, map_one]
  calc TwistedL1.torusHom hq (Ring.inverse x)
      = TwistedL1.torusHom hq (Ring.inverse x) *
          (TwistedL1.torusHom hq x * Ring.inverse (TwistedL1.torusHom hq x)) := by
        rw [Ring.mul_inverse_cancel _ hfx, mul_one]
    _ = Ring.inverse (TwistedL1.torusHom hq x) := by rw [← mul_assoc, h1, one_mul]

end TorusHom

/-! ### The trace per site -/

section Trace

variable {ι : Type*} [Fintype ι] {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {k : (ι → ℤ) → Matrix n n ℂ}

omit [DecidableEq n] in
/-- **The trace of the magnetic periodization**: `tr T_N(k) = N^d tr k̄(0)`. -/
theorem trace_magneticPeriodize [DecidableEq ι] [NeZero N] (k : (ι → ℤ) → Matrix n n ℂ) :
    (magneticPeriodize N θ k).trace = (N : ℂ) ^ Fintype.card ι * (torusFold N k 0).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, magneticPeriodize_apply, sub_self,
    torusPhase_zero_left, one_mul]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  rfl

/-- **The wrapping term**: `k̄(0) - k(0) = ∑_{v ≡ 0 mod N, v ≠ 0} k(v)`. -/
theorem torusFold_zero_sub_eq (hk : Summable fun v ↦ ‖k v‖) :
    torusFold N k 0 - k 0 = ∑' v, if v = 0 then 0 else (if toTorus N v = 0 then k v else 0) := by
  have hs := summable_ite_of_summable_norm hk (fun v ↦ toTorus N v = 0)
  rw [torusFold, hs.tsum_eq_add_tsum_ite 0, ite_eq_left toTorus_zero, add_sub_cancel_left]

/-- The wrapping term is bounded by the norms of the kernel on the nonzero points of `N ℤ^ι`. -/
theorem norm_torusFold_zero_sub_le_tsum (hk : Summable fun v ↦ ‖k v‖) :
    ‖torusFold N k 0 - k 0‖ ≤
      ∑' v, if v = 0 then 0 else (if toTorus N v = 0 then ‖k v‖ else 0) := by
  have hb (v : ι → ℤ) : ‖if v = 0 then (0 : Matrix n n ℂ) else
      (if toTorus N v = 0 then k v else 0)‖ =
      if v = 0 then 0 else (if toTorus N v = 0 then ‖k v‖ else 0) := by
    split_ifs <;> simp
  have hs : Summable fun v : ι → ℤ ↦
      if v = 0 then (0 : ℝ) else (if toTorus N v = 0 then ‖k v‖ else 0) :=
    Summable.of_nonneg_of_le (fun v ↦ by split_ifs <;> simp)
      (fun v ↦ by split_ifs <;> simp) hk
  rw [torusFold_zero_sub_eq hk]
  exact (norm_tsum_le_tsum_norm (hs.congr fun v ↦ (hb v).symm)).trans
    (le_of_eq (tsum_congr hb))

theorem le_sum_abs_of_toTorus_eq_zero {v : ι → ℤ} (hv : v ≠ 0) (h : toTorus N v = 0) :
    (N : ℝ) ≤ ∑ a, |(v a : ℝ)| := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hv
  have hd : (N : ℤ) ∣ v a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h a)
  have hle : (N : ℤ) ≤ |v a| := Int.le_of_dvd (abs_pos.2 ha) ((dvd_abs _ _).2 hd)
  have hle' : (N : ℝ) ≤ |(v a : ℝ)| := by exact_mod_cast hle
  exact hle'.trans (Finset.single_le_sum (f := fun b ↦ |(v b : ℝ)|)
    (fun b _ ↦ abs_nonneg _) (Finset.mem_univ a))

/-- **The wrapping term is exponentially small**:
`‖k̄(0) - k(0)‖ ≤ e^{-εN} ∑_v e^{ε|v|₁} ‖k(v)‖`. -/
theorem norm_torusFold_zero_sub_le {ε : ℝ≥0} (hk : WSummable (SubmulWeight.expL1 ε) k) :
    ‖torusFold N k 0 - k 0‖ ≤ Real.exp (-(ε * N)) * momentNorm ε 0 k := by
  have hks : Summable fun v ↦ ‖k v‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun v ↦ le_mul_of_one_le_left (norm_nonneg _) ((SubmulWeight.expL1 ε).one_le v))
      hk.summable
  have hb (v : ι → ℤ) : ‖if v = 0 then (0 : Matrix n n ℂ) else
      (if toTorus N v = 0 then k v else 0)‖ ≤
      Real.exp (-(ε * N)) * (SubmulWeight.expL1 ε v * ‖k v‖) := by
    have h0 : 0 ≤ Real.exp (-(ε * N)) * (SubmulWeight.expL1 ε v * ‖k v‖) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg ((SubmulWeight.expL1 ε).nonneg v)
        (norm_nonneg _))
    by_cases hv : v = 0
    · rw [ite_eq_left hv, norm_zero]
      exact h0
    by_cases ht : toTorus N v = 0
    · rw [ite_eq_right hv, ite_eq_left ht, SubmulWeight.expL1_apply, ← mul_assoc, ← Real.exp_add]
      refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
      have := le_sum_abs_of_toTorus_eq_zero hv ht
      have hε := ε.coe_nonneg
      nlinarith
    · rw [ite_eq_right hv, ite_eq_right ht, norm_zero]
      exact h0
  have hsb : Summable fun v ↦ Real.exp (-(ε * N)) * (SubmulWeight.expL1 ε v * ‖k v‖) :=
    hk.summable.mul_left _
  rw [torusFold_zero_sub_eq hks, momentNorm_zero_eq, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hsb)).trans
    (Summable.tsum_le_tsum hb (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hsb) hsb)

/-- **The trace per site**: `N^{-d} tr T_N(k) = tr k(0) + tr (k̄(0) - k(0))`, the wrapping term
bounded by `|n| e^{-εN} ∑_v e^{ε|v|₁} ‖k(v)‖`. -/
theorem trace_magneticPeriodize_eq_add [DecidableEq ι] [NeZero N] {ε : ℝ≥0}
    (hk : WSummable (SubmulWeight.expL1 ε) k) :
    (magneticPeriodize N θ k).trace =
      (N : ℂ) ^ Fintype.card ι * ((k 0).trace + (torusFold N k 0 - k 0).trace) ∧
    ‖(torusFold N k 0 - k 0).trace‖ ≤
      Fintype.card n * (Real.exp (-(ε * N)) * momentNorm ε 0 k) := by
  refine ⟨by rw [trace_magneticPeriodize, Matrix.trace_sub, add_sub_cancel], ?_⟩
  exact (norm_trace_le _).trans (mul_le_mul_of_nonneg_left (norm_torusFold_zero_sub_le hk)
    (Nat.cast_nonneg _))

end Trace

/-! ### Jacobi's formula along a segment of matrices -/

section JacobiMatrix

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- **Jacobi's formula integrated along a segment**: if `M_t = (1 - t) M₀ + t M₁` is invertible
for `t ∈ [0, 1]`, then `det M₁ = det M₀ · exp ∫₀¹ tr (M_t⁻¹ (M₁ - M₀)) dt`. No branch of the
logarithm is involved. -/
theorem _root_.Matrix.det_eq_det_mul_exp_integral_trace {M₀ M₁ : Matrix m m ℂ}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (((1 - t : ℝ) : ℂ) • M₀ + ((t : ℝ) : ℂ) • M₁)) :
    M₁.det = M₀.det * Complex.exp (∫ t in (0 : ℝ)..1,
      (Ring.inverse (((1 - t : ℝ) : ℂ) • M₀ + ((t : ℝ) : ℂ) • M₁) * (M₁ - M₀)).trace) := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ → Matrix m m ℂ,
      T = fun t ↦ ((1 - t : ℝ) : ℂ) • M₀ + ((t : ℝ) : ℂ) • M₁ := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t ↦ (Ring.inverse (T t) * (M₁ - M₀)).trace :=
    ⟨_, rfl⟩
  have hTc : Continuous T := by
    rw [hT]
    fun_prop
  have hUo : IsOpen {t : ℝ | IsUnit (T t)} := Units.isOpen.preimage hTc
  have hIU : Set.Icc (0 : ℝ) 1 ⊆ {t : ℝ | IsUnit (T t)} := fun t ht ↦ by
    change IsUnit (T t)
    rw [hT]
    exact hu t ht
  have hgc : ContinuousOn g {t : ℝ | IsUnit (T t)} := by
    intro t ht
    obtain ⟨w, hw⟩ := ht
    have hinv : ContinuousAt Ring.inverse (T t) := by
      rw [← hw]
      exact NormedRing.inverse_continuousAt w
    rw [hg]
    exact ((continuous_id.mul continuous_const).matrix_trace.continuousAt.comp
      (hinv.comp hTc.continuousAt)).continuousWithinAt
  have hsub (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Set.uIcc 0 t ⊆ {t : ℝ | IsUnit (T t)} := by
    rw [Set.uIcc_of_le ht.1]
    exact (Set.Icc_subset_Icc le_rfl ht.2).trans hIU
  have hH (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ ∫ x in (0 : ℝ)..u, g x) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hgc.mono (hsub t ht)).intervalIntegrable)
      (hgc.stronglyMeasurableAtFilter hUo t (hIU ht))
      (hgc.continuousAt (hUo.mem_nhds (hIU ht)))
  have hdet (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ (T u).det) ((T t).det * g t) t := by
    have hTz : HasDerivAt (fun z : ℂ ↦ (1 - z) • M₀ + z • M₁) (M₁ - M₀) (t : ℂ) := by
      have h1 : HasDerivAt (fun z : ℂ ↦ (1 - z) • M₀) (-M₀) (t : ℂ) := by
        simpa using ((hasDerivAt_id (t : ℂ)).const_sub 1).smul_const M₀
      have h2 : HasDerivAt (fun z : ℂ ↦ z • M₁) M₁ (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).smul_const M₁
      have h := h1.add h2
      rwa [neg_add_eq_sub] at h
    have hTt : (1 - (t : ℂ)) • M₀ + (t : ℂ) • M₁ = T t := by
      rw [hT]
      push_cast
      rfl
    have hunit : IsUnit ((1 - (t : ℂ)) • M₀ + (t : ℂ) • M₁).det := by
      rw [hTt, ← Matrix.isUnit_iff_isUnit_det]
      exact hIU ht
    have h := (hTz.matrix_det_of_isUnit hunit).comp_ofReal
    rw [hTt, Matrix.nonsing_inv_eq_ringInverse] at h
    convert h using 1
    · funext u
      rw [hT]
      push_cast
      rfl
    · rw [hg]
  have hG (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u ↦ (T u).det * Complex.exp (-∫ x in (0 : ℝ)..u, g x)) 0 t := by
    rw [Set.uIcc_of_le zero_le_one] at ht
    have h := (hdet t ht).mul ((hH t ht).neg.cexp)
    convert h using 1
    ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hG intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_same, neg_zero,
    Complex.exp_zero, mul_one] at hint
  have hT0 : T 0 = M₀ := by rw [hT]; simp
  have hT1 : T 1 = M₁ := by rw [hT]; simp
  rw [hT0, hT1] at hint
  have e : M₁.det = M₁.det * Complex.exp (-∫ x in (0 : ℝ)..1, g x) *
      Complex.exp (∫ x in (0 : ℝ)..1, g x) := by
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [e, ← sub_eq_zero.1 hint.symm, hg, hT]

end JacobiMatrix

/-! ### Jacobi's formula on the torus -/

section TorusJacobi

variable {ι : Type*} [Fintype ι] {N : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
  {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {ω : SubmulWeight (ι → ℤ)}

theorem torusFold_sub {k l : (ι → ℤ) → Matrix n n ℂ} (hk : Summable fun v ↦ ‖k v‖)
    (hl : Summable fun v ↦ ‖l v‖) (u : ι → ZMod N) :
    torusFold N (k - l) u = torusFold N k u - torusFold N l u := by
  unfold torusFold
  rw [← (summable_ite_of_summable_norm hk _).tsum_sub (summable_ite_of_summable_norm hl _)]
  refine tsum_congr fun v ↦ ?_
  split_ifs <;> simp

theorem TwistedL1.norm_torusFold_le (x : TwistedL1 ω θ n) (u : ι → ZMod N) :
    ‖torusFold N x.kernel u‖ ≤ ‖x‖ := by
  refine (MagneticKernel.norm_torusFold_le x.summable_norm_kernel u).trans ?_
  rw [TwistedL1.norm_def]
  exact Summable.tsum_le_tsum (fun v ↦ le_mul_of_one_le_left (norm_nonneg _) (ω.one_le v))
    x.summable_norm_kernel x.wSummable.summable

theorem TwistedL1.continuous_torusFold_apply (u : ι → ZMod N) :
    Continuous fun x : TwistedL1 ω θ n ↦ torusFold N x.kernel u :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      ← torusFold_sub x.summable_norm_kernel y.summable_norm_kernel, ← TwistedL1.kernel_sub]
    exact (x - y).norm_torusFold_le u).continuous

omit [Fintype ι] in
theorem TwistedL1.continuousOn_segment_inverse_mul {x₀ x₁ z : TwistedL1 ω θ n}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁)) :
    ContinuousOn (fun t : ℝ ↦ Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) * z)
      (Set.Icc 0 1) := by
  intro t ht
  obtain ⟨w, hw⟩ := hu t ht
  have hg : ContinuousAt Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) := by
    rw [← hw]
    exact NormedRing.inverse_continuousAt w
  have hlin : Continuous fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁ := by
    fun_prop
  exact ((continuous_mul_const z).continuousAt.comp
    (hg.comp_of_eq hlin.continuousAt rfl)).continuousWithinAt

variable [DecidableEq ι] [NeZero N]

theorem TwistedL1.torusHom_smul (hq : IsTorusQuantized N θ) (c : ℂ) (x : TwistedL1 ω θ n) :
    TwistedL1.torusHom hq (c • x) = c • TwistedL1.torusHom hq x := by
  rw [TwistedL1.torusHom_apply, TwistedL1.torusHom_apply, TwistedL1.kernel_smul,
    magneticPeriodize_smul]

/-- **Jacobi's formula on the torus**: for a segment `x_t = (1 - t) x₀ + t x₁` of units of the
weighted twisted algebra with `‖x_t⁻¹ (x₁ - x₀)‖ ≤ Y`, under flux quantization,
`det T_N(x₁) = det T_N(x₀) · exp (N^d (∫₀¹ tr (x_t⁻¹ (x₁ - x₀))(0) dt + W))`, with the wrapping
term `|W| ≤ |n| e^{-εN} Y`. -/
theorem TwistedL1.det_torusHom_eq {ε : ℝ≥0} (hq : IsTorusQuantized N θ)
    {x₀ x₁ : TwistedL1 (SubmulWeight.expL1 ε) θ n}
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁))
    {Y : ℝ} (hY : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) * (x₁ - x₀)‖ ≤ Y) :
    ∃ W : ℂ, ‖W‖ ≤ Fintype.card n * (Real.exp (-(ε * N)) * Y) ∧
      (TwistedL1.torusHom hq x₁).det = (TwistedL1.torusHom hq x₀).det *
        Complex.exp ((N : ℂ) ^ Fintype.card ι * ((∫ t in (0 : ℝ)..1,
          ((Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) * (x₁ - x₀)).kernel
            0).trace) + W)) := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ → TwistedL1 (SubmulWeight.expL1 ε) θ n,
      y = fun t ↦ Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) * (x₁ - x₀) :=
    ⟨_, rfl⟩
  have hyc : ContinuousOn y (Set.Icc 0 1) := by
    rw [hy]
    exact TwistedL1.continuousOn_segment_inverse_mul hu
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℂ,
      w = fun t ↦ (torusFold N (y t).kernel 0 - (y t).kernel 0).trace := ⟨_, rfl⟩
  have hfc : ContinuousOn (fun t ↦ ((y t).kernel 0).trace) (Set.Icc 0 1) :=
    (TwistedL1.continuous_kernel_apply 0).matrix_trace.comp_continuousOn hyc
  have hwc : ContinuousOn w (Set.Icc 0 1) := by
    rw [hw]
    exact ((TwistedL1.continuous_torusFold_apply 0).sub
      (TwistedL1.continuous_kernel_apply 0)).matrix_trace.comp_continuousOn hyc
  have hU : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hfi : IntervalIntegrable (fun t ↦ ((y t).kernel 0).trace) volume 0 1 :=
    (hU ▸ hfc).intervalIntegrable
  have hwi : IntervalIntegrable w volume 0 1 := (hU ▸ hwc).intervalIntegrable
  refine ⟨∫ t in (0 : ℝ)..1, w t, ?_, ?_⟩
  · have hb : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖w t‖ ≤ Fintype.card n * (Real.exp (-(ε * N)) * Y) := by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      have h := (trace_magneticPeriodize_eq_add (N := N) (θ := θ) (y t).wSummable).2
      have h2 : momentNorm ε 0 (y t).kernel = ‖y t‖ := by
        rw [momentNorm_zero_eq, TwistedL1.norm_def]
      rw [h2] at h
      have hYt : ‖y t‖ ≤ Y := by
        rw [hy]
        exact hY t ht'
      rw [hw]
      exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYt
        (Real.exp_pos _).le) (Nat.cast_nonneg _))
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
    simp
  · have hMU (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        IsUnit (((1 - t : ℝ) : ℂ) • TwistedL1.torusHom hq x₀ +
          ((t : ℝ) : ℂ) • TwistedL1.torusHom hq x₁) := by
      rw [← TwistedL1.torusHom_smul, ← TwistedL1.torusHom_smul, ← map_add]
      exact (TwistedL1.torusHom_ringInverse hq (hu t ht)).1
    rw [Matrix.det_eq_det_mul_exp_integral_trace hMU]
    congr 2
    have hpt : Set.EqOn (fun t : ℝ ↦ (Ring.inverse (((1 - t : ℝ) : ℂ) • TwistedL1.torusHom hq x₀ +
          ((t : ℝ) : ℂ) • TwistedL1.torusHom hq x₁) *
          (TwistedL1.torusHom hq x₁ - TwistedL1.torusHom hq x₀)).trace)
        (fun t ↦ (N : ℂ) ^ Fintype.card ι * (((y t).kernel 0).trace + w t)) (Set.uIcc 0 1) := by
      intro t ht
      rw [hU] at ht
      have hyt : Ring.inverse (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) * (x₁ - x₀) = y t := by
        rw [hy]
      simp only
      rw [← TwistedL1.torusHom_smul, ← TwistedL1.torusHom_smul, ← map_add,
        ← (TwistedL1.torusHom_ringInverse hq (hu t ht)).2, ← map_sub, ← map_mul, hyt,
        TwistedL1.torusHom_apply,
        (trace_magneticPeriodize_eq_add (ε := ε) (y t).wSummable).1, hw]
    rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add hfi hwi, hy]

end TorusJacobi

/-! ### The per-site torus determinant and the Jacobi integral -/

section Assembly

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : Type*} [Fintype n] [DecidableEq n]
  {ε : ℝ≥0}

/-- **The per-site log-determinant difference on the magnetic torus is the Jacobi integral**:
for two families with jets as in `HasTwistedJet.exists_jacobi_expansion`, for `|s| ≤ s₀` and
every `N` for which the phase `s Θ` is quantized (`IsTorusQuantized`,
`isTorusQuantized_smul_intPhase_iff`),
`det T_N(h₁(s)) = det T_N(h₀(s)) · exp (N^d (Λ(s) + W_N(s)))` with `det T_N(h₀(s)) ≠ 0`,
`|W_N(s)| ≤ K e^{-ε' N}`, where
`Λ(s)` is the Jacobi integral, and
`Λ(s) = ∑_{j ≤ 2} s^j ∫₀¹ Tr_□ (starInv Θ (J_t) ⋆ (J₁ - J₀))_j dt + O(|s|³)` with the regulator
transgression as coefficient of `s²`. -/
theorem HasTwistedJet.exists_torus_det_expansion (Θ : ι → ι → ℝ) (hε : 0 < ε)
    {h₀ h₁ : ℝ → (ι → ℤ) → Matrix n n ℂ} {J₀ J₁ : TJet ι n} {B₀ B₁ : ℝ}
    (hh₀ : HasTwistedJet ε h₀ J₀ B₀) (hh₁ : HasTwistedJet ε h₁ J₁ B₁)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ κ, IsUnit (symbT (TJet.segment J₀ J₁ t).k₀ κ)) :
    ∃ ε' : ℝ≥0, 0 < ε' ∧ ε' ≤ ε ∧ ∃ s₀ : ℝ, 0 < s₀ ∧ ∃ C : ℝ, ∀ s : ℝ, |s| ≤ s₀ →
      ‖(∫ t in (0 : ℝ)..1, ((Ring.inverse
          (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
            TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) *
          TwistedL1.ofKernel (h₁ s - h₀ s)).kernel 0).trace) -
        ((∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
            (J₁.symb - J₀.symb)).c₀) +
          (s : ℂ) * (∫ t in (0 : ℝ)..1, MagneticSymbol.traceCell (MagneticSymbol.star Θ
            (MagneticSymbol.starInv Θ (MagneticSymbol.Jet.segment J₀.symb J₁.symb t))
            (J₁.symb - J₀.symb)).c₁) +
          (s : ℂ) ^ 2 * MagneticSymbol.regulatorTransgression Θ 0 J₀.symb J₁.symb)‖ ≤
        C * |s| ^ 3 ∧
      ∃ K, ∀ (N : ℕ) [NeZero N], IsTorusQuantized N (s • intPhase Θ) →
        ∃ W : ℂ, ‖W‖ ≤ K * Real.exp (-(ε' * N)) ∧
          (magneticPeriodize N (s • intPhase Θ) (h₀ s)).det ≠ 0 ∧
          (magneticPeriodize N (s • intPhase Θ) (h₁ s)).det =
            (magneticPeriodize N (s • intPhase Θ) (h₀ s)).det *
              Complex.exp ((N : ℂ) ^ Fintype.card ι * ((∫ t in (0 : ℝ)..1, ((Ring.inverse
                (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
                  TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) *
                TwistedL1.ofKernel (h₁ s - h₀ s)).kernel 0).trace) + W)) := by
  obtain ⟨ε', hε'0, hε'ε, s₀, hs₀, C, H⟩ := HasTwistedJet.exists_jacobi_expansion Θ hε hh₀ hh₁ hu
  refine ⟨ε', hε'0, hε'ε, min s₀ 1, lt_min hs₀ one_pos, C, fun s hs ↦ ?_⟩
  have hs₀' : |s| ≤ s₀ := hs.trans (min_le_left _ _)
  have hs1 : |s| ≤ 1 := hs.trans (min_le_right _ _)
  obtain ⟨hunit, hexp⟩ := H s hs₀'
  refine ⟨hexp, ?_⟩
  have hw₀ := (hh₀.mono hε'ε).wSummable s hs1
  have hw₁ := (hh₁.mono hε'ε).wSummable s hs1
  obtain ⟨x₀, hx₀⟩ : ∃ x : TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n,
      x = TwistedL1.ofKernel (h₀ s) := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁⟩ : ∃ x : TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n,
      x = TwistedL1.ofKernel (h₁ s) := ⟨_, rfl⟩
  have hx (t : ℝ) : (TwistedL1.ofKernel (((1 - t : ℝ) : ℂ) • h₀ s + ((t : ℝ) : ℂ) • h₁ s) :
      TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) =
      ((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁ := by
    rw [TwistedL1.ofKernel_add (hw₀.smul _) (hw₁.smul _), TwistedL1.ofKernel_smul _ hw₀,
      TwistedL1.ofKernel_smul _ hw₁, hx₀, hx₁]
  have hD : (TwistedL1.ofKernel (h₁ s - h₀ s) :
      TwistedL1 (SubmulWeight.expL1 ε') (s • intPhase Θ) n) = x₁ - x₀ := by
    rw [TwistedL1.ofKernel_sub hw₁ hw₀, hx₀, hx₁]
  have hu' : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsUnit (((1 - t : ℝ) : ℂ) • x₀ + ((t : ℝ) : ℂ) • x₁) :=
    fun t ht ↦ hx t ▸ hunit t ht
  obtain ⟨Y, hY⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (TwistedL1.continuousOn_segment_inverse_mul (z := x₁ - x₀) hu')
  refine ⟨Fintype.card n * Y, fun N _ hq ↦ ?_⟩
  obtain ⟨W, hWb, hdet⟩ := TwistedL1.det_torusHom_eq hq hu' hY
  refine ⟨W, hWb.trans (le_of_eq (by ring)), ?_, ?_⟩
  · have hu₀ : IsUnit x₀ := by simpa using hu' 0 ⟨le_rfl, zero_le_one⟩
    have h := (TwistedL1.torusHom_ringInverse hq hu₀).1
    rw [hx₀, TwistedL1.torusHom_ofKernel hq hw₀, Matrix.isUnit_iff_isUnit_det] at h
    exact h.ne_zero
  simp only [hx, hD]
  rw [← TwistedL1.torusHom_ofKernel hq hw₁, ← TwistedL1.torusHom_ofKernel hq hw₀, ← hx₀, ← hx₁]
  exact hdet

end Assembly

end MagneticKernel
