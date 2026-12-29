/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularity
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCurlFormKernel

/-!
# CMP 102b (164) at the observation scale

T. Bałaban, CMP 102 (1985) 277 (CMP 102b), F.md:117–143: the kernel bound (161) of the flat `H`,
the data bounds (160) and (155), the count (162) and the collar (163) give (164),
`|H B|, |∇ H B|, |∂⋆∂ H B| < ¼ M_Δ max {B₃ ε₁, ½ ε₀}` in the units of the observation layer,
i.e. with the factors `ℓ⁻¹`, `ℓ⁻²`, `ℓ⁻³` of its scale `ℓ` in the units of the fine lattice.

* `le_quarter_mul_max_mul_inv_pow_of_kernel_sum`: the scalar step,
  `le_quarter_mul_max_of_kernel_sum` at the source scales `m_c ℓ⁻¹` measured in the
  observation scale `ℓ`.
-/

@[expose] public section

open Finset Matrix

universe u

namespace LatticeGauge

/-- **(164) at the observation scale** (CMP 102b F.md:117–143, the step from (161) to (164) "in
the units of the observation layer"): let `ℓ > 0` be the scale of the observation point and
`m_c > 0` the scales of the sources. If `ℓᵖ v ≤ ℓ ∑_c e^{-δ₀ D_c} m_c⁻¹ b_c` (the read-out `v`
of (161), carrying `ℓ^{-(p-1)}`), the data bounds (160) and (155) hold as in
`le_quarter_mul_max_of_kernel_sum`, and the count with the gain `ℓ⁻¹` holds,
`∑_c m_c⁻¹ (D_c + 1) e^{-δ₀ D_c / 2} ≤ ℓ⁻¹ S`, then with `B₃ = 4 K₀ S` and (163),
`v ≤ ¼ M_Δ max {B₃ ε₁, ½ ε₀} ℓ⁻ᵖ`. -/
theorem le_quarter_mul_max_mul_inv_pow_of_kernel_sum {σ : Type*} (s : Finset σ)
    (inner : σ → Prop) (D m b : σ → ℝ) (p : ℕ) {v ℓx K₀ δ₀ ρ MΔ ε₀ ε₁ S B₃ : ℝ}
    (hℓx : 0 < ℓx) (hK₀ : 0 ≤ K₀) (hδ₀ : 0 ≤ δ₀) (hMΔ : 0 ≤ MΔ) (hε₀ : 0 ≤ ε₀)
    (hε₁ : 0 ≤ ε₁) (hm : ∀ c ∈ s, 0 < m c) (hD : ∀ c ∈ s, 0 ≤ D c)
    (hv : ℓx ^ p * v ≤ ℓx * ∑ c ∈ s, Real.exp (-(δ₀ * D c)) * (m c)⁻¹ * b c)
    (hin : ∀ c ∈ s, inner c → b c ≤ K₀ * MΔ * (D c + 1) * ε₁)
    (hout : ∀ c ∈ s, ¬ inner c → b c ≤ K₀ * MΔ * (D c + 1) * ε₀ ∧ ρ ≤ D c)
    (hS : ∑ c ∈ s, (m c)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c))) ≤ ℓx⁻¹ * S)
    (hB₃ : B₃ = 4 * K₀ * S) (h163 : B₃ * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2) :
    v ≤ 1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (ℓx ^ p)⁻¹ := by
  have hinv (c : σ) : (m c * ℓx⁻¹)⁻¹ = ℓx * (m c)⁻¹ := by rw [mul_inv, inv_inv, mul_comm]
  have hv' : ℓx ^ p * v ≤ ∑ c ∈ s, Real.exp (-(δ₀ * D c)) * (m c * ℓx⁻¹)⁻¹ * b c := by
    refine hv.trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hinv]
    ring
  have hS' : ∑ c ∈ s, (m c * ℓx⁻¹)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c))) ≤ S := by
    calc ∑ c ∈ s, (m c * ℓx⁻¹)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c)))
        = ℓx * ∑ c ∈ s, (m c)⁻¹ * ((D c + 1) * Real.exp (-(δ₀ / 2 * D c))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [hinv]
          ring
      _ ≤ ℓx * (ℓx⁻¹ * S) := mul_le_mul_of_nonneg_left hS hℓx.le
      _ = S := by rw [← mul_assoc, mul_inv_cancel₀ hℓx.ne', one_mul]
  have key := le_quarter_mul_max_of_kernel_sum s inner D (fun c ↦ m c * ℓx⁻¹) b hK₀ hδ₀ hMΔ
    hε₀ hε₁ (fun c hc ↦ mul_pos (hm c hc) (inv_pos.2 hℓx)) hD hv' hin hout hS' hB₃ h163
  rw [le_mul_inv_iff₀ (pow_pos hℓx p)]
  exact (mul_comm v _).trans_le key

/-- `ℓ^{q+1} (Λ v) ≤ ℓ (Λ R)` from `v ≤ ℓ^{-q} R`, for `ℓ > 0` and `Λ ≥ 0`. -/
theorem pow_succ_mul_mul_le_of_le_inv_pow_mul {ℓx Λ v R : ℝ} (q : ℕ) (hℓx : 0 < ℓx)
    (hΛ : 0 ≤ Λ) (hv : v ≤ (ℓx ^ q)⁻¹ * R) : ℓx ^ (q + 1) * (Λ * v) ≤ ℓx * (Λ * R) := by
  have hq : 0 < ℓx ^ q := pow_pos hℓx q
  have h1 : ℓx ^ q * v ≤ R := by
    have h := mul_le_mul_of_nonneg_left hv hq.le
    rwa [← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul] at h
  calc ℓx ^ (q + 1) * (Λ * v) = ℓx * (Λ * (ℓx ^ q * v)) := by ring
    _ ≤ ℓx * (Λ * R) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hΛ) hℓx.le

/-- A kernel weight `B P e^{-δ D} Q` grows with `B` and decreases with the rate `δ`
(`D, P, Q ≥ 0`). -/
theorem mul_mul_exp_mul_le_of_le {B B' δ δ' D P Q : ℝ} (hB : B ≤ B') (hB' : 0 ≤ B')
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hD : 0 ≤ D) (hδ : δ' ≤ δ) :
    B * P * Real.exp (-(δ * D)) * Q ≤ B' * P * Real.exp (-(δ' * D)) * Q := by
  have h1 : Real.exp (-(δ * D)) ≤ Real.exp (-(δ' * D)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hδ hD))
  have h2 : B * P * Real.exp (-(δ * D)) ≤ B' * P * Real.exp (-(δ' * D)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hB hP) h1 (Real.exp_pos _).le (mul_nonneg hB' hP)
  exact mul_le_mul_of_nonneg_right h2 hQ

section Tower

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The value of `H w` as a kernel sum** (CMP 102b (161), first entry, F.md:123; a REDUCTION to
the kernel bound `hval` of the flat `H` at one colour,
`Multiscale.exists_norm_flatVariationalH_le`):
on a domain sequence, `‖(H w)(x, ν)‖ ≤ ∑_rows E(x, c) m_c⁻¹ B₀ ‖w(c)‖`, `c` the bond of the
levels of the row (`retainedLevelBond`), `m_c = L^{j(c)}`. -/
theorem norm_towerFlatVariationalH_apply_le_sum_of_kernel [FiniteDimensional ℂ A] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι) {B₀ : ℝ}
    (E : (ι → ZMod (towerSize L N K)) →
      Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → ℝ)
    (hval : ∀ x ν c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * E x c *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    (ν : ι) :
    ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
      ∑ j, ∑ b : retainedBonds L N K Ω j, E x (retainedLevelBond hΩ j b) *
        ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ * (B₀ * ‖w j b‖) := by
  rw [towerFlatVariationalH_apply hΩ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦
    (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_))
  rw [norm_smul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have hp : (0 : ℝ) < ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    positivity
  have key : ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι *
      ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩
        (retainedLevelBond hΩ j b, ())‖ ≤
      B₀ * (E x (retainedLevelBond hΩ j b) *
        ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) := by
    calc _ ≤ ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι *
          (B₀ * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            E x (retainedLevelBond hΩ j b) *
            ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_left (hval x ν _) hp.le
      _ = B₀ * (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι *
          (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
            (E x (retainedLevelBond hΩ j b) *
              ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]
  calc _ ≤ B₀ * (E x (retainedLevelBond hΩ j b) *
        ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) * ‖w j b‖ :=
        mul_le_mul_of_nonneg_right key (norm_nonneg _)
    _ = _ := by ring

/-- **The covariant gradient of `H w` as a kernel sum** (CMP 102b (161), the `∇` entry, F.md:123;
a REDUCTION to the kernel bound `hgrad` of the flat `H` at one colour,
`Multiscale.exists_norm_flatVariationalH_le`): at the flat background,
`‖∇_μ (H w)(x, ν)‖ ≤ ℓ(x)⁻¹ ∑_rows E(x, c) m_c⁻¹ B₀ ‖w(c)‖`. -/
theorem norm_covariantGrad_towerFlatVariationalH_le_sum_of_kernel [FiniteDimensional ℂ A]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι) {B₀ : ℝ}
    (E : (ι → ZMod (towerSize L N K)) →
      Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → ℝ)
    (hgrad : ∀ x ν μ c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x + Pi.single μ 1, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ()) -
      Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        E x c * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    (ν μ : ι) :
    ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) μ ⟨x, ν⟩‖ ≤
      (Multiscale.layerScale L K Ω x)⁻¹ * ∑ j, ∑ b : retainedBonds L N K Ω j,
        E x (retainedLevelBond hΩ j b) *
          ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ * (B₀ * ‖w j b‖) := by
  rw [covariantGrad_one, latticeGrad_apply, inv_one, one_smul]
  change ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x + Pi.single μ 1, ν⟩ -
    ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤ _
  rw [towerFlatVariationalH_apply hΩ, towerFlatVariationalH_apply hΩ, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← sub_smul, ← mul_sub]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [norm_smul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have hp : (0 : ℝ) < ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    positivity
  have key : ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι *
      ‖Multiscale.flatVariationalH Unit o L K Ω
          ⟨((x + Pi.single μ 1, ν), ()), Or.inl (Finset.mem_univ _)⟩
          (retainedLevelBond hΩ j b, ()) -
        Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩
          (retainedLevelBond hΩ j b, ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x)⁻¹ * (E x (retainedLevelBond hΩ j b) *
        ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) := by
    calc _ ≤ ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι *
          (B₀ * (Multiscale.layerScale L K Ω x)⁻¹ *
            (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            E x (retainedLevelBond hΩ j b) *
            ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_left (hgrad x ν μ _) hp.le
      _ = B₀ * (Multiscale.layerScale L K Ω x)⁻¹ *
          (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι *
          (((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
            (E x (retainedLevelBond hΩ j b) *
              ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]
  calc _ ≤ B₀ * (Multiscale.layerScale L K Ω x)⁻¹ * (E x (retainedLevelBond hΩ j b) *
        ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹) * ‖w j b‖ :=
        mul_le_mul_of_nonneg_right key (norm_nonneg _)
    _ = _ := by ring

/-- **The curl-curl of `H w` as a kernel sum** (CMP 102b (161), the `∂⋆∂` entry, F.md:123; a
REDUCTION to the kernel bound `hcurl` of `Δ₁ H` at one colour,
`Multiscale.exists_norm_curlForm_flatVariationalH_apply_le`): at the flat background,
`‖∂⋆∂ (H w)(x, ν)‖ ≤ ℓ(x)⁻² ∑_rows E(x, c) m_c⁻¹ B₀ ‖w(c)‖`
(`Multiscale.curlAdjointCurl_one_eq_sum_curlForm_smul`). -/
theorem norm_curlAdjointCurl_towerFlatVariationalH_le_sum_of_kernel [FiniteDimensional ℂ A]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι) {B₀ : ℝ}
    (E : (ι → ZMod (towerSize L N K)) →
      Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → ℝ)
    (hcurl : ∀ x ν c, ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        Multiscale.covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          1)) *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω
            ⟨b, Or.inl (Finset.mem_univ _)⟩ (c, ())) ((x, ν), ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * E x c * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    (ν : ι) :
    ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) 1
        (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) ⟨x, ν⟩‖ ≤
      (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * ∑ j, ∑ b : retainedBonds L N K Ω j,
        E x (retainedLevelBond hΩ j b) *
          ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ * (B₀ * ‖w j b‖) := by
  rw [Multiscale.curlAdjointCurl_one_eq_sum_curlForm_smul]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × Unit)
      (((ι → ZMod (towerSize L N K)) × ι) × Unit) ℂ,
      Δ = ((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        Multiscale.covariantCurlMatrix
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1) := ⟨_, rfl⟩
  rw [← hΔ] at hcurl ⊢
  have hexp : (∑ b : ((ι → ZMod (towerSize L N K)) × ι) × Unit,
      Δ ((x, ν), ()) b • ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨b.1.1, b.1.2⟩) =
      ∑ j, ∑ β : retainedBonds L N K Ω j,
        (((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι *
          (Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
            (retainedLevelBond hΩ j β, ())) ((x, ν), ())) • w j β := by
    simp only [towerFlatVariationalH_apply hΩ o w, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ mul_left_comm _ _ _
  rw [hexp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun β _ ↦ ?_)
  rw [norm_smul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  have hp : (0 : ℝ) < ((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ)) ^ Fintype.card ι := by
    have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    positivity
  have key : ((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ)) ^ Fintype.card ι *
      ‖(Δ *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω ⟨b, Or.inl (mem_univ _)⟩
        (retainedLevelBond hΩ j β, ())) ((x, ν), ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * (E x (retainedLevelBond hΩ j β) *
        ((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ))⁻¹) := by
    calc _ ≤ ((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ)) ^ Fintype.card ι *
          (B₀ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
            (((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            E x (retainedLevelBond hΩ j β) *
            ((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_left (hcurl x ν _) hp.le
      _ = B₀ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
          (((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ)) ^ Fintype.card ι *
          (((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
            (E x (retainedLevelBond hΩ j β) *
              ((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hp.ne', mul_one]
  calc _ ≤ B₀ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ * (E x (retainedLevelBond hΩ j β) *
        ((L : ℝ) ^ ((retainedLevelBond hΩ j β).1.1.1 : ℕ))⁻¹) * ‖w j β‖ :=
        mul_le_mul_of_nonneg_right key (norm_nonneg _)
    _ = _ := by ring

/-- **(164) at an observation site of the tower** (CMP 102b F.md:117–143 at the observation scale
`ℓ(x)`): if a read-out `v` of `H w` at `x` is at most `ℓ(x)^{-q}` times the kernel sum over the
retained rows `∑ e^{-δ₀ D_s} m_s⁻¹ B₀ ‖w(s)‖`, the data obey (160) and (155) with the distances
`D_s` and the collar `ρ`, and the count over the rows has the gain `ℓ(x)⁻¹`, then with
`B₃ = 4 Λ B₀ K₁ S` and (163), `Λ v ≤ ¼ M_Δ max {B₃ ε₁, ½ ε₀} ℓ(x)^{-(q+1)}`. -/
theorem mul_le_quarter_mul_max_inv_layerScale_pow_of_kernel_sum {N K Mc : ℕ} [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    (D : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ) (hD : ∀ s, 0 ≤ D s)
    (inner : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → Prop) (q : ℕ)
    {v Λ B₀ δ₀ K₁ ρ MΔ ε₀ ε₁ S B₃ : ℝ} (hΛ : 0 ≤ Λ) (hB₀ : 0 ≤ B₀) (hδ₀ : 0 ≤ δ₀)
    (hK₁ : 0 ≤ K₁) (hMΔ : 0 ≤ MΔ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hv : v ≤ (Multiscale.layerScale L K Ω x ^ q)⁻¹ * ∑ j, ∑ b : retainedBonds L N K Ω j,
      Real.exp (-(δ₀ * D ⟨j, b⟩)) * ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
        (B₀ * ‖w j b‖))
    (hin : ∀ s, inner s → ‖w s.1 s.2‖ ≤ K₁ * MΔ * (D s + 1) * ε₁)
    (hout : ∀ s, ¬ inner s → ‖w s.1 s.2‖ ≤ K₁ * MΔ * (D s + 1) * ε₀ ∧ ρ ≤ D s)
    (hS : ∑ s, ((L : ℝ) ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ))⁻¹ *
      ((D s + 1) * Real.exp (-(δ₀ / 2 * D s))) ≤ (Multiscale.layerScale L K Ω x)⁻¹ * S)
    (hB₃ : B₃ = 4 * (Λ * B₀ * K₁) * S) (h163 : B₃ * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2) :
    Λ * v ≤ 1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (Multiscale.layerScale L K Ω x ^ (q + 1))⁻¹ := by
  have hℓ : 0 < Multiscale.layerScale L K Ω x := Multiscale.layerScale_pos (NeZero.pos L) x
  have hΛB : 0 ≤ Λ * B₀ := mul_nonneg hΛ hB₀
  have hv' : Multiscale.layerScale L K Ω x ^ (q + 1) * (Λ * v) ≤
      Multiscale.layerScale L K Ω x * ∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(δ₀ * D s)) * ((L : ℝ) ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ))⁻¹ *
          (Λ * (B₀ * ‖w s.1 s.2‖)) := by
    refine (pow_succ_mul_mul_le_of_le_inv_pow_mul q hℓ hΛ hv).trans_eq ?_
    congr 1
    simp only [Finset.mul_sum, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  refine le_quarter_mul_max_mul_inv_pow_of_kernel_sum Finset.univ inner D
    (fun s ↦ (L : ℝ) ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ))
    (fun s ↦ Λ * (B₀ * ‖w s.1 s.2‖)) (q + 1) hℓ (mul_nonneg hΛB hK₁) hδ₀ hMΔ hε₀ hε₁
    (fun s _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun s _ ↦ hD s) hv'
    (fun s _ hs ↦ ?_) (fun s _ hs ↦ ?_) hS hB₃ h163
  · calc Λ * (B₀ * ‖w s.1 s.2‖) = (Λ * B₀) * ‖w s.1 s.2‖ := by ring
      _ ≤ (Λ * B₀) * (K₁ * MΔ * (D s + 1) * ε₁) := mul_le_mul_of_nonneg_left (hin s hs) hΛB
      _ = Λ * B₀ * K₁ * MΔ * (D s + 1) * ε₁ := by ring
  · refine ⟨?_, (hout s hs).2⟩
    calc Λ * (B₀ * ‖w s.1 s.2‖) = (Λ * B₀) * ‖w s.1 s.2‖ := by ring
      _ ≤ (Λ * B₀) * (K₁ * MΔ * (D s + 1) * ε₀) :=
          mul_le_mul_of_nonneg_left (hout s hs).1 hΛB
      _ = Λ * B₀ * K₁ * MΔ * (D s + 1) * ε₀ := by ring

/-- **CMP 102b (164) for the tower `H` from its kernel bounds** (F.md:117–143; a REDUCTION to
the kernel bounds (161) `hval`, `hgrad`, `hcurl` of the flat `H` at one colour, at the rate `δ₀`
in a distance `Dc ≥ 0`, and to the count (162) `hcount` with the gain `ℓ(x)⁻¹`): if the data of
the retained rows obey (160) and (155) as seen from `x`, `B₃ = 4 Λ B₀ K₁ S` and (163) holds,
then `Λ |H w|`, `Λ |∇ H w|`, `Λ |∂⋆∂ H w|` at `x` are at most `¼ M_Δ max {B₃ ε₁, ½ ε₀}` times
`ℓ(x)⁻¹`, `ℓ(x)⁻²`, `ℓ(x)⁻³` (flat background). -/
theorem le_quarter_mul_max_towerFlatVariationalH_of_kernel [FiniteDimensional ℂ A]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι)
    (Dc : (ι → ZMod (towerSize L N K)) →
      Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → ℝ)
    (hDc : ∀ x c, 0 ≤ Dc x c) {B₀ δ₀ S : ℝ} (hB₀ : 0 ≤ B₀) (hδ₀ : 0 ≤ δ₀)
    (hval : ∀ x ν c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Real.exp (-(δ₀ * Dc x c)) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hgrad : ∀ x ν μ c, ‖Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x + Pi.single μ 1, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ()) -
      Multiscale.flatVariationalH Unit o L K Ω
        ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩ (c, ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ₀ * Dc x c)) * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hcurl : ∀ x ν c, ‖((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
        Multiscale.covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          1)) *ᵥ fun b ↦ Multiscale.flatVariationalH Unit o L K Ω
            ⟨b, Or.inl (Finset.mem_univ _)⟩ (c, ())) ((x, ν), ())‖ ≤
      B₀ * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Real.exp (-(δ₀ * Dc x c)) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hcount : ∀ x, ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
      ((Dc x c + 1) * Real.exp (-(δ₀ / 2 * Dc x c))) ≤ (Multiscale.layerScale L K Ω x)⁻¹ * S)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (x : ι → ZMod (towerSize L N K))
    (inner : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → Prop) {Λ K₁ ρ MΔ ε₀ ε₁ B₃ : ℝ}
    (hΛ : 0 ≤ Λ) (hK₁ : 0 ≤ K₁) (hMΔ : 0 ≤ MΔ) (hε₀ : 0 ≤ ε₀) (hε₁ : 0 ≤ ε₁)
    (hin : ∀ s, inner s →
      ‖w s.1 s.2‖ ≤ K₁ * MΔ * (Dc x (retainedLevelBond hΩ s.1 s.2) + 1) * ε₁)
    (hout : ∀ s, ¬ inner s →
      ‖w s.1 s.2‖ ≤ K₁ * MΔ * (Dc x (retainedLevelBond hΩ s.1 s.2) + 1) * ε₀ ∧
        ρ ≤ Dc x (retainedLevelBond hΩ s.1 s.2))
    (hB₃ : B₃ = 4 * (Λ * B₀ * K₁) * S) (h163 : B₃ * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2)
    (ν μ : ι) :
    Λ * ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖ ≤
        1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (Multiscale.layerScale L K Ω x)⁻¹ ∧
      Λ * ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
          (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) μ ⟨x, ν⟩‖ ≤
        1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ ∧
      Λ * ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) 1
          (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)) ⟨x, ν⟩‖ ≤
        1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (Multiscale.layerScale L K Ω x ^ 3)⁻¹ := by
  have hg0 (c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω) :
      0 ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * ((Dc x c + 1) * Real.exp (-(δ₀ / 2 * Dc x c))) :=
    mul_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))
      (mul_nonneg (by linarith [hDc x c]) (Real.exp_pos _).le)
  have hS : ∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ((L : ℝ) ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ))⁻¹ *
        ((Dc x (retainedLevelBond hΩ s.1 s.2) + 1) *
          Real.exp (-(δ₀ / 2 * Dc x (retainedLevelBond hΩ s.1 s.2)))) ≤
      (Multiscale.layerScale L K Ω x)⁻¹ * S :=
    (Fintype.sum_sigma' (fun j b ↦ ((L : ℝ) ^ ((retainedLevelBond hΩ j b).1.1.1 : ℕ))⁻¹ *
        ((Dc x (retainedLevelBond hΩ j b) + 1) *
          Real.exp (-(δ₀ / 2 * Dc x (retainedLevelBond hΩ j b)))))).trans_le
      ((sum_retainedLevelBond_le hΩ _ hg0).trans (hcount x))
  have r1 := norm_towerFlatVariationalH_apply_le_sum_of_kernel hΩ o
    (fun x c ↦ Real.exp (-(δ₀ * Dc x c))) hval w x ν
  have r2 := norm_covariantGrad_towerFlatVariationalH_le_sum_of_kernel hΩ o
    (fun x c ↦ Real.exp (-(δ₀ * Dc x c))) hgrad w x ν μ
  have r3 := norm_curlAdjointCurl_towerFlatVariationalH_le_sum_of_kernel hΩ o
    (fun x c ↦ Real.exp (-(δ₀ * Dc x c))) hcurl w x ν
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_quarter_mul_max_inv_layerScale_pow_of_kernel_sum hΩ w x
      (fun s ↦ Dc x (retainedLevelBond hΩ s.1 s.2)) (fun s ↦ hDc x _) inner 0
      (v := ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) ⟨x, ν⟩‖) hΛ hB₀ hδ₀ hK₁
      hMΔ hε₀ hε₁ (by rw [pow_zero, inv_one, one_mul]; exact r1) hin hout hS hB₃ h163
    rwa [zero_add, pow_one] at h
  · exact mul_le_quarter_mul_max_inv_layerScale_pow_of_kernel_sum hΩ w x
      (fun s ↦ Dc x (retainedLevelBond hΩ s.1 s.2)) (fun s ↦ hDc x _) inner 1 hΛ hB₀ hδ₀ hK₁
      hMΔ hε₀ hε₁ (by rw [pow_one]; exact r2) hin hout hS hB₃ h163
  · exact mul_le_quarter_mul_max_inv_layerScale_pow_of_kernel_sum hΩ w x
      (fun s ↦ Dc x (retainedLevelBond hΩ s.1 s.2)) (fun s ↦ hDc x _) inner 2 hΛ hB₀ hδ₀ hK₁
      hMΔ hε₀ hε₁ r3 hin hout hS hB₃ h163

variable (ι L) in
/-- **CMP 102b (164) for the tower `H`** (F.md:117–143; (161) and (162) proved at the flat
background, the data bounds (160), (155) and the collar (163) as premises): there are `B₀ ≥ 0`,
`δ₀ > 0`, `ϱ₀` and `S ≥ 0`, depending on `d` and `L ≥ 2` only, such that on every domain sequence
separated by `ϱ ≥ ϱ₀`, for every complete axial order, every finite-dimensional `C⋆`-algebra of
field values and every datum `w` of the retained rows, at every site `x`: if the data obey (160)
on the rows `inner` and (155) beyond the collar `ρ` on the others, with the layer distance `D_s`
from the corner of `x` to the anchor of the row (`Multiscale.layerDist`), and `B₃ = 4 Λ B₀ K₁ S`,
`B₃ e^{-δ₀ ρ / 2} ≤ ½`, then `Λ |H w|`, `Λ |∇ H w|`, `Λ |∂⋆∂ H w|` at `x` are at most
`¼ M_Δ max {B₃ ε₁, ½ ε₀}` times `ℓ(x)⁻¹`, `ℓ(x)⁻²`, `ℓ(x)⁻³`
(`le_quarter_mul_max_towerFlatVariationalH_of_kernel`). -/
theorem exists_le_quarter_mul_max_towerFlatVariationalH [Nonempty ι] (hL : 2 ≤ L) :
    ∃ B₀ δ₀ ϱ₀ S : ℝ, 0 ≤ B₀ ∧ 0 < δ₀ ∧ 0 ≤ S ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ (A' : Type u) [CStarAlgebra A'] [FiniteDimensional ℂ A']
      (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A') (x : ι → ZMod (towerSize L N K))
      (D : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ),
      (∀ s, D s = Multiscale.layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω x)
          (if Multiscale.layer K Ω (retainedLevelBond hΩ s.1 s.2).1.1.2 =
              (retainedLevelBond hΩ s.1 s.2).1.1.1 then (retainedLevelBond hΩ s.1 s.2).1.1.2
            else (retainedLevelBond hΩ s.1 s.2).1.1.2 +
              (L ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ)) •
                (Pi.single (retainedLevelBond hΩ s.1 s.2).1.2 1 :
                  ι → ZMod (towerSize L N K)))) →
    ∀ (inner : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → Prop)
      (Λ K₁ ρ MΔ ε₀ ε₁ B₃ : ℝ), 0 ≤ Λ → 0 ≤ K₁ → 0 ≤ MΔ → 0 ≤ ε₀ → 0 ≤ ε₁ →
      (∀ s, inner s → ‖w s.1 s.2‖ ≤ K₁ * MΔ * (D s + 1) * ε₁) →
      (∀ s, ¬ inner s → ‖w s.1 s.2‖ ≤ K₁ * MΔ * (D s + 1) * ε₀ ∧ ρ ≤ D s) →
      B₃ = 4 * (Λ * B₀ * K₁) * S → B₃ * Real.exp (-(δ₀ / 2 * ρ)) ≤ 1 / 2 → ∀ ν μ : ι,
      Λ * ‖ScaledSup.toFun (towerFlatVariationalH A' L K N Ω o w) ⟨x, ν⟩‖ ≤
          1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (Multiscale.layerScale L K Ω x)⁻¹ ∧
        Λ * ‖covariantGrad (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A')
            (ScaledSup.toFun (towerFlatVariationalH A' L K N Ω o w)) μ ⟨x, ν⟩‖ ≤
          1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (Multiscale.layerScale L K Ω x ^ 2)⁻¹ ∧
        Λ * ‖curlAdjointCurl (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A') 1
            (ScaledSup.toFun (towerFlatVariationalH A' L K N Ω o w)) ⟨x, ν⟩‖ ≤
          1 / 4 * MΔ * max (B₃ * ε₁) (ε₀ / 2) * (Multiscale.layerScale L K Ω x ^ 3)⁻¹ := by
  obtain ⟨B₁, δ₁, ϱ₁, hB₁, hδ₁, H1⟩ := Multiscale.exists_norm_flatVariationalH_le ι hL
  obtain ⟨B₂, δ₂, ϱ₂, hB₂, hδ₂, H2⟩ :=
    Multiscale.exists_norm_curlForm_flatVariationalH_apply_le ι hL
  have hδ₀ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hB₀ : 0 ≤ max B₁ B₂ := le_max_of_le_left hB₁
  obtain ⟨ϱ₃, hϱ₃⟩ := Filter.eventually_atTop.1 ((Filter.eventually_ge_atTop ϱ₁).and
    ((Filter.eventually_ge_atTop ϱ₂).and ((Filter.eventually_gt_atTop 1).and
      (Multiscale.eventually_le_mul_sub_one (2 * Fintype.card ι * Real.log L)
        (by positivity : (0 : ℝ) < min δ₁ δ₂ / 2 / 4 / 2)))))
  have hS0 : 0 ≤ 2 * (Fintype.card ι : ℝ) * (L * (1 + 2 / (min δ₁ δ₂ / 2)) *
      Multiscale.layerSumConst (Fintype.card ι) L (min δ₁ δ₂ / 2 / 4)) := by
    have h1 := Multiscale.layerSumConst_nonneg (Fintype.card ι) L (min δ₁ δ₂ / 2 / 4)
    have h2 : 0 ≤ 2 / (min δ₁ δ₂ / 2) := by positivity
    positivity
  refine ⟨max B₁ B₂, min δ₁ δ₂, ϱ₃, _, hB₀, hδ₀, hS0, fun ϱ hϱ N K Mc _ Ω hΩ o ho ho' A' _ _
    w x D hD inner Λ K₁ ρ MΔ ε₀ ε₁ B₃ hΛ hK₁ hMΔ hε₀ hε₁ hin hout hB₃ h163 ν μ ↦ ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hϱ₃ ϱ hϱ
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  obtain ⟨-, -, hker⟩ := H1 ϱ e1 (towerSize L N K) K Ω o hgeom ho ho' hsep
  have hcu := H2 ϱ e2 (towerSize L N K) K Ω o hgeom ho ho' hsep
  simp only [hD] at hin hout
  have hℓ (x : ι → ZMod (towerSize L N K)) : 0 ≤ (Multiscale.layerScale L K Ω x)⁻¹ :=
    inv_nonneg.2 (Multiscale.layerScale_pos (NeZero.pos L) x).le
  have hℓ2 (x : ι → ZMod (towerSize L N K)) : 0 ≤ (Multiscale.layerScale L K Ω x ^ 2)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (Multiscale.layerScale_pos (NeZero.pos L) x).le 2)
  exact le_quarter_mul_max_towerFlatVariationalH_of_kernel hΩ o
    (fun x c ↦ Multiscale.layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω (Multiscale.layerCorner L K Ω x)
      (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))
    (fun x c ↦ Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _) hB₀ hδ₀.le
    (fun x ν c ↦ (hker x ν c).1.trans (mul_mul_exp_mul_le_of_le (le_max_left _ _) hB₀
      (by positivity) (by positivity) (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _)
      (min_le_left _ _)))
    (fun x ν μ c ↦ ((hker x ν c).2 μ).trans (mul_mul_exp_mul_le_of_le
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hℓ x)) (mul_nonneg hB₀ (hℓ x))
      (by positivity) (by positivity) (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _)
      (min_le_left _ _)))
    (fun x ν c ↦ (hcu x ν c).trans (mul_mul_exp_mul_le_of_le
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hℓ2 x)) (mul_nonneg hB₀ (hℓ2 x))
      (by positivity) (by positivity) (Multiscale.layerDist_nonneg (Nat.cast_nonneg L) _ _)
      (min_le_right _ _)))
    (fun x ↦ Multiscale.sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom e3 hsep
      (half_pos hδ₀) e4 x) w x inner hΛ hK₁ hMΔ hε₀ hε₁ hin hout hB₃ h163 ν μ

end Tower

end LatticeGauge
