/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerActionGradient

/-!
# A one-link witness at depth two for the compiled clauses of Proposition 4 of CMP 102

The hypotheses of `exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet` hold
jointly on the tower of depth `2`, with nested centred boxes `Ω₀ ⊋ Ω₁ ⊋ Ω₂ ≠ ∅` (`Ω₀` a proper
subset of the torus) and the field equal to `e^{isσ¹}` on one link and to `1` elsewhere, whose
current and action gradient do not vanish.

## Main results

* `LatticeGauge.current_mulSingle_self`: the current of a one-link field at its link.
* `LatticeGauge.exists_isDomainSequence_torusBox_depth_two`: nested centred boxes of depth `2`
  with every layer occupied, at every separation.
* `LatticeGauge.Multiscale.exists_retainedLift_remainder_spec_covariantGrad_mulSingle_witness`:
  the joint witness.
-/

@[expose] public section

open Finset Matrix ComplexStarModule
open scoped ComplexOrder

/-- The imaginary part of `e^{isσ^b}` is `sin s • σ^b`. -/
theorem Matrix.imaginaryPart_pauliChar (b : Fin 3) (s : ℝ) :
    (ℑ (pauliChar b s : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      (Real.sin s : ℂ) • pauli b := by
  rw [imaginaryPart_apply_coe, coe_pauliChar, star_add, star_smul, star_smul, star_one,
    star_I_smul_pauli, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    ← Complex.coe_smul]
  have e : (Real.cos s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (Real.sin s : ℂ) •
      (Complex.I • pauli b) - ((Real.cos s : ℂ) • 1 + (Real.sin s : ℂ) • -(Complex.I • pauli b)) =
      (2 * (Real.sin s : ℂ) * Complex.I) • pauli b := by
    module
  rw [e, smul_smul, smul_smul]
  congr 1
  rw [Complex.ofReal_inv, Complex.ofReal_ofNat]
  linear_combination (-(Real.sin s : ℂ)) * Complex.I_sq

/-- A positive map vanishing at `1` vanishes at every positive element. -/
theorem PositiveLinearMap.map_eq_zero_of_map_one_eq_zero {B₁ B₂ : Type*} [CStarAlgebra B₁]
    [PartialOrder B₁] [StarOrderedRing B₁] [CStarAlgebra B₂] [PartialOrder B₂]
    [StarOrderedRing B₂] (f : B₁ →ₚ[ℂ] B₂) (h : f 1 = 0) {x : B₁} (hx : 0 ≤ x) : f x = 0 :=
  norm_le_zero_iff.1 ((f.norm_apply_le_of_nonneg x hx).trans_eq (by rw [h, norm_zero, zero_mul]))

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section OneLink

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [CStarAlgebra A] (e : ι → X)

/-- **The current of a one-link field at its link**: for the field `u` on `⟨x₀, μ₀⟩` and `1`
elsewhere, with `e ν ≠ 0` for `ν ≠ μ₀`, each of the `2 (d - 1)` staples of the link has
holonomy `u`, so the current there is `2 (d - 1) ξ⁻³ proj (ℑ u)`. -/
theorem current_mulSingle_self (proj : A →L[ℂ] A) (ξ : ℝ) {x₀ : X} {μ₀ : ι}
    (he : ∀ ν, ν ≠ μ₀ → e ν ≠ 0) (u : unitary A) :
    current e proj ξ (Pi.mulSingle (⟨x₀, μ₀⟩ : LatticeLink X ι) u) ⟨x₀, μ₀⟩ =
      (2 * ((Fintype.card ι : ℝ) - 1) / ξ ^ 3) • proj (ℑ (u : A) : A) := by
  have hst (ν : ι) (b : Bool) :
      pathHolonomy e (Pi.mulSingle (⟨x₀, μ₀⟩ : LatticeLink X ι) u) x₀ (stapleWord μ₀ ν b) =
        if ν = μ₀ then 1 else u := by
    split_ifs with hν
    · rw [hν]
      exact pathHolonomy_stapleWord_self e _ x₀ μ₀ b
    · have h1 := he ν hν
      obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e
        (Pi.mulSingle (⟨x₀, μ₀⟩ : LatticeLink X ι) u) x₀ μ₀ ν
      cases b
      · rw [hf]
        simp [squareHolonomy, hν, h1]
      · rw [ht]
        simp [squareHolonomy, hν, h1]
  have hν (ν : ι) : ∑ b : Bool, proj (ℑ ((pathHolonomy e
      (Pi.mulSingle (⟨x₀, μ₀⟩ : LatticeLink X ι) u) x₀ (stapleWord μ₀ ν b) : unitary A) : A) :
        A) = if ν = μ₀ then 0 else (2 : ℝ) • proj (ℑ (u : A) : A) := by
    rw [Fintype.sum_bool, hst, hst]
    split_ifs
    · rw [OneMemClass.coe_one, (IsSelfAdjoint.one A).imaginaryPart, ZeroMemClass.coe_zero,
        map_zero, add_zero]
    · rw [two_smul]
  have hsum : ∑ ν : ι, (if ν = μ₀ then (0 : A) else (2 : ℝ) • proj (ℑ (u : A) : A)) =
      ((Fintype.card ι : ℝ) - 1) • (2 : ℝ) • proj (ℑ (u : A) : A) := by
    have h1 (ν : ι) : (if ν = μ₀ then (0 : A) else (2 : ℝ) • proj (ℑ (u : A) : A)) =
        (2 : ℝ) • proj (ℑ (u : A) : A) -
          if μ₀ = ν then (2 : ℝ) • proj (ℑ (u : A) : A) else 0 := by
      by_cases h : ν = μ₀
      · rw [ite_eq_left h, ite_eq_left h.symm, sub_self]
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h), sub_zero]
    rw [Finset.sum_congr rfl fun ν _ ↦ h1 ν, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← Nat.cast_smul_eq_nsmul ℝ, sub_smul, one_smul]
  rw [current_unitary]
  simp only [hν]
  rw [hsum, smul_smul, smul_smul]
  congr 1
  ring

end OneLink

/-- **A uniformly small field is in the class at depth `K`**: if every plaquette is within
`α ℓ_K³ / (4 d)` of `1`, `ℓ_K = L^{-K}`, the field is in the class (14) at the constant `α`. -/
theorem mem_domainRegularSet_of_norm_plaquetteHolonomy_sub_one_le {A : Type*} [CStarAlgebra A]
    [Nonempty ι] {n : ℕ} {L K : ℕ} [NeZero L] {α : ℝ} (hα : 0 < α)
    (Ω : ℕ → Finset (ι → ZMod n)) (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α * levelSpacing L K ^ 3 / (4 * Fintype.card ι)) :
    W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
      (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have ht0 : 0 < levelSpacing L K := levelSpacing_pos (NeZero.pos L) K
  have ht1 : levelSpacing L K ≤ 1 := by
    unfold levelSpacing
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
  have hη0 : 0 ≤ α * levelSpacing L K ^ 3 / (4 * Fintype.card ι) := by positivity
  have h32 : levelSpacing L K ^ 3 ≤ levelSpacing L K ^ 2 :=
    pow_le_pow_of_le_one ht0.le ht1 (by norm_num)
  have h2 : α * levelSpacing L K ^ 3 / (4 * Fintype.card ι) < α * levelSpacing L K ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have hp : 0 < α * levelSpacing L K ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h32 hα.le]
  have h3 : Fintype.card ι * (2 * (α * levelSpacing L K ^ 3 / (4 * Fintype.card ι))) <
      α * levelSpacing L K ^ 3 := by
    have hd0 : (Fintype.card ι : ℝ) ≠ 0 := (lt_of_lt_of_le one_pos hd).ne'
    have e : Fintype.card ι * (2 * (α * levelSpacing L K ^ 3 / (4 * Fintype.card ι))) =
        α * levelSpacing L K ^ 3 / 2 := by
      field_simp
      ring
    rw [e]
    have hp : 0 < α * levelSpacing L K ^ 3 := by positivity
    linarith
  refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
  · have hle : levelSpacing L K ≤ levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω p) :=
      levelSpacing_anti NeZero.one_le (plaquetteLayer_le _ _ _ _)
    exact ((hW p).trans_lt h2).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hle 2) hα.le)
  · have hle : levelSpacing L K ≤ levelSpacing L (linkLayer (Pi.single · 1) K Ω l) :=
      levelSpacing_anti NeZero.one_le (linkLayer_le _ _ _ _)
    have hD := LargeField.norm_plaquetteDivergence_le_of_meets (Pi.single · 1) hη0 W l
      (fun p _ _ ↦ hW p)
    exact (hD.trans_lt h3).trans_le
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le hle 3) hα.le)

/-- A constant site `c` lies in the centred box `[-r, r)^ι` iff `c < r` (for `c + r < n`). -/
theorem const_mem_torusBox_zero_sub_const_iff [Nonempty ι] {n : ℕ} [NeZero n] {c r : ℕ}
    (h : c + r < n) :
    (fun _ ↦ (c : ZMod n)) ∈ torusBox ((0 : ι → ZMod n) - fun _ ↦ (r : ZMod n)) (2 * r) ↔
      c < r := by
  have e : (c : ZMod n) - (0 - (r : ZMod n)) = ((c + r : ℕ) : ZMod n) := by
    push_cast
    ring
  rw [mem_torusBox_iff_val]
  simp only [Pi.sub_apply, Pi.zero_apply, e, ZMod.val_natCast_of_lt h, forall_const]
  omega

omit [Fintype ι] in
/-- **Nested centred boxes of depth `2` with every layer occupied**: for every separation `ϱ` and
every `ν` there is `N ≥ ν` and a domain sequence of depth `2` with cubes of side `1` on the torus
`(ℤ/L²(N + 1))^ι`, with a site outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a site of `Ω₁ ∖ Ω₂` and a
site of `Ω₂`. -/
theorem exists_isDomainSequence_torusBox_depth_two [Finite ι] [Nonempty ι] (L : ℕ) [NeZero L]
    (ϱ : ℝ) (ν : ℕ) :
    ∃ N : ℕ, ν ≤ N ∧ ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 2)),
      IsDomainSequence L (N + 1) 2 1 ϱ Ω ∧ (∃ x, x ∉ Ω 0) ∧ (∃ x ∈ Ω 0, x ∉ Ω 1) ∧
        (∃ x ∈ Ω 1, x ∉ Ω 2) ∧ (Ω 2).Nonempty := by
  have := Fintype.ofFinite ι
  have hL0 : 0 < L := NeZero.pos L
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = ⌈ϱ⌉₊ + 1 := ⟨_, rfl⟩
  have hϱG : ϱ ≤ G := by
    have h1 := Nat.le_ceil ϱ
    have h2 : ((⌈ϱ⌉₊ : ℕ) : ℝ) ≤ G := by exact_mod_cast (by omega : ⌈ϱ⌉₊ ≤ G)
    linarith
  have hG1 : 1 ≤ G := by omega
  have hL2 : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL0
  have hLL2 : L ≤ L ^ 2 := Nat.le_self_pow two_ne_zero L
  have hGL : 1 ≤ G * L := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨4 * G + 2 + ν, by omega, ?_⟩
  have hn : towerSize L (4 * G + 2 + ν + 1) 2 = L ^ 2 * (4 * G + 2 + ν + 1) := towerSize_eq 2
  obtain ⟨r, hr0, hr1, hr2⟩ : ∃ r : ℕ → ℕ, r 0 = L ^ 2 + G * L + G ∧ r 1 = L ^ 2 + G * L ∧
      r 2 = L ^ 2 :=
    ⟨fun j ↦ if j = 0 then L ^ 2 + G * L + G else if j = 1 then L ^ 2 + G * L else L ^ 2,
      by simp, by simp, by simp⟩
  have h2r : r 0 + r 0 < towerSize L (4 * G + 2 + ν + 1) 2 := by
    have e1 : G * L ≤ G * L ^ 2 := Nat.mul_le_mul_left G hLL2
    have e2 : G ≤ G * L ^ 2 := Nat.le_mul_of_pos_right G (by positivity)
    rw [hn, hr0]
    nlinarith
  refine ⟨fun j ↦ torusBox (0 - fun _ ↦ ((r j : ℕ) : ZMod (towerSize L (4 * G + 2 + ν + 1) 2)))
    (2 * r j), ?_, ⟨fun _ ↦ ((r 0 : ℕ) : ZMod _), ?_⟩, ⟨fun _ ↦ ((r 1 : ℕ) : ZMod _), ?_, ?_⟩,
    ⟨fun _ ↦ ((r 2 : ℕ) : ZMod _), ?_, ?_⟩, ⟨fun _ ↦ ((0 : ℕ) : ZMod _), ?_⟩⟩
  · refine isDomainSequence_torusBox (fun j hj ↦ ?_) (fun _ _ _ _ ↦ by simp) (fun j hj ↦ ?_)
      (fun j hj ↦ ?_) (by omega) (fun j hj _ ↦ ?_)
    · rw [hn, one_mul]
      exact Dvd.dvd.mul_right (pow_dvd_pow L hj) _
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp
      · rw [hr1, one_mul, pow_one]
        exact dvd_add (dvd_pow_self L two_ne_zero) (dvd_mul_left L G)
      · simp [hr2]
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [zero_add, hr1, hr0]
        omega
      · simp only [Nat.reduceAdd, hr2, hr1]
        omega
    · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simp only [zero_add, hr0, hr1, pow_zero, mul_one]
        rw [show L ^ 2 + G * L + G - (L ^ 2 + G * L) = G by omega]
        exact hϱG
      · simp only [Nat.reduceAdd, hr1, hr2, pow_one]
        rw [show L ^ 2 + G * L - L ^ 2 = G * L by omega, Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right hϱG (Nat.cast_nonneg L)
  · exact (const_mem_torusBox_zero_sub_const_iff h2r).not.2 (lt_irrefl _)
  · exact (const_mem_torusBox_zero_sub_const_iff (by omega)).2 (by omega)
  · exact (const_mem_torusBox_zero_sub_const_iff (by omega)).not.2 (lt_irrefl _)
  · exact (const_mem_torusBox_zero_sub_const_iff (by omega)).2 (by omega)
  · exact (const_mem_torusBox_zero_sub_const_iff (by omega)).not.2 (lt_irrefl _)
  · exact (const_mem_torusBox_zero_sub_const_iff (by omega)).2 (by omega)

/-- A site of `Ω₀` in the deepest domain `Ω_K` gives a retained bond of level `0`. -/
theorem retainedBonds_zero_nonempty [Nonempty ι] {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {x : ι → ZMod (towerSize L N K)}
    (hx0 : x ∈ Ω 0) (hxK : x ∈ Ω K) : (retainedBonds L N K Ω 0).Nonempty := by
  obtain ⟨μ⟩ := ‹Nonempty ι›
  have hl : Multiscale.layer K Ω x = K := Nat.findGreatest_eq hxK
  have hin (y : ι → ZMod (towerSize L N ((0 : Fin (K + 1)) : ℕ))) :
      y ∉ levelInnerSites L N K Ω ((0 : Fin (K + 1)) : ℕ) := by
    intro hy
    unfold levelInnerSites at hy
    obtain ⟨z, hz, -⟩ := Finset.mem_image.1 hy
    have hz2 := (Finset.mem_filter.1 hz).2
    have hzK := Multiscale.layer_le K Ω z
    simp only [Fin.val_zero, Nat.sub_zero] at hz2
    omega
  refine ⟨⟨towerIndex L N K ((0 : Fin (K + 1)) : ℕ) x, μ⟩, ?_⟩
  rw [mem_retainedBonds]
  refine ⟨Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx0, ?_⟩)), hin _, hin _⟩
  simp only [Fin.val_zero, Nat.sub_zero, hl]

namespace Multiscale

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

omit [Fintype κ] in
include hb in
/-- An orthonormal basis for `τᵣ` forces `τᵣ 1 ≠ 0`. -/
theorem reCLM_ofClass_one_ne_zero [Nonempty κ] : τᵣ 1 ≠ 0 := by
  obtain ⟨c⟩ := ‹Nonempty κ›
  intro h0
  have h01 : (0 : 𝕄) ≤ 1 := by simp
  have hpos := Complex.nonneg_iff.1 (τ.map_nonneg h01)
  have h1 : τ 1 = 0 := Complex.ext h0 hpos.2.symm
  have hx : (0 : 𝕄) ≤ (b c : 𝕄) * b c := by
    have h := star_mul_self_nonneg (b c : 𝕄)
    rwa [selfAdjoint.mem_iff.1 (b c).2] at h
  have h2 := PositiveLinearMap.map_eq_zero_of_map_one_eq_zero τ h1 hx
  have h3 := hb c c
  rw [ite_eq_left rfl] at h3
  have h4 : τᵣ ((b c : 𝕄) * b c) = 0 := by
    change (τ ((b c : 𝕄) * b c)).re = 0
    rw [h2, Complex.zero_re]
  exact one_ne_zero (h3.symm.trans h4)

/-- **A projection with the trace pairings of the commutators does not kill `σ¹`**: if
`τᵣ (⁅x, y⁆ proj z) = τᵣ (⁅x, y⁆ z)` and `τᵣ 1 ≠ 0`, then `proj σ¹ ≠ 0`
(`⁅σ², iσ³⁆ = -2 σ¹`). -/
theorem apply_pauli_zero_ne_zero (hτ : τᵣ 1 ≠ 0) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) : proj (pauli 0) ≠ 0 := by
  have hc : ⁅pauli 1, Complex.I • pauli 2⁆ = (-2 : ℝ) • pauli 0 := by
    rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauli, Complex.ext_iff] <;> norm_num
  intro h0
  have h := hproj (pauli 1) (Complex.I • pauli 2) (pauli 0)
  rw [h0, mul_zero, map_zero, hc, smul_mul_assoc, pauli_mul_self, map_smul, smul_eq_mul] at h
  exact hτ (by linarith)

include htr in
/-- **A one-link field `e^{isσ¹}` with every plaquette within `η` of `1`**, whose plaquette in the
plane `(μ₀, ν₀)` at the link is not `1`, whose current for every projection as in
`apply_pauli_zero_ne_zero` is not `0` at the link, and whose action gradient `𝒜′(0)` is not `0`,
on every torus of side `n ≥ 2`. -/
theorem exists_mulSingle_pauliChar_field {n : ℕ} [NeZero n] (hn : 2 ≤ n) {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {η : ℝ} (hη : 0 < η) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (hτ : τᵣ 1 ≠ 0) :
    ∃ (s : ℝ) (u : unitary 𝕄), 0 < s ∧ (u : 𝕄) = pauliChar 0 s ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι, ‖((plaquetteHolonomy (Pi.single · 1)
        (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u) p : unitary 𝕄) : 𝕄) - 1‖ ≤ η) ∧
      plaquetteHolonomy (Pi.single · 1) (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u)
        ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1
        (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u) ⟨0, μ₀⟩ ≠ 0 ∧
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ) (fun _ ↦ 1)
          (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u)) 0 ≠ 0 := by
  have hne1 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact one_ne_zero
  have he (ν : ι) : (Pi.single ν (1 : ZMod n) : ι → ZMod n) ≠ 0 := fun h ↦ hne1 (by
    have h' := congrFun h ν
    rwa [Pi.single_eq_same, Pi.zero_apply] at h')
  have hd2 : 1 < Fintype.card ι := Fintype.one_lt_card_iff.2 ⟨μ₀, ν₀, hμν.ne⟩
  have hc0 : 2 * ((Fintype.card ι : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hd2
    have : 0 < 2 * ((Fintype.card ι : ℝ) - 1) := by linarith
    exact this.ne'
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = min 1 (η / 8) := ⟨_, rfl⟩
  have hs0 : 0 < s := hsdef ▸ lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := hsdef ▸ min_le_left _ _
  have hsη : s ≤ η / 8 := hsdef ▸ min_le_right _ _
  have hsin : 0 < Real.sin s :=
    Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  let u : unitary 𝕄 := ⟨pauliChar 0 s, (mem_specialUnitaryGroup_iff.1 (pauliChar 0 s).2).1⟩
  have hu : (u : 𝕄) = pauliChar 0 s := rfl
  have hu1 : u ≠ 1 := by
    intro h
    have h1 : (u : 𝕄) 0 1 = ((1 : unitary 𝕄) : 𝕄) 0 1 :=
      congrArg (fun v : unitary 𝕄 ↦ (v : 𝕄) 0 1) h
    rw [hu, coe_pauliChar, OneMemClass.coe_one] at h1
    have h1' : Complex.sin (s : ℂ) = 0 := by simpa [pauli] using h1
    exact hsin.ne' (Complex.ofReal_eq_zero.1 ((Complex.ofReal_sin s).trans h1'))
  have hlink (l : LatticeLink (ι → ZMod n) ι) :
      ‖(((Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u :
        LatticeLink (ι → ZMod n) ι → unitary 𝕄) l : unitary 𝕄) : 𝕄) - 1‖ ≤
        η / 4 := by
    by_cases h : l = ⟨0, μ₀⟩
    · rw [h, Pi.mulSingle_eq_same, hu]
      exact (norm_pauliChar_sub_one_le 0 hs0.le hs1).trans (by linarith)
    · rw [Pi.mulSingle_eq_of_ne h, OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  have hτ1 : τ 1 ≠ 0 := fun h ↦ hτ (by change (τ 1).re = 0; rw [h, Complex.zero_re])
  have hcur (P : 𝕄 →L[ℂ] 𝕄) : current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) P 1
      (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u) ⟨0, μ₀⟩ =
        (2 * ((Fintype.card ι : ℝ) - 1)) • ((Real.sin s : ℂ) • P (pauli 0)) := by
    rw [current_mulSingle_self _ P 1 (fun ν _ ↦ he ν) u, one_pow, div_one, hu,
      imaginaryPart_pauliChar, map_smul]
  refine ⟨s, u, hs0, hu, fun p ↦ (norm_plaquetteHolonomy_sub_one_le_four_mul _ _ hlink p).trans
    (by linarith), ?_, ?_, ?_⟩
  · rw [plaquetteHolonomy_mulSingle_base _ hμν (he ν₀)]
    exact hu1
  · rw [hcur]
    exact smul_ne_zero hc0 (smul_ne_zero (Complex.ofReal_ne_zero.2 hsin.ne')
      (apply_pauli_zero_ne_zero τ hτ proj hproj))
  · intro h0
    have hcur' : current (Pi.single · 1) (ContinuousLinearMap.id ℂ 𝕄) 1
        ((MonoidHom.smulOneHom : unitary 𝕄 →* 𝕄).toHomUnits ∘
          Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u) =
        current (Pi.single · 1) (ContinuousLinearMap.id ℂ 𝕄) 1
          (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u) :=
      current_map (ContinuousLinearMap.id ℂ 𝕄) 1 _ (fun g ↦ by simp [Units.smul_def]) _
    have hsum (c : LatticeLink (ι → ZMod n) ι → 𝕄) :
        ∑ l, (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)
          (Pi.single (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) (pauli 0) l * c l) =
        (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ) (pauli 0 * c ⟨0, μ₀⟩) := by
      refine (Finset.sum_eq_single ⟨0, μ₀⟩ (fun l _ hl ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
      · rw [Pi.single_eq_of_ne hl, zero_mul, map_zero]
      · rw [Pi.single_eq_same]
    have hJ := fderiv_weightedWilsonActionC_zero_apply_eq_current (Pi.single · 1)
      (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ) (fun x y ↦ htr x y)
      (ContinuousLinearMap.id ℂ 𝕄) one_ne_zero
      (Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) u)
      (Pi.single (⟨0, μ₀⟩ : LatticeLink (ι → ZMod n) ι) (pauli 0)) (fun _ _ ↦ rfl)
    rw [h0, _root_.zero_apply, hcur', Complex.ofReal_one, one_pow, one_mul, hsum,
      hcur, ContinuousLinearMap.id_apply, mul_smul_comm, mul_smul_comm, pauli_mul_self,
      ContinuousLinearMap.map_smul_of_tower, map_smul] at hJ
    exact smul_ne_zero hc0 (smul_ne_zero (Complex.ofReal_ne_zero.2 hsin.ne') hτ1) hJ.symm

/-- **The hypotheses of
`exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet` hold jointly at depth
`2` on a proper domain, at a one-link field with nonzero current**: for `L ≥ 3`, `μ₀ < ν₀` and
`a > 0` there are `N`, `ϱ`, `α > 0`, the field `W` equal to `u = e^{isσ¹}` (`s > 0`) on the link
`⟨0, μ₀⟩` and to `1` elsewhere, and domains `Ω` such that the plaquette `(μ₀, ν₀)` at the link is
not `1`, the current and the action gradient `𝒜′(0)` of `W` are not `0`, `Ω₀` is a proper subset
with every layer `0, 1, 2` occupied, `Ω` is a domain sequence of depth `2`, `W` is in the class
(14) at `α` with current at most `ε_J ℓ⁻³`, `ε_J > 0`, a bond of level `0` is retained, and the
lift `H` is not `0`.

Exercises: (i) premise satisfiability, at the theorem's thresholds; (iii) non-degeneracy: the
curvature, a nonzero current, `𝒜′(0) ≠ 0` (the functional that (86) reads), `Ω₀` not the torus,
depth `2` with every layer occupied, `α > 0`, `ε_J > 0`, a retained row and `H ≠ 0`, in the same
example. Not (ii). Not shown: non-commuting link values; a nonzero left side of (86). -/
theorem exists_retainedLift_remainder_spec_covariantGrad_mulSingle_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : 𝕄 →L[ℂ] 𝕄) (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ (N : ℕ) (ϱ α s : ℝ) (u : unitary 𝕄)
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 2)) ι → unitary 𝕄)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 2))),
      0 < s ∧ (u : 𝕄) = pauliChar 0 s ∧
      W = Pi.mulSingle (⟨0, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L (N + 1) 2)) ι) u ∧
      plaquetteHolonomy (Pi.single · 1) W ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 2))) proj 1 W
        ⟨0, μ₀⟩ ≠ 0 ∧
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1)
        (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ) (fun _ ↦ 1) W) 0 ≠ 0 ∧
      (∃ x, x ∉ Ω 0) ∧ (∃ x ∈ Ω 0, x ∉ Ω 1) ∧ (∃ x ∈ Ω 1, x ∉ Ω 2) ∧ (Ω 2).Nonempty ∧
      0 < α ∧ 0 < (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) ∧
      IsDomainSequence L (N + 1) 2 1 ϱ Ω ∧
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω 2 Set.univ ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 2)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 2))) proj 1 W l‖ ≤
          (‖proj‖ + 1) * (α * (1 + Fintype.card ι * α)) / layerScale L 2 Ω l.site ^ 3) ∧
      (retainedBonds L (N + 1) 2 Ω 0).Nonempty ∧
      ∀ hΩ : IsDomainSequence L (N + 1) 2 1 ϱ Ω,
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 2))) L 2 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 2)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 2) (levelBasis b (2 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (2 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 2 (2 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 2))) L 2 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 2))) L 2 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 2 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 2)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 2)) × κ) ℂ,
      Q' = cellKernelMatrix L 2 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 2 contourFamily 2 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 2)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 2)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 2)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 2)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 2)))}
        {x : (ι → ZMod (towerSize L (N + 1) 2)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 2)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 2 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L (N + 1) 2)
          ((Σ j : Fin (2 + 1), retainedBonds L (N + 1) 2 Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L 2 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L (N + 1) 2 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (2 + 1), retainedBonds L (N + 1) 2 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (2 + 1), retainedBonds L (N + 1) 2 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (2 - (q.1.1 : ℕ)))) →
      ∀ S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L (N + 1) 2)) ι)
          (LatticeLink (ι → ZMod (towerSize L (N + 1) 2)) ι × ι) 𝕄,
        S = covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 2))) W
          (fun l ↦ (L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 2))) 2 Ω l)
          (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 2))) 2 Ω d.1) ^ 2)
          (fun _ ↦ sq_nonneg _) →
        retainedLift S b (retainedBonds L (N + 1) 2 Ω) H₀ ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  refine (exists_retainedLift_remainder_spec_covariantGrad_of_mem_domainRegularSet b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun _r h ↦ h.elim fun _a₃ h ↦ h.elim fun αs h ↦
      h.elim fun _K₈ h ↦ h.elim fun ϱs h ↦ h.elim fun νs HC ↦ ?_
  have hαs : 0 < αs := HC.2.2.1
  obtain ⟨N, hNν, Ω, hΩ, hout, h01, h12, h2⟩ :=
    exists_isDomainSequence_torusBox_depth_two (ι := ι) L ϱs νs
  have hn : 2 ≤ towerSize L (N + 1) 2 := by
    rw [towerSize_eq]
    have h9 : 2 ≤ L ^ 2 := by nlinarith
    exact h9.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hη : 0 < αs * levelSpacing L 2 ^ 3 / (4 * Fintype.card ι) := by
    have := levelSpacing_pos (NeZero.pos L) 2
    positivity
  obtain ⟨s, u, hs, hu, hplaq, hP, hcur, hJ⟩ := exists_mulSingle_pauliChar_field τ htr hn hμν hη
    proj hproj (reCLM_ofClass_one_ne_zero b τ hb)
  have hmem := mem_domainRegularSet_of_norm_plaquetteHolonomy_sub_one_le hαs Ω _ hplaq
  have hWc := LargeField.domainRegularSet_plaquetteDivergence_subset_current
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 2))) hαs.le proj
    (C := ‖proj‖ + 1) (by linarith [norm_nonneg proj]) (by positivity) hmem
  obtain ⟨x, hx⟩ := h2
  obtain ⟨c, hc⟩ := retainedBonds_zero_nonempty (hΩ.antitone_le (Nat.zero_le 2) le_rfl hx) hx
  refine ⟨N, ϱs, αs, s, u, _, Ω, hs, hu, rfl, hP, hcur, hJ, hout, h01, h12, ⟨x, hx⟩, hαs,
    by positivity, hΩ, hmem,
    norm_le_div_layerScale_pow_three_of_mem_domainRegularSet
      (εl := fun _ ↦ (‖proj‖ + 1) * (αs * (1 + Fintype.card ι * αs)))
      (c := (‖proj‖ + 1) * (αs * (1 + Fintype.card ι * αs))) hL1 (by positivity)
      (fun _ _ ↦ le_rfl) hWc, ⟨c, hc⟩,
    fun hΩ' Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc ↦ ?_⟩
  have h45 := (HC.2.2.2.2 (N + 1) 2 1 (by omega) ϱs Ω hΩ' le_rfl _ αs hαs.le le_rfl hmem
    Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S hSc).1
  intro h0
  have e1 := h45 (fun _ _ ↦ 1) 0 ⟨c, hc⟩
  have e2 := h45 (fun _ _ ↦ 0) 0 ⟨c, hc⟩
  rw [h0] at e1 e2
  simp only [_root_.zero_apply] at e1 e2
  exact one_ne_zero (e1.symm.trans e2)

end Witness

/-- info:
'LatticeGauge.Multiscale.reCLM_ofClass_one_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reCLM_ofClass_one_ne_zero

/-- info:
'LatticeGauge.Multiscale.apply_pauli_zero_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms apply_pauli_zero_ne_zero

/-- info:
'LatticeGauge.Multiscale.exists_mulSingle_pauliChar_field'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_mulSingle_pauliChar_field

/-- info:
'LatticeGauge.Multiscale.exists_retainedLift_remainder_spec_covariantGrad_mulSingle_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_retainedLift_remainder_spec_covariantGrad_mulSingle_witness

end Multiscale

/-- info:
'LatticeGauge.current_mulSingle_self'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms current_mulSingle_self

/-- info:
'LatticeGauge.mem_domainRegularSet_of_norm_plaquetteHolonomy_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_domainRegularSet_of_norm_plaquetteHolonomy_sub_one_le

/-- info:
'LatticeGauge.const_mem_torusBox_zero_sub_const_iff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms const_mem_torusBox_zero_sub_const_iff

/-- info:
'LatticeGauge.exists_isDomainSequence_torusBox_depth_two'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isDomainSequence_torusBox_depth_two

/-- info:
'LatticeGauge.retainedBonds_zero_nonempty'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedBonds_zero_nonempty

end LatticeGauge

/-- info:
'Matrix.imaginaryPart_pauliChar'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.imaginaryPart_pauliChar

/-- info:
'PositiveLinearMap.map_eq_zero_of_map_one_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PositiveLinearMap.map_eq_zero_of_map_one_eq_zero
