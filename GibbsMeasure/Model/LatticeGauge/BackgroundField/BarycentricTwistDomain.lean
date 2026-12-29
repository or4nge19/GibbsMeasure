/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricTwist
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.SeriesMean

/-!
# A volume independent domain for the barycentric block average

The complex loop is estimated at every small curvature unitary background, directly in
the twist chart. The mean is the existing Lie mean, normalized at an axial contour.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [Nontrivial A] (e : ι → X) {L : ℕ}

/-- The loop of the complex barycentric average is close to one at a small curvature
background throughout a complex twist ball. Every constant is independent of the lattice. -/
theorem norm_complexBlockLoop_twistedField_sub_one_le
    (U : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)
    {δ ρ d : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hU : ∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (hd : d ≤ 1 / 40)
    (hdiam : Real.exp (2 * (Fintype.card ι * L : ℕ) * ρ) - 1 +
      (Fintype.card ι * L : ℕ) ^ 2 * δ ≤ d)
    {m : ι → ℤ} (hm : m ∈ blockOffsets L) (y : X) (μ : ι) :
    ‖complexBlockLoop e L (twistedField 1 Z U) y μ m - 1‖ ≤
      Real.exp (4 * d + 2 * (Fintype.card ι * L + L : ℕ) * ρ) - 1 +
        ((Fintype.card ι + 1) * L : ℕ) ^ 2 * δ := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let W := twistedField 1 Z U
  let Γ₀ : contourFamily m :=
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  have hΓ : (Γ₀ : List (ι × Bool)).length ≤ Fintype.card ι * L :=
    length_le_of_mem_contourFamily_blockOffsets hm Γ₀.2
  have hf (z : X) (Γ : contourFamily m) :
      ‖((pathHolonomy e W z Γ : Aˣ) : A) * ↑(pathHolonomy e W z Γ₀)⁻¹ - 1‖ ≤ d := by
    rw [← Units.val_mul]
    exact (norm_pathHolonomy_twistedField_contour_mul_inv_sub_one_le e U Z hδ hρ hU hZ
      hm z Γ Γ₀).trans hdiam
  obtain ⟨Y₁, hY₁, -, hM₁⟩ := exists_lieExpMean_top_eq_exp_mul
    (fun Γ : contourFamily m ↦ pathHolonomy e W y Γ) Γ₀ hd (hf y)
  obtain ⟨Y₂, hY₂, -, hM₂⟩ := exists_lieExpMean_top_eq_exp_mul
    (fun Γ : contourFamily m ↦ pathHolonomy e W (y + L • e μ) Γ) Γ₀ hd
      (hf (y + L • e μ))
  change complexContourMean e W y m = exp Y₁ * ↑(pathHolonomy e W y Γ₀) at hM₁
  change complexContourMean e W (y + L • e μ) m =
    exp Y₂ * ↑(pathHolonomy e W (y + L • e μ) Γ₀) at hM₂
  have hMi : Ring.inverse (complexContourMean e W (y + L • e μ) m) =
      ↑(pathHolonomy e W (y + L • e μ) Γ₀)⁻¹ * exp (-Y₂) := by
    rw [hM₂, ← coe_expUnit, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev,
      Units.val_mul, coe_expUnit_inv]
  let a : A := ↑(pathHolonomy e W y Γ₀) *
    ↑(pathHolonomy e W (y + ∑ ν, m ν • e ν) (List.replicate L (μ, true))) *
      ↑(pathHolonomy e W (y + L • e μ) Γ₀)⁻¹
  let b : A := ↑(pathHolonomy e W y (List.replicate L (μ, true)))⁻¹
  have hlo : complexBlockLoop e L W y μ m = exp Y₁ * a * exp (-Y₂) * b := by
    simp only [complexBlockLoop, hM₁, hMi, a, b, mul_assoc]
  have hnorm (z : X) (w : List (ι × Bool)) :=
    norm_pathHolonomy_twistedField_le e U Z hZ z w
  have ha : ‖a‖ ≤ Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + L : ℕ) * ρ) := by
    dsimp only [a]
    refine norm_mul₃_le.trans ?_
    have h := mul_le_mul
      (mul_le_mul (hnorm y Γ₀).1
        (hnorm (y + ∑ ν, m ν • e ν) (List.replicate L (μ, true))).1
        (norm_nonneg _) (Real.exp_pos _).le)
      (hnorm (y + L • e μ) Γ₀).2 (norm_nonneg _) (by positivity)
    apply h.trans_eq
    simp only [List.length_replicate, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have hb : ‖b‖ ≤ Real.exp (L * ρ) := by
    simpa only [List.length_replicate] using (hnorm y (List.replicate L (μ, true))).2
  have hY₁e : ‖exp Y₁ - 1‖ ≤ Real.exp (2 * d) - 1 :=
    (norm_exp_sub_one_le Y₁).trans (sub_le_sub_right (Real.exp_le_exp.2 hY₁) 1)
  have hY₂e : ‖exp (-Y₂) - 1‖ ≤ Real.exp (2 * d) - 1 :=
    (norm_exp_sub_one_le (-Y₂)).trans (by
      rw [norm_neg]; exact sub_le_sub_right (Real.exp_le_exp.2 hY₂) 1)
  have hY₂n : ‖exp (-Y₂)‖ ≤ Real.exp (2 * d) :=
    (norm_exp_le_exp_norm' (-Y₂)).trans (by rw [norm_neg]; exact Real.exp_le_exp.2 hY₂)
  have hd0 : 0 ≤ d := by linarith [norm_nonneg Y₁]
  have he0 : 0 ≤ Real.exp (2 * d) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hdiff : ‖exp Y₁ * a * exp (-Y₂) * b - a * b‖ ≤
      (Real.exp (4 * d) - 1) *
        Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + 2 * L : ℕ) * ρ) := by
    have heq : exp Y₁ * a * exp (-Y₂) * b - a * b =
        (exp Y₁ - 1) * a * exp (-Y₂) * b + a * (exp (-Y₂) - 1) * b := by
      noncomm_ring
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    have h₁ := (norm_mul_le ((exp Y₁ - 1) * a * exp (-Y₂)) b).trans
      (mul_le_mul_of_nonneg_right norm_mul₃_le (norm_nonneg b))
    have h₂ := norm_mul₃_le (a := a) (b := exp (-Y₂) - 1) (c := b)
    refine (add_le_add h₁ h₂).trans ?_
    calc ‖exp Y₁ - 1‖ * ‖a‖ * ‖exp (-Y₂)‖ * ‖b‖ +
          ‖a‖ * ‖exp (-Y₂) - 1‖ * ‖b‖
        ≤ (Real.exp (2 * d) - 1) *
            Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + L : ℕ) * ρ) *
            Real.exp (2 * d) * Real.exp (L * ρ) +
          Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + L : ℕ) * ρ) *
            (Real.exp (2 * d) - 1) * Real.exp (L * ρ) := by
          gcongr
      _ = (Real.exp (4 * d) - 1) *
          Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + 2 * L : ℕ) * ρ) := by
        have he : Real.exp (4 * d) = Real.exp (2 * d) * Real.exp (2 * d) := by
          rw [← Real.exp_add]; congr 1; ring
        have he' : Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + 2 * L : ℕ) * ρ) =
            Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + L : ℕ) * ρ) *
              Real.exp (L * ρ) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [he, he']
        ring
  have hraw : a * b = ((pathHolonomy e W y
      (blockLoopWord L μ Γ₀ Γ₀) : Aˣ) : A) := by
    have hy : y + ∑ ν, m ν • e ν + L • e μ =
        pathEnd e (y + L • e μ) Γ₀ := by
      rw [pathEnd_of_mem_contourFamily Γ₀.2]
      abel
    simp only [blockLoopWord, pathHolonomy_append, pathEnd_append,
      pathEnd_of_mem_contourFamily Γ₀.2, pathEnd_replicate]
    rw [hy, pathHolonomy_invRev, pathEnd_invRev,
      ← pathEnd_replicate (e := e) y L μ, pathHolonomy_invRev]
    simp only [Units.val_mul, a, b, mul_assoc, pathEnd_replicate]
  have hlen : (blockLoopWord L μ Γ₀ Γ₀).length =
      2 * (Γ₀ : List (ι × Bool)).length + 2 * L := by
    simp only [blockLoopWord, List.length_append, List.length_replicate,
      FreeGroup.invRev_length]
    omega
  have hbase := norm_pathHolonomy_blockLoopWord_sub_one_le hU hδ Γ₀.2 Γ₀.2 y (L := L) (μ := μ)
  have htw := norm_pathHolonomy_twistedField_sub_le e U Z hZ y
    (blockLoopWord L μ Γ₀ Γ₀)
  have hrawb : ‖a * b - 1‖ ≤
      Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + 2 * L : ℕ) * ρ) - 1 +
        ((Γ₀ : List (ι × Bool)).length + L : ℕ) ^ 2 * δ := by
    rw [hraw]
    exact (norm_sub_le_norm_sub_add_norm_sub _
      ((pathHolonomy e U y (blockLoopWord L μ Γ₀ Γ₀) : unitary A) : A) 1).trans
        (add_le_add (by simpa only [hlen] using htw)
          (by simpa only [Nat.cast_add] using hbase))
  rw [hlo]
  refine ((norm_sub_le_norm_sub_add_norm_sub _ (a * b) 1).trans
    (add_le_add hdiff hrawb)).trans ?_
  have heq : (Real.exp (4 * d) - 1) *
      Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + 2 * L : ℕ) * ρ) +
        (Real.exp ((2 * (Γ₀ : List (ι × Bool)).length + 2 * L : ℕ) * ρ) - 1 +
          ((Γ₀ : List (ι × Bool)).length + L : ℕ) ^ 2 * δ) =
      Real.exp (4 * d + (2 * (Γ₀ : List (ι × Bool)).length + 2 * L : ℕ) * ρ) - 1 +
        ((Γ₀ : List (ι × Bool)).length + L : ℕ) ^ 2 * δ := by
    rw [Real.exp_add]
    ring
  rw [heq]
  gcongr
  · exact_mod_cast (by omega : 2 * (Γ₀ : List (ι × Bool)).length + 2 * L ≤
      2 * (Fintype.card ι * L + L))
  · exact_mod_cast (by nlinarith : (Γ₀ : List (ι × Bool)).length + L ≤
      (Fintype.card ι + 1) * L)

/-- A complex twist controls the ratio of the averaged contour transports at an arbitrary
unitary background. Both means are compared with the same axial contour. -/
theorem norm_complexContourMean_twistedField_mul_inverse_sub_one_le
    (U : LatticeLink X ι → unitary A) (Z : LatticeLink X ι → A)
    {δ ρ d : ℝ} (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ)
    (hU : ∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ δ)
    (hZ : ∀ l, ‖Z l‖ ≤ ρ) (hd : d ≤ 1 / 40)
    (hdiam : Real.exp (2 * (Fintype.card ι * L : ℕ) * ρ) - 1 +
      (Fintype.card ι * L : ℕ) ^ 2 * δ ≤ d)
    {m : ι → ℤ} (hm : m ∈ blockOffsets L) (y : X) :
    ‖complexContourMean e (twistedField 1 Z U) y m *
        Ring.inverse (complexContourMean e (Unitary.toUnits ∘ U) y m) - 1‖ ≤
      Real.exp (4 * d + (Fintype.card ι * L : ℕ) * ρ) - 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let Γ₀ : contourFamily m :=
    ⟨axialWord (Finset.univ : Finset ι).toList m, axialWord_mem_contourFamily m⟩
  have hf (Z' : LatticeLink X ι → A) (hZ' : ∀ l, ‖Z' l‖ ≤ ρ)
      (Γ : contourFamily m) :
      ‖((pathHolonomy e (twistedField 1 Z' U) y Γ : Aˣ) : A) *
        ↑(pathHolonomy e (twistedField 1 Z' U) y Γ₀)⁻¹ - 1‖ ≤ d := by
    rw [← Units.val_mul]
    exact (norm_pathHolonomy_twistedField_contour_mul_inv_sub_one_le e U Z' hδ hρ
      hU hZ' hm y Γ Γ₀).trans hdiam
  obtain ⟨Y₁, hY₁, -, hM₁⟩ := exists_lieExpMean_top_eq_exp_mul
    (fun Γ : contourFamily m ↦ pathHolonomy e (twistedField 1 Z U) y Γ) Γ₀ hd (hf Z hZ)
  obtain ⟨Y₀, hY₀, -, hM₀⟩ := exists_lieExpMean_top_eq_exp_mul
    (fun Γ : contourFamily m ↦ pathHolonomy e (twistedField 1 0 U) y Γ) Γ₀ hd
      (hf 0 (fun _ ↦ by simpa using hρ))
  change complexContourMean e (twistedField 1 Z U) y m =
    exp Y₁ * ↑(pathHolonomy e (twistedField 1 Z U) y Γ₀) at hM₁
  change complexContourMean e (twistedField 1 0 U) y m =
    exp Y₀ * ↑(pathHolonomy e (twistedField 1 0 U) y Γ₀) at hM₀
  rw [twistedField_zero] at hM₀
  have hinv : Ring.inverse (complexContourMean e (Unitary.toUnits ∘ U) y m) =
      ↑(pathHolonomy e (Unitary.toUnits ∘ U) y Γ₀)⁻¹ * exp (-Y₀) := by
    rw [hM₀, ← coe_expUnit, ← Units.val_mul, Ring.inverse_unit, mul_inv_rev,
      Units.val_mul, coe_expUnit_inv]
  have hP : ‖((pathHolonomy e (twistedField 1 Z U) y Γ₀ : Aˣ) : A) *
      ↑(pathHolonomy e (Unitary.toUnits ∘ U) y Γ₀)⁻¹ - 1‖ ≤
        Real.exp ((Fintype.card ι * L : ℕ) * ρ) - 1 := by
    have hp := norm_pathHolonomy_twistedField_sub_le e U Z hZ y Γ₀
    have hmap := map_pathHolonomy (e := e) U (Unitary.toUnits : unitary A →* Aˣ) y Γ₀
    rw [← hmap, Unitary.val_inv_toUnits_apply]
    have heq : ((pathHolonomy e (twistedField 1 Z U) y Γ₀ : Aˣ) : A) *
        ↑((pathHolonomy e U y Γ₀)⁻¹) - 1 =
        (((pathHolonomy e (twistedField 1 Z U) y Γ₀ : Aˣ) : A) -
          ((pathHolonomy e U y Γ₀ : unitary A) : A)) * ↑((pathHolonomy e U y Γ₀)⁻¹) := by
      simp only [sub_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
    rw [heq, CStarRing.norm_mul_coe_unitary]
    exact hp.trans (sub_le_sub_right (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right
        (by exact_mod_cast length_le_of_mem_contourFamily_blockOffsets hm Γ₀.2) hρ)) 1)
  have hE₁ := (norm_exp_sub_one_le Y₁).trans
    (sub_le_sub_right (Real.exp_le_exp.2 hY₁) 1)
  have hE₀ := (norm_exp_sub_one_le (-Y₀)).trans
    (sub_le_sub_right (Real.exp_le_exp.2 (by simpa only [norm_neg] using hY₀)) 1)
  rw [hM₁, hinv, ← mul_assoc, mul_assoc (exp Y₁)]
  refine (norm_mul_sub_one_le_mul_one_add
    (norm_mul_sub_one_le_mul_one_add hE₁ hP) hE₀).trans_eq ?_
  simp only [add_sub_cancel, ← Real.exp_add]
  congr 1
  ring_nf

end LatticeGauge
