/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ProbeVariance
public import GibbsMeasure.Mathlib.Analysis.Fourier.SampledDecay

/-!
# The midpoint transform of the probe decays uniformly in the mesh

For a two-form `β` on `ℝ³` and a mesh `η > 0`, the cube-averaged probe potential
`a⁰_{η,ν} = J_η a'_{η,ν}` (`cubeAverage η (probePotential η β ν)`, equal to
`-∑_{μ ≠ ν} δ_{η,μ} J_η β_{μν}` by `cubeAverage_centeredDiff`) sampled at the bond midpoints
`ηℤ³ + ηe_ν/2` has the **midpoint transform**

  `h_{η,ν}(K) = η³ ∑_{y ∈ ηℤ³ + ηe_ν/2} a⁰_{η,ν}(y) e^{-iK·y}` (`probeTransform`).

If the `β_{μν}` are `C^{j+1}`, supported in a cube of side `D`, with first and `(j+1)`-th
derivatives at most `B`, then for `0 < η ≤ 1` and `|η K_μ| ≤ π`
(`norm_probeTransform_le`, [PR1] eq:response-midpoint-decay):

  `|h_{η,ν}(K)| ≤ π^j (D + j + 3)³ · 2B · (1 + ‖K‖)^{-j}`, `‖K‖` the sup norm.

The cube average has norm one on sup norms (`abs_cubeAverage_le` of `ProbeVariance`), commutes
with forward differences (`fwdDiff_iter_cubeAverage`) and enlarges supports by `η/2`
(`support_cubeAverage_subset`); a centred difference is a forward difference of a translate
(`centeredDiff_eq_fwdDiff`), so `|Δ^k_{ηe_ρ} δ_{η,μ} g| ≤ ‖D^{k+1} g‖ ηᵏ`
(`abs_fwdDiff_iter_centeredDiff_le`, from `norm_fwdDiff_fwdDiff_iter_le`). Hence
`|Δ^k a⁰| ≤ 2B ηᵏ` for `k = 0, j` (`abs_fwdDiff_iter_cubeAverage_probePotential_le`), with
support in a box of side `D + 2η`, and `norm_sampledFourier_le_of_fwdDiff` applies.

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), eq:response-lattice-probe and §5.3, eq:response-midpoint-decay
  (there with the Euclidean norm of `K` and the constant `2 · 12^j (D_β + j + 3)³ |β|_{C^{j+1}}`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set Function fwdDiff

namespace AbelianGauge

/-! ### The cube average -/

/-- The cube average commutes with forward differences. -/
theorem fwdDiff_cubeAverage (η : ℝ) {g : ProbeSpace → ℝ} (hg : Continuous g) (h : ProbeSpace) :
    Δ_[h] (cubeAverage η g) = cubeAverage η (Δ_[h] g) := by
  funext y
  have h₁ : Continuous fun w ↦ g (w + h) := hg.comp (continuous_id.add continuous_const)
  rw [fwdDiff, ← cubeAverage_comp_add, ← cubeAverage_sub h₁ hg]
  rfl

theorem continuous_fwdDiff {g : ProbeSpace → ℝ} (hg : Continuous g) (h : ProbeSpace) :
    Continuous (Δ_[h] g) :=
  (hg.comp (continuous_id.add continuous_const)).sub hg

theorem continuous_fwdDiff_iter {g : ProbeSpace → ℝ} (hg : Continuous g) (h : ProbeSpace)
    (k : ℕ) : Continuous (Δ_[h] ^[k] g) := by
  induction k with
  | zero => exact hg
  | succ k ih => rw [iterate_succ_apply']; exact continuous_fwdDiff ih h

theorem fwdDiff_iter_cubeAverage (η : ℝ) {g : ProbeSpace → ℝ} (hg : Continuous g)
    (h : ProbeSpace) (k : ℕ) : Δ_[h] ^[k] (cubeAverage η g) = cubeAverage η (Δ_[h] ^[k] g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, fwdDiff_cubeAverage η (continuous_fwdDiff_iter hg h k),
      iterate_succ_apply']

/-- The cube average enlarges supports by `η/2`. -/
theorem support_cubeAverage_subset {η : ℝ} {g : ProbeSpace → ℝ} {a b : ProbeSpace}
    (hg : support g ⊆ Icc a b) :
    support (cubeAverage η g) ⊆ Icc (fun μ ↦ a μ - η / 2) (fun μ ↦ b μ + η / 2) := by
  intro y hy
  by_contra hout
  refine hy ?_
  rw [cubeAverage, setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro z hz
  by_contra hne
  have hz' := hg hne
  refine hout ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
  · have h1 := hz'.1 μ
    have h2 := (hz μ (mem_univ μ)).2
    simp only [Pi.add_apply] at h1
    linarith
  · have h1 := hz'.2 μ
    have h2 := (hz μ (mem_univ μ)).1
    simp only [Pi.add_apply] at h1
    linarith

/-! ### The centred difference -/

/-- A centred difference is a forward difference of a translate:
`δ_{η,μ} g(y) = η⁻¹ Δ_{ηe_μ} g(y - ηe_μ/2)`. -/
theorem centeredDiff_eq_fwdDiff (η : ℝ) (μ : Fin 3) (g : ProbeSpace → ℝ) (y : ProbeSpace) :
    centeredDiff η μ g y = η⁻¹ * Δ_[η • unitVec μ] g (y - (η / 2) • unitVec μ) := by
  rw [centeredDiff, fwdDiff, div_eq_inv_mul]
  congr 3
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sub_smul]
  congr 2
  ring

/-- The centred differences commute with forward differences. -/
theorem fwdDiff_iter_centeredDiff (η : ℝ) (μ : Fin 3) (g : ProbeSpace → ℝ) (h : ProbeSpace)
    (k : ℕ) : Δ_[h] ^[k] (centeredDiff η μ g) = centeredDiff η μ (Δ_[h] ^[k] g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    funext y
    simp only [fwdDiff, centeredDiff, add_right_comm y h, sub_add_eq_add_sub]
    ring

/-- `|Δ^k_{ηe_ρ} δ_{η,μ} g| ≤ ‖D^{k+1} g‖ ηᵏ`. -/
theorem abs_fwdDiff_iter_centeredDiff_le {η : ℝ} (hη : 0 < η) {g : ProbeSpace → ℝ} {k : ℕ}
    (hg : ContDiff ℝ (k + 1) g) {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ (k + 1) g x‖ ≤ M)
    (μ ρ : Fin 3) (y : ProbeSpace) :
    |Δ_[η • unitVec ρ] ^[k] (centeredDiff η μ g) y| ≤ M * η ^ k := by
  have hu : ‖η • unitVec μ‖ = η := by
    rw [norm_smul, unitVec, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg hη.le]
  have hv : ‖η • unitVec ρ‖ = η := by
    rw [norm_smul, unitVec, Pi.norm_single, norm_one, mul_one, Real.norm_of_nonneg hη.le]
  rw [fwdDiff_iter_centeredDiff, centeredDiff_eq_fwdDiff, abs_mul, abs_inv, abs_of_pos hη,
    ← Real.norm_eq_abs]
  have h := norm_fwdDiff_fwdDiff_iter_le hg hM (η • unitVec μ) (η • unitVec ρ)
    (y - (η / 2) • unitVec μ)
  rw [hu, hv] at h
  calc η⁻¹ * ‖Δ_[η • unitVec μ] (Δ_[η • unitVec ρ] ^[k] g) (y - (η / 2) • unitVec μ)‖
      ≤ η⁻¹ * (M * η * η ^ k) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M * η ^ k := by field_simp

/-- The centred difference enlarges supports by `η/2`. -/
theorem support_centeredDiff_subset {η : ℝ} (hη : 0 ≤ η) (μ : Fin 3) {g : ProbeSpace → ℝ}
    {a b : ProbeSpace} (hg : support g ⊆ Icc a b) :
    support (centeredDiff η μ g) ⊆ Icc (fun ν ↦ a ν - η / 2) (fun ν ↦ b ν + η / 2) := by
  intro y hy
  have hne : g (y + (η / 2) • unitVec μ) ≠ 0 ∨ g (y - (η / 2) • unitVec μ) ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (by simp [centeredDiff, h.1, h.2])
  have hu : ∀ ν, 0 ≤ ((η / 2) • unitVec μ) ν ∧ ((η / 2) • unitVec μ) ν ≤ η / 2 := fun ν ↦ by
    simp only [unitVec, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> constructor <;> linarith
  rcases hne with h | h
  · obtain ⟨h1, h2⟩ := hg h
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
    · have := h1 ν; have := hu ν; simp only [Pi.add_apply] at *; linarith
    · have := h2 ν; have := hu ν; simp only [Pi.add_apply] at *; linarith
  · obtain ⟨h1, h2⟩ := hg h
    refine ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩
    · have := h1 ν; have := hu ν; simp only [Pi.sub_apply] at *; linarith
    · have := h2 ν; have := hu ν; simp only [Pi.sub_apply] at *; linarith

/-! ### The probe potential -/

theorem probePotential_eq_neg_sum (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (ν : Fin 3) :
    probePotential η β ν = (-1 : ℤ) • ∑ μ ∈ univ.filter (· ≠ ν), centeredDiff η μ (β μ ν) := by
  funext y
  simp [probePotential, Finset.sum_apply]

/-- `|Δ^k_{ηe_ρ} a⁰_{η,ν}| ≤ 2 B ηᵏ` when `‖D^{k+1} β_{μν}‖ ≤ B`. -/
theorem abs_fwdDiff_iter_cubeAverage_probePotential_le {η : ℝ} (hη : 0 < η)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {k : ℕ} (hβ : ∀ μ ν, ContDiff ℝ (k + 1) (β μ ν))
    {B : ℝ} (hB : ∀ μ ν x, ‖iteratedFDeriv ℝ (k + 1) (β μ ν) x‖ ≤ B) (ν ρ : Fin 3)
    (y : ProbeSpace) :
    |Δ_[η • unitVec ρ] ^[k] (cubeAverage η (probePotential η β ν)) y| ≤ 2 * B * η ^ k := by
  have hc : Continuous (probePotential η β ν) :=
    continuous_probePotential η (fun μ ν ↦ (hβ μ ν).continuous) ν
  rw [fwdDiff_iter_cubeAverage η hc]
  refine abs_cubeAverage_le hη (fun x ↦ ?_) y
  rw [probePotential_eq_neg_sum, fwdDiff_iter_const_smul, fwdDiff_iter_finsetSum, Pi.smul_apply,
    Finset.sum_apply, abs_zsmul, abs_neg, abs_one, one_smul]
  calc |∑ μ ∈ univ.filter (· ≠ ν), Δ_[η • unitVec ρ] ^[k] (centeredDiff η μ (β μ ν)) x|
      ≤ ∑ μ ∈ univ.filter (· ≠ ν), |Δ_[η • unitVec ρ] ^[k] (centeredDiff η μ (β μ ν)) x| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _μ ∈ univ.filter (· ≠ ν), B * η ^ k :=
        sum_le_sum fun μ _ ↦ abs_fwdDiff_iter_centeredDiff_le hη (hβ μ ν) (hB μ ν) μ ρ x
    _ = 2 * B * η ^ k := by rw [sum_const, card_filter_ne_fin_three, nsmul_eq_mul]; ring

theorem support_cubeAverage_probePotential_subset {η : ℝ} (hη : 0 ≤ η)
    {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {a b : ProbeSpace}
    (hsupp : ∀ μ ν, support (β μ ν) ⊆ Icc a b) (ν : Fin 3) :
    support (cubeAverage η (probePotential η β ν)) ⊆
      Icc (fun μ ↦ a μ - η) (fun μ ↦ b μ + η) := by
  have h1 : support (probePotential η β ν) ⊆
      Icc (fun μ ↦ a μ - η / 2) (fun μ ↦ b μ + η / 2) := by
    intro y hy
    have : ∃ μ ∈ univ.filter (· ≠ ν), centeredDiff η μ (β μ ν) y ≠ 0 := by
      by_contra h
      push Not at h
      exact hy (by simp only [probePotential]; rw [sum_eq_zero h, neg_zero])
    obtain ⟨μ, -, hμ⟩ := this
    exact support_centeredDiff_subset hη μ (hsupp μ ν) hμ
  intro y hy
  obtain ⟨h2, h3⟩ := support_cubeAverage_subset h1 hy
  exact ⟨fun μ ↦ by have := h2 μ; dsimp only at this ⊢; linarith,
    fun μ ↦ by have := h3 μ; dsimp only at this ⊢; linarith⟩

/-! ### The midpoint transform -/

/-- **The midpoint transform of the probe**
`h_{η,ν}(K) = η³ ∑_{y ∈ ηℤ³ + ηe_ν/2} a⁰_{η,ν}(y) e^{-iK·y}`, `a⁰_{η,ν} = J_η a'_{η,ν}`. -/
def probeTransform (η : ℝ) (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (ν : Fin 3) (K : ProbeSpace) :
    ℂ :=
  sampledFourier η ((η / 2) • unitVec ν) K fun y ↦ (cubeAverage η (probePotential η β ν) y : ℂ)

theorem fwdDiff_iter_ofReal {h : ProbeSpace} (g : ProbeSpace → ℝ) (k : ℕ) (y : ProbeSpace) :
    Δ_[h] ^[k] (fun x ↦ (g x : ℂ)) y = ((Δ_[h] ^[k] g y : ℝ) : ℂ) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', fwdDiff, fwdDiff, ih, ih]
    push_cast
    rfl

/-- **The midpoint transform decays uniformly in the mesh** ([PR1] eq:response-midpoint-decay):
if the `β_{μν}` are `C^{j+1}`, supported in the cube `[a, a + D]`, with first and `(j+1)`-th
derivatives at most `B`, then for `0 < η ≤ 1` and `|η K_μ| ≤ π`,
`|h_{η,ν}(K)| ≤ π^j (D + j + 3)³ · 2B · (1 + ‖K‖)^{-j}`, `‖K‖` the sup norm. -/
theorem norm_probeTransform_le {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {j : ℕ}
    (hβ : ∀ μ ν, ContDiff ℝ (j + 1) (β μ ν)) {a : ProbeSpace} {D : ℝ} (hD : 0 ≤ D)
    (hsupp : ∀ μ ν, support (β μ ν) ⊆ Icc a (fun μ ↦ a μ + D)) {B : ℝ}
    (hB₁ : ∀ μ ν x, ‖iteratedFDeriv ℝ 1 (β μ ν) x‖ ≤ B)
    (hB : ∀ μ ν x, ‖iteratedFDeriv ℝ (j + 1) (β μ ν) x‖ ≤ B) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (ν : Fin 3) {K : ProbeSpace} (hK : ∀ μ, |η * K μ| ≤ Real.pi) :
    ‖probeTransform η β ν K‖ ≤
      Real.pi ^ j * (D + j + 3) ^ 3 * (2 * B) * ((1 + ‖K‖) ^ j)⁻¹ := by
  set v : ProbeSpace → ℂ := fun y ↦ (cubeAverage η (probePotential η β ν) y : ℂ)
  have hsv : support v ⊆ Icc (fun μ ↦ a μ - η) (fun μ ↦ a μ + D + η) := fun y hy ↦
    support_cubeAverage_probePotential_subset hη.le hsupp ν
      (by simpa [v, mem_support, Complex.ofReal_eq_zero] using hy)
  have hab : (fun μ ↦ a μ - η) ≤ fun μ ↦ a μ + D + η := fun μ ↦ by dsimp only; linarith
  have hℓ : ∀ μ, (fun μ ↦ a μ + D + η) μ - (fun μ ↦ a μ - η) μ ≤ D + 2 := fun μ ↦ by
    dsimp only; linarith
  have hA : ∀ y, ‖v y‖ ≤ 2 * B := fun y ↦ by
    have h := abs_fwdDiff_iter_cubeAverage_probePotential_le hη (k := 0)
      (fun μ ν ↦ (hβ μ ν).of_le (by exact_mod_cast Nat.le_add_left 1 j)) hB₁ ν ν y
    simpa [v, Complex.norm_real] using h
  have hAj : ∀ μ y, ‖(Δ_[η • Pi.single μ 1] ^[j] v) y‖ ≤ 2 * B * η ^ j := fun μ y ↦ by
    have h := abs_fwdDiff_iter_cubeAverage_probePotential_le hη hβ hB ν μ y
    rw [fwdDiff_iter_ofReal, Complex.norm_real, Real.norm_eq_abs]
    exact h
  have h := norm_sampledFourier_le_of_fwdDiff (θ := (η / 2) • unitVec ν) (K := K) hab hℓ hsv hA
    hAj hη hη1 hK
  rw [Fintype.card_fin, show D + 2 + j + 1 = D + j + 3 by ring] at h
  exact h

end AbelianGauge
