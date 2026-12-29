/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHSource
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLayeredChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapAtPlaquetteProposition

/-!
# The quadratic remainder of the flat chart

Estimate both terms of the remainder at the observation spacing. The change of variables
contributes a second kernel sum with a globally quadratic datum.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]
  [CStarAlgebra A] [FiniteDimensional ℂ A]

attribute [local instance] Multiscale.instDecidableEqLevelBondRows

/-- Use one scale-conversion factor for every order up to `n` when subtracting a
correction estimated at the observation spacing. -/
theorem norm_sub_le_mul_pow_of_le_inv_pow {E : Type*} [SeminormedAddCommGroup E]
    {x y : E} {r s t σ ℓ c : ℝ} {p n : ℕ} (hp : p ≤ n)
    (hc : 1 ≤ c) (hℓ : 0 < ℓ) (hσ : ℓ⁻¹ ≤ c * σ) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hx : ‖x‖ ≤ r * t * (ℓ ^ p)⁻¹) (hy : ‖y‖ ≤ s * t * σ ^ p) :
    ‖x - y‖ ≤ (c ^ n * r + s) * t * σ ^ p := by
  have hs : 0 ≤ σ :=
    (pos_of_mul_pos_right ((inv_pos.mpr hℓ).trans_le hσ) (by linarith)).le
  have hi : (ℓ ^ p)⁻¹ ≤ c ^ n * σ ^ p := by
    rw [← inv_pow]
    exact (pow_le_pow_left₀ (inv_pos.mpr hℓ).le hσ p).trans
      ((mul_pow c σ p).le.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hc hp) (pow_nonneg hs p)))
  exact (norm_sub_le _ _).trans ((add_le_add
    (hx.trans (mul_le_mul_of_nonneg_left hi (mul_nonneg hr ht))) hy).trans_eq (by ring))

omit [FiniteDimensional ℂ A] in
/-- In a real layered chart the derivative datum is self-adjoint as soon as the
chart image is. The linearisation identity transfers reality on the whole chart ball. -/
theorem IsLayeredChart.IsReal.isSelfAdjoint_fderiv_of_isSelfAdjoint_sub
    {N K : ℕ} [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {Φ : ScaledSup (layerCurlScaling A L K N Ω) → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A}
    {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω)} {ρ M η : ℝ}
    (hreal : IsLayeredChart.IsReal Φ H ρ) (hΦ : IsLayeredChart Φ H ρ M η)
    {Z : ScaledSup (layerCurlScaling A L K N Ω)}
    (hZ : ‖Z‖ < min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
    (hs : IsSelfAdjoint (ScaledSup.toFun
      (Z - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H Z)))) :
    IsSelfAdjoint (fderiv ℂ Φ 0 Z) := by
  have hz := mem_ball_zero_iff.mpr hZ
  obtain ⟨hl, hr⟩ := lt_min_iff.mp hZ
  have hη : 0 ≤ η := (norm_nonneg _).trans hΦ.norm_H_le
  have hM : 0 ≤ M := (norm_nonneg _).trans (hΦ.norm_le 0 (Metric.mem_ball_self hΦ.pos))
  have hρ := hΦ.pos
  have hmul := (lt_div_iff₀ (by positivity)).mp hr
  have hd := hΦ.norm_sub_H_linearizingMap_le hz (by linarith only [hmul, norm_nonneg Z])
  have he := hreal.star_apply _ (mem_ball_zero_iff.mpr (hd.trans_lt (by linarith only [hl, hρ])))
  rw [hs.star_eq, ScaledSup.ofFun_toFun, (hΦ.linearizingMap_spec.2 Z hz).1] at he
  exact he.symm

variable (ι L A) in
/-- The three bounds in (165) for the actual difference between the chart image and
the harmonic lift. The two input constants bound the chart argument and the source. -/
theorem exists_norm_sub_towerFlatVariationalH_le_of_source_stencil [Nonempty ι]
    (hL : 2 ≤ L) (D F : ℝ) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Z : ScaledSup (layerCurlScaling A L K N Ω))
        (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (ε : ℝ),
      ‖Z‖ ≤ D * ε → ‖Z‖ < a →
      let Y := ScaledSup.toFun Z
      let S := BondOn (univ : Finset (ι → ZMod (towerSize L N K))) Unit
      let e' := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
      let U' := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      let Q := (levelLineSumMatrix univ o L K Ω
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : S → _)
      (∀ φ : A →ₗ[ℂ] ℂ, flatLandauCodiff Unit o L K Ω *ᵥ
        (fun b : S ↦ φ (Y ⟨b.1.1.1, b.1.1.2⟩)) = 0) →
      (∀ δ, Q *ᵥ δ = 0 → ∑ b : S, star (δ b) •
        (curlAdjointCurl e' U' 1 Y ⟨b.1.1.1, b.1.1.2⟩ + f ⟨b.1.1.1, b.1.1.2⟩) = 0) →
      (∀ l, ‖f l‖ ≤ F * ε ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹) →
      let w := fderiv ℂ (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦
        structureNewCoordC contourFamily U' (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 Z
      let V := ScaledSup.toFun (Z - towerFlatVariationalH A L K N Ω o
        (towerFlatLinearizingMap A L K N Ω o Z)) -
        ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (σ : ℝ),
        (layerScale L K Ω l.site)⁻¹ ≤ L * σ →
        ‖V l‖ ≤ C * ε ^ 2 * σ ∧
        (∀ μ, ‖covariantGrad e' 1 U' V μ l‖ ≤ C * ε ^ 2 * σ ^ 2) ∧
        ‖curlAdjointCurl e' U' 1 V l‖ ≤ C * ε ^ 2 * σ ^ 3 := by
  obtain ⟨G, hG, ϱG, hg⟩ := exists_norm_sub_towerFlatVariationalH_le_of_source ι L A hL
  obtain ⟨B, ρ, ϱH, hB, -, -, hh⟩ :=
    exists_stencil_le_towerFlatVariationalH_of_layerDist ι L hL zero_le_one
  obtain ⟨a, ha, P, hP, _, -, ϱD, -, hd⟩ :=
    towerFlatLinearizingMap_spec_via_isLayeredChart (ι := ι) A L hL
  have hb : 0 ≤ B := by linarith
  refine ⟨a, ha, (L : ℝ) ^ 3 * (G * |F|) + B * (P * D ^ 2) / 4, by positivity,
    max ϱG (max ϱH ϱD), ?_⟩
  intro N K M _ ϱ Ω hϱ hΩ h0 hN o ho ho' Z f ε hZ hZa Y S e' U' Q hr hc hf w V l σ hσ
  obtain ⟨hϱG, hϱH, hϱD⟩ := (show ϱG ≤ ϱ ∧ ϱH ≤ ϱ ∧ ϱD ≤ ϱ from by
    simpa only [max_le_iff] using hϱ)
  let d := towerFlatLinearizingMap A L K N Ω o Z
  let H := ScaledSup.toFun (towerFlatVariationalH A L K N Ω o d)
  let W := Y - ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)
  have he : V + H = W := by
    unfold V W H d Y
    rw [ScaledSup.toFun_sub]
    abel
  have hdl : ‖d‖ ≤ P * D ^ 2 * ε ^ 2 := by
    have hl := ((hd ϱ hϱD N K M Ω hΩ hN o ho ho').2.1 Z
      (mem_ball_zero_iff.mpr hZa)).2.1
    rw [mul_assoc, ← mul_pow]
    exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg Z) hZ 2) hP)
  have h₁ := hg hϱG hΩ h0 o ho ho' Z f (|F| * ε ^ 2) hr hc (fun b ↦ by
    have := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) b.site
    exact (hf b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self F) (sq_nonneg ε)) (by positivity))) l
  have h₂ := hh hϱH hΩ o ho ho' d l.site (le_refl 0) (by positivity : 0 ≤ P * D ^ 2 * ε ^ 2)
    (fun i b ↦ Or.inl (by
      rw [one_mul]
      exact ((norm_le_pi_norm (d i) b).trans (norm_le_pi_norm d i)).trans
        (hdl.trans (le_mul_of_one_le_left (by positivity)
          (le_add_of_nonneg_left (layerDist_nonneg (Nat.cast_nonneg L) _ _))))))
    l (by rw [torusDist_self]; norm_num) σ hσ
  have ht : max (B * (P * D ^ 2 * ε ^ 2)) (0 / 2) / 4 = B * (P * D ^ 2) / 4 * ε ^ 2 := by
    rw [zero_div, max_eq_left (by positivity)]
    ring
  rw [ht] at h₂
  simp only [← mul_assoc G |F|] at h₁
  have step := fun {x y : A} {p : ℕ} (hp : p ≤ 3) ↦
    norm_sub_le_mul_pow_of_le_inv_pow (x := x) (y := y) (s := B * (P * D ^ 2) / 4)
      hp (by exact_mod_cast (by omega : 1 ≤ L)) (layerScale_pos (k := K) (Ω := Ω)
        (NeZero.pos L) l.site)
      hσ (mul_nonneg hG (abs_nonneg F)) (sq_nonneg ε)
  have hv : V l = W l - H l := eq_sub_of_add_eq (congrFun he l)
  have hgrad (μ) : covariantGrad e' 1 U' V μ l =
      covariantGrad e' 1 U' W μ l - covariantGrad e' 1 U' H μ l := by
    rw [← he, covariantGrad_add, add_sub_cancel_right]
  have hcurl : curlAdjointCurl e' U' 1 V l =
      curlAdjointCurl e' U' 1 W l - curlAdjointCurl e' U' 1 H l := by
    rw [← he, curlAdjointCurl_add, add_sub_cancel_right]
  refine ⟨?_, fun μ ↦ ?_, ?_⟩
  · rw [hv]
    have h := step (x := W l) (y := H l) (by decide : 1 ≤ 3)
    simp only [pow_one] at h
    exact h h₁.1 h₂.1
  · rw [hgrad]
    exact step (by decide : 2 ≤ 3) (h₁.2.1 μ) (h₂.2.1 μ)
  · rw [hcurl]
    exact step le_rfl h₁.2.2 h₂.2.2

end LatticeGauge
