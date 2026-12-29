/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGauge
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageKernel
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour

/-!
# Scalar estimates for contour kernels and physical adjoint coercivity

The identity-transport contour kernel gives an averaging kernel near the axial cell sum,
with a positive cell lower bound under small plaquettes
(`exists_isCellAverage_gaugeAverageKernel`). The pointwise estimates below apply the scalar
operator bounds of `MultiscaleGauge` to this kernel.

`exists_isCellAverage_gaugeAverageKernel_map` proves uniform cell coercivity when a unitary
representation is applied to the original level transports before their contour mean.
`exists_isCellAverage_gaugeAverageKernel_adjointColour` discharges the representation bound
in trace-orthonormal coordinates. Its kernel is the physical gauge-function average, as proved
by `towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec` in `GaugeFunctionLevelLinear`.

The physical mixed scalar endpoint (52.14) is proved in
`MultiscaleGaugeMixed.exists_mixed_adjointColour_bounds_of_plaquette`.
Both actual Landau bounds (52.20) and their source varying-coupling instance are proved in
`MultiscaleGaugeLandau`.

-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

section Mono

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

omit [DecidableEq κ] in
/-- **An averaging of the cells is one for every smaller lower bound.** -/
theorem IsCellAverage.mono {γ γ' : ℝ} (h : IsCellAverage L k Ω U Q a γ) (hγ : γ' ≤ γ) :
    IsCellAverage L k Ω U Q a γ' :=
  ⟨h.supp, h.norm_apply_le, fun v c hc ↦ le_trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hγ (by positivity)) (sum_nonneg fun _ _ ↦ by positivity))
    (h.cell v c hc)⟩

end Mono

section GaugeAverage

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- Uniform cell coercivity for a representation of the original background transports.
Only positive-layer corners need plaquette control: a layer-zero cell is a singleton and
its contour average is the identity. Constants precede volume, depth, domains and contours. -/
theorem exists_isCellAverage_gaugeAverageKernel_map_of_pos_layer {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ₁ ε₁ : ℝ, 0 < γ₁ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c → 0 < layer k Ω c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * ε₀) ∧
        IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a
          γ₁ := by
  set d := Fintype.card ι
  set mm := min (2 / (d : ℝ)) a
  have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos
  have hmm : 0 < mm := lt_min (by positivity) ha
  set γ₁ := cellBound d (1 / 2) a 0 / 4
  have hγ₁ : 0 < γ₁ := div_pos (cellBound_one_pos ha) (by norm_num)
  set Cd := Cρ * gaugeAverageConst d
  have hCd : 0 ≤ Cd := by simp only [Cd, gaugeAverageConst]; positivity
  set κ' := Real.pi * (d + 1) * (2 * d + 3)
  set ε₁ := min (min 1 (mm / (8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1)))) (1 / (3 * (432 * κ' ^ 2)))
  have hε₁ : 0 < ε₁ := lt_min (lt_min one_pos (by positivity)) (by positivity)
  refine ⟨γ₁, ε₁, hγ₁, hε₁, fun N K _ k Ω hgeom hkK hN o ho ho' F hF U ε₀ hε₀ hε₀1 hU ↦ ?_⟩
  have hε1 : ε₀ ≤ 1 := hε₀1.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε₀ ≤ mm / (8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1)) :=
    hε₀1.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε₀ ≤ 1 / (3 * (432 * κ' ^ 2)) := hε₀1.trans (min_le_right _ _)
  have hC : 432 * (Real.pi * (d + 1) * (2 * d + 3)) ^ 2 * ε₀ ≤ 1 / 3 := by
    have hκ : 0 < 432 * κ' ^ 2 := by positivity
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (432 * κ' ^ 2))] at hε3
    simp only [κ'] at hε3 ⊢
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  have hM : IsAveragingKernel o L k Ω (ρ ∘ U)
      (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ) (Cd * ε₀) := by
    refine ⟨fun c x ↦ norm_gaugeAverageKernel_le_one F k Ω U c x ρ, fun c hc ↦ ?_⟩
    by_cases h0 : layer k Ω c = 0
    · refine ⟨1, fun x hx ↦ ?_⟩
      have hlx : layer k Ω x = 0 := by
        rw [← layer_layerCorner hgeom.one_le hgeom.nested hgeom.block x, hx, h0]
      have hxx : layerCorner L k Ω x = x := by
        ext μ
        simp [layerCorner, hlx, blockCorner]
      have hxc : x = c := hxx.symm.trans hx
      subst x
      have ht : layerTransport o L k Ω (ρ ∘ U) c = 1 := by
        have he : (fun μ ↦ (((c μ - layerCorner L k Ω c μ).val : ℕ) : ℤ)) = 0 := by
          funext μ
          simp [hc]
        rw [layerTransport, he, axialWord_zero, pathHolonomy_nil]
      rw [gaugeAverageKernel, h0, contourFrame_zero, ht]
      simp only [OneMemClass.coe_one, one_mul, sub_self, norm_zero]
      exact mul_nonneg hCd hε₀
    · simpa only [Cd, gaugeAverageConst, mul_assoc] using
        exists_norm_gaugeAverageKernel_sub_le_map ρ hCρ hρ hF hgeom hkK hL hN
          ho ho' hε₀ hC hc (hU c hc (Nat.pos_of_ne_zero h0))
  have hQU : ∀ c, layerCorner L k Ω c = c → ∀ p,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε₀ / layerScale L k Ω c ^ 2 := by
    intro c hc p hp
    by_cases h0 : layer k Ω c = 0
    · obtain ⟨j, -, hj, -⟩ := hp
      simp only [h0, pow_zero] at hj
      omega
    · have hp' : torusDist p.site c ≤
          4 * (Fintype.card ι + 1) * L * layerScale L k Ω c := by
        refine (torusDist_site_le_of_inCornerBox hp).trans ?_
        have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
        have hd : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι + 1) * L := by
          nlinarith only [hLR, (Nat.cast_nonneg (Fintype.card ι) :
            (0 : ℝ) ≤ Fintype.card ι)]
        rw [layerScale]
        push_cast
        exact mul_le_mul_of_nonneg_right hd (by positivity)
      have he : plaquetteHolonomy (Pi.single · 1) (ρ ∘ U) p =
          ρ (plaquetteHolonomy (Pi.single · 1) U p) := by
        rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy,
          map_pathHolonomy]
      rw [he]
      exact (hρ _).trans ((mul_le_mul_of_nonneg_left
        (hU c hc (Nat.pos_of_ne_zero h0) p hp') hCρ).trans_eq (by ring))
  have hQ := hM.isCellAverage hgeom ho ho' (mul_nonneg hCρ hε₀) hQU
    (θ := 1 / 2) (by norm_num) (by norm_num) ha.le
  have hγ : γ₁ ≤ cellBound d (1 / 2) a (Cρ * ε₀) / 2 - a * (Cd * ε₀) ^ 2 := by
    have hsq : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    have h2 : ε₀ ^ 2 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1) ≤ mm / 8 := by
      have := mul_le_mul_of_nonneg_right (hsq.trans hε2) (by positivity :
        (0 : ℝ) ≤ 8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have h4 : 0 ≤ (d : ℝ) ^ 3 * Cρ ^ 2 * ε₀ ^ 2 := by positivity
    have h5 : 0 ≤ ε₀ ^ 2 := sq_nonneg _
    have key : (d : ℝ) ^ 3 * Cρ ^ 2 * ε₀ ^ 2 / 2 + a * (Cd * ε₀) ^ 2 ≤ mm / 8 := by
      rw [mul_pow]
      nlinarith
    calc γ₁ = mm / 8 := by simp only [γ₁, cellBound, mm]; ring
      _ ≤ mm / 4 - ((d : ℝ) ^ 3 * Cρ ^ 2 * ε₀ ^ 2 / 2 + a * (Cd * ε₀) ^ 2) := by linarith
      _ = cellBound d (1 / 2) a (Cρ * ε₀) / 2 - a * (Cd * ε₀) ^ 2 := by
          simp only [cellBound, mm]; ring
  refine ⟨?_, hQ.mono ?_⟩
  · simpa only [Cd, gaugeAverageConst, mul_assoc] using hM
  · simpa only [Cd, gaugeAverageConst, mul_assoc, mul_pow] using hγ

/-- Uniform represented cell coercivity from plaquette control near every corner. -/
theorem exists_isCellAverage_gaugeAverageKernel_map {B : Type*} [CStarAlgebra B]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ₁ ε₁ : ℝ, 0 < γ₁ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε₀ / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * ε₀) ∧
        IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a
          γ₁ := by
  obtain ⟨γ, ε, hγ, hε, h⟩ :=
    exists_isCellAverage_gaugeAverageKernel_map_of_pos_layer ι κ ρ hCρ hρ hL ha
  exact ⟨γ, ε, hγ, hε, fun N K _ k Ω hg hk hN o ho ho' F hF U ε₀ hε₀ hε₁ hU ↦
    h N K k Ω hg hk hN o ho ho' F hF U ε₀ hε₀ hε₁ (fun c hc _ ↦ hU c hc)⟩

/-- The identity-transport contour kernel is an averaging kernel and an averaging of the cells
under small
plaquettes near the corners.
For `L ≥ 2` and `a > 0` there are `γ₁ > 0` and `ε₁ > 0` such that on the finest torus
`(ℤ/L^K N)^ι`, `2 ((2 d + 3) L + 1) ≤ L N`, for every multiscale geometry of depth `k ≤ K` and
every gauge field whose plaquettes within `4 (d + 1) L ℓ(c)` of each corner `c` are within
`ε₀ ℓ(c)^{-2}` of `1`, `ε₀ ≤ ε₁`, the gauge average over any choice of contours is an averaging
kernel within `C_d ε₀` of the axial cell sum and an averaging of the cells with lower bound
`γ₁`. -/
theorem exists_isCellAverage_gaugeAverageKernel [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ₁ ε₁ : ℝ, 0 < γ₁ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε₀ / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω U (gaugeAverageKernel L N K F k Ω U)
          (gaugeAverageConst (Fintype.card ι) * ε₀) ∧
        IsCellAverage L k Ω U (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a
          γ₁ := by
  have h := exists_isCellAverage_gaugeAverageKernel_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    zero_le_one (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp, one_mul] at h
  delta _root_.id at h
  exact h

/-- Uniform coercivity of the physical gauge-function average in trace-orthonormal
coordinates. The representation bound is proved, rather than assumed; the lattice field
satisfies only the original plaquette smallness. The kernel is identified with the original
self-adjoint averaging tower by `towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec` in
`GaugeFunctionLevelLinear`. -/
theorem exists_isCellAverage_gaugeAverageKernel_adjointColour {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    let Cρ := 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖
    ∃ γ₁ ε₁ : ℝ, 0 < γ₁ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₀ / layerScale L k Ω c ^ 2) →
      IsAveragingKernel o L k Ω (ρ ∘ U)
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)
          (Cρ * gaugeAverageConst (Fintype.card ι) * ε₀) ∧
        IsCellAverage L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a
          γ₁ := by
  dsimp only
  exact exists_isCellAverage_gaugeAverageKernel_map ι κ
    (selfAdjoint.adjointColour b τ hτ hb)
    (mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity))
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb) hL ha

/-- Scalar analogues of the first two bounds of (3.42), with the identity-transport contour kernel,
under the regularity condition (3.35) (T. Bałaban, CMP 99 (1985) (3.19), (3.42),
Corollaries 3.5–3.6). For every `L ≥ 2` and `a > 0` there are `B`, `δ' > 0`, `ϱ₀`, `α₀ > 0` and
`ε₁ > 0` such that on the finest torus `(ℤ/L^K N)^ι` of the tower, `2 ((2 d + 3) L + 1) ≤ L N`,
for every multiscale geometry of depth `k ≤ K` separated by `ϱ₀` and every gauge field whose
plaquettes within `4 (d + 1) L ℓ(c)` of each corner `c` are within `ε₀ ℓ(c)^{-2}` of `1`,
`ε₀ ≤ ε₁`, and which near each site `x`, in some gauge, has its links within `3 R₀ ℓ(x)` within
`α ℓ(x)⁻¹` of `1` and its divergence there within `α ℓ(x)⁻²` of `0`, `α + C_d ε₀ ≤ α₀`, the
operator `G'(U)` with the gauge average over any choice of contours satisfies
`‖(G'(U) f)(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀` and `‖(D_U G'(U) f)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀`
for `f` on the cell of a corner `c`, `‖f‖ ≤ m₀`. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverage_le_map {A : Type*} [CStarAlgebra A]
    (ρ : unitary A →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary A, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : A) - 1‖) [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ α₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < α₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α + Cρ * gaugeAverageConst (Fintype.card ι) * ε₀ ≤ α₀ →
      (∀ x : ι → ZMod (towerSize L N K), ∃ g : (ι → ZMod (towerSize L N K)) →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g (ρ ∘ U) l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g (ρ ∘ U)) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *ᵥ
          f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ ((multiscaleOperator L k Ω (ρ ∘ U)
          (cellKernelMatrix L k Ω (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x ρ)) a)⁻¹ *ᵥ
            f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  obtain ⟨γ₁, ε₁, hγ₁, hε₁, hcell⟩ := exists_isCellAverage_gaugeAverageKernel_map ι κ ρ hCρ hρ hL ha
  obtain ⟨B, δ', ϱ₀, α₀, hB, hδ', hα₀, hmain⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le ι κ hL ha hγ₁
  refine ⟨B, δ', ϱ₀, α₀, ε₁, hB, hδ', hα₀, hε₁, fun N K _ k Ω hgeom hkK hN hsep o ho ho' F hF U ε₀
    hε₀ hε₀1 hU α hα hαδ hloc c hc f m₀ hfc hm x ↦ ?_⟩
  obtain ⟨hM, hQ⟩ := hcell N K k Ω hgeom hkK hN o ho ho' F hF U ε₀ hε₀ hε₀1 hU
  exact hmain (towerSize L N K) k Ω hgeom hsep o ho ho' (ρ ∘ U) _ (Cρ * gaugeAverageConst _ * ε₀) hM
    (mul_nonneg (mul_nonneg hCρ (by simp only [gaugeAverageConst]; positivity)) hε₀) hQ α hα
    hαδ hloc c hc f m₀ hfc hm x

/-- The identity representation specialization, with its original statement. -/
theorem exists_norm_inv_multiscaleOperator_gaugeAverage_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B δ' ϱ₀ α₀ ε₁ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < α₀ ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (ε₀ : ℝ), 0 ≤ ε₀ → ε₀ ≤ ε₁ →
      (∀ c, layerCorner L k Ω c = c →
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site c ≤ 4 * (Fintype.card ι + 1) * L * layerScale L k Ω c →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α + gaugeAverageConst (Fintype.card ι) * ε₀ ≤ α₀ →
      (∀ x : ι → ZMod (towerSize L N K), ∃ g : (ι → ZMod (towerSize L N K)) →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (f : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField f y‖ ≤ m₀) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U
          (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω U)) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  have h := exists_norm_inv_multiscaleOperator_gaugeAverage_le_map ι κ
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
    zero_le_one (fun _ ↦ (one_mul _).ge) hL ha
  simp only [MonoidHom.coe_id, Function.id_comp, one_mul] at h
  delta _root_.id at h
  exact h

end GaugeAverage

end LatticeGauge.Multiscale
