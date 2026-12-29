/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefect
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGauge

/-!
# Gauge covariance of the multiscale slice of the `1`-forms

A gauge transformation `g` acts on the fields by `(g w)(x) = g(x) w(x)` (`gaugeField`), on the
`1`-forms and on the plaquette rows at their base site, and on the gauge fields by
`U^g(x, μ) = g(x) U(x, μ) g(x + e_μ)⁻¹` (`gaugeLink`). The objects of the multiscale slice at a
gauge field `U` (T. Bałaban, CMP 99 (1985), 389, (3.16)–(3.21), read on the carrier's covariant
model of the averages: straight lines and axial transports) are covariant:

* the covariant difference `D(U)` (`torusDiffMatrix_gaugeTransform_mulVec`, `MultiscaleGauge`);
* the covariant curl `C(U)` (`covariantCurlMatrix_gaugeLink_mulVec`), whence its energy is
  invariant (`sum_norm_covariantCurlMatrix_gaugeLink_mulVec_sq`);
* the block and straight transports (`blockTransport_gaugeLink`, `lineTransport_gaugeLink`) and
  the line sums of the levels, `Q_j(U^g)(g v)(y, μ) = g(y) Q_j(U) v (y, μ)`
  (`levelLineSum_gaugeLink`), whence the averaging energy is invariant
  (`lineAverageEnergy_gaugeLink`);
* the covariant cell sums, `∑_{cell c} T^g(x) (g w)(x) = g(c) ∑_{cell c} T(x) w(x)`
  (`sum_layerTransport_gaugeLink_gaugeField`), whence `N(Q'(U^g)) = g N(Q'(U))`
  (`forall_sum_layerTransport_gaugeLink_gaugeField_eq_zero_iff`).

Consequently **the slice inequality** (the hypothesis `hP` of
`Matrix.sum_mul_norm_sq_le_gaugeFixed_of_defect`, with a weight on the bonds) **holds at `U` as
soon as it holds at a gauge transform `U^g`** (`exists_slice_of_gaugeLink`). This is the first
step of the covariant multiscale slice at a regular background (route R3 of the CMP 99b block),
whose local slices are taken in the local gauges of `exists_local_gauge_of_norm_plaquette_le`.

The averages here are the covariant model, weaker than the averages of CMP 99 (3.13)–(3.19) in the
object; the covariance holds for every gauge field and every gauge transformation.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The curl -/

/-- **The covariant curl as a colour vector**: `(C(U) A)(x, (μ, ν)) =
(U(x, μ) A(x + e_μ, ν) - A(x, ν)) - (U(x, ν) A(x + e_ν, μ) - A(x, μ))`. -/
theorem euclideanField_covariantCurlMatrix_mulVec
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (μ ν : ι) :
    euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ A) (x, (μ, ν)) =
      ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)) -
        ((U ⟨x, ν⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single ν 1, μ)) -
          euclideanField A (x, μ)) := by
  ext i
  have h1 := congrArg (fun z : 𝔼 ↦ z i) (euclideanField_transportShift_mulVec
    (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)) U μ (fun r ↦ A ((r.1, ν), r.2)) x)
  have h2 := congrArg (fun z : 𝔼 ↦ z i) (euclideanField_transportShift_mulVec
    (fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)) U ν (fun r ↦ A ((r.1, μ), r.2)) x)
  simp only [euclideanField, PiLp.toLp_apply] at h1 h2
  simp only [euclideanField, PiLp.toLp_apply, PiLp.sub_apply, covariantCurlMatrix_mulVec,
    covariantStep, sub_mulVec, one_mulVec, Pi.sub_apply]
  rw [h1, h2]

/-- **Covariance of the curl**: `C(U^g) (g A) = g (C(U) A)`, the `1`-forms and the plaquette rows
transformed at their base site. -/
theorem covariantCurlMatrix_gaugeLink_mulVec (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    covariantCurlMatrix (Pi.single · 1) (gaugeLink g U) *ᵥ
        gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) A =
      gaugeField (fun p : (ι → ZMod n) × (ι × ι) ↦ g p.1)
        (covariantCurlMatrix (Pi.single · 1) U *ᵥ A) := by
  refine eq_of_euclideanField_eq fun p ↦ ?_
  obtain ⟨x, μ, ν⟩ := p
  rw [euclideanField_gaugeField (fun p : (ι → ZMod n) × (ι × ι) ↦ g p.1),
    euclideanField_covariantCurlMatrix_mulVec, euclideanField_covariantCurlMatrix_mulVec]
  simp only [euclideanField_gaugeField, gaugeLink, gaugeTransform_apply, LatticeLink.target_mk,
    coe_unitary_mul_apply, coe_unitary_inv_apply_apply, map_sub]

/-- **The curl energy is gauge invariant**: `‖C(U^g) (g A)‖ = ‖C(U) A‖`. -/
theorem sum_norm_covariantCurlMatrix_gaugeLink_mulVec_sq
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (gaugeLink g U) *ᵥ
        gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) A) p‖ ^ 2 =
      ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 := by
  rw [covariantCurlMatrix_gaugeLink_mulVec]
  have h := sum_norm_gaugeField_sq_mul (fun p : (ι → ZMod n) × (ι × ι) ↦ g p.1)
    (covariantCurlMatrix (Pi.single · 1) U *ᵥ A) (fun _ ↦ (1 : ℝ))
  simpa only [mul_one] using h

/-! ### The transports and the line sums -/

omit [Fintype ι] [DecidableEq κ] in
/-- **The block transports are conjugated by the frames at the corner and at the site.** -/
theorem blockTransport_gaugeLink [Finite ι] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (j : ℕ) (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (x : ι → ZMod n) :
    blockTransport o L j (gaugeLink g U) x =
      g (blockCorner L j x) * blockTransport o L j U x * (g x)⁻¹ := by
  cases nonempty_fintype ι
  rw [blockTransport, pathHolonomy_gaugeTransform, ← blockTransport]
  congr 3
  rw [pathEnd_axialWord_of_nodup ho ho', sum_zsmul_single_one]
  funext μ
  simp

omit [Fintype ι] [NeZero n] [DecidableEq κ] in
/-- **The straight transports are conjugated by the frames at their two ends.** -/
theorem lineTransport_gaugeLink (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (x : ι → ZMod n) (μ : ι) (t : ℕ) :
    lineTransport (gaugeLink g U) x μ t =
      g x * lineTransport U x μ t * (g (x + t • (Pi.single μ 1 : ι → ZMod n)))⁻¹ := by
  rw [lineTransport, pathHolonomy_gaugeTransform, ← lineTransport, pathEnd_replicate]

omit [DecidableEq κ] in
/-- **Covariance of the line sums of the levels**:
`Q_j(U^g)(g v)(y, μ) = g(y) Q_j(U) v (y, μ)`. -/
theorem levelLineSum_gaugeLink {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (j : ℕ)
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j (gaugeLink g U) (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) v) y μ =
      (g y : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L j U v y μ) := by
  rw [levelLineSum, levelLineSum, map_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [map_sum]
  refine sum_congr rfl fun t _ ↦ ?_
  have hxy : blockCorner L j x = y := (mem_filter.1 hx).2
  rw [blockTransport_gaugeLink ho ho', lineTransport_gaugeLink, hxy,
    euclideanField_gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1)]
  simp only [coe_unitary_mul_apply, coe_unitary_inv_apply_apply]

omit [DecidableEq κ] in
/-- **The averaging energy is gauge invariant**:
`lineAverageEnergy (U^g) (g v) = lineAverageEnergy U v`. -/
theorem lineAverageEnergy_gaugeLink {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (S : Finset (ι → ZMod n)) (a : ℝ) (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    lineAverageEnergy S o L k Ω (gaugeLink g U) a
        (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) v) =
      lineAverageEnergy S o L k Ω U a v := by
  simp only [lineAverageEnergy, levelLineSum_gaugeLink ho ho', Unitary.norm_map]

/-! ### The cell sums -/

omit [DecidableEq κ] in
/-- **Covariance of the cell sums**: `∑_{cell c} T^g(x) (g w)(x) = g(c) ∑_{cell c} T(x) w(x)`. -/
theorem sum_layerTransport_gaugeLink_gaugeField {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : (ι → ZMod n) × κ → ℂ)
    (c : ι → ZMod n) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω (gaugeLink g U) x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField (gaugeField g w) x) =
      (g c : 𝔼 →L[ℂ] 𝔼) (∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x)) := by
  rw [map_sum]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [layerTransport_gaugeTransform ho ho', (mem_filter.1 hx).2, euclideanField_gaugeField]
  simp only [coe_unitary_mul_apply, coe_unitary_inv_apply_apply]

omit [DecidableEq κ] in
/-- **`N(Q'(U^g)) = g N(Q'(U))`**: the covariant cell sums of `g w` at `U^g` vanish iff those of
`w` at `U` vanish. -/
theorem forall_sum_layerTransport_gaugeLink_gaugeField_eq_zero_iff {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (w : (ι → ZMod n) × κ → ℂ) :
    (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω (gaugeLink g U) x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField (gaugeField g w) x) = 0) ↔
      ∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0 := by
  refine forall_congr' fun c ↦ imp_congr_right fun _ ↦ ?_
  rw [sum_layerTransport_gaugeLink_gaugeField ho ho', ← norm_eq_zero, Unitary.norm_map,
    norm_eq_zero]

/-! ### The slice -/

/-- **The slice inequality is gauge invariant**: if at the gauge transform `U^g` every `1`-form
`v'` has a gauge function `w'` with vanishing covariant cell sums and
`∑_b Γ(b) ‖(v' - D(U^g) w')_b‖² ≤ K (‖C(U^g) (v' - D(U^g) w')‖² + lineAverageEnergy (U^g) …)`,
then the same holds at `U`, with `w = g⁻¹ w'` for `v' = g v`. -/
theorem exists_slice_of_gaugeLink {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (S : Finset (ι → ZMod n)) (a K : ℝ) (Γ : (ι → ZMod n) × ι → ℝ)
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (h : ∀ v' : ((ι → ZMod n) × ι) × κ → ℂ, ∃ w' : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω (gaugeLink g U) x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w' x) = 0) ∧
      ∑ b, Γ b.1 * ‖(v' - torusDiffMatrix (gaugeLink g U) *ᵥ w') b‖ ^ 2 ≤
        K * (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (gaugeLink g U) *ᵥ
            (v' - torusDiffMatrix (gaugeLink g U) *ᵥ w')) p‖ ^ 2 +
          lineAverageEnergy S o L k Ω (gaugeLink g U) a
            (v' - torusDiffMatrix (gaugeLink g U) *ᵥ w')))
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ w : (ι → ZMod n) × κ → ℂ,
      (∀ c, layerCorner L k Ω c = c → ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
          (euclideanField w x) = 0) ∧
      ∑ b, Γ b.1 * ‖(v - torusDiffMatrix U *ᵥ w) b‖ ^ 2 ≤
        K * (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
            (v - torusDiffMatrix U *ᵥ w)) p‖ ^ 2 +
          lineAverageEnergy S o L k Ω U a (v - torusDiffMatrix U *ᵥ w)) := by
  obtain ⟨w', hw', hb⟩ := h (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) v)
  have hw : gaugeField g (gaugeField g⁻¹ w') = w' := gaugeField_gaugeField_inv g w'
  refine ⟨gaugeField g⁻¹ w', ?_, ?_⟩
  · rw [← forall_sum_layerTransport_gaugeLink_gaugeField_eq_zero_iff ho ho' g U, hw]
    exact hw'
  · have hdiff : gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) v -
        torusDiffMatrix (gaugeLink g U) *ᵥ w' =
        gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1)
          (v - torusDiffMatrix U *ᵥ gaugeField g⁻¹ w') := by
      conv_lhs => rw [← hw]
      rw [torusDiffMatrix_gaugeTransform_mulVec]
      refine eq_of_euclideanField_eq fun b ↦ ?_
      simp only [euclideanField_sub, euclideanField_gaugeField, map_sub]
    rw [hdiff, sum_norm_covariantCurlMatrix_gaugeLink_mulVec_sq,
      lineAverageEnergy_gaugeLink ho ho'] at hb
    have hn := sum_norm_gaugeField_sq_mul (fun b : (ι → ZMod n) × ι ↦ g b.1)
      (v - torusDiffMatrix U *ᵥ gaugeField g⁻¹ w') Γ
    have e1 : ∀ z : ((ι → ZMod n) × ι) × κ → ℂ,
        ∑ b, Γ b.1 * ‖z b‖ ^ 2 = ∑ b, ‖z b‖ ^ 2 * Γ b.1 :=
      fun z ↦ sum_congr rfl fun b _ ↦ mul_comm _ _
    have key : ∑ b, Γ b.1 * ‖(v - torusDiffMatrix U *ᵥ gaugeField g⁻¹ w') b‖ ^ 2 =
        ∑ b, Γ b.1 * ‖gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1)
          (v - torusDiffMatrix U *ᵥ gaugeField g⁻¹ w') b‖ ^ 2 := by
      rw [e1, e1, hn]
    rw [key]
    exact hb

end LatticeGauge.Multiscale
