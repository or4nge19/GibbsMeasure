/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurlColour
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSynthesis
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInduction
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauBound

/-!
# Colour transport for the Landau curl estimate

Synthesis on each link intertwines the forward shift. Unitarity gives the
backward shift without an extra hypothesis. The half in the matrix formula
removes the double counting of oriented squares.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {X ι A κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- An intertwiner of the individual forward transports sends the colour curl
and its adjoint product to their ambient counterparts on any finite lattice. -/
theorem map_half_curl_mulVec_of_intertwines (e : ι → X)
    (W : LatticeLink X ι → unitary A) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (R : 𝔼 →ₗ[ℂ] A) (hR : ∀ l v, R ((U l : 𝔼 →L[ℂ] 𝔼) v) = unitaryConj (W l) (R v))
    (v : (X × ι) × κ → ℂ) :
    let Y := fun l : LatticeLink X ι ↦ R (euclideanField v (l.site, l.dir))
    let C := covariantCurlMatrix e U
    (∀ x μ ν, R (euclideanField (C *ᵥ v) (x, (μ, ν))) = covariantSquareCurl e W Y x μ ν) ∧
    ∀ l : LatticeLink X ι, R (euclideanField
      ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (l.site, l.dir)) =
        curlAdjointCurl e W 1 Y l := by
  intro Y C
  have hs (l) (z : 𝔼) : R (star (U l : 𝔼 →L[ℂ] 𝔼) z) = unitaryConj (W l)⁻¹ (R z) := by
    have hh := hR l (star (U l : 𝔼 →L[ℂ] 𝔼) z)
    rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem (U l).2, one_apply_eq_self] at hh
    conv_rhs => rw [hh, unitaryConj_inv_unitaryConj]
  have hc (x μ ν) : R (euclideanField (C *ᵥ v) (x, (μ, ν))) =
      covariantSquareCurl e W Y x μ ν := by
    have hh : euclideanField (C *ᵥ v) (x, (μ, ν)) =
        (euclideanField (transportShift e U μ *ᵥ fun q ↦ v ((q.1, ν), q.2)) x -
          euclideanField v (x, ν)) -
        (euclideanField (transportShift e U ν *ᵥ fun q ↦ v ((q.1, μ), q.2)) x -
          euclideanField v (x, μ)) := by
      ext i
      simp only [C, euclideanField, PiLp.toLp_apply, covariantCurlMatrix_mulVec, covariantStep,
        sub_mulVec, one_mulVec, Pi.sub_apply, PiLp.sub_apply]
    rw [hh, euclideanField_transportShift_mulVec, euclideanField_transportShift_mulVec,
      map_sub, map_sub, map_sub, hR, hR, covariantSquareCurl_apply]
    change (unitaryConj (W ⟨x, μ⟩) (Y ⟨x + e μ, ν⟩) - Y ⟨x, ν⟩) -
      (unitaryConj (W ⟨x, ν⟩) (Y ⟨x + e ν, μ⟩) - Y ⟨x, μ⟩) = _
    abel
  refine ⟨hc, fun l ↦ ?_⟩
  let f := fun ν (q : X × κ) ↦ (C *ᵥ v) ((q.1, (l.dir, ν)), q.2)
  have hh : euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) (l.site, l.dir) =
      ∑ ν, (euclideanField (C *ᵥ v) (l.site, (l.dir, ν)) -
        euclideanField ((transportShift e U ν)ᴴ *ᵥ f ν) l.site) := by
    ext i
    simp only [C, euclideanField, PiLp.toLp_apply, half_curl_mulVec_apply_eq_sum_sub,
      WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, f]
  rw [hh, map_sum, curlAdjointCurl_eq, one_pow, inv_one, one_smul]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [map_sub, hc, euclideanField_conjTranspose_transportShift_mulVec, hs]
  exact congrArg (fun z ↦ covariantSquareCurl e W Y l.site l.dir ν -
    unitaryConj (W ⟨l.site - e ν, ν⟩)⁻¹ z) (hc _ _ _)

variable {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (p : κ → A →L[ℂ] ℂ)
  (hp : ∀ i j, p i (b j : A) = if i = j then 1 else 0)

include b hp in
/-- Coordinate form of the curl-curl on a proper invariant colour space. The
analysis maps may be arbitrary continuous extensions of the dual basis. -/
theorem half_curl_mulVec_eq_of_mem (e : ι → X) (W : LatticeLink X ι → unitary A)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))
    (hU : ∀ l i j, (U l : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj (W l) (b j : A)))
    (Y : LatticeLink X ι → A) (hY : ∀ l, Y l ∈ Submodule.span ℂ (𝔤 : Set A)) :
    let C := covariantCurlMatrix e U
    (((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ (fun q ↦ p q.2 (Y ⟨q.1.1, q.1.2⟩)) =
      fun q ↦ p q.2 (curlAdjointCurl e W 1 Y ⟨q.1.1, q.1.2⟩) := by
  intro C
  let R : 𝔼 →ₗ[ℂ] A :=
    { toFun := fun v ↦ ∑ i, v i • (b i : A)
      map_add' := by intros; simp only [PiLp.add_apply, add_smul, sum_add_distrib]
      map_smul' := by
        intros
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hR (l) (v : 𝔼) : R ((U l : 𝔼 →L[ℂ] 𝔼) v) = unitaryConj (W l) (R v) :=
    sum_smul_unitaryConj_of_apply_single b (W l) (hW l) p hp _ (hU l) v
  let v : (X × ι) × κ → ℂ := fun q ↦ p q.2 (Y ⟨q.1.1, q.1.2⟩)
  have hv : (fun l : LatticeLink X ι ↦ R (euclideanField v (l.site, l.dir))) = Y := by
    funext l
    change ∑ i, p i (Y l) • (b i : A) = Y l
    have hl := hY l
    generalize Y l = u at hl ⊢
    induction hl using Submodule.span_induction with
    | mem y hy =>
      let z : 𝔤 := ⟨y, hy⟩
      have hh : ∑ i, ((b.repr z i : ℝ) : ℂ) • (b i : A) = y := by
        simpa only [Complex.coe_smul, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
          using congrArg (fun t : 𝔤 ↦ (t : A)) (b.sum_repr z)
      refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hh
      rw [← hh]
      simp [map_sum, hp]
    | zero => simp
    | add x y _ _ hx hy => simp only [map_add, add_smul, sum_add_distrib, hx, hy]
    | smul a x _ hx => simp only [map_smul, smul_eq_mul, mul_smul, ← smul_sum, hx]
  funext q
  obtain ⟨⟨x, μ⟩, i⟩ := q
  have hh := (map_half_curl_mulVec_of_intertwines e W U R hR v).2 ⟨x, μ⟩
  rw [hv] at hh
  rw [← hh]
  change _ = p i (∑ j, ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ v) ((x, μ), j) • (b j : A))
  simp [map_sum, hp, v]

include b hp in
/-- The colour form of the regular curl estimate. For arbitrary dual
extensions the sum of the operator norms works without a choice of trace
normalisation. -/
theorem norm_euclideanField_half_curl_mulVec_le_of_regular
    {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))
    (hU : ∀ l i j, (U l : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj (W l) (b j : A)))
    (Y : FineField ι A L N K) (hY : ∀ l, (Y l : A) ∈ Submodule.span ℂ (𝔤 : Set A))
    {α S : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S) :
    let reg := domainRegularSet (Pi.single · 1) (plaquetteDivergence (A := A)
      (Pi.single · 1) 1) L (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ
    let w := fun l ↦ (L : ℝ) ^ linkLayer (Pi.single · 1) K Ω l
    let J := ‖ScaledSup.ofFun (covariantGradScaling (Pi.single · 1) W w
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (fun r ↦ w r.1 ^ 2)
      (fun _ ↦ sq_nonneg _)) (fun l ↦ (Y l : A))‖
    let C := covariantCurlMatrix (Pi.single · 1) U
    W ∈ reg → twistField W Y ∈ reg → (∀ l, w l * ‖(Y l : A)‖ ≤ S) →
    ∀ x, ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • (Cᴴ * C)) *ᵥ
      fun q ↦ p q.2 (Y ⟨q.1.1, q.1.2⟩ : A)) x‖ ≤
        (∑ i, ‖p i‖) * ((2 * α + Fintype.card ι * (L : ℝ) ^ 3 *
          (36 * S * J + 50 * S ^ 3 + 10 * S * α)) * (layerScale L K Ω x.1 ^ 3)⁻¹) := by
  intro reg w J C hu hv hval x
  have hw (l) : layerScale L K Ω l.site ≤ w l :=
    layerScale_le_pow_linkLayer (NeZero.pos L) _ _ l
  have hc := LargeField.norm_curlAdjointCurl_le_of_norm_ofFun_covariantGradScaling_le
    (NeZero.pos L) hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱ W Y
    (w := w) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
    (w' := fun r ↦ w r.1 ^ 2) (fun _ ↦ sq_nonneg _)
    (fun r ↦ pow_le_pow_left₀ (layerScale_pos (NeZero.pos L) _).le (hw r.1) _)
    hα hS (show 0 ≤ J from norm_nonneg _) hu hv
    (fun l ↦ (mul_le_mul_of_nonneg_right (hw l) (norm_nonneg _)).trans (hval l))
    le_rfl ⟨x.1, x.2⟩
  rw [half_curl_mulVec_eq_of_mem b p hp (Pi.single · 1) W U hW hU (fun l ↦ (Y l : A)) hY]
  rw [sum_mul]
  exact (norm_euclideanField_le_sum _ _).trans (sum_le_sum fun i _ ↦
    ((p i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))

end LatticeGauge.Multiscale
