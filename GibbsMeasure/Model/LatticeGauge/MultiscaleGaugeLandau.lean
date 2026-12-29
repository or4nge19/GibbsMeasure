/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeMixed
public import GibbsMeasure.Model.LatticeGauge.CovariantLieAlgebra
public import GibbsMeasure.Model.LatticeGauge.MultiscaleProjection
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauBound
public import GibbsMeasure.Model.LatticeGauge.LandauGauge
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GramProjectionWeight

/-!
# The mixed scalar bounds through the actual Landau projection

The weighted cell sums and coarse contraction preserve one logarithmic weight through
the correction in the existing `multiscaleLandauProjection`. Both mixed bounds retain the
printed (52.20) constants on every periodic volume. The source varying coupling has the
same projection and composed inverse. The native `multiscaleLandauGauge` obeys the weighted
covariant curl norm bound (44.5); its domain-regularity corollary is in
`MultiscaleGaugeRegular`.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

/-- On the whole torus, reading the inverse on `univ` just changes its index type. -/
theorem inv_multiscaleOperatorOn_univ_mulVec
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (f : (ι → ZMod n) × κ → ℂ) :
    (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ (fun y ↦ f y.1) =
      fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) y.1 := by
  classical
  let e : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ≃
      (ι → ZMod n) × κ := Equiv.subtypeUnivEquiv (fun x ↦ mem_univ x.1)
  change ((multiscaleOperator L k Ω U Q a).submatrix e e)⁻¹ *ᵥ (f ∘ e) = _
  rw [inv_submatrix_equiv, submatrix_mulVec_equiv]
  rfl

/-- Reading the native Landau gauge function on the whole torus gives the composed
scalar inverse and actual Landau projection on the original field space. -/
theorem multiscaleLandauGauge_univ_mulVec
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (h : (((ι → ZMod n) × ι) × κ) → ℂ) :
    (multiscaleLandauGauge univ L k Ω U Q a *ᵥ h) =
      fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ
        (fun p ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
          (fun z ↦ ((torusDiffMatrix U)ᴴ *ᵥ h) z.1)) ⟨p, mem_univ _⟩)) y.1 := by
  classical
  rw [multiscaleLandauGauge]
  simp only [← mulVec_mulVec, conjTranspose_submatrix]
  exact inv_multiscaleOperatorOn_univ_mulVec U Q a
    (fun p ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
      (fun z ↦ ((torusDiffMatrix U)ᴴ *ᵥ h) z.1)) ⟨p, mem_univ _⟩)

/-- The actual Landau correction, read on the original periodic field space. This is the
algebraic identity used in rs17 (52.19), for every background and every cell matrix. -/
theorem inv_mulVec_multiscaleLandauProjection_univ
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (f : (ι → ZMod n) × κ → ℂ) :
    let G := (multiscaleOperator L k Ω U Q a)⁻¹
    let A := averageOn univ L k Ω Q
    let K := (cornerGreenSq univ L k Ω U Q a)⁻¹
    G *ᵥ (fun p ↦ (multiscaleLandauProjection univ L k Ω U Q a *ᵥ
        (fun y ↦ f y.1)) ⟨p, mem_univ _⟩) =
      G *ᵥ f - G *ᵥ (G *ᵥ (fun p ↦ (Aᴴ *ᵥ
        (K *ᵥ (A *ᵥ (fun y ↦ (G *ᵥ f) y.1)))) ⟨p, mem_univ _⟩)) := by
  classical
  dsimp only
  simp only [multiscaleLandauProjection, sub_mulVec, one_mulVec, ← mulVec_mulVec,
    inv_multiscaleOperatorOn_univ_mulVec]
  rw [← mulVec_sub]
  congr 1
  funext p
  change f p - _ = f p - _
  congr 1
  exact congrFun (inv_multiscaleOperatorOn_univ_mulVec U Q a
    (fun p ↦ ((averageOn univ L k Ω Q)ᴴ *ᵥ ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ
      (averageOn univ L k Ω Q *ᵥ fun y ↦ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) y.1)))
        ⟨p, mem_univ _⟩)) ⟨p, mem_univ _⟩

/-- Weighted contraction through a cell sum, a coarse kernel and the adjoint sum.
This reduces rs17 (52.17) to the displayed coarse decay; the actual contour inverse
is supplied by `exists_landau_adjointColour_bounds_explicit_of_plaquette`. -/
theorem norm_averageOn_conjTranspose_mulVec_inv_mulVec_le_of_weight
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y)
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {K : Matrix (CornerIndex L k Ω univ κ) (CornerIndex L k Ω univ κ) ℂ}
    {B β t A : ℝ} (hB : 0 ≤ B) (hβ : 0 < β) (ht : 0 ≤ t) (htβ : t ≤ β / 2)
    (hK : ∀ i j, ‖K i j‖ * (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
      Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B * Real.exp (-(β * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω i.1.1 j.1.1)))
    (hrate : (2 * Fintype.card ι + 4) * Real.log L ≤ β / 2 / 2 * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ β / 2 / 2 / 2 * (ϱ - 1))
    (w : (ι → ZMod n) → ℝ)
    (hw : ∀ x y, w x ≤ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x y + w y)
    (hA : 0 ≤ A) (u : (ι → ZMod n) × κ → ℂ)
    (hu : ∀ x, ‖euclideanField u x‖ ≤ A * Real.exp (-(t * w x))) (x : ι → ZMod n) :
    let J := B * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
      (Fintype.card κ * layerSumConst (Fintype.card ι) L (β / 2 / 2))
    let T := averageOn univ L k Ω Q
    layerScale L k Ω x ^ 4 * ‖euclideanField
      (fun p ↦ (Tᴴ *ᵥ (K *ᵥ (T *ᵥ fun y ↦ u y.1))) ⟨p, mem_univ _⟩) x‖ ≤
        (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * Fintype.card ι) * J * A *
          Real.exp (-(t * w x)) := by
  classical
  let J := B * (L : ℝ) ^ (Fintype.card ι + 4) * (L : ℝ) ^ Fintype.card ι *
    (Fintype.card κ * layerSumConst (Fintype.card ι) L (β / 2 / 2))
  have hJ : 0 ≤ J := by
    dsimp only [J]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _))
  let T := averageOn univ L k Ω Q
  let z := T *ᵥ fun y ↦ u y.1
  let C := Fintype.card κ * A * Real.exp (t * Fintype.card ι)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hz (i : CornerIndex L k Ω univ κ) :
      ‖z i‖ ≤ C * layerScale L k Ω i.1.1 ^ Fintype.card ι *
        Real.exp (-(t * w i.1.1)) :=
    norm_averageOn_mulVec_le_of_weight hgeom hsupp hent univ hA ht w hw
      (fun y ↦ u y.1) (fun y ↦ (norm_le_norm_euclideanField u y.1.1 y.1.2).trans (hu _)) i
  have hv (i : CornerIndex L k Ω univ κ) :
      ‖(K *ᵥ z) i‖ ≤ J * C / layerScale L k Ω i.1.1 ^ 4 *
        Real.exp (-(t * w i.1.1)) := by
    have hh := norm_mulVec_le_of_cornerGreenSq_decay_of_weight hgeom hϱ hsep univ
      hB hβ ht htβ hK hrate hcond w hw z hz i
    have hi := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le i.1.1) 4
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hi).2
    calc
      _ = layerScale L k Ω i.1.1 ^ 4 * ‖(K *ᵥ z) i‖ := by ring
      _ ≤ _ := hh
      _ = _ := by ring
  have hv' (i : κ) := norm_averageOn_conjTranspose_mulVec_le_of_weight hgeom hsupp hent
    univ (mul_nonneg hJ hC) ht 4 w hw (K *ᵥ z) hv ⟨(x, i), mem_univ _⟩
  have hnorm := norm_euclideanField_le_sum
    (fun p ↦ (Tᴴ *ᵥ (K *ᵥ z)) ⟨p, mem_univ _⟩) x
  have hh := hnorm.trans (sum_le_sum fun i _ ↦ hv' i)
  simp only [sum_const, card_univ, nsmul_eq_mul] at hh
  have hx := pow_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x) 4
  refine (mul_le_mul_of_nonneg_left hh hx.le).trans_eq ?_
  dsimp only [C, J]
  rw [show Real.exp (2 * t * Fintype.card ι) =
    Real.exp (t * Fintype.card ι) * Real.exp (t * Fintype.card ι) by
      rw [← Real.exp_add]; congr 1; ring]
  field_simp [(layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).ne']

/-- Both mixed bounds through the actual periodic Landau projection, rs17 (52.20).
The printed constant is `2 C₀ + C_G₀ C_G₂ C_q C_J`, with the literal `C₀` of (52.13).
All geometry-independent constants precede volume, depth and domains. The representation
acts on the original transports before contour averaging. -/
theorem exists_landau_adjointColour_bounds_explicit_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ A₀ * H := by
  classical
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  let Cρ := 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖
  have hCρ : 0 ≤ Cρ := by dsimp only [Cρ]; positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb
  obtain ⟨tM, K₂, rM, εM, htM, hK₂, hεM, hM⟩ :=
    exists_mixed_adjointColour_bounds_explicit_of_plaquette ι κ b τ hτ hb hL ha
  obtain ⟨C₀, t₀, r₀, ε₀, hC₀, ht₀, hε₀, hG₀⟩ :=
    exists_norm_inv_multiscaleOperator_gaugeAverage_weighted_le_of_plaquette_map
      ι κ ρ hCρ hρ hL ha 0
  obtain ⟨C₂, t₂, r₂, ε₂, hC₂, ht₂, hε₂, hG₂⟩ :=
    exists_norm_inv_multiscaleOperator_gaugeAverage_weighted_le_of_plaquette_map
      ι κ ρ hCρ hρ hL ha 2
  obtain ⟨B, β, rJ, εJ, hB, hβ, hεJ, hJ⟩ :=
    exists_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map ι κ ρ hCρ hρ hL ha
  let d := Fintype.card ι
  let J := B * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d *
    (Fintype.card κ * layerSumConst d L (β / 2 / 2))
  have hJ₀ : 0 ≤ J := by
    dsimp only [J]
    exact mul_nonneg (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _))
  let r := max (max rM rJ) (max r₀ (max r₂ (2 + 8 * (4 * d + 4) * Real.log L / β)))
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hr : 2 + 8 * (4 * d + 4) * Real.log L / β ≤ r :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hr1 : 1 < r := by
    have hh : 0 ≤ 8 * (4 * (d : ℝ) + 4) * Real.log L / β := by positivity
    linarith only [hr, hh]
  have hkey : (4 * d + 4) * Real.log L ≤ β / 8 * (r - 1) := by
    have hh := mul_le_mul_of_nonneg_left
      (show 8 * (4 * (d : ℝ) + 4) * Real.log L / β ≤ r - 1 by linarith only [hr])
      (show 0 ≤ β / 8 by positivity)
    have he : β / 8 * (8 * (4 * (d : ℝ) + 4) * Real.log L / β) =
        (4 * d + 4) * Real.log L := by field_simp
    rwa [he] at hh
  have hrate : (2 * d + 4) * Real.log L ≤ β / 2 / 2 * (r - 1) := by
    have hh : 0 ≤ (d : ℝ) * Real.log L := by positivity
    nlinarith only [hkey, hh, hlog]
  have hcount : 2 * d * Real.log L ≤ β / 2 / 2 / 2 * (r - 1) := by
    have hh : 0 ≤ (d : ℝ) * Real.log L := by positivity
    nlinarith only [hkey, hh, hlog]
  refine ⟨min tM (min t₀ (min t₂ (β / 2))), K₂, C₀, C₂, J, r,
    min (min εM εJ) (min ε₀ ε₂), by positivity, hK₂, hC₀, hC₂, hJ₀, by positivity,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htt w hw
      Y H hH hY hcY x ↦ ?_⟩
  have hsep' {s : ℝ} (hs : s ≤ r) := fun j hj hjk y hy z hz ↦
    (mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk y hy z hz)
  have hw' y z : w y ≤ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z + w z :=
    by have hh := (le_abs_self (w y - w z)).trans (hw y z); linarith only [hh]
  have htM' : t ≤ tM := htt.trans (min_le_left _ _)
  have ht₀' : t ≤ t₀ := (htt.trans (min_le_right _ _)).trans (min_le_left _ _)
  have ht₂' : t ≤ t₂ := ((htt.trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have htβ : t ≤ β / 2 := ((htt.trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  have hεM' : ε ≤ εM := (hε₁.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεJ' : ε ≤ εJ := (hε₁.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hε₀' : ε ≤ ε₀ := (hε₁.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε₂' : ε ≤ ε₂ := (hε₁.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmix := hM N K k Ω hgeom hkK
    (hsep' ((le_max_left _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε
    hεM' hU t ht htM' w hw Y H hH hY hcY
  have hscalar₀ := hG₀ N K k Ω hgeom hkK
    (hsep' ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε
    hε₀' hU t ht ht₀' w hw'
  have hscalar₂ := hG₂ N K k Ω hgeom hkK
    (hsep' ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    o ho ho' F hF U ε hε hε₂' hU t ht ht₂' w hw'
  have hcoarse := hJ N K k Ω hgeom hkK
    (hsep' ((le_max_right _ _).trans (le_max_left _ _))) o ho ho' F hF U ε hε
    hεJ' hU univ (fun _ _ ↦ mem_univ _)
  let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
  let G := (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹
  let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (b.repr (Y p.1) p.2 : ℂ)
  let u := G *ᵥ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
  let T := averageOn univ L k Ω Q
  let f := fun p ↦ (Tᴴ *ᵥ ((cornerGreenSq univ L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
    (T *ᵥ fun y ↦ u y.1))) ⟨p, mem_univ _⟩
  let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
    (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
      (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
  let C := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
    (1 + a) * (1 + H_d) * (1 + K₂) * Real.exp (t * ((4 * d + 5) * (L : ℝ)))
  let Cq := 2 * C * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
  have hC : 0 ≤ C := by dsimp only [C, H_d]; positivity
  have hCq : 0 ≤ Cq := by dsimp only [Cq]; positivity
  have he (s : ℝ) : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hu (z) : ‖euclideanField u z‖ ≤ (2 * C * H) * Real.exp (-(t * w z)) := by
    have hh := mul_le_mul_of_nonneg_right (hmix z).1 (Real.exp_pos (-(t * w z))).le
    calc
      _ = (Real.exp (t * w z) * ‖euclideanField u z‖) * Real.exp (-(t * w z)) := by
        rw [mul_right_comm, he, one_mul]
      _ ≤ _ := hh
  have hf (z) : layerScale L k Ω z ^ 4 * ‖euclideanField f z‖ ≤
      (Cq * J * H) * Real.exp (-(t * w z)) := by
    have hh := norm_averageOn_conjTranspose_mulVec_inv_mulVec_le_of_weight hgeom hr1 hsep
      (Q := Q) (fun _ _ hy ↦ cellKernelMatrix_apply_ne_zero hy)
      (norm_cellKernelMatrix_apply_le fun c y v ↦
        ((gaugeAverageKernel L N K F k Ω U c y ρ).le_of_opNorm_le
          (norm_gaugeAverageKernel_le_one F k Ω U c y ρ) v).trans_eq (one_mul _))
      hB hβ ht
      htβ hcoarse hrate hcount w hw' (by positivity : 0 ≤ 2 * C * H) u hu z
    exact hh.trans_eq (by dsimp only [Cq]; ring)
  have hgf (z) : layerScale L k Ω z ^ (0 + 2) * ‖euclideanField (G *ᵥ f) z‖ ≤
      (C₂ * (Cq * J * H)) * Real.exp (-(t * w z)) :=
    (hscalar₂ f (Cq * J * H) hf z).1
  have hgg := hscalar₀ (G *ᵥ f) (C₂ * (Cq * J * H)) hgf x
  have hid := inv_mulVec_multiscaleLandauProjection_univ (L := L) (k := k) (Ω := Ω)
    (ρ ∘ U) Q a
    ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h)
  change G *ᵥ (fun p ↦ (multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a *ᵥ
      (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩) =
    u - G *ᵥ (G *ᵥ f) at hid
  change Real.exp (t * w x) * ‖euclideanField _ x‖ ≤
      (2 * C + C₀ * C₂ * Cq * J) * H ∧
    ∀ μ, Real.exp (t * w x) * layerScale L k Ω x * ‖euclideanField
      (torusDiffMatrix (ρ ∘ U) *ᵥ _) (x, μ)‖ ≤ (2 * C + C₀ * C₂ * Cq * J) * H
  rw [hid]
  have hgg₀ := hgg.1
  simp only [pow_zero, one_mul] at hgg₀
  have hval : Real.exp (t * w x) * ‖euclideanField (G *ᵥ (G *ᵥ f)) x‖ ≤
      C₀ * (C₂ * (Cq * J * H)) := by
    have hh := mul_le_mul_of_nonneg_left hgg₀ (Real.exp_pos (t * w x)).le
    calc
      _ ≤ _ := hh
      _ = _ := by rw [mul_left_comm, he, mul_one]
  constructor
  · have hnorm : ‖euclideanField (u - G *ᵥ (G *ᵥ f)) x‖ ≤
        ‖euclideanField u x‖ + ‖euclideanField (G *ᵥ (G *ᵥ f)) x‖ := by
      have heq : euclideanField (u - G *ᵥ (G *ᵥ f)) x =
          euclideanField u x - euclideanField (G *ᵥ (G *ᵥ f)) x := by ext i; rfl
      rw [heq]
      exact norm_sub_le _ _
    have hh := mul_le_mul_of_nonneg_left hnorm (Real.exp_pos (t * w x)).le
    calc
      _ ≤ Real.exp (t * w x) * ‖euclideanField u x‖ +
          Real.exp (t * w x) * ‖euclideanField (G *ᵥ (G *ᵥ f)) x‖ := by
        simpa only [mul_add] using hh
      _ ≤ 2 * C * H + C₀ * (C₂ * (Cq * J * H)) := add_le_add (hmix x).1 hval
      _ = _ := by ring
  · intro μ
    have hgrad := (hgg.2 μ)
    simp only [zero_add, pow_one] at hgrad
    have hgrad' := mul_le_mul_of_nonneg_left hgrad (Real.exp_pos (t * w x)).le
    have hnorm : ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ
        (u - G *ᵥ (G *ᵥ f))) (x, μ)‖ ≤
      ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ +
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ (G *ᵥ (G *ᵥ f))) (x, μ)‖ := by
      rw [mulVec_sub]
      have heq : euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u -
          torusDiffMatrix (ρ ∘ U) *ᵥ (G *ᵥ (G *ᵥ f))) (x, μ) =
          euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ) -
          euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ (G *ᵥ (G *ᵥ f))) (x, μ) := by
        ext i
        rfl
      rw [heq]
      exact norm_sub_le _ _
    have hh := mul_le_mul_of_nonneg_left hnorm
      (mul_nonneg (Real.exp_pos (t * w x)).le
        (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x).le)
    refine hh.trans ?_
    rw [mul_add]
    have hc : Real.exp (t * w x) * layerScale L k Ω x *
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ (G *ᵥ (G *ᵥ f))) (x, μ)‖ ≤
      C₀ * (C₂ * (Cq * J * H)) := by
      calc
        _ ≤ Real.exp (t * w x) *
            (C₀ * (C₂ * (Cq * J * H)) * Real.exp (-(t * w x))) := by
          simpa only [mul_assoc] using hgrad'
        _ = _ := by rw [mul_left_comm, he, mul_one]
    exact (add_le_add ((hmix x).2 μ) hc).trans_eq (by ring)

/-- Reduction of the weight independence in rs17 (52.22) to invertibility. For arbitrary
matrix cell weights the Gram formula gives the existing native Landau projection,
and composing its scalar inverse with that projection is independent of the weight. -/
theorem multiscaleLandauProjection_eq_and_inv_mul_eq_of_weight
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (S : Finset (ι → ZMod n)) (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S)
    (W : (ι → ZMod n) → ℝ)
    (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hBW : IsUnit ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    let G := ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
      Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹
    let T := averageOn S L k Ω Q
    1 - G * Tᴴ * ((G * Tᴴ)ᴴ * (G * Tᴴ))⁻¹ * (G * Tᴴ)ᴴ =
        multiscaleLandauProjection S L k Ω U Q a ∧
      G * multiscaleLandauProjection S L k Ω U Q a =
        (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
          multiscaleLandauProjection S L k Ω U Q a := by
  classical
  let Δ := laplacianOn S U
  let T := averageOn S L k Ω Q
  let V := diagonal fun b : CornerIndex L k Ω S κ ↦ (W b.1.1 : ℂ)
  let A := Δ + Tᴴ * cornerWeight S L k Ω a * T
  let B := Δ + Tᴴ * V * T
  have hA : multiscaleOperatorOn S L k Ω U Q a = A :=
    multiscaleOperatorOn_eq_add hgeom hsupp S hS
  have hW : (multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val = B :=
    submatrix_multiscaleOperatorW_eq_add W hgeom hsupp S hS
  have hH : A.IsHermitian := hA ▸ isHermitian_multiscaleOperatorOn S
  have ha : IsUnit A.det := (isUnit_iff_isUnit_det _).1 (hA ▸ hB)
  have hb : IsUnit B.det := (isUnit_iff_isUnit_det _).1 (hW ▸ hBW)
  have hgram : (A⁻¹ * Tᴴ)ᴴ * (A⁻¹ * Tᴴ) = cornerGreenSq S L k Ω U Q a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hH.inv.eq, ← hA]
    simp only [cornerGreenSq, T, Matrix.mul_assoc]
  have hXa : IsUnit ((A⁻¹ * Tᴴ)ᴴ * (A⁻¹ * Tᴴ)).det :=
    (isUnit_iff_isUnit_det _).1 (hgram.symm ▸ hK)
  have hp : 1 - A⁻¹ * Tᴴ * ((A⁻¹ * Tᴴ)ᴴ * (A⁻¹ * Tᴴ))⁻¹ * (A⁻¹ * Tᴴ)ᴴ =
      multiscaleLandauProjection S L k Ω U Q a := by
    rw [← hA]
    exact (multiscaleLandauProjection_eq S).symm
  have he := congrArg (fun Z ↦ 1 - Z) (gram_inv_add_mul_eq Δ T ha hb hXa)
  have he' : 1 - B⁻¹ * Tᴴ * ((B⁻¹ * Tᴴ)ᴴ * (B⁻¹ * Tᴴ))⁻¹ * (B⁻¹ * Tᴴ)ᴴ =
      multiscaleLandauProjection S L k Ω U Q a := he.symm.trans hp
  have hg := inv_mul_one_sub_gram_inv_add_mul_eq Δ T hH ha hb hXa
  change A⁻¹ * _ = B⁻¹ * _ at hg
  rw [hp, he'] at hg
  simpa only [hW, hA, T] using And.intro he' hg.symm

/-- Both printed mixed Landau bounds at the source varying couplings `balabanCoupling`.
The weight independence of the Gram projection and of its composed inverse is proved
at the original contour kernel; no invertibility is an additional source hypothesis. -/
theorem exists_landau_adjointColour_balaban_eq_and_bounds_explicit_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      let T := averageOn univ L k Ω Q
      let G_on : Matrix {y : (ι → ZMod (towerSize L N K)) × κ // y.1 ∈ univ}
          {y : (ι → ZMod (towerSize L N K)) × κ // y.1 ∈ univ} ℂ :=
        ((multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a)).submatrix
          Subtype.val Subtype.val)⁻¹
      (1 - G_on * Tᴴ * ((G_on * Tᴴ)ᴴ * (G_on * Tᴴ))⁻¹ * (G_on * Tᴴ)ᴴ = R) ∧
      (u = (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
        (fun p ↦ (R *ᵥ (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1))
          ⟨p, mem_univ _⟩)) ∧
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ A₀ * H := by
  classical
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  let Cρ := 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖
  have hCρ : 0 ≤ Cρ := by dsimp only [Cρ]; positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₀, ht₀, hK₂, hC₀, hC₂, hJ, hε₀, hmain⟩ :=
    exists_landau_adjointColour_bounds_explicit_of_plaquette ι κ b τ hτ hb hL ha
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hα : 0 < a * (1 - 1 / (L : ℝ) ^ 2) := by
    have hh : (1 : ℝ) < (L : ℝ) ^ 2 := by nlinarith only [hL']
    exact mul_pos ha (sub_pos.2 ((div_lt_one (by positivity)).2 hh))
  obtain ⟨γ, εQ, rQ, hγ, hεQ, hcell⟩ :=
    exists_isCellAverage_gaugeAverageKernel_of_plaquette_map ι κ ρ hCρ hρ hL hα
  obtain ⟨B, β, rK, εK, hB, hβ, hεK, hcoarse⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_gaugeAverage_le_of_plaquette_map
      ι κ ρ hCρ hρ hL ha
  refine ⟨t₀, K₂, C₀, C₂, J, max r₀ (max rQ rK), min ε₀ (min εQ εK),
    ht₀, hK₂, hC₀, hC₂, hJ, by positivity,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htt w hw
      Y H hH hY hcY x ↦ ?_⟩
  have hsep' {s : ℝ} (hs : s ≤ max r₀ (max rQ rK)) := fun j hj hjk y hy z hz ↦
    (mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt
      (hsep j hj hjk y hy z hz)
  have hQ := hcell N K k Ω hgeom hkK
    (hsep' ((le_max_left _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε
    ((hε₁.trans (min_le_right _ _)).trans (min_le_left _ _)) hU
  have hK := (hcoarse N K k Ω hgeom hkK
    (hsep' ((le_max_right _ _).trans (le_max_right _ _))) o ho ho' F hF U ε hε
    ((hε₁.trans (min_le_right _ _)).trans (min_le_right _ _)) hU univ
    (fun _ _ ↦ mem_univ _)).1
  let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
  have hunit (W : (ι → ZMod (towerSize L N K)) → ℝ)
      (hW : ∀ c, cellWeight L k Ω (a * (1 - 1 / (L : ℝ) ^ 2)) c ≤ W c) :
      IsUnit (multiscaleOperatorW (ρ ∘ U) Q W) := by
    apply isUnit_of_sum_mul_norm_sq_le (Γ := fun y ↦ γ / layerScale L k Ω y.1 ^ 2)
    · intro y
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y.1
      positivity
    · exact sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec
        hgeom.one_le hgeom.nested hgeom.block
        (fun c ↦ (cellWeight_nonneg hα.le c).trans (hW c)) (hQ.cell_le hW)
  have hBa : IsUnit (multiscaleOperator L k Ω (ρ ∘ U) Q a) :=
    hunit _ (fun c ↦ cellWeight_le_cellWeight
      (by nlinarith only [mul_nonneg ha.le (by positivity : 0 ≤ 1 / (L : ℝ) ^ 2)]) c)
  have hBW : IsUnit (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a)) :=
    hunit _ (fun c ↦ (balabanCellWeight_mem_Icc ha (by omega) c).1)
  let e : {y : (ι → ZMod (towerSize L N K)) × κ //
      y.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ≃
        (ι → ZMod (towerSize L N K)) × κ := Equiv.subtypeUnivEquiv (fun y ↦ mem_univ y.1)
  have hBa' : IsUnit (multiscaleOperatorOn univ L k Ω (ρ ∘ U) Q a) :=
    (isUnit_submatrix_equiv e e).2 hBa
  have hBW' : IsUnit ((multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a)).submatrix
      (Subtype.val : {y : (ι → ZMod (towerSize L N K)) × κ // y.1 ∈ univ} → _) Subtype.val) :=
    (isUnit_submatrix_equiv e e).2 hBW
  have hweight := multiscaleLandauProjection_eq_and_inv_mul_eq_of_weight hgeom (ρ ∘ U) Q a
    (fun _ _ hy ↦ cellKernelMatrix_apply_ne_zero hy) univ (fun _ _ ↦ mem_univ _)
    (balabanCellWeight L k Ω a) hBa' hBW' hK
  let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (b.repr (Y p.1) p.2 : ℂ)
  let v := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a *ᵥ
    (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)
  let f := fun p ↦ v ⟨p, mem_univ _⟩
  have he := congrArg (fun M ↦ M *ᵥ
    (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) hweight.2
  simp only [← mulVec_mulVec] at he
  change ((multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a)).submatrix e e)⁻¹ *ᵥ
      (f ∘ e) = ((multiscaleOperator L k Ω (ρ ∘ U) Q a).submatrix e e)⁻¹ *ᵥ (f ∘ e) at he
  rw [inv_submatrix_equiv, inv_submatrix_equiv, submatrix_mulVec_equiv,
    submatrix_mulVec_equiv] at he
  have he' : (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹ *ᵥ f =
      (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ f := by
    funext p
    exact congrFun he (e.symm p)
  have hm := hmain N K k Ω hgeom hkK (hsep' (le_max_left _ _)) o ho ho' F hF U ε hε
    (hε₁.trans (min_le_left _ _)) hU t ht htt w hw Y H hH hY hcY x
  refine ⟨hweight.1, he', ?_⟩
  change Real.exp (t * w x) * ‖euclideanField
      ((multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹ *ᵥ f) x‖ ≤ _ ∧ _
  rw [he']
  exact hm

/-- Both mixed bounds at the source varying couplings, with the full original
statement. The stronger theorem also identifies its projection and composed inverse. -/
theorem exists_landau_adjointColour_balaban_bounds_explicit_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      Real.exp (t * w x) * ‖euclideanField u x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (x, μ)‖ ≤ A₀ * H := by
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁, hmain⟩ :=
    exists_landau_adjointColour_balaban_eq_and_bounds_explicit_of_plaquette
      ι κ b τ hτ hb hL ha
  refine ⟨t₀, K₂, C₀, C₂, J, r₀, ε₁, ht₀, hK₂, hC₀, hC₂, hJ, hε₁,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU t ht htt w hw
      Y H hH hY hcY x ↦ ?_⟩
  exact (hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁' hU t ht htt w hw
    Y H hH hY hcY x).2.2

/-- Coordinate value and gradient bounds imply original-algebra bounds with the
explicit reconstruction factor. This reduction is instantiated before geometry in
`exists_landau_balaban_algebra_bounds_explicit_of_plaquette`. -/
theorem algebra_bounds_of_adjointColour_bounds
    {X ι κ A : Type*} [Fintype X] [DecidableEq X] [Add X]
    [Fintype κ] [DecidableEq κ] [CStarAlgebra A] (e : ι → X)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    (U : LatticeLink X ι → unitary A)
    (u : X × κ → ℂ) (x : X)
    {m s B : ℝ} (hm : 0 ≤ m)
    (hv : Real.exp s * ‖euclideanField u x‖ ≤ B)
    (hd : ∀ μ, Real.exp s * m * ‖euclideanField
      (covariantDiffMatrix e (fun _ _ ↦ True) (selfAdjoint.adjointColour b τ hτ hb ∘ U) *ᵥ u)
        (x, μ)‖ ≤ B) :
    let φ := fun z ↦ ∑ i, u (z, i) • (b i : A)
    let E := 1 + ∑ i, ‖(b i : A)‖
    Real.exp s * ‖φ x‖ ≤ E * B ∧
      ∀ μ, Real.exp s * m *
        ‖unitaryConj (U ⟨x, μ⟩) (φ (x + e μ)) - φ x‖ ≤ E * B := by
  classical
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  let E := 1 + ∑ i, ‖(b i : A)‖
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hrec (v : EuclideanSpace ℂ κ) : ‖∑ i, v i • (b i : A)‖ ≤ E * ‖v‖ := by
    calc
      _ ≤ ∑ i, ‖v i • (b i : A)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖v‖ * ‖(b i : A)‖ := sum_le_sum fun i _ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
      _ = (∑ i, ‖(b i : A)‖) * ‖v‖ := by rw [sum_mul]; apply sum_congr rfl; intro i _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  have hident (μ : ι) :
      unitaryConj (U ⟨x, μ⟩) (∑ i, u (x + e μ, i) • (b i : A)) -
        (∑ i, u (x, i) • (b i : A)) =
      ∑ i, (covariantDiffMatrix e (fun _ _ ↦ True) (ρ ∘ U) *ᵥ u) ((x, μ), i) • (b i : A) := by
    exact (sum_smul_covariantDiffMatrix b τ hτ hb e U u x μ).symm
  constructor
  · calc
      _ ≤ Real.exp s * (E * ‖euclideanField u x‖) :=
        mul_le_mul_of_nonneg_left (hrec (euclideanField u x)) (Real.exp_pos _).le
      _ = E * (Real.exp s * ‖euclideanField u x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hE
  · intro μ
    rw [hident μ]
    calc
      _ ≤ (Real.exp s * m) * (E *
          ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) (ρ ∘ U) *ᵥ u) (x, μ)‖) :=
        mul_le_mul_of_nonneg_left
          (hrec (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) (ρ ∘ U) *ᵥ u) (x, μ)))
          (mul_nonneg (Real.exp_pos _).le hm)
      _ = E * (Real.exp s * m *
          ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) (ρ ∘ U) *ᵥ u) (x, μ)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hd μ) hE

/-- Both original-algebra bounds of periodic scalar O-3, rs17 (52.20), at the actual
source coupling and Landau projection. The reconstruction factor is absorbed into `K₂`
before geometry: `E′ = 1 + ∑ i, ‖b i‖` and `K̂₂ = E′(1 + K₂) − 1` give
`Â₀ = E′ A₀` by the same displayed formula. The coordinate Hilbert norm is not the algebra norm. -/
theorem exists_landau_balaban_algebra_bounds_explicit_of_plaquette
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
      ∀ (Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A) (H : ℝ), 0 ≤ H →
      (∀ z μ, layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤ H * Real.exp (-(t * w z))) →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        layerScale L k Ω p.site ^ 2 *
          ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
            H * Real.exp (-(t * w p.site))) →
      ∀ x : ι → ZMod (towerSize L N K),
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let G := (multiscaleOperatorW (ρ ∘ U) Q (balabanCellWeight L k Ω a))⁻¹
      let R := multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a
      let u := G *ᵥ (fun p ↦ (R *ᵥ
        (fun y ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) y.1)) ⟨p, mem_univ _⟩)
      let φ := fun z ↦ ∑ i, u (z, i) • (b i : A)
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      Real.exp (t * w x) * ‖φ x‖ ≤ A₀ * H ∧
        ∀ μ, Real.exp (t * w x) * layerScale L k Ω x *
          ‖unitaryConj (U ⟨x, μ⟩) (φ (x + Pi.single μ 1)) - φ x‖ ≤ A₀ * H := by
  classical
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₀, ht₀, hK₂, hC₀, hC₂, hJ, hε₀, hmain⟩ :=
    exists_landau_adjointColour_balaban_bounds_explicit_of_plaquette
      ι κ b τ hτ hb hL ha
  let E := ∑ i, ‖(b i : A)‖
  let E' := 1 + E
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 0 ≤ E' * (1 + K₂) - 1 := by
    dsimp only [E']
    nlinarith only [hE, hK₂, mul_nonneg hE hK₂]
  refine ⟨t₀, E' * (1 + K₂) - 1, C₀, C₂, J, r₀, ε₀, ht₀, hK, hC₀, hC₂, hJ, hε₀,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htt w hw
      Y H hH hY hcY x ↦ ?_⟩
  have hm := hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htt w hw
    Y H hH hY hcY x
  let d := Fintype.card ι
  let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
    (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
      (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
  let C := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
    (1 + a) * (1 + H_d) * (1 + K₂) * Real.exp (t * ((4 * d + 5) * (L : ℝ)))
  let Aold := 2 * C + C₀ * C₂ *
    (2 * C * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)) * J
  let Cstar := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
    (1 + a) * (1 + H_d) * (1 + (E' * (1 + K₂) - 1)) *
      Real.exp (t * ((4 * d + 5) * (L : ℝ)))
  let Astar := 2 * Cstar + C₀ * C₂ *
    (2 * Cstar * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)) * J
  have hAeq : Astar = E' * Aold := by dsimp only [Astar, Aold, Cstar, C]; ring
  have hbound := algebra_bounds_of_adjointColour_bounds (Pi.single · 1) b τ hτ hb U _ x
    (layerScale_pos hgeom.one_le x).le hm.1 hm.2
  have he : E' * (Aold * H) = Astar * H := by rw [hAeq]; ring
  exact ⟨hbound.1.trans_eq he, fun μ ↦ (hbound.2 μ).trans_eq he⟩

/-- A scalar gauge correction preserves the weighted covariant curl norm with the
printed factor of rs17 (44.5). This reduction is instantiated at the native Landau gauge
by `exists_landauGaugeFix_covariantCurlScaling_bounds`. -/
theorem norm_gaugeCorrection_le_of_covariant_bounds
    {X ι A : Type*} [Fintype X] [AddCommGroup X] [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] (e : ι → X) (U : LatticeLink X ι → unitary A)
    (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) (t : ℝ) (w : X → ℝ)
    (h : LatticeLink X ι → A) (φ : X → A) {A₀ A₁ ε H : ℝ}
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hε : 0 ≤ ε) (hH : 0 ≤ H)
    (hU : ∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ ≤ ε * sc p.site ^ 2)
    (hh : ∀ l, ‖h l‖ ≤ H * sc l.site * Real.exp (-(t * w l.site)))
    (hcurl : ∀ p, ‖covariantCurlC e U h p‖ ≤
      H * sc p.site ^ 2 * Real.exp (-(t * w p.site)))
    (hφ : ∀ x, ‖φ x‖ ≤ A₀ * H * Real.exp (-(t * w x)))
    (hdφ : ∀ l, ‖unitaryConj (U l) (φ (l.target e)) - φ l.site‖ ≤
      A₁ * H * sc l.site * Real.exp (-(t * w l.site))) :
    let S := { covariantCurlScaling e U sc hsc with
      weight := fun l ↦ Real.exp (t * w l.site) / sc l.site
      weight_pos := fun l ↦ div_pos (Real.exp_pos (t * w l.site)) (hsc l.site)
      derWeight := fun p ↦ Real.exp (t * w p.site) / sc p.site ^ 2
      derWeight_nonneg := fun p ↦
          div_nonneg (Real.exp_pos (t * w p.site)).le (sq_nonneg (sc p.site)) }
    ‖ScaledSup.ofFun S (fun l ↦ h l -
      (unitaryConj (U l) (φ (l.target e)) - φ l.site))‖ ≤
        max (1 + A₁) (1 + 2 * ε * A₀) * H := by
  classical
  have hC : 0 ≤ max (1 + A₁) (1 + 2 * ε * A₀) * H := by positivity
  apply (ScaledSup.norm_le_iff hC).2
  constructor
  · intro l
    change Real.exp (t * w l.site) / sc l.site * ‖h l -
      (unitaryConj (U l) (φ (l.target e)) - φ l.site)‖ ≤ _
    have hbound := (norm_sub_le _ _).trans (add_le_add (hh l) (hdφ l))
    have he : Real.exp (t * w l.site) / sc l.site *
        (H * sc l.site * Real.exp (-(t * w l.site)) +
          A₁ * H * sc l.site * Real.exp (-(t * w l.site))) = (1 + A₁) * H := by
      rw [show Real.exp (-(t * w l.site)) = (Real.exp (t * w l.site))⁻¹ by
        rw [Real.exp_neg]]
      field_simp [(hsc l.site).ne', (Real.exp_pos (t * w l.site)).ne']
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound
        (div_nonneg (Real.exp_pos _).le (hsc _).le)
      _ = _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hH
  · intro p
    change Real.exp (t * w p.site) / sc p.site ^ 2 *
      ‖covariantCurlC e U (fun l ↦ h l -
        (unitaryConj (U l) (φ (l.target e)) - φ l.site)) p‖ ≤ _
    have hidentity : covariantCurlC e U
        (fun l ↦ unitaryConj (U l) (φ (l.target e)) - φ l.site) p =
      unitaryConj (plaquetteHolonomy e U p) (φ p.site) - φ p.site := by
      rw [covariantCurlC, covPathSum_unitaryConj_sub,
        plaquetteHolonomy_eq_pathHolonomy, plaquetteWord, pathEnd_square]
    have hsub : covariantCurlC e U (fun l ↦ h l -
        (unitaryConj (U l) (φ (l.target e)) - φ l.site)) p =
      covariantCurlC e U h p - (unitaryConj (plaquetteHolonomy e U p) (φ p.site) - φ p.site) := by
      change (covariantCurlLinear e U (h - _)) p = _
      rw [map_sub]
      exact congrArg (fun z ↦ covariantCurlC e U h p - z) hidentity
    have hc := (norm_unitaryConj_sub_le (plaquetteHolonomy e U p) (φ p.site)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (hU p) (by norm_num)) (hφ p.site)
        (norm_nonneg _) (by positivity))
    rw [hsub]
    have hbound := (norm_sub_le _ _).trans (add_le_add (hcurl p) hc)
    have he : Real.exp (t * w p.site) / sc p.site ^ 2 *
        (H * sc p.site ^ 2 * Real.exp (-(t * w p.site)) +
          (2 * (ε * sc p.site ^ 2)) * (A₀ * H * Real.exp (-(t * w p.site)))) =
        (1 + 2 * ε * A₀) * H := by
      rw [Real.exp_neg]
      field_simp [(hsc p.site).ne', (Real.exp_pos (t * w p.site)).ne']
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound
        (div_nonneg (Real.exp_pos _).le (sq_nonneg _))
      _ = _ := he
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hH

/-- The actual periodic Landau correction in the weighted covariant curl norm,
rs17 (44.5) with the printed (52.20) constants. The scalar function is the existing
`multiscaleLandauGauge`; its identification with the source varying coupling is
`exists_landau_adjointColour_balaban_eq_and_bounds_explicit_of_plaquette`.
The reconstruction norm is absorbed into the existential `K₂` before geometry is chosen. -/
theorem exists_landauGaugeFix_covariantCurlScaling_bounds
    (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
    {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    let ρ := selfAdjoint.adjointColour b τ hτ hb
    ∃ t₀ K₂ C_G₀ C_G₂ C_J ϱ ε₁ : ℝ,
      0 < t₀ ∧ 0 ≤ K₂ ∧ 0 ≤ C_G₀ ∧ 0 ≤ C_G₂ ∧ 0 ≤ C_J ∧ 0 < ε₁ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
      ∀ w : (ι → ZMod (towerSize L N K)) → ℝ,
      (∀ y z, |w y - w z| ≤ layerDist
        (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y z) →
      ∀ Y : ((ι → ZMod (towerSize L N K)) × ι) → selfAdjoint A,
      let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
      let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        (b.repr (Y p.1) p.2 : ℂ)
      let u := fun p ↦ (multiscaleLandauGauge univ L k Ω (ρ ∘ U) Q a *ᵥ h) ⟨p, mem_univ _⟩
      let φ := fun x ↦ ∑ i, u (x, i) • (b i : A)
      let sc := fun x ↦ (layerScale L k Ω x)⁻¹
      let S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A :=
        { covariantCurlScaling (Pi.single · 1) U sc
          (fun x ↦ inv_pos.2 (layerScale_pos (by omega) x)) with
        weight := fun l ↦ Real.exp (t * w l.site) / sc l.site
        weight_pos := fun l ↦ div_pos (Real.exp_pos _) (inv_pos.2 (layerScale_pos (by omega) _))
        derWeight := fun p ↦ Real.exp (t * w p.site) / sc p.site ^ 2
        derWeight_nonneg := fun p ↦
          div_nonneg (Real.exp_pos (t * w p.site)).le (sq_nonneg (sc p.site)) }
      let d := Fintype.card ι
      let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
        (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
          (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
      let C₀ := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
        (1 + a) * (1 + H_d) * (1 + K₂) *
          Real.exp (t * ((4 * d + 5) * (L : ℝ)))
      let C_q := 2 * C₀ * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)
      let A₀ := 2 * C₀ + C_G₀ * C_G₂ * C_q * C_J
      ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : A) -
        (unitaryConj (U l) (φ (l.target (Pi.single · 1))) - φ l.site))‖ ≤
          max (1 + A₀) (1 + 2 * ε * A₀) *
            ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : A))‖ := by
  classical
  let ρ := selfAdjoint.adjointColour b τ hτ hb
  obtain ⟨t₀, K₂, C₀, C₂, J, r₀, ε₀, ht₀, hK₂, hC₀, hC₂, hJ, hε₀, hmain⟩ :=
    exists_landau_adjointColour_balaban_eq_and_bounds_explicit_of_plaquette
      ι κ b τ hτ hb hL ha
  let E := ∑ i, ‖(b i : A)‖
  let E' := 1 + E
  have hE : 0 ≤ E := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hE' : 0 ≤ E' := by dsimp only [E']; positivity
  have hE₁ : E ≤ E' := by dsimp only [E']; linarith only
  have hK : 0 ≤ E' * (1 + K₂) - 1 := by
    dsimp only [E']
    nlinarith only [hE, hK₂, mul_nonneg hE hK₂]
  refine ⟨t₀, E' * (1 + K₂) - 1, C₀, C₂, J, r₀, ε₀, ht₀, hK, hC₀, hC₂, hJ, hε₀,
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htt w hw Y ↦ ?_⟩
  let Q := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z ρ)
  let h := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (b.repr (Y p.1) p.2 : ℂ)
  let u := fun p ↦ (multiscaleLandauGauge univ L k Ω (ρ ∘ U) Q a *ᵥ h) ⟨p, mem_univ _⟩
  let φ := fun x ↦ ∑ i, u (x, i) • (b i : A)
  let sc := fun x ↦ (layerScale L k Ω x)⁻¹
  have hsc (x) : 0 < sc x := inv_pos.2 (layerScale_pos hgeom.one_le x)
  let S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A :=
    { covariantCurlScaling (Pi.single · 1) U sc hsc with
    weight := fun l ↦ Real.exp (t * w l.site) / sc l.site
    weight_pos := fun l ↦ div_pos (Real.exp_pos (t * w l.site)) (hsc l.site)
    derWeight := fun p ↦ Real.exp (t * w p.site) / sc p.site ^ 2
    derWeight_nonneg := fun p ↦
          div_nonneg (Real.exp_pos (t * w p.site)).le (sq_nonneg (sc p.site)) }
  let H := ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : A))‖
  have hH : 0 ≤ H := norm_nonneg _
  have hbound := (ScaledSup.norm_le_iff hH).1 (le_refl H)
  have he (s : ℝ) : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have unweight {r z : ℝ} (hr : Real.exp (t * z) * r ≤ H) :
      r ≤ H * Real.exp (-(t * z)) := by
    calc
      _ = (Real.exp (t * z) * r) * Real.exp (-(t * z)) := by
        rw [mul_right_comm, he, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hr (Real.exp_pos _).le
  have hY (z μ) : layerScale L k Ω z * ‖(Y (z, μ) : A)‖ ≤
      H * Real.exp (-(t * w z)) := by
    apply unweight
    have hh := hbound.1 (⟨z, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    change Real.exp (t * w z) / (layerScale L k Ω z)⁻¹ * ‖(Y (z, μ) : A)‖ ≤ H at hh
    simpa only [div_inv_eq_mul, mul_assoc] using hh
  have hcY (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      layerScale L k Ω p.site ^ 2 *
        ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤
          H * Real.exp (-(t * w p.site)) := by
    apply unweight
    have hh := hbound.2 p
    change Real.exp (t * w p.site) / ((layerScale L k Ω p.site)⁻¹) ^ 2 *
      ‖covariantCurlC (Pi.single · 1) U (fun l ↦ (Y (l.site, l.dir) : A)) p‖ ≤ H at hh
    simpa only [inv_pow, div_inv_eq_mul, mul_assoc] using hh
  have hmbase := hmain N K k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₁ hU t ht htt w hw
    Y H hH hY hcY
  have hm (z : ι → ZMod (towerSize L N K)) := by
    have hz := (hmbase z).2.2
    rw [(hmbase z).2.1] at hz
    exact hz
  let d := Fintype.card ι
  let H_d := 2 ^ (d + 2 + 6) * Real.sqrt ((1 + 4 * 3 ^ d) *
    (2 ^ (4 * (d + 2) + 4) * (d : ℝ) ^ (2 * (d + 2) + 2) *
      (2 * (d + 2)).factorial * Real.exp 2)) + 16 * 3 ^ d
  let C := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
    (1 + a) * (1 + H_d) * (1 + K₂) * Real.exp (t * ((4 * d + 5) * (L : ℝ)))
  let Aold := 2 * C + C₀ * C₂ *
    (2 * C * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)) * J
  have hC : 0 ≤ C := by dsimp only [C, H_d]; positivity
  have hAold : 0 ≤ Aold := by dsimp only [Aold]; positivity
  have hrec (v : EuclideanSpace ℂ κ) : ‖∑ i, v i • (b i : A)‖ ≤ E' * ‖v‖ := by
    calc
      _ ≤ ∑ i, ‖v i • (b i : A)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖v‖ * ‖(b i : A)‖ := sum_le_sum fun i _ ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
      _ = E * ‖v‖ := by dsimp only [E]; rw [sum_mul]; apply sum_congr rfl; intro i _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hE₁ (norm_nonneg _)
  have hu : u = (multiscaleOperator L k Ω (ρ ∘ U) Q a)⁻¹ *ᵥ
      (fun p ↦ (multiscaleLandauProjection univ L k Ω (ρ ∘ U) Q a *ᵥ
        (fun z ↦ ((torusDiffMatrix (ρ ∘ U))ᴴ *ᵥ h) z.1)) ⟨p, mem_univ _⟩) := by
    funext p
    exact congrFun (multiscaleLandauGauge_univ_mulVec (L := L) (k := k) (Ω := Ω)
      (ρ ∘ U) Q a h) ⟨p, mem_univ _⟩
  have hφ (z) : ‖φ z‖ ≤ (E' * Aold) * H * Real.exp (-(t * w z)) := by
    have hv : Real.exp (t * w z) * ‖euclideanField u z‖ ≤ Aold * H := by
      rw [hu]
      exact (hm z).1
    have hv' := mul_le_mul_of_nonneg_right hv (Real.exp_pos (-(t * w z))).le
    have hv'' : ‖euclideanField u z‖ ≤ Aold * H * Real.exp (-(t * w z)) := by
      calc
        _ = (Real.exp (t * w z) * ‖euclideanField u z‖) * Real.exp (-(t * w z)) := by
          rw [mul_right_comm, he, one_mul]
        _ ≤ _ := hv'
    exact (hrec (euclideanField u z)).trans
      ((mul_le_mul_of_nonneg_left hv'' hE').trans_eq (by ring))
  have hdφ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖unitaryConj (U l) (φ (l.target (Pi.single · 1))) - φ l.site‖ ≤
        (E' * Aold) * H * sc l.site * Real.exp (-(t * w l.site)) := by
    have hident : unitaryConj (U l) (φ (l.target (Pi.single · 1))) - φ l.site =
        ∑ i, (torusDiffMatrix (ρ ∘ U) *ᵥ u) ((l.site, l.dir), i) • (b i : A) := by
      change unitaryConj (U l) (∑ i, u (l.target (Pi.single · 1), i) • (b i : A)) -
        (∑ i, u (l.site, i) • (b i : A)) = _
      have hi := selfAdjoint.sum_smul_adjointColour b hτ hb (U l)
        (euclideanField u (l.target (Pi.single · 1)))
      change (∑ i, (ρ (U l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField u (l.target (Pi.single · 1))) i • (b i : A)) =
        unitaryConj (U l) (∑ i, u (l.target (Pi.single · 1), i) • (b i : A)) at hi
      rw [← hi, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sub_smul]
      congr 1
      exact (congrArg (fun v : EuclideanSpace ℂ κ ↦ v i)
        (euclideanField_torusDiffMatrix_mulVec (ρ ∘ U) u l.site l.dir)).symm
    have hv : Real.exp (t * w l.site) * layerScale L k Ω l.site *
        ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (l.site, l.dir)‖ ≤ Aold * H := by
      rw [hu]
      exact (hm l.site).2 l.dir
    have hv' := mul_le_mul_of_nonneg_right hv (Real.exp_pos (-(t * w l.site))).le
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le l.site
    have hdu : ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (l.site, l.dir)‖ ≤
        Aold * H * Real.exp (-(t * w l.site)) / layerScale L k Ω l.site := by
      apply (le_div_iff₀ hℓ).2
      calc
        _ = (Real.exp (t * w l.site) * layerScale L k Ω l.site *
            ‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (l.site, l.dir)‖) *
              Real.exp (-(t * w l.site)) := by
          symm
          calc
            _ = (‖euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (l.site, l.dir)‖ *
                layerScale L k Ω l.site) *
                  (Real.exp (t * w l.site) * Real.exp (-(t * w l.site))) := by ring
            _ = _ := by rw [he, mul_one]
        _ ≤ _ := hv'
    rw [hident]
    refine (hrec (euclideanField (torusDiffMatrix (ρ ∘ U) *ᵥ u) (l.site, l.dir))).trans ?_
    refine (mul_le_mul_of_nonneg_left hdu hE').trans_eq ?_
    dsimp only [sc]
    ring
  let Cstar := 2 ^ 20 * (d + 1 : ℝ) ^ 2 * (L + 1 : ℝ) ^ (d + 4) *
    (1 + a) * (1 + H_d) * (1 + (E' * (1 + K₂) - 1)) *
      Real.exp (t * ((4 * d + 5) * (L : ℝ)))
  let Astar := 2 * Cstar + C₀ * C₂ *
    (2 * Cstar * (Fintype.card κ : ℝ) ^ 3 * Real.exp (2 * t * d)) * J
  have hAeq : Astar = E' * Aold := by dsimp only [Astar, Aold, Cstar, C]; ring
  change ‖ScaledSup.ofFun S (fun l ↦ (Y (l.site, l.dir) : A) -
      (unitaryConj (U l) (φ (l.target (Pi.single · 1))) - φ l.site))‖ ≤
    max (1 + Astar) (1 + 2 * ε * Astar) * H
  rw [hAeq]
  apply norm_gaugeCorrection_le_of_covariant_bounds (Pi.single · 1) U sc hsc t w
    (fun l ↦ (Y (l.site, l.dir) : A)) φ (mul_nonneg hE' hAold) (mul_nonneg hE' hAold)
    hε hH (fun p ↦ ?_) (fun l ↦ ?_) (fun p ↦ ?_) hφ hdφ
  · change ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      ε * ((layerScale L k Ω p.site)⁻¹) ^ 2
    rw [inv_pow]
    exact hU p
  · have hh := hY l.site l.dir
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le l.site
    calc
      _ ≤ (H * Real.exp (-(t * w l.site))) / layerScale L k Ω l.site :=
        (le_div_iff₀ hℓ).2 ((mul_comm _ _).trans_le hh)
      _ = _ := by dsimp only [sc]; ring
  · have hh := hcY p
    have hℓ := sq_pos_of_pos (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le p.site)
    calc
      _ ≤ (H * Real.exp (-(t * w p.site))) / layerScale L k Ω p.site ^ 2 :=
        (le_div_iff₀ hℓ).2 ((mul_comm _ _).trans_le hh)
      _ = _ := by dsimp only [sc]; rw [inv_pow]; ring

end LatticeGauge.Multiscale
