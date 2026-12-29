/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauColour
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevelLinear
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExtension
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceBasisMatrix

/-!
# Colour coordinates of the two tower averages

The bond average must send the chosen colours into themselves. The scalar average
occurs by its adjoint in the Landau condition, so here the corresponding requirement
is on its action on the trace annihilator. The latter follows by averaging transports.
-/

@[expose] public section

open Finset Matrix Function

namespace LatticeGauge

variable {ι κ η A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L N K : ℕ} {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
  {F : (ι → ℤ) → Finset (List (ι × Bool))}

/-- Averaging preserves any real subspace preserved by the contour transports
which actually occur between the specified level and the fine lattice. -/
theorem towerGaugeAverage_mem_of_pathHolonomy {S : Submodule ℝ A} {i : ℕ}
    (h : ∀ j, i ≤ j → j < K → ∀ (z : ι → ZMod (towerSize L N j)) m, m ∈ blockOffsets L →
      ∀ Γ ∈ F m, S ≤ S.comap (Unitary.conjRep ℝ A (pathHolonomy (Pi.single · 1)
        (levelFieldN A L N K W (j + 1)) (torusBlockCenter L (towerSize L N j) z) Γ)))
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A} (hω : ∀ x, (ω x : A) ∈ S)
    (z : ι → ZMod (towerSize L N i)) : (towerGaugeAverage F W i ω z : A) ∈ S := by
  by_cases hi : i < K
  · rw [towerGaugeAverage_apply_of_lt F W hi]
    refine S.sum_mem fun m hm ↦ S.smul_mem _ (S.sum_mem fun Γ hΓ ↦ S.smul_mem _ ?_)
    exact h i le_rfl hi z m hm Γ hΓ (towerGaugeAverage_mem_of_pathHolonomy
      (i := i + 1) (fun j hj ↦ h j (by omega)) hω _)
  · rw [towerGaugeAverage_of_le F W (le_of_not_gt hi)]
    exact hω _
termination_by K - i

variable {τ : A →L[ℝ] ℝ} {𝔤 : Submodule ℝ A}

/-- A trace annihilator is transported contragrediently. -/
theorem trace_mul_unitaryConj_eq_zero (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {u : unitary A} (hu : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u⁻¹))
    {x : A} (hx : ∀ y ∈ 𝔤, τ (y * x) = 0) (y : A) (hy : y ∈ 𝔤) :
    τ (y * unitaryConj u x) = 0 := by
  have he : star (u : A) * y * (u : A) ∈ 𝔤 := by
    have hh : Unitary.conjRep ℝ A u⁻¹ y ∈ 𝔤 := hu hy
    change star (u : A) * y * star (star (u : A)) ∈ 𝔤 at hh
    simpa only [star_star] using hh
  change τ (y * ((u : A) * x * star (u : A))) = 0
  rw [← mul_assoc y, hτ _ (star (u : A)), ← mul_assoc, ← mul_assoc]
  exact hx _ he

/-- At every depth the scalar tower preserves the trace annihilator if the
subspace is invariant under inverse contour transport. -/
theorem trace_mul_towerGaugeAverage_eq_zero (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {i : ℕ}
    (h : ∀ j, i ≤ j → j < K → ∀ (z : ι → ZMod (towerSize L N j)) m, m ∈ blockOffsets L →
      ∀ Γ ∈ F m, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (pathHolonomy (Pi.single · 1)
        (levelFieldN A L N K W (j + 1)) (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹))
    {ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A}
    (hω : ∀ x, ∀ y ∈ 𝔤, τ (y * (ω x : A)) = 0)
    (z : ι → ZMod (towerSize L N i)) (y : A) (hy : y ∈ 𝔤) :
    τ (y * (towerGaugeAverage F W i ω z : A)) = 0 := by
  let S : Submodule ℝ A :=
    { carrier := {x | ∀ w ∈ 𝔤, τ (w * x) = 0}
      zero_mem' := by simp
      add_mem' := fun hx hz w hw ↦ by rw [mul_add, map_add, hx w hw, hz w hw, add_zero]
      smul_mem' := fun r _ hx w hw ↦ by rw [mul_smul_comm, map_smul, hx w hw, smul_zero] }
  have hs : (towerGaugeAverage F W i ω z : A) ∈ S :=
    towerGaugeAverage_mem_of_pathHolonomy (S := S) (W := W) (F := F)
      (fun j hj hj' c m hm Γ hΓ _ hx ↦ trace_mul_unitaryConj_eq_zero hτ
        (h j hj hj' c m hm Γ hΓ) hx) hω z
  exact hs y hy

namespace Multiscale

variable [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
  (b : Module.Basis κ ℝ 𝔤) (B : Module.Basis η ℝ (selfAdjoint A))
  (e : κ ↪ η) (he : ∀ i, (B (e i) : A) = b i)
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
  (hB : ∀ i j, τ ((B i : A) * B j) = if i = j then 1 else 0)

include he hB

omit [DecidableEq κ] [Fintype η] [Fintype κ] in
/-- The extra basis vectors annihilate the physical colours. -/
theorem trace_mul_basis_eq_zero_of_notMem_range [Finite κ] {j : η} (hj : j ∉ Set.range e)
    (x : A) (hx : x ∈ 𝔤) : τ (x * (B j : A)) = 0 := by
  let := Fintype.ofFinite κ
  let y : 𝔤 := ⟨x, hx⟩
  have heq : x = ∑ i, b.repr y i • (b i : A) := by
    simpa only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul] using
      congrArg (fun z : 𝔤 ↦ (z : A)) (b.sum_repr y).symm
  rw [heq, sum_mul, map_sum]
  exact sum_eq_zero fun i _ ↦ by
    rw [smul_mul_assoc, map_smul, ← he, hB, ite_eq_right (fun h ↦ hj ⟨i, h⟩), smul_zero]

include hτ hb in
/-- The colour representation at one stabilising link has the restricted
representation as a reducing block in any adapted orthonormal basis. -/
theorem adjointColour_apply_single_of_inclusion (u : unitary A)
    (hu : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u)) :
    let V := (selfAdjoint.adjointColour B τ hτ hB u :
      EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η)
    let U := (LinearMap.toEuclideanUnitary ((Unitary.conjRep ℝ A u).restrict hu) b
      (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb hu) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (∀ i j, V (EuclideanSpace.single (e j) 1) (e i) = U (EuclideanSpace.single j 1) i) ∧
    (∀ i, i ∉ Set.range e → ∀ j, V (EuclideanSpace.single (e j) 1) i = 0) ∧
    (∀ j, j ∉ Set.range e → ∀ i, V (EuclideanSpace.single j 1) (e i) = 0) := by
  dsimp only
  simp only [selfAdjoint.adjointColour_apply_single, LinearMap.toEuclideanUnitary_apply_single,
    LinearMap.toMatrix_apply, selfAdjoint.repr_eq_trace_mul B hB,
    Submodule.repr_eq_trace_mul hb, selfAdjoint.coe_unitaryConjLinear_apply, he]
  refine ⟨fun _ _ ↦ rfl, fun i hi j ↦ ?_, fun j hj i ↦ ?_⟩
  · rw [hτ]
    exact (congrArg Complex.ofReal
      (trace_mul_basis_eq_zero_of_notMem_range b B e he hB hi _ (hu (b j).2))).trans
        Complex.ofReal_zero
  · let := Module.Finite.of_basis b
    obtain ⟨T, -, hT⟩ := Unitary.exists_linearIsometryEquiv_restrict_conjRep hu
    have hu' : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u⁻¹) := by
      intro x hx
      change star (u : A) * x * star (star (u : A)) ∈ 𝔤
      rw [star_star, ← show (T.symm ⟨x, hx⟩ : A) = _ from hT _]
      exact (T.symm _).2
    exact (congrArg Complex.ofReal (trace_mul_unitaryConj_eq_zero hτ hu'
      (trace_mul_basis_eq_zero_of_notMem_range b B e he hB hj) _ (b i).2)).trans
        Complex.ofReal_zero

variable [NeZero L] [NeZero N] {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "X" => ι → ZMod (towerSize L N K)
local notation "𝒱" => selfAdjoint.adjointColour B τ hτ hB

omit he [DecidableEq κ] [Fintype κ] in
/-- The corner entries of the cell kernel are coefficients of the response to a
single-site input. The volume converts the mean to the sum in the scalar operator. -/
theorem cellKernelMatrix_gaugeAverageKernel_apply_corner (hF : IsContourChoice F)
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) (W : LatticeLink X ι → unitary A)
    (r p : X × η) (hr : layerCorner L k Ω r.1 = r.1) :
    cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω W c z 𝒱) r p =
      (L : ℂ) ^ (Fintype.card ι * layer k Ω r.1) *
        (τ ((B r.2 : A) * (towerGaugeAverage F W (K - layer k Ω r.1)
          (Pi.single p.1 (B p.2)) (towerIndex L N K (K - layer k Ω r.1) r.1) : A)) : ℂ) := by
  have h := towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec B τ hτ hB hF hgeom hkK W hr
    (Pi.single p.1 (B p.2))
  have hs : (fun q : X × η ↦
      (B.repr ((Pi.single p.1 (B p.2) : X → selfAdjoint A) q.1) q.2 : ℂ)) = Pi.single p 1 := by
    funext q
    by_cases h : q.1 = p.1
    · by_cases hi : q.2 = p.2
      · simp [Pi.single_apply, h, hi, Prod.ext_iff]
      · simp [h, hi, Prod.ext_iff]
    · simp [h, Prod.ext_iff]
  rw [hs] at h
  have h' := congrArg (fun v : EuclideanSpace ℂ η ↦ v r.2) h
  change (B.repr _ r.2 : ℂ) = ((_ : ℝ) • euclideanField _ r.1) r.2 at h'
  rw [selfAdjoint.repr_eq_trace_mul B hB, PiLp.smul_apply, Complex.real_smul] at h'
  rw [h', Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))), one_mul]
  simp [euclideanField, mulVec, dotProduct, Pi.single_apply]


include hτ in
omit [DecidableEq κ] in
/-- Each column of the adjoint corner average is the corresponding ambient
column extended by zero. No scalar Green matrix enters this identity. -/
theorem conjTranspose_averageOn_mulVec_extend
    (hF : IsContourChoice F) (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K)
    (hperp : ∀ c, layerCorner L k Ω c = c → ∀ ω : X → selfAdjoint A,
      (∀ x, ∀ y ∈ 𝔤, τ (y * (ω x : A)) = 0) → ∀ y ∈ 𝔤, τ (y *
        (towerGaugeAverage F W (K - layer k Ω c) ω
          (towerIndex L N K (K - layer k Ω c) c) : A)) = 0)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    {Q : Matrix (X × κ) (X × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ if layerCorner L k Ω r.1 = r.1 then
      (L : ℂ) ^ (Fintype.card ι * layer k Ω r.1) *
        (τ ((b r.2 : A) * (towerGaugeAverage F W (K - layer k Ω r.1)
          (Pi.single p.1 (Submodule.inclusion h𝔤 (b p.2)))
          (towerIndex L N K (K - layer k Ω r.1) r.1) : A)) : ℂ) else 0)
    (S : Finset X) :
    let P := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω W c z 𝒱)
    let j := fun r : {x : X × κ // x.1 ∈ S} ↦
      (⟨(r.1.1, e r.1.2), r.2⟩ : {x : X × η // x.1 ∈ S})
    let i := fun r : CornerIndex L k Ω S κ ↦
      (⟨(r.1.1, e r.1.2), r.2⟩ : CornerIndex L k Ω S η)
    (∀ r p, Q r p ≠ 0 → layerCorner L k Ω p.1 = r.1) ∧
      ∀ v, (averageOn S L k Ω P)ᴴ *ᵥ extend i v 0 =
        extend j ((averageOn S L k Ω Q)ᴴ *ᵥ v) 0 := by
  intro P j i
  have hj : Injective j := by
    rintro ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩
    simp [j]
  have hi : Injective i := by
    rintro ⟨⟨x, a⟩, hx⟩ ⟨⟨y, b⟩, hy⟩
    simp [i]
  have hbe : ∀ a, B (e a) = Submodule.inclusion h𝔤 (b a) := fun a ↦ Subtype.ext (he a)
  have heq (r p : X × κ) (hr : layerCorner L k Ω r.1 = r.1) :
      P (r.1, e r.2) (p.1, e p.2) = Q r p := by
    unfold P
    rw [hQ, of_apply, ite_eq_left hr, cellKernelMatrix_gaugeAverageKernel_apply_corner B hτ hB
      hF hgeom hkK W _ _ hr]
    simp only [hbe, Submodule.coe_inclusion]
  constructor
  · intro r p hne
    have hr : layerCorner L k Ω r.1 = r.1 := by
      by_contra hn
      simp only [hQ, of_apply, ite_eq_right hn, ne_eq, not_true_eq_false] at hne
    rw [← heq r p hr] at hne
    exact cellKernelMatrix_apply_ne_zero (r := (r.1, e r.2)) (y := (p.1, e p.2)) hne
  refine (Matrix.mulVec_extend_eq_extend_iff hj hi).2
    ⟨fun p r ↦ congrArg star (heq r.1 p.1 r.2.1), ?_⟩
  intro p hp r
  have hn : p.1.2 ∉ Set.range e := fun ⟨a, ha⟩ ↦
    hp ⟨⟨(p.1.1, a), p.2⟩, Subtype.ext (Prod.ext rfl ha)⟩
  have hz : ∀ x : X, ∀ y ∈ 𝔤,
      τ (y * ((Pi.single p.1.1 (B p.1.2) : X → selfAdjoint A) x : A)) = 0 := by
    intro x y hy
    by_cases hx : x = p.1.1
    · rw [hx, Pi.single_eq_same]
      exact trace_mul_basis_eq_zero_of_notMem_range b B e he hB hn y hy
    · simp [Pi.single_eq_of_ne hx]
  change star (P (r.1.1, e r.1.2) p.1) = 0
  unfold P
  rw [cellKernelMatrix_gaugeAverageKernel_apply_corner B hτ hB hF hgeom hkK W _ _ r.2.1]
  simp only [he, hperp _ r.2.1 _ hz _ (b r.1.2).2, Complex.ofReal_zero, mul_zero, star_zero]


include hτ hb in
/-- Landau transport for the actual scalar tower at two arbitrary penalties. -/
theorem landau_towerGaugeAverage_of_inclusion
    (hF : IsContourChoice F) (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K)
    (hperp : ∀ c, layerCorner L k Ω c = c → ∀ ω : X → selfAdjoint A,
      (∀ x, ∀ y ∈ 𝔤, τ (y * (ω x : A)) = 0) → ∀ y ∈ 𝔤, τ (y *
        (towerGaugeAverage F W (K - layer k Ω c) ω
          (towerIndex L N K (K - layer k Ω c) c) : A)) = 0)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    {Q : Matrix (X × κ) (X × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ if layerCorner L k Ω r.1 = r.1 then
      (L : ℂ) ^ (Fintype.card ι * layer k Ω r.1) *
        (τ ((b r.2 : A) * (towerGaugeAverage F W (K - layer k Ω r.1)
          (Pi.single p.1 (Submodule.inclusion h𝔤 (b p.2)))
          (towerIndex L N K (K - layer k Ω r.1) r.1) : A)) : ℂ) else 0)
    (hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)))
    (S : Finset X) (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) {a a' : ℝ}
    (v : (X × ι) × κ → ℂ) :
    let U := fun l ↦
      LinearMap.toEuclideanUnitary ((Unitary.conjRep ℝ A (W l)).restrict (hW l)) b
        (Unitary.transpose_toMatrix_restrict_conjRep_mul_self hτ hb (hW l))
    let V := fun l ↦ 𝒱 (W l)
    let P := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω W c z 𝒱)
    IsUnit (multiscaleOperatorOn S L k Ω V P a') →
    IsUnit (cornerGreenSq S L k Ω V P a') →
    multiscaleLandauProjection S L k Ω U Q a *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ v) = 0 →
    multiscaleLandauProjection S L k Ω V P a' *ᵥ
      (((torusDiffMatrix V).submatrix id Subtype.val)ᴴ *ᵥ
        extend (fun p : (X × ι) × κ ↦ (p.1, e p.2)) v 0) = 0 := by
  intro U V P hM hK hv
  have hlink (l) := adjointColour_apply_single_of_inclusion b B e he hτ hb hB (W l) (hW l)
  have hD := torusDiffMatrix_mulVec_extend (U := U) (V := V) e
    (fun l ↦ (hlink l).1) (fun l ↦ (hlink l).2.1) (fun l ↦ (hlink l).2.2) S
  have hg := conjTranspose_averageOn_mulVec_extend b B e he hτ hB hF hgeom hkK hperp h𝔤 hQ S
  exact landau_of_intertwines (P := P) (V := V) (U := U) hgeom hg.1 S hS
    (fun r p h ↦ cellKernelMatrix_apply_ne_zero (r := r) (y := p) h) hM hK
    (fun w ↦ extend (fun r ↦ ⟨(r.1.1, e r.1.2), r.2⟩) w 0)
    (fun w ↦ extend (fun p ↦ (p.1, e p.2)) w 0)
    (fun w ↦ extend (fun r ↦ ⟨(r.1.1, e r.1.2), r.2⟩) w 0) hD.1 hD.2 hg.2 hv

attribute [local instance] instDecidableEqLevelBondRows

include hτ in
omit [DecidableEq κ] in
/-- The selected bond directions give entire columns of the tower derivative.
The output coordinates outside the inclusion vanish by invariance of the average. -/
theorem towerLevelLineSum_mulVec_extend
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hW : ∀ i Y, (∀ l, (Y l : A) ∈ 𝔤) → ∀ c, (towerBlockSumAverage F W i Y c : A) ∈ 𝔤)
    (Q : Matrix (LevelBond (univ : Finset X) L k Ω × κ) ((X × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦
      (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        τ ((b r.2 : A) * (towerBlockSumAverage F W (K - r.1.1.1.1)
          (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
          ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)) : ℝ) : ℂ))
    (P : Matrix (LevelBond (univ : Finset X) L k Ω × η) ((X × ι) × η) ℂ)
    (hP : P = Matrix.of fun r p ↦
      (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis B K) (levelBasis B (K - r.1.1.1.1))
          (towerBlockSumAverage F W (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
          (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)) (v : (X × ι) × κ → ℂ) :
    P *ᵥ extend (fun p : (X × ι) × κ ↦ (p.1, e p.2)) v 0 =
      extend (fun r : LevelBond univ L k Ω × κ ↦ (r.1, e r.2)) (Q *ᵥ v) 0 := by
  have hj : Injective (fun p : (X × ι) × κ ↦ (p.1, e p.2)) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp
  have hi : Injective (fun p : LevelBond univ L k Ω × κ ↦ (p.1, e p.2)) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp
  refine (Matrix.mulVec_extend_eq_extend_iff hi hj).2 ⟨?_, ?_⟩ v
  · intro r p
    have hu : B (e p.2) = Submodule.inclusion h𝔤 (b p.2) := Subtype.ext (he _)
    simp only [hQ, hP, of_apply, LinearMap.toMatrix_apply, levelBasis_repr_apply,
      levelBasis_apply, hu, selfAdjoint.repr_eq_trace_mul B hB, he]
  · intro r hr p
    have hn : r.2 ∉ Set.range e := fun ⟨a, ha⟩ ↦ hr ⟨(r.1, a), Prod.ext rfl ha⟩
    have hx : ∀ l, ((Pi.single ⟨p.1.1, p.1.2⟩
        (B (e p.2)) : LatticeLink X ι → selfAdjoint A) l : A) ∈ 𝔤 := by
      intro l
      by_cases hl : l = ⟨p.1.1, p.1.2⟩
      · rw [hl, Pi.single_eq_same, he]
        exact (b p.2).2
      · simp [Pi.single_eq_of_ne hl]
    simp only [hP, of_apply, LinearMap.toMatrix_apply, levelBasis_repr_apply, levelBasis_apply,
      selfAdjoint.repr_eq_trace_mul B hB]
    rw [hτ, trace_mul_basis_eq_zero_of_notMem_range b B e he hB hn _ (hW _ _ hx _), mul_zero,
      Complex.ofReal_zero]

end Multiscale

end LatticeGauge
