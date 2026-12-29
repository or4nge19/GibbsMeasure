/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletNonpositiveWitness

/-!
# A proper domain with a large plaquette outside it, where the operator of its action is coercive

The operator `(H_P + D R Dᴴ + Qᴴ W Q)↾S` of the action of the plaquettes `P` of a domain `S` reads
the background on the links of `S` only. On the box `S` of side `4 L` around the block of the
origin, at the background equal to `-1` on the links transverse to `μ₀` based on the hyperplane
`x μ₀ = 3 L` (just outside `S`) and to `1` elsewhere, a plaquette through a normal boundary link of
`S` has holonomy `-1`, so the plaquette hypothesis of the torus theorems fails; every premise of
`sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le` holds there.

* `selfAdjoint.adjointColour_neg_one`: the adjoint representation of `-1` is the identity;
* `plaquetteHolonomy_eq_one_of_forall_mem_pathLinks`: a plaquette whose links carry `1` has
  holonomy `1`;
* `three_lt_torusDist_of_not_forall_val_add_lt`: the box is more than `3` from the block;
* `exists_pos_forall_sum_mul_norm_sq_le_re_torusHessianMatrixOn_hyperplane`: the witness.
-/

@[expose] public section

open Finset Matrix

namespace selfAdjoint

variable {A : Type*} [CStarAlgebra A]

/-- Conjugation by `-1` is the identity. -/
theorem unitaryConjLinear_neg_one : unitaryConjLinear (-1 : unitary A) = LinearMap.id := by
  ext a
  simp [coe_unitaryConjLinear_apply, Unitary.coe_neg]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A))
  {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

/-- **The adjoint representation of `-1` is the identity.** -/
theorem adjointColour_neg_one : adjointColour b τ hτ hb (-1) = 1 := by
  rw [← map_one (adjointColour b τ hτ hb)]
  refine Subtype.ext ?_
  rw [coe_adjointColour, coe_adjointColour, unitaryConjLinear_neg_one, unitaryConjLinear_one]

end selfAdjoint

namespace LatticeGauge.Multiscale

variable {ι : Type*} [LinearOrder ι] {A : Type*} [CStarAlgebra A] {n : ℕ}

omit [LinearOrder ι] in
/-- **The box of side `4 L` around the block of the origin is more than `3` from it** in the `ℓ¹`
distance of the torus: for `L ≥ 4` on a torus of side at least `5 L`, a site with
`(x μ + L) mod n ≥ 4 L` at some `μ` is at distance at least `L` from the block of side `L` of the
origin. -/
theorem three_lt_torusDist_of_not_forall_val_add_lt [Fintype ι] [NeZero n] {L : ℕ}
    (hL : 4 ≤ L) (hn : 5 * L ≤ n) {x y : ι → ZMod n}
    (hx : ¬ ∀ μ, (x μ + (L : ZMod n)).val < 4 * L) (hy : blockCorner L 1 y = 0) :
    3 < torusDist x y := by
  obtain ⟨μ, hμ⟩ := not_forall.1 hx
  have hyv := val_lt_of_blockCorner_one_eq_zero (by omega) hy μ
  have hvL : ((L : ℕ) : ZMod n).val = L := ZMod.val_natCast_of_lt (by omega)
  have hlt := ZMod.val_lt (x μ)
  rw [ZMod.val_add, hvL] at hμ
  have hxv' : (x μ).val + L < n := by
    by_contra h
    have h' : ((x μ).val + L) % n = (x μ).val + L - n := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h'] at hμ
    omega
  rw [Nat.mod_eq_of_lt hxv'] at hμ
  have hsub : (x μ - y μ).val = (x μ).val - (y μ).val := ZMod.val_sub (by omega)
  have hmin : L ≤ (x μ - y μ).valMinAbs.natAbs := by
    rw [ZMod.valMinAbs_natAbs_eq_min, hsub]
    omega
  have h1 : (((x μ - y μ).valMinAbs.natAbs : ℕ) : ℝ) ≤ torusDist x y := by
    unfold torusDist
    exact single_le_sum (f := fun ν ↦ (((x ν - y ν).valMinAbs.natAbs : ℕ) : ℝ))
      (fun ν _ ↦ by positivity) (mem_univ μ)
  have h2 : (3 : ℝ) < L := by exact_mod_cast (show 3 < L by omega)
  calc (3 : ℝ) < L := h2
    _ ≤ (((x μ - y μ).valMinAbs.natAbs : ℕ) : ℝ) := by exact_mod_cast hmin
    _ ≤ torusDist x y := h1

/-- **A plaquette whose four links carry `1` has holonomy `1`.** -/
theorem plaquetteHolonomy_eq_one_of_forall_mem_pathLinks
    {W : LatticeLink (ι → ZMod n) ι → unitary A} (p : LatticePlaquette (ι → ZMod n) ι)
    (h : ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), W l = 1) :
    plaquetteHolonomy (Pi.single · 1) W p = 1 := by
  obtain ⟨s, d₁, d₂, hd⟩ := p
  have h1 := h ⟨s, d₁⟩ (by rw [pathLinks_squareWord]; simp)
  have h2 := h ⟨s + Pi.single d₁ 1, d₂⟩ (by rw [pathLinks_squareWord]; simp)
  have h3 := h ⟨s + Pi.single d₂ 1, d₁⟩ (by rw [pathLinks_squareWord]; simp)
  have h4 := h ⟨s, d₂⟩ (by rw [pathLinks_squareWord]; simp)
  simp [plaquetteHolonomy, squareHolonomy, h1, h2, h3, h4]

section Witness

open scoped ComplexOrder

variable [Fintype ι] {κ : Type*} [Fintype κ] [DecidableEq κ] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

attribute [local instance] instDecidableEqLevelBondRows in
/-- **A proper domain with a plaquette of holonomy `-1` outside it, where the operator of the
action of the domain is coercive**: on the torus of side `L N`, `L ≥ 4`, with the geometry of depth
`1` of the block of the origin, the box `S` of side `4 L` around it and `W = -1` on the links
transverse to `μ₀` based on `x μ₀ = 3 L`, `1` elsewhere: `S ≠ univ`, a plaquette has holonomy `-1`,
and `∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (H_P + D R Dᴴ + Qᴴ W Q)↾S v⟩`, `C` before `N`, the averages the print's
at the unit field.
Exercises: (i) the premises of `sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le` jointly
outside the hypothesis of the torus theorems; (iii) the holonomy `-1`, stated here. Not compiled:
the equality of the averages at `W` with those at the unit field (their locality). -/
theorem exists_pos_forall_sum_mul_norm_sq_le_re_torusHessianMatrixOn_hyperplane
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 4 ≤ L) {a : ℝ} (ha : 0 < a)
    {μ₀ ν₀ : ι} (hν₀ : ν₀ ≠ μ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      let Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      let S : Finset (ι → ZMod (towerSize L N 1)) :=
        univ.filter fun x ↦ ∀ μ, (x μ + (L : ZMod (towerSize L N 1))).val < 4 * L
      let x₀ : ι → ZMod (towerSize L N 1) :=
        Pi.single μ₀ ((3 * L - 1 : ℕ) : ZMod (towerSize L N 1))
      let W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A := fun l ↦
        if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1
      let P : Finset (LatticePlaquette (ι → ZMod (towerSize L N 1)) ι) :=
        univ.filter fun p ↦ ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
          l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S
      ∀ Q : Matrix (LevelBond S L 1 Ω × κ) (((ι → ZMod (towerSize L N 1)) × ι) × κ) ℂ,
      Q = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) (1 - r.1.1.1.1))
            (⟨towerIndex L N 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) →
      S ≠ univ ∧ (∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1) ∧
      ∀ v : BondOn S κ → ℂ, ∑ i, (layerScale L 1 Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
        C * RCLike.re (star v ⬝ᵥ ((torusHessianMatrixOn b τᵣ P W +
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N 1)) × κ // x.1 ∈ S} → _) *
            multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) c z 𝒜)) a *
            ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)ᴴ +
          Qᴴ * diagonal (fun r : LevelBond S L 1 Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
          Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on
      (ι := ι) (κ := κ) (A := A) (by omega : 3 ≤ L) b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb ha
  have hc0 : 0 < K₃ * (1 + 8 * Fintype.card ι / a) :=
    mul_pos hK₃ (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) ha.le))
  refine ⟨2 * (K₃ * (1 + 8 * Fintype.card ι / a)), mul_pos two_pos hc0, fun N _ hN hN2 ↦ ?_⟩
  intro Ω S x₀ W P Q hQ
  have hN5 : 5 ≤ N := by omega
  have hn5 : 5 * L ≤ towerSize L N 1 := by
    change 5 * L ≤ L * N
    nlinarith
  obtain ⟨hgeom, hΩS, hsep1, -⟩ := exists_eq_one_and_not_posSemidef_multiscaleOneFormOperator_add
    b τ htr hb (L := L) (N := N) hN5 μ₀ (a := -2)
    (by have h : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
  have h1c : ((1 : ℕ) : ZMod (towerSize L N 1)) = 1 := Nat.cast_one
  have hv1 : (1 : ZMod (towerSize L N 1)).val = 1 := by
    rw [← h1c, ZMod.val_natCast_of_lt (show 1 < towerSize L N 1 by omega)]
  have hn : (1 : ZMod (towerSize L N 1)) ≠ 0 := fun h ↦ by
    have h' := congrArg ZMod.val h
    rw [hv1, ZMod.val_zero] at h'
    exact one_ne_zero h'
  have hc3 : ((3 * L - 1 : ℕ) : ZMod (towerSize L N 1)) = 3 * (L : ZMod _) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ 3 * L by omega)]
    push_cast
    ring
  have h4 : x₀ μ₀ + 1 + (L : ZMod (towerSize L N 1)) = ((4 * L : ℕ) : ZMod _) := by
    change (Pi.single μ₀ ((3 * L - 1 : ℕ) : ZMod (towerSize L N 1)) :
      ι → ZMod (towerSize L N 1)) μ₀ + 1 + (L : ZMod (towerSize L N 1)) = _
    rw [Pi.single_eq_same, hc3]
    push_cast
    ring
  have hS : ∀ z ∈ S, z μ₀ ≠ x₀ μ₀ + 1 := fun z hz hzμ ↦ by
    have h' := (mem_filter.1 hz).2 μ₀
    rw [hzμ, h4, ZMod.val_natCast_of_lt (show 4 * L < towerSize L N 1 by omega)] at h'
    omega
  have hx₁ : x₀ + Pi.single μ₀ 1 ∉ S := fun h ↦ hS _ h (by simp)
  have hSne : S ≠ univ := fun h ↦ hx₁ (by rw [h]; exact mem_univ _)
  have hplaq : ∃ p, plaquetteHolonomy (Pi.single · 1) W p = -1 := by
    rcases lt_or_gt_of_ne hν₀ with h | h
    · exact ⟨⟨x₀, ν₀, μ₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one hn x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
    · exact ⟨⟨x₀, μ₀, ν₀, h⟩, plaquetteHolonomy_hyperplaneField_eq_neg_one hn x₀ μ₀ _
        (by rw [pathLinks_squareWord]; simp)⟩
  have hp1 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) p = 1 :=
    fun p ↦ plaquetteHolonomy_eq_one_of_forall_mem_pathLinks p fun _ _ ↦ rfl
  have hAd : ∀ l, 𝒜 (W l) = 1 := fun l ↦ by
    change 𝒜 (if l.dir ≠ μ₀ ∧ l.site μ₀ = x₀ μ₀ + 1 then (-1 : unitary A) else 1) = 1
    split_ifs
    · exact selfAdjoint.adjointColour_neg_one b _ hb
    · exact map_one _
  have hU1 : (fun l : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦
      𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) l)) =
        fun l ↦ 𝒜 (W l) :=
    funext fun l ↦ by simp only [Pi.one_apply, map_one, hAd]
  have h3 : ∀ v : BondOn S κ → ℂ, ∑ i, (layerScale L 1 Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L 1 Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω
          (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) c z 𝒜)) Q a *ᵥ v)) := by
    intro v
    have h := H N 1 hN hN2 1 Ω (univ : Finset ι).toList le_rfl hgeom
      (by change 4 * L ^ 1 ≤ L * N; nlinarith) (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ)) ϱ₀ le_rfl (fun j hj hj1 ↦ absurd hj1 (by omega))
      contourFamily isContourChoice_contourFamily 1
      (fun p ↦ by
        rw [hp1 p, OneMemClass.coe_one, sub_self, norm_zero]
        exact div_nonneg hε₁.le (sq_nonneg _))
      S hΩS hsep1 Q hQ v
    rw [hU1] at h
    exact h
  have hsep3 : ∀ x ∉ S, ∀ y ∈ Ω 1, 3 < torusDist x y := fun x hx y hy ↦
    three_lt_torusDist_of_not_forall_val_add_lt hL hn5
      (fun h ↦ hx (mem_filter.2 ⟨mem_univ _, h⟩)) (by simpa [Ω] using hy)
  have hWP : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      0 / layerScale L 1 Ω p.site ^ 2 := fun p hp ↦ by
    rw [plaquetteHolonomy_eq_one_of_forall_mem_pathLinks (W := W) p fun l hl ↦
      hyperplaneField_eq_one_of_mem x₀ μ₀ hS l ((mem_filter.1 hp).2 l hl),
      OneMemClass.coe_one, sub_self, norm_zero, zero_div]
  have key := fun v ↦ sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le b τ htr hb W Ω S P
    (cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L N 1 contourFamily 1 Ω
      (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) c z 𝒜)) Q ha
    (fun w r hr ↦ towerLevelLineSum_mulVec_apply_of_level_zero b S 1 hQ w r hr)
    (fun r i h ↦ isLevelBond_zero_of_covariantCurlMatrixOn_ne hgeom.nested hsep3 _ r i h)
    (ϱ := 4 * L) le_rfl (by omega) hgeom.nested (fun j hj hj1 ↦ absurd hj1 (by omega)) le_rfl
    hWP hK₃ (by rw [mul_zero]; exact (inv_pos.2 (mul_pos two_pos hc0)).le) h3 v
  exact ⟨hSne, hplaq, key⟩

end Witness

/-- info:
'selfAdjoint.unitaryConjLinear_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  selfAdjoint.unitaryConjLinear_neg_one

/-- info:
'selfAdjoint.adjointColour_neg_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  selfAdjoint.adjointColour_neg_one

/-- info:
'LatticeGauge.Multiscale.three_lt_torusDist_of_not_forall_val_add_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.three_lt_torusDist_of_not_forall_val_add_lt

/-- info:
'LatticeGauge.Multiscale.plaquetteHolonomy_eq_one_of_forall_mem_pathLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.plaquetteHolonomy_eq_one_of_forall_mem_pathLinks

/-- info:
'LatticeGauge.Multiscale.exists_pos_forall_sum_mul_norm_sq_le_re_torusHessianMatrixOn_hyperplane'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pos_forall_sum_mul_norm_sq_le_re_torusHessianMatrixOn_hyperplane

end LatticeGauge.Multiscale
