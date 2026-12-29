/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGauge

/-!
# Pointwise bounds of `G'(U)` with Dirichlet conditions

T. Bałaban, CMP 99 (1985) (3.42), first two bounds, for `G'(U) = (Ω₀ Δ'_a Ω₀)⁻¹` with Dirichlet
conditions outside `S = Ω₀` (`multiscaleOperatorOn`), under the regularity condition (3.35) in
local gauges at the sites of `Ω₁` only (`exists_norm_dirichletSolution_cellKernel_le`), when `Ω₁`
is separated from the complement of `S` and the source lies in `S`. The solution is read on the
whole torus, extended by `0` (`dirichletSolution`).

**Proof.** The weighted bootstrap of `LatticeGauge.Multiscale.MultiscaleCovariant`, for every
`L ≥ 2`. At a site `y` of a layer `j ≥ 1` the covariant heat step applies in the gauge of `y`
(`localNorm_le_of_torusCutoff_of_local_eq`): its patch lies in `S`, where the extended solution
solves the equation (`multiscaleOperator_mulVec_dirichletSolution`), and the patch energies and
the averaging term come from the weighted `L²` decay of the Dirichlet operator
(`exists_norm_star_dotProduct_dirichletSolution_le`,
`sqrt_sum_norm_sq_le_of_cell_of_forall_star_dotProduct_le`,
`norm_cellKernelMatrix_mass_le_of_cell_of_forall_star_dotProduct_le`). At a site of layer `0` the
scale is `1` and the weighted `L²` decay bounds the field directly
(`norm_apply_le_of_forall_star_dotProduct_le`, `localNorm_le_of_layer_eq_zero`).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-! ### Sources on a cell -/

section Source

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Scales across layers**: `ℓ(x)^q ≤ ℓ(c)^q L^q e^{b ρ(x)}` for `q log L ≤ b (ϱ - 1)`, `ρ` the
layer distance to the cell of `c`. -/
theorem layerScale_pow_le_mul_exp (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) {b : ℝ} (hb : 0 ≤ b) (q : ℕ) (hq : q * Real.log L ≤ b * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    layerScale L k Ω x ^ q ≤ layerScale L k Ω c ^ q * ((L : ℝ) ^ q *
      Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have h := pow_mul_natDist_le_exp hgeom hsep hϱ1 hb q hq hc x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c; positivity))
  simp only [layerScale, ← pow_mul, ← pow_add]
  refine pow_le_pow_right₀ hL1 ?_
  have : layer k Ω x ≤ layer k Ω c + Nat.dist (layer k Ω c) (layer k Ω x) := by
    unfold Nat.dist; omega
  nlinarith

end Source

/-! ### The Dirichlet solution -/

section Dirichlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The solution with Dirichlet conditions outside `S`**, extended by `0`:
`ũ = ext ((Ω₀ B Ω₀)⁻¹ f|_S)`. -/
noncomputable def dirichletSolution (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    (f : (ι → ZMod n) × κ → ℂ) : (ι → ZMod n) × κ → ℂ :=
  Function.extend Subtype.val
    ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
      fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ f p.1) 0

theorem dirichletSolution_apply_of_not_mem {S : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {f : (ι → ZMod n) × κ → ℂ}
    {p : (ι → ZMod n) × κ} (hp : p.1 ∉ S) : dirichletSolution S L k Ω U Q a f p = 0 := by
  rw [dirichletSolution, Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hp (hq ▸ q.2)]
  rfl

/-- The Dirichlet operator is invertible for an averaging of the cells. -/
theorem isUnit_multiscaleOperatorOn_of_isCellAverage (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) :
    IsUnit (multiscaleOperatorOn S L k Ω U Q a) := by
  have hL0 : 0 < L := hgeom.one_le
  exact isUnit_of_sum_mul_norm_sq_le
    (Γ := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ γ / layerScale L k Ω x.1.1 ^ 2)
    (fun x ↦ by have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1; positivity)
    (Matrix.sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec hL0 hgeom.nested
        hgeom.block ha hQ.cell))

/-- **The Dirichlet solution solves the equation on `S`.** -/
theorem multiscaleOperator_mulVec_dirichletSolution (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a γ : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ) (S : Finset (ι → ZMod n)) (f : (ι → ZMod n) × κ → ℂ)
    {p : (ι → ZMod n) × κ} (hp : p.1 ∈ S) :
    (multiscaleOperator L k Ω U Q a *ᵥ dirichletSolution S L k Ω U Q a f) p = f p := by
  have hU := isUnit_multiscaleOperatorOn_of_isCellAverage hgeom ha hγ hQ S
  have h := congrFun (submatrix_mulVec_eq_mulVec_extend
    (e := (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))
    Subtype.val_injective Subtype.val (multiscaleOperator L k Ω U Q a)
    ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
      fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ f p.1))
    (⟨p, hp⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ S})
  rw [← multiscaleOperatorOn, mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hU), one_mulVec] at h
  exact h.symm

/-- **Weighted `L²` decay of the Dirichlet solution and of its covariant differences**, read on the
whole torus: for an averaging of the cells with lower bound `γ > 0` there are `ε ∈ (0, 1]` and `C`
such that, for `f` supported in `S ∩ F`, `‖⟨g, ũ⟩‖ ≤ C e^{-D₀} (∑ ‖g‖² ℓ²)^{1/2} (∑ ‖f‖² ℓ²)^{1/2}`
and `‖⟨h, D ũ⟩‖ ≤ C e^{-D₀} ‖h‖ (∑ ‖f‖² ℓ²)^{1/2}` when `ε ρ_F ≥ D₀` on the supports. -/
theorem exists_norm_star_dotProduct_dirichletSolution_le (ι κ : Type*) [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] (a : ℝ) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 ≤ C ∧ ∀ (n : ℕ) [NeZero n]
      (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ),
      IsMultiscaleGeometry L k Ω → IsCellAverage L k Ω U Q a γ →
      ∀ (S F : Finset (ι → ZMod n)) (hF : F.Nonempty) (f : (ι → ZMod n) × κ → ℂ),
      (∀ y, f y ≠ 0 → y.1 ∈ S) → (∀ y, f y ≠ 0 → y.1 ∈ F) → ∀ D₀ : ℝ,
      (∀ g : (ι → ZMod n) × κ → ℂ, (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF y.1) →
        ‖star g ⬝ᵥ dirichletSolution S L k Ω U Q a f‖ ≤ C * Real.exp (-D₀) *
          (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
            Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2))) ∧
      (∀ h : ((ι → ZMod n) × ι) × κ → ℂ,
        (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) →
        ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a f)‖ ≤
          C * Real.exp (-D₀) * (Real.sqrt (∑ b, ‖h b‖ ^ 2) *
            Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2))) := by
  obtain ⟨ε, hε, hε1, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  set s := multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε
  have hs0 : 0 ≤ s := multiscaleError_nonneg ha hγ
  have hs1 : 0 < 1 - s := by linarith
  set η := Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ))
  set C₁ := (1 - s)⁻¹ * γ⁻¹
  set C₂ := η * (1 - s)⁻¹ * Real.sqrt γ⁻¹
  have hγs : Real.sqrt γ⁻¹ * Real.sqrt γ⁻¹ = γ⁻¹ := Real.mul_self_sqrt (inv_pos.2 hγ).le
  refine ⟨ε, max C₁ C₂, hε, hε1, le_max_of_le_left (by positivity),
    fun n _ L k Ω U Q hgeom hQ S F hF f hfS hf D₀ ↦ ⟨fun g hg ↦ ?_, fun h hh ↦ ?_⟩⟩
  all_goals
    set fS : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ := fun p ↦ f p.1
    have hfS' : ∀ x, fS x ≠ 0 → x.1.1 ∈ F := fun x hx ↦ hf x.1 hx
    have hfsum : ∑ x, ‖fS x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2) =
        γ⁻¹ * ∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2 := by
      rw [sum_norm_sq_div_eq (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ fS x)
        (fun x ↦ layerScale L k Ω x.1.1)]
      congr 1
      have := sum_extend_zero (𝕜 := ℂ) (e := (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} →
        (ι → ZMod n) × κ)) Subtype.val_injective fS
        (fun y w ↦ ‖w‖ ^ 2 * layerScale L k Ω y.1 ^ 2) (fun _ ↦ by simp)
      rw [← this]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y.1 ∈ S
      · rw [Subtype.val_injective.extend_apply fS 0 (⟨y, hy⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ S})]
      · rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hy (hq ▸ q.2)]
        by_cases hfy : f y = 0
        · rw [hfy]; simp
        · exact absurd (hfS y hfy) hy
  · have h1 := norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ hQ S hF hε.le hs
      (f := fS) (g := fun x ↦ g x.1) hfS' fun x hx ↦ hg x.1 hx
    have hgsum : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ‖g x.1‖ ^ 2 /
        (γ / layerScale L k Ω x.1.1 ^ 2) ≤ γ⁻¹ * ∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2 := by
      rw [sum_norm_sq_div_eq (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ g x.1)
        (fun x ↦ layerScale L k Ω x.1.1)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hγ).le
      have := sum_extend_zero (𝕜 := ℂ) (e := (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} →
        (ι → ZMod n) × κ)) Subtype.val_injective (fun x ↦ g x.1)
        (fun y w ↦ ‖w‖ ^ 2 * layerScale L k Ω y.1 ^ 2) (fun _ ↦ by simp)
      rw [← this]
      refine sum_le_sum fun y _ ↦ ?_
      by_cases hy : y.1 ∈ S
      · rw [Subtype.val_injective.extend_apply (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ g x.1)
          0 (⟨y, hy⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ S})]
      · rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hy (hq ▸ q.2)]
        simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, zero_mul]
        positivity
    have hpair : star g ⬝ᵥ dirichletSolution S L k Ω U Q a f =
        star (fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ g x.1) ⬝ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ fS) := by
      simp only [dotProduct, Pi.star_apply, dirichletSolution]
      exact sum_extend_zero Subtype.val_injective _ (fun y w ↦ star (g y) * w)
        fun _ ↦ mul_zero _
    rw [hpair]
    refine h1.trans ?_
    rw [hfsum, Real.sqrt_mul (inv_pos.2 hγ).le]
    have hgs := Real.sqrt_le_sqrt hgsum
    rw [Real.sqrt_mul (inv_pos.2 hγ).le] at hgs
    have hC : C₁ = (1 - s)⁻¹ * (Real.sqrt γ⁻¹ * Real.sqrt γ⁻¹) := by rw [hγs]
    have hF0 : 0 ≤ Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) := Real.sqrt_nonneg _
    calc (1 - s)⁻¹ * Real.exp (-D₀) * (Real.sqrt (∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
          ‖g x.1‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          (Real.sqrt γ⁻¹ * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
        ≤ (1 - s)⁻¹ * Real.exp (-D₀) * ((Real.sqrt γ⁻¹ *
            Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) *
          (Real.sqrt γ⁻¹ * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2))) := by
          gcongr
      _ = C₁ * Real.exp (-D₀) * (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) := by rw [hC]; ring
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have h1 := norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ hQ S
      hF hε.le hε1 hs (f := fS) (g := h) hfS' hh
    have hD : (torusDiffMatrix U).submatrix id Subtype.val *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ fS) =
        torusDiffMatrix U *ᵥ dirichletSolution S L k Ω U Q a f :=
      submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective _ _
    rw [hD, hfsum, Real.sqrt_mul (inv_pos.2 hγ).le] at h1
    refine h1.trans ?_
    calc _ = C₂ * Real.exp (-D₀) * (Real.sqrt (∑ b, ‖h b‖ ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)) := by
          simp only [C₂, η, s]; ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end Dirichlet

/-! ### Point values -/

section PointValues

/-- **Point values from a weighted `L²` decay**: if `‖⟨g, u⟩‖ ≤ C e^{-D₀} (∑ ‖g‖² w²)^{1/2} W`
whenever `ε ρ ≥ D₀` on the support of `g`, then testing against `δ_p` gives
`‖u(p)‖ ≤ C e^{-ε ρ(p)} w(p) W`. -/
theorem norm_apply_le_of_forall_star_dotProduct_le {Z : Type*} [Fintype Z]
    {u : Z → ℂ} (ρ w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) {ε C W : ℝ}
    (h : ∀ (D₀ : ℝ) (g : Z → ℂ), (∀ y, g y ≠ 0 → D₀ ≤ ε * ρ y) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) * (Real.sqrt (∑ y, ‖g y‖ ^ 2 * w y ^ 2) * W))
    (p : Z) : ‖u p‖ ≤ C * Real.exp (-(ε * ρ p)) * (w p * W) := by
  classical
  have h1 := h (ε * ρ p) (Pi.single p 1) fun y hy ↦ by
    have : y = p := by
      by_contra hne
      exact hy (by simp [hne])
    rw [this]
  have hsum : ∑ y, ‖(Pi.single p (1 : ℂ) : Z → ℂ) y‖ ^ 2 * w y ^ 2 = w p ^ 2 := by
    rw [sum_eq_single p (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  have hdot : star (Pi.single p (1 : ℂ) : Z → ℂ) ⬝ᵥ u = u p := by
    rw [dotProduct, sum_eq_single p (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  rwa [hsum, Real.sqrt_sq (hw p), hdot] at h1

end PointValues

/-! ### Sites of layer `0` -/

section LayerZero

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The weighted local norm at a site of layer `0`**: there `ℓ = 1`, and the weighted `L²`
decay of `u` and `D_U u` bounds it by `(1 + d) |κ| C L^{d+2} m₀`, the scale of the source cell
being paid by the decay (`pow_mul_natDist_le_exp`). -/
theorem localNorm_le_of_layer_eq_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hϱε : (Fintype.card ι + 2) * Real.log L ≤ ε / 2 * (ϱ - 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) {u f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) × κ → ℂ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) y.1) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    {x : ι → ZMod n} (hx : layer k Ω x = 0) :
    localNorm L k Ω U (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)) (ε / 2)
        u x ≤
      (1 + Fintype.card ι) * Fintype.card κ * (C * (L : ℝ) ^ (Fintype.card ι + 2)) * m₀ := by
  set d := Fintype.card ι
  set κc := Fintype.card κ
  set ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  set W := Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ : layerScale L k Ω x = 1 := by rw [layerScale, hx, pow_zero]
  have hρ0 : 0 ≤ ρ x := infLayerDist_nonneg _ x
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm x)
  set X := (L : ℝ) ^ (d + 2) * Real.exp (ε / 2 * ρ x)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1)
    (Real.one_le_exp (by positivity))
  have hW : W ≤ m₀ * X := by
    have h1 := sum_norm_sq_mul_layerScale_sq_le_of_cell hgeom hc hfc hm
    have h2 := pow_mul_natDist_le_exp hgeom hsep hϱ1 (by positivity : 0 ≤ ε / 2) (d + 2)
      (by push_cast; exact hϱε) hc x
    rw [hx, Nat.dist_zero_right] at h2
    have h3 : ((L : ℝ) ^ layer k Ω c) ^ (d + 2) ≤ X := by rw [← pow_mul, mul_comm]; exact h2
    calc W ≤ Real.sqrt (m₀ ^ 2 * X) :=
          Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)))
      _ = m₀ * Real.sqrt X := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm0]
      _ ≤ m₀ * X := by
          refine mul_le_mul_of_nonneg_left ?_ hm0
          calc Real.sqrt X ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            _ = X := Real.sqrt_sq (by linarith)
  set T := C * Real.exp (-(ε * ρ x)) * W
  have hpt : ∀ j, ‖u (x, j)‖ ≤ T := fun j ↦ by
    have := norm_apply_le_of_forall_star_dotProduct_le (Z := (ι → ZMod n) × κ) (u := u)
      (fun p ↦ ρ p.1) (fun p ↦ layerScale L k Ω p.1)
      (fun p ↦ (layerScale_pos hgeom.one_le p.1).le) (ε := ε) (C := C) (W := W)
      (fun D₀ g hg ↦ hR1 D₀ g hg) (x, j)
    rw [hℓ, one_mul] at this
    exact this
  have hDpt : ∀ μ j, ‖(torusDiffMatrix U *ᵥ u) ((x, μ), j)‖ ≤ T := fun μ j ↦ by
    have := norm_apply_le_of_forall_star_dotProduct_le (Z := ((ι → ZMod n) × ι) × κ)
      (u := torusDiffMatrix U *ᵥ u) (fun b ↦ ρ b.1.1) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
      (ε := ε) (C := C) (W := W) (fun D₀ h hh ↦ by
        have := hR2 D₀ h hh
        simp only [one_pow, mul_one]
        exact this) ((x, μ), j)
    rw [one_mul] at this
    exact this
  have hE : ∀ v : (ι → ZMod n) × κ → ℂ, (∀ j, ‖v (x, j)‖ ≤ T) →
      ‖euclideanField v x‖ ≤ κc * T := fun v hv ↦ by
    refine (norm_le_sum_norm_apply _).trans ?_
    calc ∑ j, ‖euclideanField v x j‖ ≤ ∑ _j : κ, T := sum_le_sum fun j _ ↦ hv j
      _ = κc * T := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hED : ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤ κc * T := fun μ ↦ by
    refine (norm_le_sum_norm_apply _).trans ?_
    calc ∑ j, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ) j‖ ≤ ∑ _j : κ, T :=
          sum_le_sum fun j _ ↦ hDpt μ j
      _ = κc * T := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hT : T ≤ C * Real.exp (-(ε * ρ x)) * (m₀ * X) :=
    mul_le_mul_of_nonneg_left hW (by positivity)
  have hexp : Real.exp (ε / 2 * ρ x) * Real.exp (-(ε * ρ x)) * Real.exp (ε / 2 * ρ x) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  have hsumD : ∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤ d * (κc * T) := by
    calc ∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖ ≤ ∑ _μ : ι, κc * T :=
          sum_le_sum fun μ _ ↦ hED μ
      _ = d * (κc * T) := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hκ0 : (0 : ℝ) ≤ κc := Nat.cast_nonneg _
  unfold localNorm
  rw [hℓ, one_pow, div_one, div_one]
  calc Real.exp (ε / 2 * ρ x) * (‖euclideanField u x‖ +
        ∑ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (x, μ)‖)
      ≤ Real.exp (ε / 2 * ρ x) * ((1 + d) * κc * T) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have := hE u hpt
        nlinarith
    _ ≤ Real.exp (ε / 2 * ρ x) * ((1 + d) * κc * (C * Real.exp (-(ε * ρ x)) * (m₀ * X))) := by
        gcongr
    _ = (1 + d) * κc * (C * (L : ℝ) ^ (d + 2)) * m₀ *
        (Real.exp (ε / 2 * ρ x) * Real.exp (-(ε * ρ x)) * Real.exp (ε / 2 * ρ x)) := by
        simp only [X]; ring
    _ = _ := by rw [hexp, mul_one]

end LayerZero

/-! ### Patch energies and mass from the weighted `L²` decay -/

section GaugeSum

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The `L²` mass of a colour field on the sites over a set is gauge invariant. -/
theorem sum_filter_norm_gaugeField_sq {X : Type*} [Fintype X] (g : X → unitary (𝔼 →L[ℂ] 𝔼))
    (v : X × κ → ℂ) (s : X → Prop) [DecidablePred s] :
    ∑ p ∈ univ.filter (fun p : X × κ ↦ s p.1), ‖gaugeField g v p‖ ^ 2 =
      ∑ p ∈ univ.filter (fun p : X × κ ↦ s p.1), ‖v p‖ ^ 2 := by
  have h := sum_norm_gaugeField_sq_mul g v (fun z ↦ if s z then (1 : ℝ) else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  rw [sum_filter, sum_filter]
  exact h

end GaugeSum

section Patch

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Patch energies from a weighted `L²` decay** (rs17 (51.18a)): if the pairings of `u` and
of `D_U u` decay at the rate `ε` from the cell of `c` as in
`exists_norm_star_dotProduct_dirichletSolution_le`, then on the patch `|y - x| ≤ R ℓ(x)`

  `‖u‖_{L²} ≤ K m₀ ℓ(x)² ℓ(x)^{d/2} e^{-ε ρ(x)/2}`,
  `‖D_U u‖_{L²} ≤ K m₀ ℓ(x) ℓ(x)^{d/2} e^{-ε ρ(x)/2}`,

`K = C L^{d+3} e^{ε R L}`, once the separation `ϱ` pays the scale of the source cell. -/
theorem sqrt_sum_norm_sq_le_of_cell_of_forall_star_dotProduct_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {ε C R : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hR : 0 ≤ R) (hϱ1 : 1 < ϱ) (hϱR : 2 * R * L ≤ ϱ)
    (hϱε : (Fintype.card ι + 2) * Real.log L ≤ ε / 2 * (ϱ - 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) {u f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) × κ → ℂ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) y.1) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (x : ι → ZMod n) :
    let m := layerScale L k Ω x
    let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * m)
    let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
    Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤
        C * (L : ℝ) ^ (Fintype.card ι + 3) * Real.exp (ε * R * L) * m₀ * m ^ 2 *
          Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(ε / 2 * ρ)) ∧
      Real.sqrt (∑ e ∈ univ.filter (fun e : ((ι → ZMod n) × ι) × κ ↦ e.1.1 ∈ P),
        ‖(torusDiffMatrix U *ᵥ u) e‖ ^ 2) ≤
        C * (L : ℝ) ^ (Fintype.card ι + 3) * Real.exp (ε * R * L) * m₀ * m *
          Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(ε / 2 * ρ)) := by
  classical
  let d := Fintype.card ι
  let q := d + 2
  let K := C * (L : ℝ) ^ (d + 3) * Real.exp (ε * R * L)
  let m := layerScale L k Ω x
  let P := univ.filter (fun y : ι → ZMod n ↦ torusDist x y ≤ R * m)
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let S := Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hmpos : 0 < m := layerScale_pos hgeom.one_le x
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hm x)
  have hρ : 0 ≤ ρ x := infLayerDist_nonneg _ x
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hpatch (y : ι → ZMod n) (hy : y ∈ P) :
      layerScale L k Ω y ≤ L * m ∧ ε * (ρ x - R * L) ≤ ε * ρ y := by
    have hy' := (mem_filter.1 hy).2
    have hloc := local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱR hy'
    constructor
    · calc
        layerScale L k Ω y ≤ (L : ℝ) ^ (layer k Ω x + 1) :=
          pow_le_pow_right₀ hL1 hloc.2.1
        _ = L * m := by rw [pow_succ]; dsimp only [m, layerScale]; ring
    · have hdist := abs_infLayerDist_sub_infLayerDist_le
        (L := L) (k := k) (Ω := Ω) (cellSites_nonempty hc) x y
      have habs := le_abs_self (ρ x - ρ y)
      have : ρ x - R * L ≤ ρ y := by linarith [hloc.2.2]
      exact mul_le_mul_of_nonneg_left this hε.le
  have hval : Real.sqrt (∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤
      C * Real.exp (-(ε * (ρ x - R * L))) * (L * m) * S := by
    apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
    intro g hg
    have hweight : Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) ≤
        (L * m) * Real.sqrt (∑ y, ‖g y‖ ^ 2) := by
      calc
        _ ≤ Real.sqrt ((L * m) ^ 2 * ∑ y, ‖g y‖ ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [mul_sum]
          refine sum_le_sum fun y _ ↦ ?_
          by_cases hy : g y = 0
          · simp [hy]
          · have hyP := (hpatch y.1 (mem_filter.1 (hg y hy)).2).1
            have hy0 := (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y.1).le
            calc
              ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2 ≤ ‖g y‖ ^ 2 * (L * m) ^ 2 :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyP 2) (sq_nonneg _)
              _ = (L * m) ^ 2 * ‖g y‖ ^ 2 := by ring
        _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hv := hR1 _ g (fun y hy ↦ (hpatch y.1 (mem_filter.1 (hg y hy)).2).2)
    calc
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * ((L * m) * Real.sqrt (∑ y, ‖g y‖ ^ 2) * S) :=
        hv.trans (by gcongr)
      _ = _ := by ring
  have hgrad : Real.sqrt (∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ b.1.1 ∈ P),
      ‖(torusDiffMatrix U *ᵥ u) b‖ ^ 2) ≤ C * Real.exp (-(ε * (ρ x - R * L))) * S := by
    apply sqrt_sum_norm_sq_le_of_forall_star_dotProduct_le _ (by positivity)
    intro h hh
    have hv := hR2 _ h (fun b hb ↦ (hpatch b.1.1 (mem_filter.1 (hh b hb)).2).2)
    exact hv.trans (le_of_eq (by ring))
  have hcross := pow_mul_natDist_le_exp hgeom hsep hϱ1 (by positivity : 0 ≤ ε / 2)
    q (by dsimp only [q, d]; push_cast; exact hϱε) hc x
  let X := (L : ℝ) ^ q * Real.exp (ε / 2 * ρ x)
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1)
    (Real.one_le_exp (by positivity))
  have hscale : layerScale L k Ω c ^ q ≤ m ^ q * X := by
    have hj : layer k Ω c ≤ layer k Ω x + Nat.dist (layer k Ω c) (layer k Ω x) := by
      simp only [Nat.dist]
      omega
    calc
      layerScale L k Ω c ^ q = (L : ℝ) ^ (q * layer k Ω c) := by
        rw [layerScale, ← pow_mul, Nat.mul_comm]
      _ ≤ (L : ℝ) ^ (q * (layer k Ω x + Nat.dist (layer k Ω c) (layer k Ω x))) :=
        pow_le_pow_right₀ hL1 (Nat.mul_le_mul_left q hj)
      _ = m ^ q * (L : ℝ) ^ (q * Nat.dist (layer k Ω c) (layer k Ω x)) := by
        rw [Nat.mul_add, pow_add]
        congr 1
        simp only [m, layerScale, ← pow_mul, Nat.mul_comm]
      _ ≤ m ^ q * X := mul_le_mul_of_nonneg_left hcross (by positivity)
  have hS : S ≤ m₀ * (m * Real.sqrt (m ^ d)) * X := by
    have hsource := sum_norm_sq_mul_layerScale_sq_le_of_cell hgeom hc hfc hm
    have hsource' : ∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2 ≤ m₀ ^ 2 * (m ^ q * X) :=
      hsource.trans (mul_le_mul_of_nonneg_left hscale (sq_nonneg _))
    have hroot : Real.sqrt (m ^ q) = m * Real.sqrt (m ^ d) := by
      dsimp only [q]
      rw [pow_add, Real.sqrt_mul (by positivity), Real.sqrt_sq hmpos.le, mul_comm]
    calc
      S ≤ Real.sqrt (m₀ ^ 2 * (m ^ q * X)) := Real.sqrt_le_sqrt hsource'
      _ = m₀ * (m * Real.sqrt (m ^ d)) * Real.sqrt X := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm₀,
          Real.sqrt_mul (by positivity : 0 ≤ m ^ q), hroot]
        ring
      _ ≤ m₀ * (m * Real.sqrt (m ^ d)) * X := by
        gcongr
        calc
          Real.sqrt X ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = X := Real.sqrt_sq (by linarith)
  have hExp : Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x) =
      Real.exp (ε * R * L) * Real.exp (-(ε / 2 * ρ x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  dsimp only
  constructor
  · calc
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * (L * m) *
          (m₀ * (m * Real.sqrt (m ^ d)) * X) := hval.trans (by gcongr)
      _ = K * m₀ * m ^ 2 * Real.sqrt (m ^ d) * Real.exp (-(ε / 2 * ρ x)) := by
        dsimp only [K, X, q]
        rw [pow_succ (L : ℝ) (d + 2)]
        calc
          _ = C * (L : ℝ) ^ (d + 2) * L * m₀ * m ^ 2 * Real.sqrt (m ^ d) *
              (Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x)) := by ring
          _ = _ := by rw [hExp]; ring
  · calc
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * S := hgrad
      _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) * L *
          (m₀ * (m * Real.sqrt (m ^ d)) * X) := by
        have hCS : 0 ≤ C * Real.exp (-(ε * (ρ x - R * L))) := by positivity
        calc
          _ ≤ C * Real.exp (-(ε * (ρ x - R * L))) *
              (m₀ * (m * Real.sqrt (m ^ d)) * X) := mul_le_mul_of_nonneg_left hS hCS
          _ ≤ (C * Real.exp (-(ε * (ρ x - R * L))) *
              (m₀ * (m * Real.sqrt (m ^ d)) * X)) * L :=
            le_mul_of_one_le_right (by positivity) hL1
          _ = _ := by ring
      _ = K * m₀ * m * Real.sqrt (m ^ d) * Real.exp (-(ε / 2 * ρ x)) := by
        dsimp only [K, X, q]
        rw [pow_succ (L : ℝ) (d + 2)]
        calc
          _ = C * (L : ℝ) ^ (d + 2) * L * m₀ * m * Real.sqrt (m ^ d) *
              (Real.exp (-(ε * (ρ x - R * L))) * Real.exp (ε / 2 * ρ x)) := by ring
          _ = _ := by rw [hExp]; ring

/-- **The averaging term from a weighted `L²` decay**: under the hypotheses of
`sqrt_sum_norm_sq_le_of_cell_of_forall_star_dotProduct_le` (patch radius `d`), for a kernel with
`‖M‖ ≤ 1` the averaging term `Qᴴ W Q u` of the equation decays pointwise,
`‖(Qᴴ W Q u)(x)‖ ≤ a K e^{ε d / 2} m₀ e^{-ε ρ(x)/2}`, `K = C L^{d+3} e^{ε d L}`: the cell-volume
factor of the kernel cancels the one of the patch energy. -/
theorem norm_cellKernelMatrix_mass_le_of_cell_of_forall_star_dotProduct_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C) (hϱ1 : 1 < ϱ)
    (hϱR : 2 * (Fintype.card ι : ℝ) * L ≤ ϱ)
    (hϱε : (Fintype.card ι + 2) * Real.log L ≤ ε / 2 * (ϱ - 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {M : (ι → ZMod n) → (ι → ZMod n) → 𝔼 →L[ℂ] 𝔼} (hM : ∀ c x, ‖M c x‖ ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) {u f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (hR1 : ∀ (D₀ : ℝ) (g : (ι → ZMod n) × κ → ℂ),
      (∀ y, g y ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) y.1) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ y, ‖g y‖ ^ 2 * layerScale L k Ω y.1 ^ 2) *
          Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (hR2 : ∀ (D₀ : ℝ) (h : ((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b, h b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) b.1.1) →
      ‖star h ⬝ᵥ (torusDiffMatrix U *ᵥ u)‖ ≤ C * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖h b‖ ^ 2) * Real.sqrt (∑ y, ‖f y‖ ^ 2 * layerScale L k Ω y.1 ^ 2)))
    (x : ι → ZMod n) :
    ‖euclideanField ((((cellKernelMatrix L k Ω M)ᴴ *
        diagonal (fun b ↦ (cellWeight L k Ω a b.1 : ℂ)) * cellKernelMatrix L k Ω M)) *ᵥ u) x‖ ≤
      a * (C * (L : ℝ) ^ (Fintype.card ι + 3) * Real.exp (ε * Fintype.card ι * L)) *
        Real.exp (ε / 2 * Fintype.card ι) * m₀ *
          Real.exp (-(ε / 2 * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) x)) := by
  classical
  let d := Fintype.card ι
  let K := C * (L : ℝ) ^ (d + 3) * Real.exp (ε * d * L)
  let b := ε / 2
  let q := layerCorner L k Ω x
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  let m := layerScale L k Ω x
  have hmpos : 0 < m := layerScale_pos hgeom.one_le x
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hm x)
  have hK : 0 ≤ K := by positivity
  have hq := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x
  have hscale : layerScale L k Ω q = m := by
    dsimp only [q, m]
    rw [layerScale, layerScale, layer_layerCorner hgeom.one_le hgeom.nested hgeom.block]
  let P := univ.filter (fun y : ι → ZMod n ↦ torusDist q y ≤ d * layerScale L k Ω q)
  have hsub : cellSites L k Ω q ⊆ P := by
    intro y hy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    exact torusDist_le_of_layerCorner_eq hgeom (hq.trans (mem_filter.1 hy).2.symm)
  have hsum : ∑ y ∈ P, ‖euclideanField u y‖ ^ 2 =
      ∑ y ∈ univ.filter (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2 := by
    symm
    calc
      _ = ∑ y, if y ∈ P then ∑ i, ‖u (y, i)‖ ^ 2 else 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun y _ ↦ ?_
        by_cases hy : y ∈ P <;> simp [hy]
      _ = ∑ y ∈ P, ∑ i, ‖u (y, i)‖ ^ 2 := by
        rw [← sum_filter]
        simp
      _ = _ := by
        refine sum_congr rfl fun y _ ↦ ?_
        exact (EuclideanSpace.norm_sq_eq (euclideanField u y)).symm
  have hlocal := (sqrt_sum_norm_sq_le_of_cell_of_forall_star_dotProduct_le hgeom hsep hε hC
    (by positivity : (0 : ℝ) ≤ d) hϱ1 hϱR hϱε U hc hfc hm hR1 hR2 q).1
  change Real.sqrt (∑ y ∈ univ.filter
    (fun y : (ι → ZMod n) × κ ↦ y.1 ∈ P), ‖u y‖ ^ 2) ≤ _ at hlocal
  rw [← hsum, hscale] at hlocal
  have hcell : Real.sqrt (∑ y ∈ cellSites L k Ω q, ‖euclideanField u y‖ ^ 2) ≤
      K * m₀ * m ^ 2 * Real.sqrt (m ^ d) * Real.exp (-(b * ρ q)) :=
    (Real.sqrt_le_sqrt (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _)).trans
      hlocal
  have hmass := norm_euclideanField_cellKernelMatrix_cellWeight_mulVec_le hgeom hM ha u x
  have hcancel : a / (m ^ 2 * Real.sqrt (m ^ d)) *
      (K * m₀ * m ^ 2 * Real.sqrt (m ^ d) * Real.exp (-(b * ρ q))) =
      a * K * m₀ * Real.exp (-(b * ρ q)) := by
    have hs : 0 < Real.sqrt (m ^ d) := by positivity
    field_simp
  have hdist := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
    (cellSites_nonempty hc) q x
  have hqx := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  have hexp : Real.exp (-(b * ρ q)) ≤
      Real.exp (b * Fintype.card ι) * Real.exp (-(b * ρ x)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := le_abs_self (ρ x - ρ q)
    rw [abs_sub_comm] at this
    have : ρ x - ρ q ≤ (Fintype.card ι : ℝ) := by linarith
    have hb : 0 ≤ b := by positivity
    nlinarith
  calc
    _ ≤ a / (m ^ 2 * Real.sqrt (m ^ d)) *
        Real.sqrt (∑ y ∈ cellSites L k Ω q, ‖euclideanField u y‖ ^ 2) := hmass
    _ ≤ a * K * m₀ * Real.exp (-(b * ρ q)) := by
      rw [← hcancel]
      exact mul_le_mul_of_nonneg_left hcell (by positivity)
    _ ≤ a * K * m₀ * (Real.exp (b * Fintype.card ι) * Real.exp (-(b * ρ x))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by dsimp only [K, b, ρ, d]; ring

/-- **The weighted bootstrap step with the equation on the patch only**: the step of
`localNorm_le_of_torusCutoff` when `B u = f` holds at the sites within `(4d + 4) ℓ(y)` of `y`,
as for the Dirichlet solution near a site whose patch lies in `S`. The covariant heat estimate
is applied to the source `B u`, which equals `f` on the patch. -/
theorem localNorm_le_of_torusCutoff_of_local_eq
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ : 2 * (3 * comparisonRadius (Fintype.card ι) L) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    {u f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ z, f z ≠ 0 → layerCorner L k Ω z.1 = c)
    (hm : ∀ z, ‖euclideanField f z‖ ≤ m₀) (y : ι → ZMod n)
    (hu : ∀ p, torusDist y p.1 ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω y →
      (multiscaleOperator L k Ω U Q a *ᵥ u) p = f p)
    {b b₁ b₂ K C α N : ℝ} (hb : 0 < b) (hbb₁ : b ≤ b₁) (hbb₂ : b ≤ b₂)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hα : 0 ≤ α) (hα1 : α ≤ 1)
    (hreg : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist y l.site ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω y →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α / (L : ℝ) ^ layer k Ω y)
    (hdiv : ∀ z, torusDist y z ≤
      3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω y →
      ‖linkDivergence U z‖ ≤ α / ((L : ℝ) ^ layer k Ω y) ^ 2)
    (hpatch :
      let m := layerScale L k Ω y
      let P := univ.filter (fun z : ι → ZMod n ↦
        torusDist y z ≤ (4 * Fintype.card ι + 4) * m)
      let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y
      Real.sqrt (∑ z ∈ univ.filter (fun z : (ι → ZMod n) × κ ↦ z.1 ∈ P), ‖u z‖ ^ 2) ≤
          K * m₀ * m ^ 2 * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b₂ * ρ)) ∧
        Real.sqrt (∑ z ∈ univ.filter (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2) ≤
          K * m₀ * m * Real.sqrt (m ^ Fintype.card ι) * Real.exp (-(b₂ * ρ)))
    (hmass : ∀ z, ‖euclideanField
      ((Qᴴ * diagonal (fun z ↦ (cellWeight L k Ω a z.1 : ℂ)) * Q) *ᵥ u) z‖ ≤
      C * m₀ * Real.exp (-(b₁ * infLayerDist L k Ω (cellSites L k Ω c)
        (cellSites_nonempty hc) z)))
    (hN : ∀ z, localNorm L k Ω U
      (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)) b u z ≤ N) :
    let d := Fintype.card ι
    let E := Real.exp (b * (3 * comparisonRadius d L * L)) * (L : ℝ) ^ 2
    let H₀ := Real.sqrt (5 ^ d) + 6 * d * Real.sqrt (d.factorial * 160 ^ d)
    let H₁ := Real.sqrt (15 * 20 ^ d) +
      6 * d * Real.sqrt (444 * (d + 2).factorial * 320 ^ d)
    localNorm L k Ω U (infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)) b u y ≤
      (K * (H₀ + d * H₁) + (1 + 2 * d) * ((1 + C) * E)) * m₀ +
        (((1 + 2 * d) * (1 + 5 * d) + d) * E) * α * N := by
  classical
  let d := Fintype.card ι
  let R := comparisonRadius d L
  let E := Real.exp (b * (3 * R * L)) * (L : ℝ) ^ 2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let H₀ := Real.sqrt (5 ^ d) + 6 * d * Real.sqrt (d.factorial * 160 ^ d)
  let H₁ := Real.sqrt (15 * 20 ^ d) +
    6 * d * Real.sqrt (444 * (d + 2).factorial * 320 ^ d)
  let c₁ := K * (H₀ + d * H₁) + (1 + 2 * d) * ((1 + C) * E)
  let Θ := ((1 + 2 * d) * (1 + 5 * d) + d) * E
  let ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hm y)
  have hN0 : 0 ≤ N := (localNorm_nonneg U ρ b u hgeom.one_le y).trans (hN y)
  have hLreal : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hRpatch : (4 * d + 4 : ℝ) ≤ 3 * R := by
    dsimp only [R, comparisonRadius]
    have hd : (0 : ℝ) ≤ d := by positivity
    have hdL : (0 : ℝ) ≤ d * L := by positivity
    linarith only [hd, hdL]
  let m := L ^ layer k Ω y
  have hmpos : 0 < m := pow_pos hgeom.one_le _
  have hscale : (m : ℝ) = layerScale L k Ω y := by simp only [m, layerScale, Nat.cast_pow]
  have hmn : m ≤ n := Nat.le_of_dvd (NeZero.pos n)
    ((pow_dvd_pow L (layer_le k Ω y)).trans hgeom.pow_dvd)
  let e := Real.exp (-(b * ρ y))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hnear (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      torusDist y z ≤ 3 * R * (L : ℝ) ^ layer k Ω y := by
    rw [← layerScale, ← hscale]
    exact hz.trans (mul_le_mul_of_nonneg_right hRpatch (by positivity))
  have hweight (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      Real.exp (-(b * ρ z)) ≤ E * e := by
    have hdist := (local_layers_radius hgeom.one_le hgeom.nested hsep
      (by have := comparisonRadius_pos d L; positivity) hϱ (hnear z hz)).2.2
    have hρ := abs_infLayerDist_sub_infLayerDist_le (L := L) (k := k) (Ω := Ω)
      (cellSites_nonempty hc) y z
    have hexp : Real.exp (-(b * ρ z)) ≤ Real.exp (b * (3 * R * L)) * e := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have := le_abs_self (ρ y - ρ z)
      have hgap : ρ y - ρ z ≤ 3 * R * L := this.trans (hρ.trans hdist)
      linarith only [mul_le_mul_of_nonneg_left hgap hb.le]
    exact hexp.trans (by dsimp only [E]; gcongr; nlinarith [sq_nonneg (L - 1 : ℝ)])
  have hrate (t : ℝ) (hbt : b ≤ t) (z) :
      Real.exp (-(t * ρ z)) ≤ Real.exp (-(b * ρ z)) := by
    apply Real.exp_le_exp.2
    have := infLayerDist_nonneg (L := L) (k := k) (Ω := Ω) (cellSites_nonempty hc) z
    dsimp only [ρ]
    nlinarith
  have hlocal := local_bounds_of_localNorm_le hgeom hsep hϱ U u
    (abs_infLayerDist_sub_infLayerDist_le (cellSites_nonempty hc)) hb.le hN y
  have hsums {X : Type _} [Fintype X] [DecidableEq X] (P : Finset X) (v : X × κ → ℂ) :
      ∑ z ∈ univ.filter (fun z : X × κ ↦ z.1 ∈ P), ‖v z‖ ^ 2 =
        ∑ z ∈ P, ‖euclideanField v z‖ ^ 2 := by
    calc
      _ = ∑ z, if z ∈ P then ∑ i, ‖v (z, i)‖ ^ 2 else 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
        refine sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ P <;> simp [hz]
      _ = ∑ z ∈ P, ∑ i, ‖v (z, i)‖ ^ 2 := by rw [← sum_filter]; simp
      _ = _ := by
        refine sum_congr rfl fun z _ ↦ ?_
        exact (EuclideanSpace.norm_sq_eq (euclideanField v z)).symm
  let P := univ.filter (fun z ↦ torusDist y z ≤ (4 * d + 4) * (m : ℝ))
  have hE₀ : Real.sqrt (∑ z ∈ P, ‖euclideanField u z‖ ^ 2) ≤
      (K * m₀ * e) * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) ^ d) := by
    have hp := hpatch.1
    rw [← hscale] at hp
    change Real.sqrt (∑ z ∈ univ.filter (fun z : (ι → ZMod n) × κ ↦ z.1 ∈ P),
      ‖u z‖ ^ 2) ≤ _ at hp
    rw [hsums] at hp
    refine hp.trans ?_
    calc
      _ ≤ K * m₀ * (m : ℝ) ^ 2 * Real.sqrt ((m : ℝ) ^ d) * e := by
        gcongr
        exact hrate b₂ (hbb₂) y
      _ = _ := by ring
  have hE₁ : Real.sqrt (∑ μ, ∑ z ∈ P,
      ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2) ≤
      (K * m₀ * e) * m * Real.sqrt ((m : ℝ) ^ d) := by
    have hp := hpatch.2
    rw [← hscale] at hp
    change Real.sqrt (∑ z ∈ univ.filter
      (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P),
      ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2) ≤ _ at hp
    have heq : (∑ z ∈ univ.filter
        (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P),
        ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2) =
        ∑ μ, ∑ z ∈ P, ‖euclideanField (torusDiffMatrix U *ᵥ u) (z, μ)‖ ^ 2 := by
      calc
        _ = ∑ z ∈ univ.filter (fun z : ((ι → ZMod n) × ι) × κ ↦
            z.1 ∈ univ.filter (fun z : (ι → ZMod n) × ι ↦ z.1 ∈ P)),
            ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2 := by simp only [mem_filter, mem_univ, true_and]
        _ = ∑ z ∈ univ.filter (fun z : (ι → ZMod n) × ι ↦ z.1 ∈ P),
            ‖euclideanField (torusDiffMatrix U *ᵥ u) z‖ ^ 2 := hsums _ _
        _ = _ := by
          rw [sum_filter, Fintype.sum_prod_type, sum_comm]
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [← sum_filter]
          simp
    rw [heq] at hp
    refine hp.trans ?_
    calc
      _ ≤ K * m₀ * m * Real.sqrt ((m : ℝ) ^ d) * e := by
        gcongr
        exact hrate b₂ (hbb₂) y
      _ = _ := by ring
  have hfpatch (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      ‖euclideanField f z‖ ≤ E * m₀ * e := by
    by_cases hz0 : euclideanField f z = 0
    · rw [hz0, norm_zero]
      positivity
    · have hzmem : z ∈ cellSites L k Ω c := by
        by_contra hn
        apply hz0
        ext i
        have hzi : f (z, i) = 0 := by
          by_contra hi
          exact hn (mem_filter.2 ⟨mem_univ _, hfc (z, i) hi⟩)
        exact hzi
      have hw := hweight z hz
      rw [show ρ z = 0 from infLayerDist_eq_zero (cellSites_nonempty hc) hzmem,
        mul_zero, neg_zero, Real.exp_zero] at hw
      calc
        _ ≤ m₀ := hm z
        _ ≤ m₀ * (E * e) := by nlinarith only [mul_le_mul_of_nonneg_left hw hm₀]
        _ = _ := by ring
  have hmpatch (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      ‖euclideanField ((Qᴴ * diagonal
        (fun z ↦ (cellWeight L k Ω a z.1 : ℂ)) * Q) *ᵥ u) z‖ ≤ C * E * m₀ * e := by
    have hh := hmass z
    refine hh.trans ?_
    calc
      _ ≤ C * m₀ * Real.exp (-(b * ρ z)) :=
        mul_le_mul_of_nonneg_left (hrate b₁ hbb₁ z) (mul_nonneg hC hm₀)
      _ ≤ C * m₀ * (E * e) := by gcongr; exact hweight z hz
      _ = _ := by ring
  have hfpatch' (z) (hz : torusDist y z ≤ (4 * d + 4) * (m : ℝ)) :
      ‖euclideanField (multiscaleOperator L k Ω U Q a *ᵥ u) z‖ ≤ E * m₀ * e := by
    have heq : euclideanField (multiscaleOperator L k Ω U Q a *ᵥ u) z = euclideanField f z := by
      ext i
      exact hu (z, i) (hz.trans_eq (by rw [hscale]))
    rw [heq]
    exact hfpatch z hz
  obtain ⟨h₀, h₁⟩ := norm_and_norm_torusDiffMatrix_le_of_scaled_torusCutoff hmpos hmn
    U Q (cellWeight L k Ω a) (f := multiscaleOperator L k Ω U Q a *ᵥ u) rfl y hα hα1
    (show 0 ≤ N * E * e by positivity) (show 0 ≤ E * m₀ * e by positivity)
    (show 0 ≤ C * E * m₀ * e by positivity) (show 0 ≤ K * m₀ * e by positivity)
    (fun z hz μ ↦ by simpa only [hscale, layerScale] using hreg ⟨z, μ⟩ (hnear z hz))
    (fun z hz ↦ by simpa only [hscale, layerScale, linkDivergence] using hdiv z (hnear z hz))
    (fun z hz ↦ by
      have hh := hlocal.1 z (hnear z hz)
      rw [← layerScale, ← hscale] at hh
      exact hh.trans_eq (by dsimp only [E, e, R]; ring))
    (fun z hz μ ↦ by
      have hh := hlocal.2 z μ (hnear z hz)
      rw [← layerScale, ← hscale] at hh
      exact hh.trans_eq (by dsimp only [E, e, R]; ring))
    hfpatch' hmpatch hE₀ hE₁
  let S := E * m₀ * e + C * E * m₀ * e + (1 + 5 * d) * α * (N * E * e)
  change ‖euclideanField u y‖ ≤ (m : ℝ) ^ 2 * (H₀ * (K * m₀ * e) + S) at h₀
  change ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ u) (y, μ)‖ ≤
    m * (H₁ * (K * m₀ * e) + 2 * S + α * (N * E * e)) at h₁
  have hsum := sum_le_sum fun μ (_ : μ ∈ univ) ↦ h₁ μ
  rw [sum_const, card_univ, nsmul_eq_mul] at hsum
  change localNorm L k Ω U ρ b u y ≤ c₁ * m₀ + Θ * α * N
  rw [localNorm, ← hscale]
  calc
    _ ≤ Real.exp (b * ρ y) * ((H₀ * (K * m₀ * e) + S) +
        d * (H₁ * (K * m₀ * e) + 2 * S + α * (N * E * e))) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply add_le_add
      · apply (div_le_iff₀ (by positivity)).2
        simpa only [mul_comm] using h₀
      · apply (div_le_iff₀ (by exact_mod_cast hmpos)).2
        exact hsum.trans_eq (by ring)
    _ = Real.exp (b * ρ y) * ((c₁ * m₀ + Θ * α * N) * e) := by
      congr 1
      dsimp only [c₁, Θ, S]
      ring
    _ = c₁ * m₀ + Θ * α * N := by
      have hcancel : Real.exp (b * ρ y) * e = 1 := by
        dsimp only [e]
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [mul_left_comm, mul_assoc, hcancel, mul_one]

end Patch

/-! ### (3.42) with Dirichlet conditions -/

section Main

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **The first two bounds of (3.42) for `G'(U)` with Dirichlet conditions** (T. Bałaban,
CMP 99 (1985) (3.42) and Corollaries 3.5–3.6, `Ω₀ = S`; in units of the fine spacing). For every
`L ≥ 2`, `a > 0` and a lower bound `γ > 0` of the cell averages there are `B`, `δ' > 0`, a
separation `ϱ₀` and `α₀ > 0` such that: on every torus `(ℤ/n)^ι` and multiscale geometry separated
by `ϱ₀`, for every `S` with `Ω₁` separated by `ϱ₀` from the complement of `S`, every averaging
kernel `M` within `δ` of the axial cell sum whose averaging has lower bound `γ`, and every gauge
field which near each site `x` of `Ω₁`, in some gauge `g_x`, has its links within `3 R₀ ℓ(x)` within
`α ℓ(x)⁻¹` of `1` and its divergence there within `α ℓ(x)⁻²` of `0`, `α + δ ≤ α₀` (only the sites of
`Ω₁` are used: at the sites of layer `0` the `L²` decay suffices), the Dirichlet
solution `ũ = G'(U) f` (`dirichletSolution`, extended by `0` outside `S`) satisfies, for `f`
supported in `S` on the cell of a corner `c` with `‖f‖ ≤ m₀`,

  `‖ũ(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀`,  `‖(D_U ũ)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀`,

`ρ` the layer distance to the cell, at every site of the torus. -/
theorem exists_norm_dirichletSolution_cellKernel_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
    ∃ B δ' ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < δ' ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ),
      (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, f y ≠ 0 → y.1 ∈ S) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField (dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) x‖ ≤
          B * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) (x, μ)‖ ≤
        B * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀ := by
  classical
  obtain ⟨ε, C, hε, hε1, hC, hdec⟩ :=
    exists_norm_star_dotProduct_dirichletSolution_le ι κ a ha.le hγ
  set d := Fintype.card ι
  set κc := Fintype.card κ
  set R := comparisonRadius d L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hR := comparisonRadius_pos d L
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hRd : (4 * d + 4 : ℝ) ≤ 3 * R := by
    simp only [R, comparisonRadius]
    have : (0 : ℝ) ≤ d * L := by positivity
    linarith
  -- patch energies at radius `4d + 4`, the averaging term from radius `d`
  set K := C * (L : ℝ) ^ (d + 3) * Real.exp (ε * (4 * d + 4) * L)
  have hK : 0 ≤ K := by positivity
  set Cm := a * (C * (L : ℝ) ^ (d + 3) * Real.exp (ε * d * L)) * Real.exp (ε / 2 * d)
  have hCm : 0 ≤ Cm := by positivity
  set E := Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2
  set H₀ := Real.sqrt (5 ^ d) + 6 * d * Real.sqrt (d.factorial * 160 ^ d)
  set H₁ := Real.sqrt (15 * 20 ^ d) + 6 * d * Real.sqrt (444 * (d + 2).factorial * 320 ^ d)
  set c₁ := K * (H₀ + d * H₁) + (1 + 2 * d) * ((1 + Cm) * E)
  set Θ := ((1 + 2 * d) * (1 + 5 * d) + d) * E
  have hΘ : 0 ≤ Θ := by positivity
  set c₀ := (1 + d) * κc * (C * (L : ℝ) ^ (d + 2))
  have hc₀ : 0 ≤ c₀ := by positivity
  set ϱ₀ := 2 * (3 * R) * L + 2 * ((d + 2) * Real.log L) / ε + 2
  set α₀ := min 1 (1 / (2 * (Θ + 1)))
  have hα₀ : 0 < α₀ := lt_min one_pos (by positivity)
  set B := 2 * max c₁ c₀
  refine ⟨B, ε / 2, ϱ₀, α₀, by positivity, half_pos hε, hα₀,
    fun n _ k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα hαδ hloc c hc f m₀ hfc hfS hm x ↦
      ?_⟩
  have hϱ : 2 * (3 * R) * L ≤ ϱ₀ := by
    have : 0 ≤ 2 * ((d + 2) * Real.log L) / ε := by positivity
    simp only [ϱ₀]; linarith
  have hϱ1 : 1 < ϱ₀ := by
    have : 0 ≤ 2 * (3 * R) * L := by positivity
    have : 0 ≤ 2 * ((d + 2) * Real.log L) / ε := by positivity
    simp only [ϱ₀]; linarith
  have hϱε : ((d : ℝ) + 2) * Real.log L ≤ ε / 2 * (ϱ₀ - 1) := by
    have h1 : ε / 2 * (2 * ((d + 2) * Real.log L) / ε) = (d + 2) * Real.log L := by
      field_simp
    have h2 : 0 ≤ ε / 2 * (2 * (3 * R) * L + 1) := by positivity
    have : ε / 2 * (ϱ₀ - 1) = ε / 2 * (2 * ((d + 2) * Real.log L) / ε) +
        ε / 2 * (2 * (3 * R) * L + 1) := by simp only [ϱ₀]; ring
    rw [this, h1]
    linarith
  have hϱP : 2 * (4 * (d : ℝ) + 4) * L ≤ ϱ₀ :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hϱ
  have hϱd : 2 * (d : ℝ) * L ≤ ϱ₀ :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans hϱ
  have hα1 : α ≤ 1 := by linarith [min_le_left 1 (1 / (2 * (Θ + 1)))]
  have hθ : Θ * α ≤ 1 / 2 := by
    have h1 : α ≤ 1 / (2 * (Θ + 1)) := by linarith [min_le_right 1 (1 / (2 * (Θ + 1)))]
    have h2 := mul_le_mul_of_nonneg_left h1 hΘ
    refine h2.trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  -- the solution and its weighted `L²` decay
  set F := cellSites L k Ω c
  have hF := cellSites_nonempty hc
  have hfF : ∀ y, f y ≠ 0 → y.1 ∈ F := fun y hy ↦ mem_filter.2 ⟨mem_univ _, hfc y hy⟩
  set u := dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f
  have hR1 := fun D₀ ↦ (hdec n L k Ω U _ hgeom hQ S F hF f hfS hfF D₀).1
  have hR2 := fun D₀ ↦ (hdec n L k Ω U _ hgeom hQ S F hF f hfS hfF D₀).2
  -- the sites within `3 R ℓ(y)` of a site `y` of a layer `j ≥ 1` lie in `S`
  have hnearS : ∀ y, 1 ≤ layer k Ω y → ∀ z, torusDist y z ≤ 3 * R * (L : ℝ) ^ layer k Ω y →
      z ∈ S := fun y hy z hz3 ↦ by
    by_contra hzS
    have hy1 : y ∈ Ω 1 := mem_of_le_layer hgeom.nested le_rfl hy
    rcases Nat.lt_or_ge (layer k Ω y) 2 with hy2 | hy2
    · have hyl : layer k Ω y = 1 := by omega
      have h1 := hS z hzS y hy1
      rw [SimpleGraph.dist_comm] at h1
      have h2 := dist_le_torusDist y z
      rw [hyl, pow_one] at hz3
      have : 0 ≤ 3 * R * L := by positivity
      linarith
    · have hzl := (local_layers_radius hgeom.one_le hgeom.nested hsep (by positivity)
        (by linarith) hz3).1
      have hz1 : z ∈ Ω 1 := mem_of_le_layer hgeom.nested le_rfl (by omega)
      have h1 := hS z hzS z hz1
      rw [SimpleGraph.dist_self] at h1
      push_cast at h1
      linarith
  -- the bootstrap
  set ρ := infLayerDist L k Ω F hF
  have hstep : ∀ N, (∀ y, localNorm L k Ω U ρ (ε / 2) u y ≤ N) →
      ∀ y, localNorm L k Ω U ρ (ε / 2) u y ≤ max c₁ c₀ * m₀ + Θ * α * N := fun N hN y ↦ by
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm y)
    have hN0 : 0 ≤ N := (localNorm_nonneg U ρ (ε / 2) u hgeom.one_le y).trans (hN y)
    have hθN : 0 ≤ Θ * α * N := by positivity
    rcases Nat.eq_zero_or_pos (layer k Ω y) with hy0 | hy1
    · have h := localNorm_le_of_layer_eq_zero hgeom hsep hϱ1 hε.le hC hϱε U hc hfc hm hR1 hR2
        hy0
      have : c₀ * m₀ ≤ max c₁ c₀ * m₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm0
      exact h.trans (le_add_of_le_of_nonneg this hθN)
    · obtain ⟨g, hgreg, hgdiv⟩ := hloc y (mem_of_le_layer hgeom.nested le_rfl hy1)
      let Ug : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) := gaugeLink g U
      let Qg : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
        cellKernelMatrix L k Ω (gaugeKernel g M)
      let fg := gaugeField g f
      let ug := gaugeField g u
      let P := univ.filter (fun z : ι → ZMod n ↦
        torusDist y z ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω y)
      have hfg (z) (hz : fg z ≠ 0) : layerCorner L k Ω z.1 = c := by
        obtain ⟨i, hi⟩ := exists_ne_zero_of_gaugeField_ne_zero g hz
        exact hfc (z.1, i) hi
      have hfgbound (z) : ‖euclideanField fg z‖ ≤ m₀ := by
        rw [norm_euclideanField_gaugeField]
        exact hm z
      have hug (p : (ι → ZMod n) × κ)
          (hp : torusDist y p.1 ≤ (4 * Fintype.card ι + 4) * layerScale L k Ω y) :
          (multiscaleOperator L k Ω Ug Qg a *ᵥ ug) p = fg p := by
        have hpS : p.1 ∈ S := hnearS y hy1 p.1
          (hp.trans (mul_le_mul_of_nonneg_right hRd
            (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y).le))
        have heq : euclideanField (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ
            u) p.1 = euclideanField f p.1 := by
          ext i
          exact multiscaleOperator_mulVec_dirichletSolution hgeom ha.le hγ hQ S f
            (p := (p.1, i)) hpS
        dsimp only [Ug, Qg, ug, fg]
        rw [multiscaleOperator_gaugeTransform_mulVec]
        simp only [gaugeField, heq]
      obtain ⟨hp₀, hp₁⟩ := sqrt_sum_norm_sq_le_of_cell_of_forall_star_dotProduct_le hgeom hsep
        hε hC (R := 4 * Fintype.card ι + 4) (by positivity) hϱ1 hϱP hϱε U hc hfc hm hR1 hR2 y
      have hmass := norm_cellKernelMatrix_mass_le_of_cell_of_forall_star_dotProduct_le hgeom
        hsep hε hC hϱ1 hϱd hϱε U hM.norm_le ha.le hc hfc hm hR1 hR2
      have hlocalmass (z) : ‖euclideanField ((Qgᴴ * diagonal
          (fun z ↦ (cellWeight L k Ω a z.1 : ℂ)) * Qg) *ᵥ ug) z‖ ≤
          Cm * m₀ * Real.exp (-(ε / 2 * ρ z)) := by
        rw [cellKernelMatrix_mass_gaugeTransform_mulVec, norm_euclideanField_gaugeField]
        exact hmass z
      have hpatch₀ : Real.sqrt (∑ z ∈ univ.filter (fun z : (ι → ZMod n) × κ ↦ z.1 ∈ P),
          ‖ug z‖ ^ 2) = Real.sqrt (∑ z ∈ univ.filter (fun z : (ι → ZMod n) × κ ↦ z.1 ∈ P),
          ‖u z‖ ^ 2) :=
        congrArg Real.sqrt (sum_filter_norm_gaugeField_sq g u (· ∈ P))
      have hpatch₁ : Real.sqrt (∑ z ∈ univ.filter
          (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P), ‖(torusDiffMatrix Ug *ᵥ ug) z‖ ^ 2) =
          Real.sqrt (∑ z ∈ univ.filter (fun z : ((ι → ZMod n) × ι) × κ ↦ z.1.1 ∈ P),
          ‖(torusDiffMatrix U *ᵥ u) z‖ ^ 2) := by
        dsimp only [Ug, ug]
        rw [torusDiffMatrix_gaugeTransform_mulVec]
        exact congrArg Real.sqrt (sum_filter_norm_gaugeField_sq
          (fun b : (ι → ZMod n) × ι ↦ g b.1) _ (fun b ↦ b.1 ∈ P))
      have hN' (z) : localNorm L k Ω Ug ρ (ε / 2) ug z ≤ N := by
        rw [localNorm_gaugeTransform]; exact hN z
      have h := localNorm_le_of_torusCutoff_of_local_eq hgeom hsep hϱ Ug Qg a hc hfg hfgbound
        y hug (half_pos hε) le_rfl le_rfl hK hCm hα hα1 hgreg hgdiv
        ⟨hpatch₀.trans_le hp₀, hpatch₁.trans_le hp₁⟩ hlocalmass hN'
      rw [← localNorm_gaugeTransform g U ρ (ε / 2) u y]
      exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0) le_rfl)
  obtain ⟨h1, h2⟩ := bounds_of_localNorm_step hgeom.one_le U ρ (ε / 2) u hθ hstep x
  exact ⟨h1.trans (le_of_eq (by simp only [B]; ring)),
    fun μ ↦ (h2 μ).trans (le_of_eq (by simp only [B]; ring))⟩

end Main

end LatticeGauge.Multiscale
