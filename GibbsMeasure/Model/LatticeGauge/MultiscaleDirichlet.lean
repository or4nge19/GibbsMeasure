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
local gauges (`exists_norm_dirichletSolution_cellKernel_le`), when `Ω₁` is separated from the
complement of `S` and the source lies in `S`. The solution is read on the whole torus, extended
by `0` (`dirichletSolution`).

**Proof.** The bootstrap of `LatticeGauge.Multiscale.MultiscaleCovariant`. At a site of a layer
`j ≥ 1` the local comparison applies, since the cutoff lives in `S`, where the extended solution
solves the equation (`multiscaleOperator_mulVec_dirichletSolution`). At a site of layer `0` the
scale is `1` and the weighted `L²` decay of the Dirichlet operator
(`exists_norm_star_dotProduct_dirichletSolution_le`) bounds the field directly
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

/-- **The weighted norm of a source on one cell**: `∑ ‖f‖² ℓ² ≤ m₀² ℓ(c)^{d+2}`. -/
theorem sum_norm_sq_mul_layerScale_sq_le_of_cell (hgeom : IsMultiscaleGeometry L k Ω)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : (ι → ZMod n) × κ → ℂ} {m₀ : ℝ}
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀) :
    ∑ p, ‖f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2 ≤
      m₀ ^ 2 * ((L : ℝ) ^ layer k Ω c) ^ (Fintype.card ι + 2) := by
  have hL0 : 0 < L := hgeom.one_le
  set F := cellSites L k Ω c
  set Fn : (ι → ZMod n) → ℝ := fun y ↦ ‖euclideanField f y‖
  have hsum : ∑ p, ‖f p‖ ^ 2 * layerScale L k Ω p.1 ^ 2 =
      ∑ y, Fn y ^ 2 * layerScale L k Ω y ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [Fn]
    rw [EuclideanSpace.norm_sq_eq, sum_mul]
    rfl
  have hS : ∀ y, Fn y ≠ 0 → y ∈ F := fun y hy ↦ by
    refine mem_filter.2 ⟨mem_univ y, ?_⟩
    by_contra hne
    apply hy
    have : euclideanField f y = 0 := by
      ext i
      simp only [euclideanField, PiLp.zero_apply]
      by_contra hfi
      exact hne (hfc (y, i) hfi)
    simp only [Fn, this, norm_zero]
  set ℓc : ℝ := (L : ℝ) ^ layer k Ω c
  have hw : ∀ y ∈ F, 0 ≤ layerScale L k Ω y ∧ layerScale L k Ω y ≤ ℓc := fun y hy ↦ by
    have hy' : layerCorner L k Ω y = c := (mem_filter.1 hy).2
    have : layer k Ω y = layer k Ω c := by
      rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y, hy']
    exact ⟨(layerScale_pos hL0 y).le, by rw [layerScale, this]⟩
  rw [hsum]
  refine (sum_sq_mul_sq_le_of_support hS (fun y _ ↦ by
    simp only [Fn, abs_norm]; exact hm y) hw).trans (le_of_eq ?_)
  have hcard : (#F : ℝ) = ℓc ^ Fintype.card ι :=
    card_filter_layerCorner_eq hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc
  rw [hcard]
  ring

/-- **Crossing layers costs the decay**: `L^{q |j(c) - j(x)|} ≤ L^q e^{b ρ(x)}` for
`q log L ≤ b (ϱ - 1)`, `ρ` the layer distance to the cell of `c`. -/
theorem pow_mul_natDist_le_exp (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) {b : ℝ} (hb : 0 ≤ b) (q : ℕ) (hq : q * Real.log L ≤ b * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    (L : ℝ) ^ (q * Nat.dist (layer k Ω c) (layer k Ω x)) ≤
      (L : ℝ) ^ q *
        Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x) := by
  set ρ := infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hLr0 : (0 : ℝ) < L := by linarith
  obtain ⟨y', hy'F, hρy'⟩ := exists_mem_eq_inf' (cellSites_nonempty hc)
    fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x
  have hρeq : ρ = layerDist 𝕋 (L : ℝ) k Ω y' x := hρy'
  have hly' : layer k Ω y' = layer k Ω c := by
    rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y', (mem_filter.1 hy'F).2]
  set nd := Nat.dist (layer k Ω c) (layer k Ω x)
  have hnd := mul_sub_one_le_layerDist torus_connected hL1 hϱ1.le hgeom.nested hsep y' x
  rw [hly', ← hρeq] at hnd
  have h1 : nd ≤ 1 + (nd - 1) := by omega
  calc (L : ℝ) ^ (q * nd) ≤ (L : ℝ) ^ (q * (1 + (nd - 1))) :=
        pow_le_pow_right₀ hL1 (Nat.mul_le_mul_left _ h1)
    _ = (L : ℝ) ^ q * (L : ℝ) ^ (q * (nd - 1)) := by
        rw [mul_add, mul_one, pow_add]
    _ ≤ (L : ℝ) ^ q * Real.exp (b * ρ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hLr0]
        refine Real.exp_le_exp.2 ?_
        push_cast
        have hk : (0 : ℝ) ≤ ((nd - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        calc Real.log L * ((q : ℝ) * ((nd - 1 : ℕ) : ℝ))
            = (q : ℝ) * Real.log L * ((nd - 1 : ℕ) : ℝ) := by ring
          _ ≤ b * (ϱ - 1) * ((nd - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_right hq hk
          _ = b * ((ϱ - 1) * ((nd - 1 : ℕ) : ℝ)) := by ring
          _ ≤ b * ρ := mul_le_mul_of_nonneg_left hnd hb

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
theorem norm_apply_le_of_forall_star_dotProduct_le {Z : Type*} [Fintype Z] [DecidableEq Z]
    {u : Z → ℂ} (ρ w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) {ε C W : ℝ}
    (h : ∀ (D₀ : ℝ) (g : Z → ℂ), (∀ y, g y ≠ 0 → D₀ ≤ ε * ρ y) →
      ‖star g ⬝ᵥ u‖ ≤ C * Real.exp (-D₀) * (Real.sqrt (∑ y, ‖g y‖ ^ 2 * w y ^ 2) * W))
    (p : Z) : ‖u p‖ ≤ C * Real.exp (-(ε * ρ p)) * (w p * W) := by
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

/-! ### (3.42) with Dirichlet conditions -/

section Main

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **The first two bounds of (3.42) for `G'(U)` with Dirichlet conditions** (T. Bałaban,
CMP 99 (1985) (3.42) and Corollaries 3.5–3.6, `Ω₀ = S`; in units of the fine spacing). For odd
`L ≥ 3`, `a > 0` and a lower bound `γ > 0` of the cell averages there are `B`, `δ' > 0`, a
separation `ϱ₀` and `α₀ > 0` such that: on every torus `(ℤ/n)^ι` and multiscale geometry separated
by `ϱ₀`, for every `S` with `Ω₁` separated by `ϱ₀` from the complement of `S`, every averaging
kernel `M` within `δ` of the axial cell sum whose averaging has lower bound `γ`, and every gauge
field which near each site `x`, in some gauge `g_x`, has its links within `3 R₀ ℓ(x)` within
`α ℓ(x)⁻¹` of `1` and its divergence there within `α ℓ(x)⁻²` of `0`, `α + δ ≤ α₀`, the Dirichlet
solution `ũ = G'(U) f` (`dirichletSolution`, extended by `0` outside `S`) satisfies, for `f`
supported in `S` on the cell of a corner `c` with `‖f‖ ≤ m₀`,

  `‖ũ(x)‖ ≤ B ℓ(x)² e^{-δ' ρ(x)} m₀`,  `‖(D_U ũ)(x, μ)‖ ≤ B ℓ(x) e^{-δ' ρ(x)} m₀`,

`ρ` the layer distance to the cell, at every site of the torus. -/
theorem exists_norm_dirichletSolution_cellKernel_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) :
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
      (∀ x : ι → ZMod n, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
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
  obtain ⟨K₂, γ₂, hK₂, hγ₂, hb₂⟩ := exists_isScaleBounded ι hL hLo ha
  obtain ⟨K₁, γ₁, hK₁, hγ₁, hb₁⟩ := exists_isScaleDiffBounded ι hL hLo ha
  set d := Fintype.card ι
  set κc := Fintype.card κ
  set R := comparisonRadius d L
  set A := max (max (2 * K₂ * (2 * (1 + γ₂) / γ₂) ^ d) (2 * K₂ * d.factorial / γ₂ ^ d))
    (max (2 * K₁ * (2 * (1 + γ₁) / γ₁) ^ d) (2 * K₁ * d.factorial / γ₁ ^ d))
  have hA : 0 ≤ A := le_max_of_le_left (le_max_of_le_left (by positivity))
  set s := sourceConst d L a ε C
  have hs : 0 ≤ s := sourceConst_nonneg d L a ε C hC
  set P := perturbConst d L a
  have hP : 0 ≤ P := by simp only [P, perturbConst]; positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hR := comparisonRadius_pos d L
  set ϱ₀ := 2 * (3 * R) * L + 2 * ((d + 2) * Real.log L) / ε + 2
  set Θ := ((1 + d) * κc * P * A + d) *
    (Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2)
  have hΘ : 0 ≤ Θ := by positivity
  set α₀ := min 1 (1 / (2 * (Θ + 1)))
  have hα₀ : 0 < α₀ := lt_min one_pos (by positivity)
  set c₁ := (1 + d) * κc * (A * s)
  set c₀ := (1 + d) * κc * (C * (L : ℝ) ^ (d + 2))
  set B := 2 * max c₁ c₀
  have hc₀ : 0 ≤ c₀ := by positivity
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
  have hα1 : α ≤ 1 := by linarith [min_le_left 1 (1 / (2 * (Θ + 1)))]
  have hαδΘ : (α + δ) * Θ ≤ 1 / 2 := by
    have h1 : α + δ ≤ 1 / (2 * (Θ + 1)) := hαδ.trans (min_le_right _ _)
    have h2 : (α + δ) * Θ ≤ 1 / (2 * (Θ + 1)) * Θ :=
      mul_le_mul_of_nonneg_right h1 hΘ
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  -- the solution
  set F := cellSites L k Ω c
  have hF := cellSites_nonempty hc
  have hfF : ∀ y, f y ≠ 0 → y.1 ∈ F := fun y hy ↦ mem_filter.2 ⟨mem_univ _, hfc y hy⟩
  set u := dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f
  have hR1 := fun D₀ ↦ (hdec n L k Ω U _ hgeom hQ S F hF f hfS hfF D₀).1
  have hR2 := fun D₀ ↦ (hdec n L k Ω U _ hgeom hQ S F hF f hfS hfF D₀).2
  -- the cutoffs of the sites of the layers `j ≥ 1` live in `S`
  have hcut : ∀ y, 1 ≤ layer k Ω y → ∀ z, comparisonCutoff L y (layer k Ω y) z ≠ 0 →
      z ∈ S := fun y hy z hz ↦ by
    have hL0 : 0 < L := hgeom.one_le
    have hz4 := torusDist_le_of_comparisonCutoff_ne_zero hz
    have hd : (4 * d : ℝ) ≤ 3 * R := by
      simp only [R, comparisonRadius]
      have : (0 : ℝ) ≤ d * L := by positivity
      linarith
    have hz3 : torusDist y z ≤ 3 * R * (L : ℝ) ^ layer k Ω y :=
      hz4.trans (mul_le_mul_of_nonneg_right hd (by positivity))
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
  set θ := ((1 + d) * κc * P * A + d) * (α + δ) * (Real.exp (ε / 2 * (3 * R * L)) * (L : ℝ) ^ 2)
  have hθ : θ ≤ 1 / 2 := by
    have : θ = (α + δ) * Θ := by simp only [θ, Θ]; ring
    rw [this]; exact hαδΘ
  have hθ0 : 0 ≤ θ := by positivity
  have hstep : ∀ N, (∀ y, localNorm L k Ω U ρ (ε / 2) u y ≤ N) →
      ∀ y, localNorm L k Ω U ρ (ε / 2) u y ≤ max c₁ c₀ * m₀ + θ * N := fun N hN y ↦ by
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm y)
    have hN0 : 0 ≤ N := (localNorm_nonneg U ρ (ε / 2) u hgeom.one_le y).trans (hN y)
    have hθN : 0 ≤ θ * N := mul_nonneg hθ0 hN0
    rcases Nat.eq_zero_or_pos (layer k Ω y) with hy0 | hy1
    · have h := localNorm_le_of_layer_eq_zero hgeom hsep hϱ1 hε.le hC hϱε U hc hfc hm hR1 hR2
        hy0
      have : c₀ * m₀ ≤ max c₁ c₀ * m₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hm0
      exact h.trans (by simp only [c₀]; linarith)
    · obtain ⟨g, hgreg, hgdiv⟩ := hloc y
      have hu : ∀ z, comparisonCutoff L y (layer k Ω y) z ≠ 0 → ∀ i,
          (multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a *ᵥ u) (z, i) = f (z, i) :=
        fun z hz i ↦ multiscaleOperator_mulVec_dirichletSolution hgeom ha.le hγ hQ S f
          (p := (z, i)) (hcut y hy1 z hz)
      have h := localNorm_le_of_comparison_gauge hgeom hsep hϱ hϱ1 hL ha hε.le hC hϱε ho ho' U
        hM hδ hc hfc hm y hu hR1 hR2 (fun m ↦ hb₂ m) hK₂ hγ₂
        (fun m ↦ hb₁ m) hK₁ hγ₁ hA
        ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_left _ _))
        ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
        hα hα1 g hgreg hgdiv hN
      have : c₁ * m₀ ≤ max c₁ c₀ * m₀ := mul_le_mul_of_nonneg_right (le_max_left _ _) hm0
      calc localNorm L k Ω U ρ (ε / 2) u y ≤ _ := h
        _ = c₁ * m₀ + θ * N := by simp only [c₁, θ]; ring
        _ ≤ _ := by linarith
  obtain ⟨h1, h2⟩ := bounds_of_localNorm_step hgeom.one_le U ρ (ε / 2) u hθ hstep x
  exact ⟨h1.trans (le_of_eq (by simp only [B]; ring)),
    fun μ ↦ (h2 μ).trans (le_of_eq (by simp only [B]; ring))⟩

end Main

end LatticeGauge.Multiscale
