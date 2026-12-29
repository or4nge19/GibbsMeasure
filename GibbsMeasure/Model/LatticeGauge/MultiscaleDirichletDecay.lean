/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletSchur
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDecay
public import GibbsMeasure.Mathlib.Analysis.Normed.Group.FiniteSum

/-!
# Decay of the omitted flat covariance inverse

Colour blocks are labelled by individual fine bonds. Counting directions costs
exactly `d`, while the colour dimension does not enter. `MultiscaleDirichletPointwise`
proves the flat value and difference endpoints; `MultiscaleDirichletPhysical` proves
both physical absolute sums of the value and full gradient. The nonflat source
identification and the rs60 comparison remain owed in REG-X.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- Bond colour-block decay gives both weighted absolute sums, with exactly
one factor for the directions. Any summability rate at most `r - w` is allowed. -/
theorem blockSchurNorm_expWeight_bond_layerDist_le
    {m m' : Type*} [Fintype m] [Fintype m'] [DecidableEq m']
    {p : m → (ι → ZMod n) × ι} {q : m' → (ι → ZMod n) × ι}
    {A : Matrix m m' ℂ} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {u r w c : ℝ} (hu : 0 < u) (hur : u ≤ r - w)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ u / 2 * (ϱ - 1)) (hc : 0 ≤ c)
    (hp : ∀ i, layerCorner L k Ω (p i).1 = (p i).1)
    (hq : ∀ i, layerCorner L k Ω (q i).1 = (q i).1)
    (hA : ∀ b b', layerCorner L k Ω b.1 = b.1 → layerCorner L k Ω b'.1 = b'.1 →
      blockNorm p q A b b' ≤ c * Real.exp (-(r * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω b.1 b'.1))) :
    (blockSchurNorm (expWeight w fun b b' ↦ layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω b.1 b'.1) p q A : ℝ) ≤
      c * Fintype.card ι * layerSumConst (Fintype.card ι) L u := by
  let T := univ.filter fun b : (ι → ZMod n) × ι ↦ layerCorner L k Ω b.1 = b.1
  have hsum (x : ι → ZMod n) :
      ∑ b ∈ T, Real.exp (-((r - w) * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω x b.1)) ≤
        Fintype.card ι * layerSumConst (Fintype.card ι) L u := by
    have heq (f : (ι → ZMod n) → ℝ) :
        ∑ b ∈ T, f b.1 = (Fintype.card ι : ℝ) *
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = x), f x := by
      simp only [T, sum_filter, Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul,
        ← mul_sum]
    rw [heq (fun z ↦ Real.exp (-((r - w) * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω x z)))]
    exact mul_le_mul_of_nonneg_left
      (sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hu hur hcount x)
      (Nat.cast_nonneg _)
  refine (l2_blockSchurNorm_expWeight_le_of_le hc
    (mul_nonneg (Nat.cast_nonneg _) (layerSumConst_nonneg _ _ _))
    (T := T) (fun i ↦ mem_filter.2 ⟨mem_univ _, hp i⟩)
    (fun i ↦ mem_filter.2 ⟨mem_univ _, hq i⟩)
    (fun b hb b' hb' ↦ hA b b' (mem_filter.1 hb).2 (mem_filter.1 hb').2)
    (fun b _ ↦ hsum b.1) (fun b _ ↦ ?_)).trans_eq (by ring)
  simpa only [layerDist_comm (Nat.cast_nonneg L)] using hsum b.1

open scoped Classical in
/-- Transfer a proved global block bound to the omitted covariance inverse.
This reduction uses the reciprocal lower bound explicitly.
`exists_blockNorm_inv_omittedCovariance_one_le` derives both analytic inputs
at the actual flat operator under its stated geometry hypotheses. -/
theorem blockNorm_inv_omittedCovariance_le_of_global [Nonempty ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (K : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    {C b₀ r ϱ : ℝ} (hC : 0 < C) (hb₀ : 0 < b₀) (hr : 0 < r) (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hcount : 2 * Fintype.card ι * Real.log L ≤ r / 2 / 2 * (ϱ - 1))
    (hlower : ∀ f : {x : BondOn (univ : Finset (ι → ZMod n)) κ //
        x ∉ Set.range (fun b : BondOn S κ ↦ (⟨b.1, Or.inl (mem_univ _)⟩ : BondOn univ κ))} → ℂ,
      C⁻¹ * ∑ i, ‖f i‖ ^ 2 ≤ RCLike.re (star f ⬝ᵥ
        (K⁻¹.submatrix Subtype.val Subtype.val *ᵥ f)))
    (hglobal : ∀ y z, layerCorner L k Ω y = y → layerCorner L k Ω z = z →
      blockNorm
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω i.1.1.1)
        (diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ)) * K⁻¹ *
          diagonal (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((layerScale L k Ω i.1.1.1)⁻¹ : ℝ) : ℂ))) y z ≤
        b₀ * Real.exp (-(r * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω y z))) :
    let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
    let F := K⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ)
      (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ)
    let p : {x // x ∉ Set.range e} → (ι → ZMod n) × ι := fun x ↦ x.1.1.1
    let D := fun b b' : (ι → ZMod n) × ι ↦ layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω b.1 b'.1
    let B_G := b₀ * Fintype.card ι * layerSumConst (Fintype.card ι) L (r / 2)
    let t_H := min (r / 2 / 2) (Real.exp 1 * (r / 2) / (4 * C * B_G))
    0 < t_H ∧
    (∀ b b', blockNorm p p F⁻¹ b b' ≤ 2 * C * Real.exp (-(t_H * D b b'))) ∧
    ∀ w : ℝ, 0 < w → w < t_H →
      2 * Fintype.card ι * Real.log L ≤ (t_H - w) / 2 * (ϱ - 1) →
      (blockSchurNorm (expWeight w D) p p F⁻¹ : ℝ) ≤
        2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (t_H - w) := by
  let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
  let O := {x : BondOn (univ : Finset (ι → ZMod n)) κ // x ∉ Set.range e}
  let F : Matrix O O ℂ := K⁻¹.submatrix Subtype.val Subtype.val
  let p : O → (ι → ZMod n) × ι := fun x ↦ x.1.1.1
  let D := fun b b' : (ι → ZMod n) × ι ↦ layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω b.1 b'.1
  have hlayer (z : O) : layer k Ω (p z).1 = 0 := by
    have hxS : (p z).1 ∉ S := fun hz ↦
      z.2 ⟨⟨z.1.1, Or.inl hz⟩, Subtype.ext rfl⟩
    by_contra hl
    exact hxS (hS (mem_of_le_layer hgeom.nested (by omega) (by omega)))
  have hcorner (z : O) : layerCorner L k Ω (p z).1 = (p z).1 := by
    change blockCorner L (layer k Ω (p z).1) (p z).1 = (p z).1
    rw [hlayer z]
    funext μ
    simp only [blockCorner, pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val]
  have hscale (z : O) : layerScale L k Ω (p z).1 = 1 := by
    simp only [layerScale, hlayer, pow_zero]
  let q := fun z : BondOn (univ : Finset (ι → ZMod n)) κ ↦ layerCorner L k Ω z.1.1.1
  let X := diagonal (fun z : BondOn (univ : Finset (ι → ZMod n)) κ ↦
    (((layerScale L k Ω z.1.1.1)⁻¹ : ℝ) : ℂ)) * K⁻¹ *
      diagonal (fun z : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (((layerScale L k Ω z.1.1.1)⁻¹ : ℝ) : ℂ))
  have hFeq : X.submatrix (Subtype.val : O → BondOn univ κ) Subtype.val = F := by
    ext x y
    simp only [X, F, submatrix_apply, mul_diagonal, diagonal_mul]
    have hx : layerScale L k Ω x.1.1.1.1 = 1 := hscale x
    have hy : layerScale L k Ω y.1.1.1.1 = 1 := hscale y
    rw [hx, hy]
    simp only [inv_one, Complex.ofReal_one, one_mul, mul_one]
  have hpoint (b b' : (ι → ZMod n) × ι)
      (hb : layerCorner L k Ω b.1 = b.1) (hb' : layerCorner L k Ω b'.1 = b'.1) :
      blockNorm p p F b b' ≤
        b₀ * Real.exp (-(r * D b b')) := by
    have hminor := l2_blockNorm_submatrix_le_of_fiber_subset
      (m := BondOn (univ : Finset (ι → ZMod n)) κ) (n := BondOn univ κ)
      (m' := O) (n' := O) X q q p p
      (e := (Subtype.val : O → BondOn univ κ))
      (f := (Subtype.val : O → BondOn univ κ)) Subtype.val_injective Subtype.val_injective
      (y := b.1) (z := b'.1) (y' := b) (z' := b')
      (fun z hz ↦ (hcorner z).trans (congrArg Prod.fst hz))
      (fun z hz ↦ (hcorner z).trans (congrArg Prod.fst hz))
    rw [hFeq] at hminor
    exact hminor.trans (hglobal b.1 b'.1 hb hb')
  let B_G : ℝ := b₀ * Fintype.card ι *
    layerSumConst (Fintype.card ι) L (r / 2)
  have hN : (blockSchurNorm (expWeight (r / 2) D) p p F : ℝ) ≤ B_G := by
    exact blockSchurNorm_expWeight_bond_layerDist_le (m := O) (m' := O)
      (A := F) (p := p) (q := p) (u := r / 2) (r := r) (w := r / 2)
      (c := b₀) hgeom hϱ hsep (half_pos hr)
      (by linarith only [hr]) hcount (by positivity) hcorner hcorner hpoint
  have hB (v : O → ℂ) :
      C⁻¹ * RCLike.re (star v ⬝ᵥ v) ≤ RCLike.re (star v ⬝ᵥ (F *ᵥ v)) := by
    rw [re_star_dotProduct_self]
    exact hlower v
  have hdecay := l2_blockNorm_inv_le_two_mul_of_blockSchurNorm_expWeight_le
    (B := F) (p := p) (D := D) (C := C) (ν := r / 2) (N := B_G)
    (fun b b' ↦ layerDist_nonneg (Nat.cast_nonneg L) b.1 b'.1)
    (fun b ↦ layerDist_self (Nat.cast_nonneg L) b.1)
    (fun b b' b'' ↦ layerDist_triangle (addCayley_connected
      (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n))
        (Nat.cast_nonneg L) b.1 b'.1 b''.1)
    (fun b b' ↦ layerDist_comm (Nat.cast_nonneg L) b.1 b'.1)
    hC (half_pos hr) hB hN
  have hBG : 0 < B_G :=
    mul_pos (mul_pos hb₀ (by exact_mod_cast Fintype.card_pos))
      (layerSumConst_pos _ _ hgeom.one_le (half_pos hr))
  refine ⟨lt_min (half_pos (half_pos hr)) (div_pos (by positivity) (by positivity)),
    hdecay, fun w _hw hwt hcount ↦ ?_⟩
  exact blockSchurNorm_expWeight_bond_layerDist_le hgeom hϱ hsep
    (sub_pos.2 hwt) le_rfl hcount (by positivity) hcorner hcorner
    (fun b b' _ _ ↦ hdecay b b')

open scoped Classical in
/-- The actual omitted flat covariance inverse has colour-block decay at
the rate in research reconstruction rs58 (6.1b), with constant `2 C`, and
both absolute sums at `2 C d κ_{t_H-w}`. The native global constants and
their rate/counting conditions are retained at every volume allowed by
the geometry. REG-X still owes the complete Dirichlet Green endpoint
and the nonflat source identification. -/
theorem exists_blockNorm_inv_omittedCovariance_one_le [Nonempty ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ] (hL : 2 ≤ L)
    {a : ℝ} (ha : 0 < a) :
    ∃ γ c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧
    ∀ ν ϱ t : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → ϱ₀ ≤ ϱ →
      Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      4 * Fintype.card ι * L ≤ ϱ → 0 < t → t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let F := K⁻¹.submatrix (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ)
        (Subtype.val : {x // x ∉ Set.range e} → BondOn univ κ)
      let p : {x // x ∉ Set.range e} → (ι → ZMod n) × ι := fun x ↦ x.1.1.1
      let D : ((ι → ZMod n) × ι) → ((ι → ZMod n) × ι) → ℝ := fun b b' ↦ layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω b.1 b'.1
      let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
        2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
      let B_G : ℝ := 2 / γ * Real.exp (2 * Fintype.card ι * t) * Fintype.card ι *
        layerSumConst (Fintype.card ι) L (t / 2)
      let t_H := min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * C * B_G))
      0 < t_H ∧
      (∀ b b', blockNorm p p F⁻¹ b b' ≤ 2 * C * Real.exp (-(t_H * D b b'))) ∧
      ∀ w : ℝ, 0 < w → w < t_H →
        2 * Fintype.card ι * Real.log L ≤ (t_H - w) / 2 * (ϱ - 1) →
        (blockSchurNorm (expWeight w D) p p F⁻¹ : ℝ) ≤
          2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (t_H - w) := by
  let : LinearOrder ι := LinearOrder.lift' _ (Fintype.equivFin ι).injective
  obtain rfl : ‹DecidableEq ι› = fun a b ↦ LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  obtain ⟨γ, c_g, c_K, lam, lamK, ϱ₁, hγ, hcg, hcK, hlam, hlamK, H⟩ :=
    exists_norm_inv_multiscaleOneFormOperator_endpoint_le ι (one_le_two.trans hL) ha
  obtain ⟨ϱ₂, HS⟩ :=
    exists_multiscaleOneFormOperator_one_dirichlet_schur (ι := ι) (κ := κ) hL ha
  refine ⟨γ, c_g, c_K, lam, lamK, max ϱ₁ ϱ₂, hγ, hcg, hcK, hlam, hlamK,
    fun ν ϱ t hν hνl hνK hϱ hθ hcount hϱL ht ht1 htν ht2 ht3 hτ
      n _ k Ω o hgeom ho ho' hsep S hS houter ↦ ?_⟩
  have hϱ1 : 1 < ϱ := by
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith only [hϱL, hd, hLr]
  let K := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  obtain ⟨_, _, hlower, _⟩ := HS n k Ω o hgeom ho ho'
    (fun j hj hk x hx y hy ↦ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans hϱ) (by positivity)).trans_lt (hsep j hj hk x hx y hy)) S hS houter
  have hγ' : 0 < cellBound (Fintype.card ι) (1 / 2) a 0 := cellBound_one_pos ha
  have hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) a (cellBound (Fintype.card ι) (1 / 2) a 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) ha.le
  have hKQ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom ha.le hγ' hQ univ)
  have hE := H ν ϱ hν hνl hνK ((le_max_left _ _).trans hϱ) hθ hcount hϱL
    n k Ω o hgeom ho ho' hsep κ _ _ hγ' hQ hKQ (fun _ ↦ Iff.rfl)
    t ht.le ht1 htν ht2 ht3
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
  have hC : 0 < C := add_pos_of_pos_of_nonneg
    (add_pos_of_nonneg_of_pos (by positivity)
      (mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos))) (by positivity)
  exact blockNorm_inv_omittedCovariance_le_of_global hgeom hS K hC
    (by positivity) ht hϱ1 hsep hτ hlower (fun y z _ hz ↦
      blockNorm_scale_inv_mul_scale_inv_le (G := K⁻¹) (C := 2 / γ) (t := t) hgeom
        (by positivity) ht.le (fun T hT d f g hf hg ↦ (hE T hT d).1 f g hf hg) hz)

/-- Exponential convolution over the actual layer corners, at the exact
rate difference. The sum counts sites; it adds no factor for bond directions. -/
theorem sum_exp_neg_layerDist_mul_exp_neg_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {σ w : ℝ} (hw : 0 ≤ w) (hσ : 0 < σ - w)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ (σ - w) / 2 * (ϱ - 1))
    (a c : ι → ZMod n) :
    ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
      Real.exp (-(σ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω a z)) *
      Real.exp (-(w * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω z c)) ≤
      layerSumConst (Fintype.card ι) L (σ - w) *
        Real.exp (-(w * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω a c)) := by
  exact Finset.sum_exp_neg_mul_exp_neg_le_sub _
    (layerDist_triangle (addCayley_connected
      (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)) (Nat.cast_nonneg L))
    hw a c (sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hσ le_rfl hcount a)

open scoped Classical in
/-- Reduction for the inner source of the Dirichlet Schur correction.
Restricting a scale-squared Green bound to omitted coordinates removes its
scale factor; the omitted inverse preserves its rate. The extended source is
supported on layer zero. REG-X owes the unconditional full Green endpoints. -/
theorem norm_euclideanField_extend_omitted_mulVec_le [Nonempty ι]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) {S : Finset (ι → ZMod n)} (hS : Ω 1 ⊆ S)
    (c : ι → ZMod n) {r B A M : ℝ} (hr : 0 ≤ r) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (g : (((ι → ZMod n) × ι) × κ) → ℂ)
    (hg : ∀ b, ‖euclideanField g b‖ ≤ A * layerScale L k Ω b.1 ^ 2 *
      Real.exp (-(r * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω (layerCorner L k Ω b.1) c)) * M) :
    let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
    let O := {x : BondOn (univ : Finset (ι → ZMod n)) κ // x ∉ Set.range e}
    let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
    let j : O → (((ι → ZMod n) × ι) × κ) := fun z ↦ z.1.1
    let D := fun b b' : (ι → ZMod n) × ι ↦ layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω b.1 b'.1
    ∀ H : Matrix O O ℂ, (blockSchurNorm (expWeight r D) p p H : ℝ) ≤ B →
      let f := euclideanField (Function.extend j (H *ᵥ (g ∘ j)) 0)
      (∀ b, f b ≠ 0 → layer k Ω b.1 = 0) ∧
        ∀ b, ‖f b‖ ≤ B * A * Real.exp (-(r * D b (c, Classical.choice ‹Nonempty ι›))) * M := by
  classical
  dsimp only
  intro H hH
  let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
  let O := {x : BondOn (univ : Finset (ι → ZMod n)) κ // x ∉ Set.range e}
  let p : O → (ι → ZMod n) × ι := fun z ↦ z.1.1.1
  let j : O → (((ι → ZMod n) × ι) × κ) := fun z ↦ z.1.1
  let D := fun b b' : (ι → ZMod n) × ι ↦ layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω b.1 b'.1
  change Matrix O O ℂ at H
  change (blockSchurNorm (expWeight r D) p p H : ℝ) ≤ B at hH
  have hj : Function.Injective j := fun z z' h ↦ Subtype.ext (Subtype.ext h)
  have hlayer (z : O) : layer k Ω (p z).1 = 0 := by
    have hx : (p z).1 ∉ S := fun hz ↦
      z.2 ⟨⟨z.1.1, Or.inl hz⟩, Subtype.ext rfl⟩
    by_contra h
    exact hx (hS (mem_of_le_layer hgeom.nested (by omega) (by omega)))
  let c' : (ι → ZMod n) × ι := (c, Classical.choice ‹Nonempty ι›)
  have hin (b : (ι → ZMod n) × ι) :
      √(∑ z ∈ univ.filter (fun z : O ↦ p z = b), ‖g (j z)‖ ^ 2) ≤
        Real.exp (-(r * D b c')) * (A * M) := by
    by_cases hb : ∃ z : O, p z = b
    · obtain ⟨z, rfl⟩ := hb
      have hcorner : layerCorner L k Ω (p z).1 = (p z).1 := by
        change blockCorner L (layer k Ω (p z).1) (p z).1 = (p z).1
        rw [hlayer z]
        funext μ
        simp only [blockCorner, pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val]
      have hscale : layerScale L k Ω (p z).1 = 1 := by
        simp only [layerScale, hlayer, pow_zero]
      have h := (sqrt_sum_norm_sq_restrict_fiber_le hj g (p z)).trans (hg (p z))
      rw [hscale, one_pow, mul_one, hcorner] at h
      calc
        _ ≤ A * Real.exp (-(r * D (p z) c')) * M := h
        _ = _ := by ring
    · have hz : ∀ z : O, p z ≠ b := fun z hz ↦ hb ⟨z, hz⟩
      simp only [hz, filter_false, sum_empty, Real.sqrt_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hA hM)
  constructor
  · intro b hb
    have hn : ∃ i, Function.extend j (H *ᵥ (g ∘ j)) 0 (b, i) ≠ 0 := by
      by_contra! h
      apply hb
      ext i
      exact h i
    obtain ⟨i, hi⟩ := hn
    have hm : (b, i) ∈ Set.range j := by
      by_contra h
      exact hi (Function.extend_apply' _ _ _ h)
    obtain ⟨z, hz⟩ := hm
    exact (congrArg (fun w : (((ι → ZMod n) × ι) × κ) ↦ layer k Ω w.1.1) hz).symm.trans
      (hlayer z)
  · intro b
    change ‖WithLp.toLp 2 (fun i ↦ Function.extend j (H *ᵥ (g ∘ j)) 0 (b, i))‖ ≤ _
    rw [norm_toLp_extend_fiber_eq hj]
    calc
      _ ≤ B * Real.exp (-(r * D b c')) * (A * M) :=
        sqrt_sum_norm_sq_mulVec_fiber_le_exp p p H
          (fun b b' b'' ↦ layerDist_triangle (addCayley_connected
            (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n))
              (Nat.cast_nonneg L) b.1 b'.1 b''.1)
          hr (mul_nonneg hA hM) hH (g ∘ j) c' hin b
      _ = _ := by ring

/-- Reduction of the outer Schur correction to its decaying source bound.
This applies to either a value read or a full first-difference read of the
periodic Green operator. REG-X still owes the unconditional Dirichlet
value/gradient instance and its global physical absolute bounds. -/
theorem norm_apply_layerZero_source_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (T : (((ι → ZMod n) × ι) → E) →+ F) (a c : ι → ZMod n)
    {H₀ ω B M σ w : ℝ} (hH₀ : 0 ≤ H₀) (hω : 0 ≤ ω)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hw : 0 ≤ w) (hσ : 0 < σ - w)
    (hcount : 2 * Fintype.card ι * Real.log L ≤ (σ - w) / 2 * (ϱ - 1))
    (hT : ∀ z, layerCorner L k Ω z = z →
      ∀ (g : ((ι → ZMod n) × ι) → E) (m : ℝ),
      (∀ b, g b ≠ 0 → layerCorner L k Ω b.1 = z) → (∀ b, ‖g b‖ ≤ m) →
      ‖T g‖ ≤ H₀ * ω * Real.exp (-(σ * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω a z)) * m)
    (f : ((ι → ZMod n) × ι) → E)
    (hsupp : ∀ b, f b ≠ 0 → layer k Ω b.1 = 0)
    (hf : ∀ b, ‖f b‖ ≤ B * Real.exp (-(w * layerDist
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω b.1 c)) * M) :
    ‖T f‖ ≤ H₀ * ω * B * layerSumConst (Fintype.card ι) L (σ - w) *
      Real.exp (-(w * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω a c)) * M := by
  let D := layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω
  have hcorner (b : (ι → ZMod n) × ι) (hb : f b ≠ 0) :
      layerCorner L k Ω b.1 = b.1 := by
    change blockCorner L (layer k Ω b.1) b.1 = b.1
    rw [hsupp b hb]
    funext μ
    simp only [blockCorner, pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val]
  have h := T.norm_apply_le_sum_of_fiber Prod.fst
    (univ.filter fun z ↦ layerCorner L k Ω z = z)
    (C := fun z ↦ H₀ * ω * Real.exp (-(σ * D a z)))
    (M := fun z ↦ B * Real.exp (-(w * D z c)) * M)
    (fun _ _ ↦ mul_nonneg (mul_nonneg hB (Real.exp_pos _).le) hM)
    (fun z hz g hg hg' ↦ hT z (mem_filter.1 hz).2 g _
      (fun b hb ↦ (by simpa only [hg b hb] using (mem_filter.1 hz).2)) hg')
    f (fun b hb ↦ mem_filter.2 ⟨mem_univ _, hcorner b hb⟩) hf
  have he : (∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
      H₀ * ω * Real.exp (-(σ * D a z)) * (B * Real.exp (-(w * D z c)) * M)) =
      H₀ * ω * B * M * ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
        Real.exp (-(σ * D a z)) * Real.exp (-(w * D z c)) := by
    simp only [mul_sum]
    exact sum_congr rfl fun z _ ↦ by ring
  rw [he] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (sum_exp_neg_layerDist_mul_exp_neg_le hgeom hϱ hsep hw hσ hcount a c)
    (mul_nonneg (mul_nonneg (mul_nonneg hH₀ hω) hB) hM)).trans_eq (by ring))

end LatticeGauge.Multiscale
