/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenAbsolute
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGradientAbsolute

/-!
# Physical absolute sums of the flat Dirichlet Green operator

The inverse of the actual compression is extended by zero to every output bond.
Its two physical absolute sums retain the Schur constant `B_G + B_G² B_H`.
The two Green factors have scale indices `1 ← 3`, and the omitted inverse
has indices `3 ← 1`; the omitted scales are one. Every positive mesh is included.
Both full-gradient sums have a uniform constant, including differences across omitted
rows. REG-X still owes the nonflat source identification and the rs60 comparison.
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L]

open scoped Classical in
/-- Both physical absolute sums of the full zero-extended flat Dirichlet inverse.
The constants precede the period, depth, domains, Dirichlet support and mesh.
The same witnesses bound the periodic Green and the omitted inverse; the latter has
constant `2 C d κ_{r-w}`. Their value bound is research reconstruction rs58 (6.1f).
The periodic gradient has a uniform witness `B_D`. The full Dirichlet gradient has
bound `B_D (1 + B_H B_G)`, including differences across omitted output rows.
The sharper transfer in terms of the actual periodic gradient norm is retained.
This is a flat theorem; no nonflat source identification is asserted. -/
theorem exists_sum_blockNorm_inv_multiscaleOneFormOperator_one_dirichlet_physical_le
    [Nonempty κ] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B_G B_H B_D r w ϱ₀ : ℝ,
    0 < B_G ∧ 0 < B_H ∧ 0 < B_D ∧ 0 < r ∧ 0 < w ∧ w < r ∧ 1 < ϱ₀ ∧
    B_H = 2 * (8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
      2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)) * Fintype.card ι *
        layerSumConst (Fintype.card ι) L (r - w) ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ₀ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ S : Finset (ι → ZMod n), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 1 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y) →
    ∀ η : ℝ, 0 < η →
      let K := multiscaleOneFormOperator (κ := κ) S L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
      let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
      let T := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
        (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
      let O := {x : BondOn (univ : Finset (ι → ZMod n)) κ // x ∉ Set.range e}
      let _ : DecidableEq O := Subtype.instDecidableEq
      let F : Matrix O O ℂ := T⁻¹.submatrix Subtype.val Subtype.val
      let E : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn S κ) ℂ :=
        fun x y ↦ Function.extend e (fun z ↦ K⁻¹ z y) 0 x
      let G := (η ^ 3 / (η ^ Fintype.card ι * η)) • E
      let p : BondOn univ κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
      let q : BondOn S κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
      let s : (ι → ZMod n) × ι → ℝ := fun b ↦ η * layerScale L k Ω b.1
      let D := fun b c : (ι → ZMod n) × ι ↦ layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1)
      let s₀ : (ι → ZMod n) × ι → ℝ := fun b ↦ layerScale L k Ω b.1
      let pO : O → (ι → ZMod n) × ι := fun b ↦ b.1.1.1
      (blockSchurNorm (fun b c ↦ Real.toNNReal
        (s₀ b / s₀ c ^ 3 * Real.exp (w * D b c))) p p T⁻¹ : ℝ) ≤ B_G ∧
      (blockSchurNorm (fun b c ↦ Real.toNNReal
        (s₀ b ^ 3 / s₀ c * Real.exp (w * D b c))) pO pO F⁻¹ : ℝ) ≤ B_H ∧
      (∀ b : (ι → ZMod n) × ι,
        (∑ c, η ^ Fintype.card ι * (s b / s c ^ 3) * Real.exp (w * D b c) *
          blockNorm p q G b c) ≤ B_G + B_G ^ 2 * B_H ∧
        (∑ c, η ^ Fintype.card ι * (s c / s b ^ 3) * Real.exp (w * D c b) *
          blockNorm p q G c b) ≤ B_G + B_G ^ 2 * B_H) ∧
      (blockSchurNorm (fun b c ↦ Real.toNNReal
        (η ^ Fintype.card ι * (s b / s c ^ 3) * Real.exp (w * D b c))) p q G : ℝ) ≤
          B_G + B_G ^ 2 * B_H ∧
      let J : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
        of fun z b ↦ if z.1 = b.1.1.2 then
          torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
            z.2 (b.1.1.1, b.1.2) else 0
      let pD : ι × (((ι → ZMod n) × ι) × κ) → (ι → ZMod n) × ι :=
        fun z ↦ (z.2.1.1, z.1)
      let WD := fun b c ↦ Real.toNNReal (s₀ b ^ 2 / s₀ c ^ 3 * Real.exp (w * D b c))
      let GD := (η ^ 2 / (η ^ Fintype.card ι * η)) • (J * E)
      (blockSchurNorm WD pD p (J * T⁻¹) : ℝ) ≤ B_D ∧
      (blockSchurNorm WD pD q (J * E) : ℝ) ≤
        (blockSchurNorm WD pD p (J * T⁻¹) : ℝ) * (1 + B_H * B_G) ∧
      (blockSchurNorm WD pD q (J * E) : ℝ) ≤ B_D * (1 + B_H * B_G) ∧
      ∀ b : (ι → ZMod n) × ι,
        (∑ c, η ^ Fintype.card ι * (s b ^ 2 / s c ^ 3) * Real.exp (w * D b c) *
          blockNorm pD q GD b c) ≤ B_D * (1 + B_H * B_G) ∧
        (∑ c, η ^ Fintype.card ι * (s c ^ 2 / s b ^ 3) * Real.exp (w * D c b) *
          blockNorm pD q GD c b) ≤ B_D * (1 + B_H * B_G) := by
  classical
  obtain ⟨B_G, u, ϱG, hBG, hu, hϱG, HG⟩ :=
    exists_sum_blockNorm_inv_multiscaleOneFormOperator_one_physical_uniform_le (ι := ι) hL ha
  obtain ⟨B_D, v, ϱD, hBD, hv, hϱD, HD⟩ :=
    exists_blockSchurNorm_componentwise_mul_inv_multiscaleOneFormOperator_one_uniform_le
      (ι := ι) hL ha
  obtain ⟨r, ϱH, hr, hϱH, HH⟩ :=
    exists_blockNorm_inv_omittedCovariance_one_uniform_le (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱK, HK⟩ := exists_posDef_multiscaleOneFormOperator_layerCellSumMatrix_one
    (ι := ι) (κ := κ) (L := L) (by omega) ha
  let C : ℝ := 8 * (Fintype.card ι - 1 : ℕ) + 4 * Fintype.card ι +
    2 * a / (1 - ((L : ℝ) ^ 2)⁻¹)
  let w := min (min u v) (r / 2)
  have hw : 0 < w := lt_min (lt_min hu hv) (half_pos hr)
  have hwu : w ≤ u := (min_le_left _ _).trans (min_le_left _ _)
  have hwv : w ≤ v := (min_le_left _ _).trans (min_le_right _ _)
  have hwr : w ≤ r / 2 := min_le_right _ _
  have hwr' : w < r := hwr.trans_lt (half_lt_self hr)
  let ϱ := max (max ϱG (max ϱH ϱK))
    (max ϱD (2 + 8 * Fintype.card ι * Real.log L / r))
  have hGϱ : ϱG ≤ ϱ := (le_max_left _ _).trans (le_max_left _ _)
  have hHϱ : ϱH ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)
  have hKϱ : ϱK ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_left _ _)
  have hDϱ : ϱD ≤ ϱ := (le_max_left _ _).trans (le_max_right _ _)
  have hϱ : 1 < ϱ := hϱG.trans_le hGϱ
  have hnum : 8 * Fintype.card ι * Real.log L ≤ r * (ϱ - 1) := by
    have h : 2 + 8 * Fintype.card ι * Real.log L / r ≤ ϱ :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hd : 8 * Fintype.card ι * Real.log L / r ≤ ϱ - 1 := by
      change 2 + 8 * Fintype.card ι * Real.log L / r ≤ ϱ at h
      linarith only [h]
    exact (div_le_iff₀ hr).1 hd |>.trans_eq (mul_comm _ _)
  have hcount : 2 * Fintype.card ι * Real.log L ≤ (r - w) / 2 * (ϱ - 1) := by
    calc
      _ ≤ r / 4 * (ϱ - 1) := by linarith only [hnum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hwr]) (sub_pos.2 hϱ).le
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hden : 0 < 1 - ((L : ℝ) ^ 2)⁻¹ :=
    sub_pos.2 (inv_lt_one_of_one_lt₀ (by nlinarith only [hLr]))
  have hC : 0 < C := by dsimp [C]; positivity
  let B_H := 2 * C * Fintype.card ι * layerSumConst (Fintype.card ι) L (r - w)
  have hBH : 0 < B_H := mul_pos (by positivity)
    (layerSumConst_pos _ _ (by omega) (sub_pos.2 hwr'))
  refine ⟨B_G, B_H, B_D, r, w, ϱ, hBG, hBH, hBD, hr, hw, hwr', hϱ, rfl,
    fun n _ k Ω o hgeom ho ho' hsep S hS houter η hη ↦ ?_⟩
  let T := multiscaleOneFormOperator (κ := κ) univ L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) a
  let K := multiscaleOneFormOperator (κ := κ) S L k Ω 1
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix S o L k Ω 1) a
  let e : BondOn S κ → BondOn univ κ := fun b ↦ ⟨b.1, Or.inl (mem_univ _)⟩
  let O := {x : BondOn (univ : Finset (ι → ZMod n)) κ // x ∉ Set.range e}
  let _ : DecidableEq O := Subtype.instDecidableEq
  let F : Matrix O O ℂ := T⁻¹.submatrix Subtype.val Subtype.val
  let p : BondOn (univ : Finset (ι → ZMod n)) κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
  let q : BondOn S κ → (ι → ZMod n) × ι := fun b ↦ b.1.1
  let pO : O → (ι → ZMod n) × ι := p ∘ Subtype.val
  let s : (ι → ZMod n) × ι → ℝ := fun b ↦ layerScale L k Ω b.1
  let D := fun b c : (ι → ZMod n) × ι ↦ layerDist
    (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω (layerCorner L k Ω b.1) (layerCorner L k Ω c.1)
  let W := fun b c ↦ Real.toNNReal (s b / s c ^ 3 * Real.exp (w * D b c))
  let U := fun b c ↦ Real.toNNReal (s b / s c * Real.exp (w * D b c))
  let V := fun b c ↦ Real.toNNReal (s b ^ 3 / s c * Real.exp (w * D b c))
  have hs (b : (ι → ZMod n) × ι) : 0 < s b := layerScale_pos hgeom.one_le b.1
  have hsep' (ρ : ℝ) (hρ : ρ ≤ ϱ) :
      ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ρ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ) :=
    fun j hj hk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hρ (by positivity)).trans_lt (hsep j hj hk x hx y hy)
  have hT : T.PosDef := HK n k Ω o hgeom ho ho' (hsep' _ hKϱ)
  have he : Function.Injective e := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : BondOn univ κ ↦ z.1) h)
  have hcomp : K = T.submatrix e e :=
    multiscaleOneFormOperator_one_eq_restrict_univ hgeom hS houter o ha
  have hlayer (z : O) : layer k Ω (pO z).1 = 0 := by
    have hz : (pO z).1 ∉ S := fun hz ↦
      z.2 ⟨⟨z.1.1, Or.inl hz⟩, Subtype.ext rfl⟩
    by_contra hl
    exact hz (hS (mem_of_le_layer hgeom.nested (by omega) (by omega)))
  have hcorner (z : O) : layerCorner L k Ω (pO z).1 = (pO z).1 := by
    change blockCorner L (layer k Ω (pO z).1) (pO z).1 = (pO z).1
    rw [hlayer z]
    funext μ
    simp only [blockCorner, pow_zero, Nat.div_one, mul_one, ZMod.natCast_zmod_val]
  have hscale (z : O) : s (pO z) = 1 := by
    simp only [s, layerScale, hlayer z, pow_zero]
  have hHpoint := (HH n k Ω o hgeom ho ho' (hsep' _ hHϱ) S hS houter).1
  have hHnative : (blockSchurNorm (expWeight w D) pO pO F⁻¹ : ℝ) ≤ B_H := by
    have h := blockSchurNorm_expWeight_bond_layerDist_le
      (p := pO) (q := pO) (A := F⁻¹) hgeom hϱ hsep (sub_pos.2 hwr') le_rfl hcount
      (c := 2 * C) (by positivity) hcorner hcorner
      (fun b c _ _ ↦ hHpoint b c)
    have heq := l2_blockSchurNorm_congr_weight pO pO F⁻¹
      (w := expWeight w D) (v := expWeight w fun b c ↦ layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω b.1 c.1)
      (fun b c ↦ by
        apply NNReal.eq
        simp only [coe_expWeight, D, hcorner])
    exact (congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) heq).le.trans h
  have hHnorm : (blockSchurNorm V pO pO F⁻¹ : ℝ) ≤ B_H := by
    have heq := l2_blockSchurNorm_congr_weight pO pO F⁻¹
      (w := V) (v := expWeight w D) (fun b c ↦ by
        apply NNReal.eq
        simp only [V, hscale, one_pow, div_one, one_mul, coe_expWeight,
          Real.coe_toNNReal _ (Real.exp_pos _).le])
    exact (congrArg (fun z : ℝ≥0 ↦ (z : ℝ)) heq).le.trans hHnative
  let i : ((ι → ZMod n) × ι) → BondOn (univ : Finset (ι → ZMod n)) Unit :=
    fun b ↦ ⟨(b, ()), Or.inl (mem_univ _)⟩
  have hi : Function.Injective i := fun _ _ h ↦ congrArg (fun z ↦ z.1.1) h
  have hglobal := (HG n k Ω o hgeom ho ho' (hsep' _ hGϱ) κ 1 zero_lt_one).2
  have hrestrict := l2_blockSchurNorm_le_of_injective hi
    (fun b c ↦ Real.toNNReal (layerScale L k Ω b.1.1.1 /
      layerScale L k Ω c.1.1.1 ^ 3 * Real.exp (u * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω (layerCorner L k Ω b.1.1.1) (layerCorner L k Ω c.1.1.1)))) p p T⁻¹
  have hGu : (blockSchurNorm
      (fun b c ↦ Real.toNNReal (s b / s c ^ 3 * Real.exp (u * D b c))) p p T⁻¹ : ℝ)
      ≤ B_G := by
    exact (NNReal.coe_le_coe.mpr hrestrict).trans (by
      simpa only [one_pow, one_mul, mul_one, div_one, one_smul, Function.comp_def,
        i, p, T] using hglobal)
  have hGnorm : (blockSchurNorm W p p T⁻¹ : ℝ) ≤ B_G := by
    have hm (b c : (ι → ZMod n) × ι) :
        W b c ≤ Real.toNNReal (s b / s c ^ 3 * Real.exp (u * D b c)) := by
      have := hs b
      have := hs c
      apply Real.toNNReal_mono
      apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ s b / s c ^ 3)
      apply Real.exp_le_exp.2
      exact mul_le_mul_of_nonneg_right hwu (layerDist_nonneg (Nat.cast_nonneg L) _ _)
    have h : blockSchurNorm W p p T⁻¹ ≤ blockSchurNorm
        (fun b c ↦ Real.toNNReal (s b / s c ^ 3 * Real.exp (u * D b c))) p p T⁻¹ :=
      max_le_max (weightedRowNorm_mono hm (fun _ _ ↦ le_rfl))
        (weightedColNorm_mono hm (fun _ _ ↦ le_rfl))
    exact (NNReal.coe_le_coe.mpr h).trans hGu
  have hW (b c : (ι → ZMod n) × ι) :
      (W b c : ℝ) = s b / s c ^ 3 * Real.exp (w * D b c) := by
    have := hs b
    have := hs c
    exact Real.coe_toNNReal _ (by positivity)
  have hU (b c : (ι → ZMod n) × ι) :
      (U b c : ℝ) = s b / s c * Real.exp (w * D b c) := by
    have := hs b
    have := hs c
    exact Real.coe_toNNReal _ (by positivity)
  have hV (b c : (ι → ZMod n) × ι) :
      (V b c : ℝ) = s b ^ 3 / s c * Real.exp (w * D b c) := by
    have := hs b
    have := hs c
    exact Real.coe_toNNReal _ (by positivity)
  have hexp (b c d : (ι → ZMod n) × ι) :
      Real.exp (w * D b d) ≤ Real.exp (w * D b c) * Real.exp (w * D c d) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have ht := layerDist_triangle (k := k) (Ω := Ω) (SimpleGraph.addCayley_connected
      (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n))
      (Nat.cast_nonneg L) (layerCorner L k Ω b.1) (layerCorner L k Ω c.1)
      (layerCorner L k Ω d.1)
    exact (mul_le_mul_of_nonneg_left ht hw.le).trans_eq (mul_add _ _ _)
  have hWU (b c d : (ι → ZMod n) × ι) : W b d ≤ U b c * W c d := by
    have := hs b
    have := hs d
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, hW, hU, hW]
    calc
      _ ≤ s b / s d ^ 3 *
          (Real.exp (w * D b c) * Real.exp (w * D c d)) :=
        mul_le_mul_of_nonneg_left (hexp b c d) (by positivity)
      _ = _ := by field_simp [(hs c).ne']
  have hUV (b c d : (ι → ZMod n) × ι) : U b d ≤ W b c * V c d := by
    have := hs b
    have := hs d
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, hU, hW, hV]
    calc
      _ ≤ s b / s d * (Real.exp (w * D b c) * Real.exp (w * D c d)) :=
        mul_le_mul_of_nonneg_left (hexp b c d) (by positivity)
      _ = _ := by field_simp [(hs c).ne']
  let E : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn S κ) ℂ :=
    fun x y ↦ Function.extend e (fun z ↦ K⁻¹ z y) 0 x
  have hE := l2_blockSchurNorm_extend_inv_submatrix_le p e hWU hUV
    (K := T) he hT.isUnit
    (hT.inv.submatrix (e := (Subtype.val : O → BondOn univ κ))
      Subtype.val_injective).isUnit
  rw [← hcomp] at hE
  have hbound : (blockSchurNorm W p q E : ℝ) ≤ B_G + B_G ^ 2 * B_H := by
    refine hE.trans (add_le_add hGnorm ?_)
    exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) hGnorm 2)
      hHnorm (NNReal.coe_nonneg _) (sq_nonneg _)
  have hphysical (b c : (ι → ZMod n) × ι) :
      η ^ Fintype.card ι * ((η * s b) / (η * s c) ^ 3) * Real.exp (w * D b c) *
        blockNorm p q ((η ^ 3 / (η ^ Fintype.card ι * η)) • E) b c =
      (W b c : ℝ) * blockNorm p q E b c := by
    rw [blockNorm_smul (fun c X ↦ norm_smul c X), Real.norm_eq_abs,
      abs_of_pos (by positivity), hW]
    field_simp [hη.ne', (hs c).ne']
  have hb (b : (ι → ZMod n) × ι) :
      (∑ c, η ^ Fintype.card ι * ((η * s b) / (η * s c) ^ 3) *
        Real.exp (w * D b c) *
        blockNorm p q ((η ^ 3 / (η ^ Fintype.card ι * η)) • E) b c) ≤
          B_G + B_G ^ 2 * B_H ∧
      (∑ c, η ^ Fintype.card ι * ((η * s c) / (η * s b) ^ 3) *
        Real.exp (w * D c b) *
        blockNorm p q ((η ^ 3 / (η ^ Fintype.card ι * η)) • E) c b) ≤
          B_G + B_G ^ 2 * B_H := by
    simp only [hphysical]
    exact ⟨(sum_mul_blockNorm_le_blockSchurNorm norm_nonneg p q E b).trans hbound,
      (sum_mul_blockNorm_le_blockSchurNorm' norm_nonneg p q E b).trans hbound⟩
  refine ⟨hGnorm, hHnorm, hb, ?_, ?_⟩
  · refine l2_blockSchurNorm_le_of_sum_mul_le (by positivity) ?_ ?_
    · intro b
      convert (hb b).1 using 1
      apply sum_congr rfl
      intro c _
      have := hs b
      have := hs c
      rw [Real.coe_toNNReal _ (by dsimp only; positivity)]
    · intro b
      convert (hb b).2 using 1
      apply sum_congr rfl
      intro c _
      have := hs b
      have := hs c
      rw [Real.coe_toNNReal _ (by dsimp only; positivity)]
  dsimp only
  let J : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (BondOn univ κ) ℂ :=
    of fun z b ↦ if z.1 = b.1.1.2 then
      torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) z.2 (b.1.1.1, b.1.2) else 0
  let pD : ι × (((ι → ZMod n) × ι) × κ) → (ι → ZMod n) × ι :=
    fun z ↦ (z.2.1.1, z.1)
  let WD := fun b c ↦ Real.toNNReal (s b ^ 2 / s c ^ 3 * Real.exp (w * D b c))
  let UD := fun b c ↦ Real.toNNReal (s b ^ 2 / s c * Real.exp (w * D b c))
  have hWD (b c : (ι → ZMod n) × ι) :
      (WD b c : ℝ) = s b ^ 2 / s c ^ 3 * Real.exp (w * D b c) :=
    Real.coe_toNNReal _ (by have := hs b; have := hs c; positivity)
  have hUD (b c : (ι → ZMod n) × ι) :
      (UD b c : ℝ) = s b ^ 2 / s c * Real.exp (w * D b c) :=
    Real.coe_toNNReal _ (by have := hs b; have := hs c; positivity)
  have hDnorm : (blockSchurNorm WD pD p (J * T⁻¹) : ℝ) ≤ B_D := by
    let WDv := fun b c ↦ Real.toNNReal (s b ^ 2 / s c ^ 3 * Real.exp (v * D b c))
    have hm (b c : (ι → ZMod n) × ι) : WD b c ≤ WDv b c := by
      apply Real.toNNReal_mono
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (pow_nonneg (hs c).le _))
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hwv
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))
    have hh : blockSchurNorm WD pD p (J * T⁻¹) ≤
        blockSchurNorm WDv pD p (J * T⁻¹) :=
      max_le_max (weightedRowNorm_mono hm (fun _ _ ↦ le_rfl))
        (weightedColNorm_mono hm (fun _ _ ↦ le_rfl))
    exact (NNReal.coe_le_coe.mpr hh).trans
      (HD n k Ω o hgeom ho ho' (hsep' _ hDϱ) κ)
  have hcompat₁ (b c d : (ι → ZMod n) × ι) : WD b d ≤ UD b c * W c d := by
    have := hs b
    have := hs d
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, hWD, hUD, hW]
    calc
      _ ≤ s b ^ 2 / s d ^ 3 * (Real.exp (w * D b c) * Real.exp (w * D c d)) :=
        mul_le_mul_of_nonneg_left (hexp b c d) (by positivity)
      _ = _ := by field_simp [(hs c).ne']
  have hcompat₂ (b c d : (ι → ZMod n) × ι) : UD b d ≤ WD b c * V c d := by
    have := hs b
    have := hs d
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, hUD, hWD, hV]
    calc
      _ ≤ s b ^ 2 / s d * (Real.exp (w * D b c) * Real.exp (w * D c d)) :=
        mul_le_mul_of_nonneg_left (hexp b c d) (by positivity)
      _ = _ := by field_simp [(hs c).ne']
  have htransfer := l2_blockSchurNorm_mul_extend_inv_submatrix_le
    (w := WD) (u := UD) (v := V) (z := W) pD p e hcompat₁ hcompat₂ J
    (K := T) he hT.isUnit
    (hT.inv.submatrix (e := (Subtype.val : O → BondOn univ κ))
      Subtype.val_injective).isUnit
  rw [← hcomp] at htransfer
  have hgrad : (blockSchurNorm WD pD q (J * E) : ℝ) ≤
      (blockSchurNorm WD pD p (J * T⁻¹) : ℝ) * (1 + B_H * B_G) := by
    refine htransfer.trans (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
    exact add_le_add le_rfl (mul_le_mul hHnorm hGnorm (NNReal.coe_nonneg _) hBH.le)
  have hgrad_uniform : (blockSchurNorm WD pD q (J * E) : ℝ) ≤
      B_D * (1 + B_H * B_G) :=
    hgrad.trans (mul_le_mul_of_nonneg_right hDnorm (by positivity))
  have hphysicalD (b c : (ι → ZMod n) × ι) :
      η ^ Fintype.card ι * ((η * s b) ^ 2 / (η * s c) ^ 3) * Real.exp (w * D b c) *
        blockNorm pD q ((η ^ 2 / (η ^ Fintype.card ι * η)) • (J * E)) b c =
      (WD b c : ℝ) * blockNorm pD q (J * E) b c := by
    rw [blockNorm_smul (fun c X ↦ norm_smul c X), Real.norm_eq_abs,
      abs_of_pos (by positivity), hWD]
    field_simp [hη.ne', (hs c).ne']
  refine ⟨hDnorm, hgrad, hgrad_uniform, fun b ↦ ?_⟩
  change (∑ c, η ^ Fintype.card ι * ((η * s b) ^ 2 / (η * s c) ^ 3) *
      Real.exp (w * D b c) *
      blockNorm pD q ((η ^ 2 / (η ^ Fintype.card ι * η)) • (J * E)) b c) ≤ _ ∧
    (∑ c, η ^ Fintype.card ι * ((η * s c) ^ 2 / (η * s b) ^ 3) *
      Real.exp (w * D c b) *
      blockNorm pD q ((η ^ 2 / (η ^ Fintype.card ι * η)) • (J * E)) c b) ≤ _
  simp only [hphysicalD]
  exact ⟨(sum_mul_blockNorm_le_blockSchurNorm norm_nonneg pD q (J * E) b).trans hgrad_uniform,
    (sum_mul_blockNorm_le_blockSchurNorm' norm_nonneg pD q (J * E) b).trans hgrad_uniform⟩

end LatticeGauge.Multiscale
