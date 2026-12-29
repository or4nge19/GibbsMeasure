/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.KernelSquareSum
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedMinimizerColour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormSecondDifference
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledLineCovariance

/-!
# The coarse energy of a localised lift, at any colour field

T. Bałaban, CMP 102 (1985), 277, (87)–(89), p. 291, and CMP 99 (1985), 389, (3.132): the operator
`H_πᴴ Δ H_π` on the coarse fields. Here it is bounded by the energy: the form of the Hessian is
half the square of the covariant curl up to a local part of size `ℓ⁻²`, so its value on two fields
which decay from two sites with their covariant gradients is a sum over the sites, with the two
decays. No kernel of an inverse on the coarse fields is estimated. On a multiscale geometry, at
any colour field:

* `norm_star_dotProduct_mulVec_le_sum_layerScale`: the form on two decaying fields;
* `sqrt_sum_norm_sq_conjTranspose_mul_mul_mulVec_le`: `‖(H_πᴴ Δ H_π v)_c‖ ≤ C m_c⁻⁴ β` for
  `‖v_c‖ ≤ m_c^d β`;
* `norm_conjTranspose_mulVec_le_of_rows`, `sqrt_sum_norm_sq_mulVec_le_of_rows`: a matrix of local
  rows of size `m_c` read on coarse fields of size `m_c⁻⁴` and on fields of size `ℓ⁻¹`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The form of the Hessian on two decaying fields**: let `H` be `½ Cᴴ C`, `C` the covariant curl
of the colour field `U`, up to a part with
`‖(E v)(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ R ℓ(x)} ‖v(y)‖`. For fields `v₁`, `v₂` with
`‖vᵢ(x)‖ ≤ Bᵢ e^{-λ D(x, cᵢ)}` and covariant gradients at most `Bᵢ ℓ(x)⁻¹ e^{-λ D(x, cᵢ)}`,
`|⟨v₁, H v₂⟩| ≤ (2 d² + d e e^{λ R L}) B₁ B₂ ∑_x ℓ(x)⁻² e^{-λ D(x, c₁)} e^{-λ D(x, c₂)}`. -/
theorem norm_star_dotProduct_mulVec_le_sum_layerScale
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋).dist x y) {R e lam : ℝ} (hR : 0 ≤ R) (hϱR : 2 * R * L ≤ ϱ)
    (he : 0 ≤ e) (hlam : 0 ≤ lam)
    (H : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField ((H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)) *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖)
    {B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (c₁ c₂ : ι → ZMod n)
    {v₁ v₂ : ((ι → ZMod n) × ι) × κ → ℂ}
    (h₁ : ∀ x ν, ‖euclideanField v₁ (x, ν)‖ ≤
        B₁ * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₁)) ∧
      ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ v₁ ((s.1, ν), s.2)) (x, μ)‖ ≤
        B₁ * (layerScale L k Ω x)⁻¹ * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₁)))
    (h₂ : ∀ x ν, ‖euclideanField v₂ (x, ν)‖ ≤
        B₂ * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₂)) ∧
      ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ v₂ ((s.1, ν), s.2)) (x, μ)‖ ≤
        B₂ * (layerScale L k Ω x)⁻¹ * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₂))) :
    ‖star v₁ ⬝ᵥ (H *ᵥ v₂)‖ ≤
      (2 * (Fintype.card ι : ℝ) ^ 2 + Fintype.card ι * e * Real.exp (lam * (R * L))) * (B₁ * B₂) *
        ∑ x, layerScale L k Ω x ^ (-2 : ℤ) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₁)) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₂)) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨C, hC⟩ : ∃ C, C = covariantCurlMatrix (κ := κ) (Pi.single · 1) U := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = H - ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C) := ⟨_, rfl⟩
  rw [← hC] at hE
  rw [← hEd] at hE
  obtain ⟨e₁, he₁⟩ : ∃ e₁ : (ι → ZMod n) → ℝ, ∀ x, e₁ x =
    Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₁)) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : (ι → ZMod n) → ℝ, ∀ x, e₂ x =
    Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₂)) := ⟨_, fun _ ↦ rfl⟩
  have he₁0 : ∀ x, 0 ≤ e₁ x := fun x ↦ by rw [he₁]; exact (Real.exp_pos _).le
  have he₂0 : ∀ x, 0 ≤ e₂ x := fun x ↦ by rw [he₂]; exact (Real.exp_pos _).le
  simp only [← he₁, ← he₂] at h₁ h₂ ⊢
  have hz : ∀ x, layerScale L k Ω x ^ (-2 : ℤ) = (layerScale L k Ω x)⁻¹ * (layerScale L k Ω x)⁻¹ :=
    fun x ↦ by rw [_root_.zpow_neg, ← mul_inv, ← sq]; rfl
  -- the curl of a decaying field
  have hcurl : ∀ {v : ((ι → ZMod n) × ι) × κ → ℂ} {B : ℝ} {f : (ι → ZMod n) → ℝ},
      (∀ x ν, ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ v ((s.1, ν), s.2)) (x, μ)‖ ≤
        B * (layerScale L k Ω x)⁻¹ * f x) → ∀ x μ ν,
      ‖euclideanField (C *ᵥ v) (x, (μ, ν))‖ ≤ 2 * (B * (layerScale L k Ω x)⁻¹ * f x) := by
    intro v B f hv x μ ν
    have h3 : ∀ μ ν : ι, euclideanField (torusDiffMatrix U *ᵥ fun s ↦ v ((s.1, ν), s.2)) (x, μ) =
        (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField v (x + Pi.single μ 1, ν)) -
          euclideanField v (x, ν) := fun μ ν ↦
      euclideanField_covariantDiffMatrix_mulVec (Pi.single · 1) U
        (fun s ↦ v ((s.1, ν), s.2)) x μ
    rw [hC, euclideanField_covariantCurlMatrix_mulVec, ← h3, ← h3]
    refine (norm_sub_le _ _).trans ?_
    linarith [hv x ν μ, hv x μ ν]
  have hsplit : star v₁ ⬝ᵥ (H *ᵥ v₂) =
      ((1 / 2 : ℝ) : ℂ) * (star (C *ᵥ v₁) ⬝ᵥ (C *ᵥ v₂)) + star v₁ ⬝ᵥ (E *ᵥ v₂) := by
    have h3 : H = ((1 / 2 : ℝ) : ℂ) • (Cᴴ * C) + E := by rw [hEd, add_sub_cancel]
    rw [h3, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul, star_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec]
  have hcu : ‖((1 / 2 : ℝ) : ℂ) * (star (C *ᵥ v₁) ⬝ᵥ (C *ᵥ v₂))‖ ≤
      2 * (Fintype.card ι : ℝ) ^ 2 * (B₁ * B₂) *
        ∑ x, layerScale L k Ω x ^ (-2 : ℤ) * e₁ x * e₂ x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have h3 : ‖star (C *ᵥ v₁) ⬝ᵥ (C *ᵥ v₂)‖ ≤ ∑ x : ι → ZMod n, ∑ _q : ι × ι,
        4 * (B₁ * B₂) * (layerScale L k Ω x ^ (-2 : ℤ) * e₁ x * e₂ x) := by
      refine (norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
      have h4 := hcurl (fun x ν μ ↦ (h₁ x ν).2 μ) x q.1 q.2
      have h5 := hcurl (fun x ν μ ↦ (h₂ x ν).2 μ) x q.1 q.2
      refine (mul_le_mul h4 h5 (norm_nonneg _) ((norm_nonneg _).trans h4)).trans_eq ?_
      rw [hz]
      ring
    refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hloc : ‖star v₁ ⬝ᵥ (E *ᵥ v₂)‖ ≤ Fintype.card ι * e * Real.exp (lam * (R * L)) * (B₁ * B₂) *
      ∑ x, layerScale L k Ω x ^ (-2 : ℤ) * e₁ x * e₂ x := by
    have h3 : ‖star v₁ ⬝ᵥ (E *ᵥ v₂)‖ ≤ ∑ x : ι → ZMod n, ∑ _ν : ι,
        e * Real.exp (lam * (R * L)) * (B₁ * B₂) *
          (layerScale L k Ω x ^ (-2 : ℤ) * e₁ x * e₂ x) := by
      refine (norm_star_dotProduct_le_sum_norm_euclideanField _ _).trans ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
      have h4 : (⨆ y : {y : (ι → ZMod n) × ι //
          ((𝕋).dist y.1 (x, ν).1 : ℝ) ≤ R * layerScale L k Ω (x, ν).1}, ‖euclideanField v₂ y.1‖) ≤
          B₂ * (Real.exp (lam * (R * L)) * e₂ x) := by
        refine Real.iSup_le (fun y ↦ ((h₂ y.1.1 y.1.2).1).trans
          (mul_le_mul_of_nonneg_left ?_ hB₂))
          (mul_nonneg hB₂ (mul_nonneg (Real.exp_pos _).le (he₂0 x)))
        have h5 : torusDist x y.1.1 ≤ R * (L : ℝ) ^ layer k Ω x := by
          rw [torusDist_eq_dist, SimpleGraph.dist_comm]
          exact y.2
        have h6 := (local_layers_radius hgeom.one_le hgeom.nested hsep hR hϱR h5).2.2
        have h7 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x y.1.1 c₂
        rw [he₂, he₂, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left (h7.trans (add_le_add_left h6 _)) hlam]
      have h8 := (hE v₂ (x, ν)).trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      refine (mul_le_mul (h₁ x ν).1 h8 (norm_nonneg _) (mul_nonneg hB₁ (he₁0 x))).trans_eq ?_
      rw [hz, div_eq_mul_inv, sq, mul_inv]
      ring
    refine h3.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hcu hloc).trans_eq ?_)
  ring

/-- **The coarse operator of a localised lift is of order `m⁻⁴`**: let `M` be a matrix from the
coarse fields on the bonds of the levels to the links, such that for data `g` on one bond `u` of
scale `m = L^{j(u)}` and anchor `a_u` the field `M (m g)` is at most
`C m^{-d} e^{-λ D(x, a_u)} ‖g‖`, with covariant gradient at most the same with the factor `ℓ(x)⁻¹`,
and `H` a Hessian as in `norm_star_dotProduct_mulVec_le_sum_layerScale`. Then for `‖v_c‖ ≤ m_c^d β`
the coarse field `Mᴴ H M v` is at most `K m_c⁻⁴ β`, with `K` explicit. -/
theorem sqrt_sum_norm_sq_conjTranspose_mul_mul_mulVec_le
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋).dist x y) {R e lam : ℝ} (hR : 0 ≤ R) (hϱR : 2 * R * L ≤ ϱ)
    (he : 0 ≤ e) (hlam : 0 < lam)
    (hθ : (((-2 : ℤ) + Fintype.card ι).natAbs : ℝ) * (Real.log L / (ϱ - 1)) ≤ lam / 2)
    (hθ' : Real.log L / (ϱ - 1) ≤ lam / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ lam / 4 / 2 * (ϱ - 1))
    (H : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hE : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField ((H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)) *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖)
    (M : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      let v := (M * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g
      ∀ (x : ι → ZMod n) (ν : ι),
        ‖euclideanField v (x, ν)‖ ≤ C * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
            √(∑ r, ‖g r‖ ^ 2) ∧
        ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ v ((s.1, ν), s.2)) (x, μ')‖ ≤
          C * ((layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
            √(∑ r, ‖g r‖ ^ 2))
    {β : ℝ} (hβ : 0 ≤ β) (v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hv : ∀ c, √(∑ i, ‖v (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    √(∑ i, ‖((Mᴴ * H * M) *ᵥ v) (c, i)‖ ^ 2) ≤
      (2 * (Fintype.card ι : ℝ) ^ 2 + Fintype.card ι * e * Real.exp (lam * (R * L))) * C ^ 2 *
        (Real.exp (2 * Fintype.card ι * lam) * (L : ℝ) ^ ((-2 : ℤ) + Fintype.card ι).natAbs *
          layerSumConst (Fintype.card ι) L (lam / 2)) *
        (L * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 4))) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  have hlog : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hm : ∀ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 < (L : ℝ) ^ (c'.1.1.1 : ℕ) := fun c' ↦ pow_pos hLp _
  have hκ2 := layerSumConst_nonneg (Fintype.card ι) L (lam / 2)
  have hκ4 := layerSumConst_nonneg (Fintype.card ι) L (lam / 4)
  -- the anchors
  obtain ⟨r, hr⟩ : ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n,
      r = fun c' ↦ if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
        else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n) := ⟨_, rfl⟩
  have hr' : ∀ c', (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
      else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)) = r c' :=
    fun c' ↦ by rw [hr]
  have hrl : ∀ c', layerScale L k Ω (r c') = (L : ℝ) ^ (c'.1.1.1 : ℕ) := fun c' ↦ by
    simp only [hr]
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c'.1.1.1.2) c'.2).1]
  have hrc : ∀ c', layerCorner L k Ω (r c') = r c' := fun c' ↦ by
    rw [hr]
    exact layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c'.1.1.1.2) c'.2
  have hrf : ∀ z, (univ.filter fun c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
      r c' = z).card ≤ 2 * Fintype.card ι := fun z ↦ by
    rw [hr]
    exact card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom z
  simp only [hr'] at hM
  -- the restriction of a coarse field to one bond, divided by the scale
  obtain ⟨F, hF⟩ : ∃ F : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ, ∀ w c' q, F w c' q =
        if q.1 = c' then ((((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ) * w q else 0 :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hF0 : ∀ w c' q, F w c' q ≠ 0 → q.1 = c' := fun w c' q hq ↦ by
    by_contra h
    exact hq (by rw [hF, ite_eq_right h])
  have hFn : ∀ w c', √(∑ q, ‖F w c' q‖ ^ 2) =
      ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖w (c', i)‖ ^ 2) := fun w c' ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single c' (fun c'' _ h ↦
      Finset.sum_eq_zero fun i _ ↦ by rw [hF, ite_eq_right h, norm_zero, zero_pow two_ne_zero])
      (fun h ↦ absurd (Finset.mem_univ c') h)]
    have h1 : ∀ i, ‖F w c' (c', i)‖ ^ 2 =
        (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹) ^ 2 * ‖w (c', i)‖ ^ 2 := fun i ↦ by
      rw [hF, ite_eq_left rfl, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 (hm c').le), mul_pow]
    simp only [h1]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 (hm c').le)]
  have hMF : ∀ w c', (M * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ F w c' =
      M *ᵥ fun q ↦ if q.1 = c' then w q else 0 := fun w c' ↦ by
    rw [← mulVec_mulVec]
    refine congrArg (M *ᵥ ·) (funext fun q ↦ ?_)
    rw [mulVec_diagonal, hF]
    split_ifs with h
    · subst h
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hm q.1).ne', Complex.ofReal_one,
        one_mul]
    · rw [mul_zero]
  -- the energy of two bonds
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 * (Fintype.card ι : ℝ) ^ 2 +
      Fintype.card ι * e * Real.exp (lam * (R * L)) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℝ, K₂ = Real.exp (2 * Fintype.card ι * lam) *
      (L : ℝ) ^ ((-2 : ℤ) + Fintype.card ι).natAbs * layerSumConst (Fintype.card ι) L (lam / 2) :=
    ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨y, hy⟩ : ∃ y, y = (Mᴴ * H * M) *ᵥ v := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(∑ i, ‖y (c, i)‖ ^ 2) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  rw [← hy, ← hs, ← hK₁, ← hK₂]
  have hpair : ∀ c', ‖star (M *ᵥ fun q ↦ if q.1 = c then y q else 0) ⬝ᵥ
      (H *ᵥ (M *ᵥ fun q ↦ if q.1 = c' then v q else 0))‖ ≤
      K₁ * C ^ 2 * K₂ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 3)⁻¹ * s * β *
        (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
          Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')))) := fun c' ↦ by
    have h1 := hM c (F y c) (hF0 y c)
    have h2 := hM c' (F v c') (hF0 v c')
    rw [hMF, hFn, ← hs] at h1
    rw [hMF, hFn] at h2
    have hB₁ : 0 ≤ C * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * s) := by have := hm c; positivity
    have hB₂ : 0 ≤ C * (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * β) := by have := hm c'; positivity
    have hvc : (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖v (c', i)‖ ^ 2)) ≤
        ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * β := by
      have h3 := hm c'
      have h4 := mul_le_mul_of_nonneg_left (hv c') (inv_nonneg.2 (pow_pos h3 (Fintype.card ι)).le)
      rw [← mul_assoc, inv_mul_cancel₀ (pow_pos h3 _).ne', one_mul] at h4
      calc _ = ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            √(∑ i, ‖v (c', i)‖ ^ 2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 h3.le)
    have h5 := norm_star_dotProduct_mulVec_le_sum_layerScale U hgeom hsep hR hϱR he hlam.le H hE
      hB₁ hB₂ (r c) (r c')
      (v₁ := M *ᵥ fun q ↦ if q.1 = c then y q else 0)
      (v₂ := M *ᵥ fun q ↦ if q.1 = c' then v q else 0)
      (fun x ν ↦ ⟨((h1 x ν).1).trans_eq (by ring), fun μ ↦ ((h1 x ν).2 μ).trans_eq (by ring)⟩)
      (fun x ν ↦ by
        have hx := layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero
          (Nat.one_le_iff_ne_zero.1 hgeom.one_le)) x
        refine ⟨((h2 x ν).1).trans ?_, fun μ ↦ ((h2 x ν).2 μ).trans ?_⟩
        · calc _ = C * ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
                (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖v (c', i)‖ ^ 2))) *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x (r c'))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvc hC)
                (Real.exp_pos _).le
        · calc _ = C * ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
                (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖v (c', i)‖ ^ 2))) *
                (layerScale L k Ω x)⁻¹ *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x (r c'))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hvc hC) (inv_nonneg.2 hx.le)) (Real.exp_pos _).le)
    have h6 := sum_layerScale_zpow_mul_exp_neg_layerDist_mul_exp_neg_le hgeom hϱ hsep (-2) hlam hθ
      (hcond.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))) (r c) (r c')
    rw [hrl] at h6
    rw [← hK₁] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_left h6 (mul_nonneg hK₁0
      (mul_nonneg hB₁ hB₂))).trans_eq ?_)
    have hmz : ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ ((-2 : ℤ) + Fintype.card ι) =
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ := by
      rw [zpow_add₀ (hm c).ne', zpow_natCast, mul_comm, _root_.zpow_neg]
      rfl
    have hmd : (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι = 1 := inv_mul_cancel₀ (pow_pos (hm c) _).ne'
    rw [hmz, hK₂]
    calc _ = K₁ * C ^ 2 * (Real.exp (2 * Fintype.card ι * lam) *
          (L : ℝ) ^ ((-2 : ℤ) + Fintype.card ι).natAbs *
            layerSumConst (Fintype.card ι) L (lam / 2)) *
          ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι) *
          (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹) * s * β *
          (((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
            Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c')))) := by ring
      _ = _ := by
          rw [hmd, ← mul_inv, ← pow_succ', mul_one]
  -- the sum over the bonds
  have hsum : ∑ c', ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
      Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) ≤
      L * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 4)) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
    have h1 : ∀ c', ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ *
        Real.exp (-(lam / 2 * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) ≤
        L * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
          Real.exp (-(lam / 4 * layerDist 𝕋 (L : ℝ) k Ω (r c) (r c'))) := fun c' ↦ by
      have h2 := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep (r c') (r c)
      rw [hrl, hrl, layerDist_comm hLp.le (r c') (r c)] at h2
      obtain ⟨Dc, hDc⟩ : ∃ Dc : ℝ, Dc = layerDist 𝕋 (L : ℝ) k Ω (r c) (r c') := ⟨_, rfl⟩
      rw [← hDc] at h2 ⊢
      have hDc0 : 0 ≤ Dc := by rw [hDc]; exact layerDist_nonneg hLp.le _ _
      have h3 : ((L : ℝ) ^ (c'.1.1.1 : ℕ))⁻¹ ≤
          L * Real.exp (lam / 4 * Dc) * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := by
        have h4 : Real.exp (Real.log L / (ϱ - 1) * Dc) ≤ Real.exp (lam / 4 * Dc) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hθ' hDc0)
        have h5 : (L : ℝ) ^ (c.1.1.1 : ℕ) ≤ L * (L : ℝ) ^ (c'.1.1.1 : ℕ) *
            Real.exp (lam / 4 * Dc) :=
          h2.trans (mul_le_mul_of_nonneg_left h4 (mul_nonneg hLp.le (hm c').le))
        rw [← div_eq_mul_inv, le_div_iff₀ (hm c), inv_mul_le_iff₀ (hm c')]
        exact h5.trans_eq (by ring)
      calc _ ≤ L * Real.exp (lam / 4 * Dc) * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
            Real.exp (-(lam / 2 * Dc)) := mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = L * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
            (Real.exp (lam / 4 * Dc) * Real.exp (-(lam / 2 * Dc))) := by ring
        _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
    refine (Finset.sum_le_sum fun c' _ ↦ h1 c').trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep
      (by positivity : 0 < lam / 4) hcond r hrc hrf (r c))
        (mul_nonneg hLp.le (inv_nonneg.2 (hm c).le))).trans_eq ?_
    ring
  -- the square of the colour norm is an energy
  have hsq : ((s ^ 2 : ℝ) : ℂ) = ∑ c', star (M *ᵥ fun q ↦ if q.1 = c then y q else 0) ⬝ᵥ
      (H *ᵥ (M *ᵥ fun q ↦ if q.1 = c' then v q else 0)) := by
    have h1 : v = ∑ c', fun q ↦ if q.1 = c' then v q else 0 := by
      funext q
      simp [Finset.sum_apply]
    have h2 : ∑ c', star (M *ᵥ fun q ↦ if q.1 = c then y q else 0) ⬝ᵥ
        (H *ᵥ (M *ᵥ fun q ↦ if q.1 = c' then v q else 0)) =
        star (M *ᵥ fun q ↦ if q.1 = c then y q else 0) ⬝ᵥ (H *ᵥ (M *ᵥ v)) := by
      conv_rhs => rw [h1]
      rw [mulVec_sum, mulVec_sum, dotProduct_sum]
    rw [h2, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← hy, hs,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), dotProduct, Fintype.sum_prod_type,
      Finset.sum_eq_single c (fun c'' _ h ↦ Finset.sum_eq_zero fun i _ ↦ by
        simp [h]) (fun h ↦ absurd (Finset.mem_univ c) h), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Pi.star_apply, ite_true, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = K₁ * C ^ 2 * K₂ *
      (L * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (lam / 4))) *
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β := ⟨_, rfl⟩
  have hmc := hm c
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  rw [← hX]
  have hfin : s ^ 2 ≤ s * X := by
    have h1 : s ^ 2 = ‖((s ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg s)]
    rw [h1, hsq]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c' _ ↦ hpair c').trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [hX, pow_succ ((L : ℝ) ^ (c.1.1.1 : ℕ)) 3, mul_inv]
    ring
  rcases hs0.eq_or_lt with h | h
  · rw [← h]
    exact hX0
  · rw [sq] at hfin
    exact le_of_mul_le_mul_left hfin h

section Rows

variable (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
  (((ι → ZMod n) × ι) × κ) ℂ)

open scoped Matrix.Norms.L2Operator in
/-- **The read-out of coarse fields of order `m⁻⁴`**: let the colour block of `Q` at `(c, x)` vanish
beyond the distance `R m_c` and be at most `K_Q m_c`, `m_c = L^{j(c)}`. If `‖Y_c‖ ≤ m_c⁻⁴ β` then
`‖(Qᴴ Y)(x)‖ ≤ K ℓ(x)⁻³ β`, `K` depending on `d`, `L`, `R` and `K_Q`. -/
theorem norm_conjTranspose_mulVec_le_of_rows (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋).dist x y) {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ 1 / 2 * (ϱ - 1)) {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (h1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0)
    (h3 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {β : ℝ} (hβ : 0 ≤ β) (Y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hY : ∀ c, √(∑ i, ‖Y (c, i)‖ ^ 2) ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β)
    (x : (ι → ZMod n) × ι) :
    ‖euclideanField (Qᴴ *ᵥ Y) x‖ ≤
      KQ * (L : ℝ) ^ 3 * Real.exp (((R : ℝ) + 1) * L + Fintype.card ι) *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1) *
        (layerScale L k Ω x.1 ^ 3)⁻¹ * β := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  have hx := layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 hgeom.one_le)) x.1
  have hm : ∀ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 < (L : ℝ) ^ (c'.1.1.1 : ℕ) := fun c' ↦ pow_pos hLp _
  obtain ⟨r, hr⟩ : ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n,
      r = fun c' ↦ if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
        else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n) := ⟨_, rfl⟩
  have hrc : ∀ c', layerCorner L k Ω (r c') = r c' := fun c' ↦ by
    rw [hr]
    exact layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c'.1.1.1.2) c'.2
  have hrf : ∀ z, (univ.filter fun c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
      r c' = z).card ≤ 2 * Fintype.card ι := fun z ↦ by
    rw [hr]
    exact card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom z
  have hsum := norm_le_sum_mul_of_rows_diagonal_mulVec
    (fun g ↦ euclideanField (Qᴴ *ᵥ g) x) (fun g₁ g₂ ↦ by
      simp only [mulVec_add, euclideanField_add]) _
    (fun c g hg ↦ norm_euclideanField_conjTranspose_mulVec_le_of_block Q c hg x le_rfl)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) Y
  have h0 : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((fun _ ↦ (1 : ℝ)) r.1 : ℝ) : ℂ)) *ᵥ Y = Y := by
    simp only [Complex.ofReal_one, diagonal_one, one_mulVec]
  rw [h0] at hsum
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (((R : ℝ) + 1) * L + Fintype.card ι) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; exact (Real.exp_pos _).le
  have hterm : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ * 1 * √(∑ i, ‖Y (c, i)‖ ^ 2) ≤
        KQ * (L : ℝ) ^ 3 * E * (layerScale L k Ω x.1 ^ 3)⁻¹ * β *
          Real.exp (-(1 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1) (r c))) := fun c ↦ by
    by_cases hc : (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist x.1 c.1.1.2 : ℝ)
    · rw [h1 c x hc, norm_zero, zero_mul, zero_mul]
      positivity
    · obtain ⟨h4, h5⟩ := layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR
        c (not_lt.1 hc)
      have h6 : (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 3)⁻¹ ≤ (L : ℝ) ^ 3 * (layerScale L k Ω x.1 ^ 3)⁻¹ := by
        have h7 := pow_le_pow_left₀ hx.le h4 3
        rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hx 3), inv_mul_le_iff₀ (pow_pos (hm c) 3)]
        exact h7.trans_eq (by ring)
      have h8 : 1 ≤ E *
          Real.exp (-(1 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1) (r c))) := by
        rw [hE, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have h9 : layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1) (r c) ≤
            ((R : ℝ) + 1) * L + Fintype.card ι := by
          rw [layerDist_comm hLp.le, hr]
          exact h5
        linarith
      have hmc := hm c
      calc _ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ) * 1 * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (h3 c x) zero_le_one) (hY c)
              (Real.sqrt_nonneg _) (by positivity)
        _ = KQ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 3)⁻¹ * β := by
            field_simp
        _ ≤ KQ * ((L : ℝ) ^ 3 * (layerScale L k Ω x.1 ^ 3)⁻¹) * β * 1 := by
            rw [mul_one]
            gcongr
        _ ≤ KQ * ((L : ℝ) ^ 3 * (layerScale L k Ω x.1 ^ 3)⁻¹) * β *
            (E * Real.exp (-(1 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1) (r c)))) :=
            mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = _ := by ring
  refine hsum.trans ((Finset.sum_le_sum fun c _ ↦ hterm c).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep one_pos hcond r
    hrc hrf (layerCorner L k Ω x.1)) (by positivity)).trans_eq ?_
  rw [hE]
  ring

open scoped Matrix.Norms.L2Operator in
/-- **The rows on fields of order `ℓ⁻¹`**: for `Q` as in `norm_conjTranspose_mulVec_le_of_rows` and
a field with `ℓ(x) ‖v(x, ν)‖ ≤ β`, `‖(Q v)_c‖ ≤ K m_c^d β`, `K` depending on `d`, `L`, `R` and
`K_Q`. -/
theorem sqrt_sum_norm_sq_mulVec_le_of_rows (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋).dist x y) {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (hθ : Real.log L / (ϱ - 1) ≤ 1)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ 1 / 2 * (ϱ - 1)) {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (h1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0)
    (h3 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {β : ℝ} (hβ : 0 ≤ β) (v : ((ι → ZMod n) × ι) × κ → ℂ)
    (hv : ∀ x ν, layerScale L k Ω x * ‖euclideanField v (x, ν)‖ ≤ β)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    √(∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2) ≤
      KQ * L * Real.exp (((Fintype.card ι : ℝ) + 2) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        (Fintype.card ι * ((L : ℝ) ^ Fintype.card ι * layerSumConst (Fintype.card ι) L 1)) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β := by
  have hLp : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hmc : 0 < (L : ℝ) ^ (c.1.1.1 : ℕ) := pow_pos hLp _
  have hx := fun x ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero
    (Nat.one_le_iff_ne_zero.1 hgeom.one_le)) x
  obtain ⟨r, hr⟩ : ∃ r : ι → ZMod n, r = if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := ⟨_, rfl⟩
  have hrl : layerScale L k Ω r = (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    rw [hr, layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2).1]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ((R : ℝ) + 1) * L + Fintype.card ι := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hq : √(∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2) = ‖euclideanField (Q *ᵥ v) c‖ := by
    rw [EuclideanSpace.norm_eq]
    rfl
  have hsum : ‖euclideanField (Q *ᵥ v) c‖ ≤ ∑ x : (ι → ZMod n) × ι,
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ * ‖euclideanField v x‖ := by
    have h4 : euclideanField (Q *ᵥ v) c = ∑ x : (ι → ZMod n) × ι,
        WithLp.toLp 2 ((Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) *ᵥ
          WithLp.ofLp (euclideanField v x)) := by
      ext i
      simp only [euclideanField, mulVec, dotProduct, PiLp.toLp_apply, WithLp.ofLp_sum,
        Finset.sum_apply, of_apply]
      rw [Fintype.sum_prod_type]
    rw [h4]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ ↦ Matrix.l2_opNorm_mulVec _ _)
  have hterm : ∀ x : (ι → ZMod n) × ι,
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ * ‖euclideanField v x‖ ≤
        KQ * L * Real.exp (((Fintype.card ι : ℝ) + 2) * X) * β *
          ((layerScale L k Ω x.1 ^ 0)⁻¹ * Real.exp (-(((Fintype.card ι : ℝ) + 1) *
            layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1) r))) := fun x ↦ by
    by_cases hc : (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋).dist x.1 c.1.1.2 : ℝ)
    · rw [h1 c x hc, norm_zero, zero_mul]
      have := hx x.1
      positivity
    · obtain ⟨-, h5⟩ := layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR
        c (not_lt.1 hc)
      rw [← hr, ← hX] at h5
      have hD0 := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) hLp.le r (layerCorner L k Ω x.1)
      have h6 := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep
        (layerCorner L k Ω x.1) r
      rw [hrl, layerScale_layerCorner hgeom, layerDist_comm hLp.le (layerCorner L k Ω x.1) r] at h6
      have h7 : Real.exp (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω r
          (layerCorner L k Ω x.1)) ≤ Real.exp X :=
        Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hθ hD0).trans (by rw [one_mul]; exact h5))
      have h8 : Real.exp X ≤ Real.exp (((Fintype.card ι : ℝ) + 2) * X) *
          Real.exp (-(((Fintype.card ι : ℝ) + 1) *
            layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1) r)) := by
        rw [← Real.exp_add, layerDist_comm hLp.le (layerCorner L k Ω x.1) r]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (Fintype.card ι : ℝ) + 1)]
      have hxp := hx x.1
      have h9 : ‖euclideanField v x‖ ≤ (layerScale L k Ω x.1)⁻¹ * β := by
        rw [← div_eq_inv_mul, le_div_iff₀' hxp]
        exact hv x.1 x.2
      have h10 : (L : ℝ) ^ (c.1.1.1 : ℕ) * (layerScale L k Ω x.1)⁻¹ ≤ L * Real.exp X := by
        rw [← div_eq_mul_inv, div_le_iff₀ hxp]
        exact (h6.trans (mul_le_mul_of_nonneg_left h7 (by positivity))).trans_eq (by ring)
      calc _ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ) * ((layerScale L k Ω x.1)⁻¹ * β) :=
            mul_le_mul (h3 c x) h9 (norm_nonneg _) (by positivity)
        _ = KQ * ((L : ℝ) ^ (c.1.1.1 : ℕ) * (layerScale L k Ω x.1)⁻¹) * β := by ring
        _ ≤ KQ * (L * Real.exp X) * β := by gcongr
        _ ≤ KQ * (L * (Real.exp (((Fintype.card ι : ℝ) + 2) * X) *
              Real.exp (-(((Fintype.card ι : ℝ) + 1) *
                layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x.1) r)))) * β := by gcongr
        _ = _ := by rw [pow_zero, inv_one, one_mul]; ring
  have hs := sum_inv_layerScale_pow_mul_exp_neg_layerDist_le hgeom hϱ hsep 0
    (a := (Fintype.card ι : ℝ) + 1) (ν := 1) one_pos (by
      rw [Nat.cast_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left hθ hd0]) hcond r
  rw [hrl] at hs
  rw [hq]
  refine hsum.trans ((Finset.sum_le_sum fun x _ ↦ hterm x).trans ?_)
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hd0) (by positivity)).trans_eq ?_
  rw [hX, pow_zero, inv_one, add_zero]
  ring

end Rows

end LatticeGauge.Multiscale
