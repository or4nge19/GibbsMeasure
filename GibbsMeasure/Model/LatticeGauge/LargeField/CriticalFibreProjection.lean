/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalFibreCoarseSum
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlForm
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormSecondDifference

/-!
# The adjoint of the constrained projection in the weighted norm `|·|_{(-3)}`

T. Bałaban, CMP 102 (1985), 277, (131)–(133), p. 297: the right-hand side of (133) is `-P₀* f`,
`P₀ = 1 - H₀ Q`. On one multiscale geometry, if the columns of `H` decay from the anchors `a_u` of
the coarse bonds with the weight `m_u^{-d-1}`, `m_u = L^{j(u)}`, and the rows of `Q` are local
with colour blocks at most `K_Q m_u`, then `Qᴴ Hᴴ`, hence `P₀ᴴ = 1 - Qᴴ Hᴴ`, is bounded for the
weighted norm `|f|_{(-3)} = sup_x ℓ(x)³ ‖f(x)‖`.

## Main results

* `inv_layerScale_pow_three_mul_exp_neg_layerDist_le`: `ℓ(a)⁻³ e^{-3λ D(r(x), a)}` is at most
  `(L e^{λ d / 2})³ ℓ(x)⁻³ e^{-(3λ/2) D(r(x), a)}`.
* `norm_conjTranspose_mulVec_apply_le_of_anchor_decay`: `|(Hᴴ f)(u, i)| ≤ C m_u⁻⁴ |f|_{(-3)}`.
* `norm_euclideanField_conjTranspose_mul_conjTranspose_mulVec_le`: `|Qᴴ Hᴴ f|_{(-3)}` is at most
  `C |f|_{(-3)}`.
* `norm_euclideanField_conjTranspose_one_sub_mul_mulVec_le`: `|(1 - H Q)ᴴ f|_{(-3)}` is at most
  `(1 + C) |f|_{(-3)}`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Projection

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

attribute [local instance] instDecidableEqLevelBondRows

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- `ℓ(a)⁻³ e^{-3λ D(r(x), a)} ≤ (L e^{λ d / 2})³ ℓ(x)⁻³ e^{-(3λ/2) D(r(x), a)}` at the separation
`ϱ ≥ 2 + 2 log L / λ`, `λ > 0`: the cube of `inv_layerScale_mul_exp_neg_layerDist_le`. -/
theorem inv_layerScale_pow_three_mul_exp_neg_layerDist_le (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {lam : ℝ} (hlam : 0 < lam) (hϱ : 2 + 2 * Real.log L / lam ≤ ϱ) (a x : ι → ZMod n) :
    (layerScale L k Ω a ^ 3)⁻¹ *
        Real.exp (-(3 * lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) ≤
      (L * Real.exp (lam / 2 * Fintype.card ι)) ^ 3 * (layerScale L k Ω x ^ 3)⁻¹ *
        Real.exp (-(3 * (lam / 2) * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) := by
  have h := inv_layerScale_mul_exp_neg_layerDist_le hgeom hsep hlam hϱ a x
  have ha := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le a
  generalize layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a = D at h ⊢
  generalize layerScale L k Ω a = s at h ha ⊢
  generalize layerScale L k Ω x = t at h ⊢
  generalize (L : ℝ) * Real.exp (lam / 2 * Fintype.card ι) = P at h ⊢
  calc (s ^ 3)⁻¹ * Real.exp (-(3 * lam * D)) = (s⁻¹ * Real.exp (-(lam * D))) ^ 3 := by
        rw [mul_pow, inv_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring
    _ ≤ (P * t⁻¹ * Real.exp (-(lam / 2 * D))) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (inv_nonneg.2 ha.le) (Real.exp_pos _).le) h 3
    _ = P ^ 3 * (t ^ 3)⁻¹ * Real.exp (-(3 * (lam / 2) * D)) := by
        rw [mul_pow, mul_pow, inv_pow, ← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-- `(m^{d+1})⁻¹ (m^d (m^3)⁻¹) = (m^4)⁻¹` for `m ≠ 0`. -/
theorem inv_pow_succ_mul_pow_mul_inv_pow_three {m : ℝ} (hm : m ≠ 0) (d : ℕ) :
    (m ^ (d + 1))⁻¹ * (m ^ d * (m ^ 3)⁻¹) = (m ^ 4)⁻¹ := by
  have h1 : m ^ (d + 1) = m ^ d * m := pow_succ m d
  have h4 : m ^ 4 = m * m ^ 3 := by ring
  rw [h1, h4, mul_inv, mul_inv]
  calc (m ^ d)⁻¹ * m⁻¹ * (m ^ d * (m ^ 3)⁻¹) = ((m ^ d)⁻¹ * m ^ d) * (m⁻¹ * (m ^ 3)⁻¹) := by
        ring
    _ = m⁻¹ * (m ^ 3)⁻¹ := by rw [inv_mul_cancel₀ (pow_ne_zero d hm), one_mul]

omit [DecidableEq κ] in
/-- **The entries of `Hᴴ f` on a coarse bond** (one geometry): if the columns of `H` on each
coarse bond `u` decay from its anchor `a_u` with the weight `m_u^{-d-1}`,
`‖(H g)(x, μ)‖ ≤ C_H m_u^{-d-1} e^{-λ D(r(x), a_u)} ‖g‖`, and `‖f(y)‖ ≤ B ℓ(y)⁻³`, then
`‖(Hᴴ f)(u, i)‖ ≤ d C_H B L^{d+3} κ_ν m_u⁻⁴` for `ν + (d + 3) θ ≤ λ`, `θ = log L / (ϱ - 1)`
(`norm_star_dotProduct_le_sum_norm_euclideanField`,
`sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le`). -/
theorem norm_conjTranspose_mulVec_apply_le_of_anchor_decay (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {lam ν : ℝ} (hν : 0 < ν)
    (hνa : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ lam)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (H : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    {CH : ℝ} (hCH : 0 ≤ CH)
    (hH : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ (x : ι → ZMod n) (μ : ι), ‖euclideanField (H *ᵥ g) (x, μ)‖ ≤
        CH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (f : ((ι → ZMod n) × ι) × κ → ℂ) {Bf : ℝ} (hBf : 0 ≤ Bf)
    (hf : ∀ y : (ι → ZMod n) × ι, ‖euclideanField f y‖ ≤ Bf * (layerScale L k Ω y.1 ^ 3)⁻¹)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) :
    ‖(Hᴴ *ᵥ f) r‖ ≤ Fintype.card ι * CH * Bf *
      ((L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L ν) *
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹ := by
  classical
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
  have hm : (0 : ℝ) < (L : ℝ) ^ (r.1.1.1.1 : ℕ) := pow_pos hL0 _
  have hsupp : ∀ r', (Pi.single r (1 : ℂ) :
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) r' ≠ 0 → r'.1 = r.1 := by
    intro r' h
    by_contra hne
    exact h (Pi.single_eq_of_ne (fun e ↦ hne (congrArg Prod.fst e)) 1)
  have hs1 : √(∑ r', ‖(Pi.single r (1 : ℂ) :
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) r'‖ ^ 2) = 1 := by
    rw [Finset.sum_eq_single r (fun b _ hb ↦ by rw [Pi.single_eq_of_ne hb, _root_.norm_zero,
      zero_pow two_ne_zero]) (fun h ↦ absurd (Finset.mem_univ r) h), Pi.single_eq_same, norm_one,
      one_pow, Real.sqrt_one]
  have hcol : (Hᴴ *ᵥ f) r = star (H *ᵥ Pi.single r 1) ⬝ᵥ f := by
    rw [mulVec_single_one]
    rfl
  have hℓa : layerScale L k Ω (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
      else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n)) =
      (L : ℝ) ^ (r.1.1.1.1 : ℕ) := by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 r.1.1.1.1.2) r.1.2).1]
  have hsum := sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le hgeom hϱ hsep hν hνa hcond
    (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
      else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n))
  rw [hℓa] at hsum
  have hc0 : 0 ≤ CH * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ * Bf :=
    mul_nonneg (mul_nonneg hCH (inv_nonneg.2 (pow_nonneg hm.le _))) hBf
  have hterm : ∀ y : (ι → ZMod n) × ι,
      ‖euclideanField (H *ᵥ Pi.single r 1) y‖ * ‖euclideanField f y‖ ≤
        CH * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ * Bf *
          ((layerScale L k Ω y.1 ^ 3)⁻¹ * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω
            (layerCorner L k Ω y.1) (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
              else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n))))) := by
    intro y
    have h1 := hH r.1 _ hsupp y.1 y.2
    rw [hs1, mul_one] at h1
    have h0 : 0 ≤ CH * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y.1)
          (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
            else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n)))) :=
      mul_nonneg (mul_nonneg hCH (inv_nonneg.2 (pow_nonneg hm.le _))) (Real.exp_pos _).le
    exact (mul_le_mul h1 (hf y) (norm_nonneg _) h0).trans_eq (by ring)
  rw [hcol]
  refine (norm_star_dotProduct_le_sum_norm_euclideanField _ f).trans
    ((Finset.sum_le_sum fun y _ ↦ hterm y).trans ?_)
  have hconst : ∀ a : ℝ, ∑ _μ : ι, a = (Fintype.card ι : ℝ) * a := fun a ↦ by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.sum_prod_type]
  simp only [hconst]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  calc (Fintype.card ι : ℝ) * (CH * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ * Bf *
        ∑ x, (layerScale L k Ω x ^ 3)⁻¹ * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω
          (layerCorner L k Ω x) (if layer k Ω r.1.1.1.2 = r.1.1.1.1 then r.1.1.1.2
            else r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n)))))
      ≤ (Fintype.card ι : ℝ) * (CH * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
          Bf * ((L : ℝ) ^ (Fintype.card ι + 3) * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ Fintype.card ι *
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 3)⁻¹) * layerSumConst (Fintype.card ι) L ν)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hc0) (Nat.cast_nonneg _)
    _ = Fintype.card ι * CH * Bf *
          ((L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L ν) *
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹ := by
        rw [← inv_pow_succ_mul_pow_mul_inv_pow_three hm.ne' (Fintype.card ι)]
        ring

/-- `(m^d)⁻¹ (m^{d+1} (m^4)⁻¹) = (m^3)⁻¹` for `m ≠ 0`. -/
theorem inv_pow_mul_pow_succ_mul_inv_pow_four {m : ℝ} (hm : m ≠ 0) (d : ℕ) :
    (m ^ d)⁻¹ * (m ^ (d + 1) * (m ^ 4)⁻¹) = (m ^ 3)⁻¹ := by
  have h1 : m ^ (d + 1) = m ^ d * m := pow_succ m d
  have h4 : m ^ 4 = m * m ^ 3 := by ring
  rw [h1, h4, mul_inv]
  calc (m ^ d)⁻¹ * (m ^ d * m * (m⁻¹ * (m ^ 3)⁻¹))
      = ((m ^ d)⁻¹ * m ^ d) * (m * m⁻¹) * (m ^ 3)⁻¹ := by ring
    _ = (m ^ 3)⁻¹ := by
        rw [inv_mul_cancel₀ (pow_ne_zero d hm), mul_inv_cancel₀ hm, one_mul, one_mul]

/-- **`Qᴴ Hᴴ` is bounded for `|·|_{(-3)}`** (one geometry): with the columns of `H` as in
`norm_conjTranspose_mulVec_apply_le_of_anchor_decay` and rows `u` of `Q` reading only the bonds
within graph distance `R m_u` of their corners, with colour blocks at most `K_Q m_u`, every `f`
with `‖f(y)‖ ≤ B ℓ(y)⁻³` has `‖(Qᴴ Hᴴ f)(z, μ)‖ ≤ C B ℓ(z)⁻³`, `C` explicit. Proof: the coarse
field `m⁴ Hᴴ f` has colour vectors at most `√|κ| d C_H B L^{d+3} κ_ν`; on one coarse bond `u`,
`Qᴴ (m⁻⁴ g) = Q_meanᴴ (m^{d-3} g)` (`norm_euclideanField_rowMean_conjTranspose_mulVec_le`) and
`m_u⁻³ e^{-3λ D} ≤ c ℓ(z)⁻³ e^{-(3λ/2) D}`; the sum over the bonds is `norm_le_of_anchor_decay`. -/
theorem norm_euclideanField_conjTranspose_mul_conjTranspose_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 < ν)
    (hνa : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ lam)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (hϱl : 2 + 2 * Real.log L / lam ≤ ϱ)
    (hcond' : 2 * Fintype.card ι * Real.log L ≤ 3 * (lam / 2) / 2 * (ϱ - 1))
    (H : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    {CH : ℝ} (hCH : 0 ≤ CH)
    (hH : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ (x : ι → ZMod n) (μ : ι), ‖euclideanField (H *ᵥ g) (x, μ)‖ ≤
        CH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (f : ((ι → ZMod n) × ι) × κ → ℂ) {Bf : ℝ} (hBf : 0 ≤ Bf)
    (hf : ∀ y : (ι → ZMod n) × ι, ‖euclideanField f y‖ ≤ Bf * (layerScale L k Ω y.1 ^ 3)⁻¹)
    (z : ι → ZMod n) (μ : ι) :
    ‖euclideanField ((Qᴴ * Hᴴ) *ᵥ f) (z, μ)‖ ≤
      KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        (L * Real.exp (lam / 2 * Fintype.card ι)) ^ 3 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (3 * (lam / 2))) *
        (√(Fintype.card κ : ℝ) * (Fintype.card ι * CH * Bf *
          ((L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L ν))) *
        (layerScale L k Ω z ^ 3)⁻¹ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
  have hω := norm_conjTranspose_mulVec_apply_le_of_anchor_decay hgeom hϱ hsep hν hνa hcond H hCH
    hH f hBf hf
  obtain ⟨Cω, hCωdef⟩ : ∃ Cω : ℝ, Cω = Fintype.card ι * CH * Bf *
      ((L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L ν) := ⟨_, rfl⟩
  have hCω : 0 ≤ Cω := by
    rw [hCωdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCH) hBf)
      (mul_nonneg (pow_nonneg hL0.le _) (layerSumConst_nonneg _ _ _))
  rw [← hCωdef] at hω
  obtain ⟨D4, hD4⟩ : ∃ D4 : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ,
      D4 = diagonal (fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4 : ℝ) : ℂ)) := ⟨_, rfl⟩
  have hB : ∀ u, √(∑ i, ‖(D4 *ᵥ (Hᴴ *ᵥ f)) (u, i)‖ ^ 2) ≤ √(Fintype.card κ : ℝ) * Cω := by
    intro u
    have hm4 : (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 4) ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hL0.ne')
    have hBi : ∀ i, ‖(D4 *ᵥ (Hᴴ *ᵥ f)) (u, i)‖ ≤ Cω := fun i ↦ by
      rw [hD4, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (pow_nonneg hL0.le _) _)]
      calc ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 4 * ‖(Hᴴ *ᵥ f) (u, i)‖
          ≤ ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 4 * (Cω * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 4)⁻¹) :=
            mul_le_mul_of_nonneg_left (hω (u, i)) (pow_nonneg (pow_nonneg hL0.le _) _)
        _ = Cω := by rw [mul_comm Cω, ← mul_assoc, mul_inv_cancel₀ hm4, one_mul]
    calc √(∑ i, ‖(D4 *ᵥ (Hᴴ *ᵥ f)) (u, i)‖ ^ 2) ≤ √(∑ _i : κ, Cω ^ 2) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hBi i) 2)
      _ = √(Fintype.card κ : ℝ) * Cω := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
            Real.sqrt_sq hCω]
  obtain ⟨Dc, hDc⟩ : ∃ Dc : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ,
      Dc = diagonal (fun r ↦ ((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) *
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹ : ℝ) : ℂ)) := ⟨_, rfl⟩
  obtain ⟨Qm, hQm⟩ : ∃ Qm : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ,
      Qm = diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q := ⟨_, rfl⟩
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) →
      EuclideanSpace ℂ κ, Ψ = fun g ↦ euclideanField ((Qmᴴ * Dc) *ᵥ g) (z, μ) := ⟨_, rfl⟩
  have hΨ : ∀ g₁ g₂, Ψ (g₁ + g₂) = Ψ g₁ + Ψ g₂ := fun g₁ g₂ ↦ by
    simp only [hΨdef, mulVec_add, euclideanField_add]
  have hC1 : 0 ≤ KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
      (L * Real.exp (lam / 2 * Fintype.card ι)) ^ 3 * (layerScale L k Ω z ^ 3)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg hKQ (Real.exp_pos _).le)
      (pow_nonneg (mul_nonneg hL0.le (Real.exp_pos _).le) 3))
      (inv_nonneg.2 (pow_nonneg (layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z).le 3))
  have hK : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ‖Ψ g‖ ≤ KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        (L * Real.exp (lam / 2 * Fintype.card ι)) ^ 3 * (layerScale L k Ω z ^ 3)⁻¹ *
        Real.exp (-(3 * (lam / 2) * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
    intro u g hg
    have hm : ((L : ℝ) ^ (u.1.1.1 : ℕ)) ≠ 0 := pow_ne_zero _ hL0.ne'
    obtain ⟨cu, hcu⟩ : ∃ cu : ℝ, cu = ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) *
        (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 4)⁻¹ := ⟨_, rfl⟩
    have hcu0 : 0 ≤ cu := by
      rw [hcu]
      exact mul_nonneg (pow_nonneg (pow_nonneg hL0.le _) _)
        (inv_nonneg.2 (pow_nonneg (pow_nonneg hL0.le _) _))
    have hw : Dc *ᵥ g = (cu : ℂ) • g := by
      funext r
      rw [hDc, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases h : g r = 0
      · rw [h, mul_zero, mul_zero]
      · rw [hg r h, hcu]
    have hsupp : ∀ r, (Dc *ᵥ g) r ≠ 0 → r.1 = u := fun r h ↦ hg r (by
      rw [hw, Pi.smul_apply, smul_eq_mul] at h
      exact right_ne_zero_of_mul h)
    have hnorm : √(∑ r, ‖(Dc *ᵥ g) r‖ ^ 2) = cu * √(∑ r, ‖g r‖ ^ 2) := by
      rw [hw]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hcu0, mul_pow]
      rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcu0]
    have hrow := norm_euclideanField_rowMean_conjTranspose_mulVec_le hgeom hsep hR Q hKQ hB1 hB2b
      (r := 3 * lam) (mul_nonneg (by norm_num) hlam.le) u hsupp z μ
    have hΨg : Ψ g = euclideanField (fun b ↦ (((diagonal
        (fun r' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((((L : ℝ) ^ (r'.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *ᵥ (Dc *ᵥ g))
        ⟨b, Or.inl (mem_univ _)⟩) (z, μ) := by
      simp only [hΨdef]
      rw [← mulVec_mulVec, hQm]
      rfl
    have hℓa : layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := by
      rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
    have hdec := inv_layerScale_pow_three_mul_exp_neg_layerDist_le hgeom hsep hlam hϱl
      (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) z
    rw [hℓa] at hdec
    have hS0 : 0 ≤ KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        √(∑ r, ‖g r‖ ^ 2) := mul_nonneg (mul_nonneg hKQ (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    rw [hΨg]
    refine hrow.trans ?_
    rw [hnorm]
    calc KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * (cu * √(∑ r, ‖g r‖ ^ 2)) *
          Real.exp (-(3 * lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))))
        = KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          √(∑ r, ‖g r‖ ^ 2) * ((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * cu *
          Real.exp (-(3 * lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))))) := by
          ring
      _ = KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          √(∑ r, ‖g r‖ ^ 2) * ((((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 3)⁻¹ *
          Real.exp (-(3 * lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))))) := by
          rw [hcu, inv_pow_mul_pow_succ_mul_inv_pow_four hm (Fintype.card ι)]
      _ ≤ KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          √(∑ r, ‖g r‖ ^ 2) * ((L * Real.exp (lam / 2 * Fintype.card ι)) ^ 3 *
            (layerScale L k Ω z ^ 3)⁻¹ *
          Real.exp (-(3 * (lam / 2) * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))))) :=
          mul_le_mul_of_nonneg_left hdec hS0
      _ = _ := by ring
  have hmain := norm_le_of_anchor_decay hgeom hϱ hsep (σ := 3 * (lam / 2))
    (mul_pos (by norm_num) (half_pos hlam))
    hcond' Ψ hΨ (layerCorner L k Ω z) hC1 hK (D4 *ᵥ (Hᴴ *ᵥ f))
    (mul_nonneg (Real.sqrt_nonneg _) hCω) hB
  have hdiag : diagonal (star (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ))) * (Dc * D4) = 1 := by
    rw [hDc, hD4, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext r
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, inv_mul_cancel_right₀
        (pow_ne_zero _ (pow_ne_zero _ hL0.ne')), inv_mul_cancel₀
          (pow_ne_zero _ (pow_ne_zero _ hL0.ne')), Complex.ofReal_one]
  have hΨB : Ψ (D4 *ᵥ (Hᴴ *ᵥ f)) = euclideanField ((Qᴴ * Hᴴ) *ᵥ f) (z, μ) := by
    simp only [hΨdef]
    congr 1
    rw [mulVec_mulVec, Matrix.mul_assoc, hQm, conjTranspose_mul, diagonal_conjTranspose,
      Matrix.mul_assoc, hdiag, Matrix.mul_one, mulVec_mulVec]
  rw [← hΨB]
  refine hmain.trans_eq ?_
  rw [hCωdef]
  ring

/-- **`P₀ᴴ = (1 - H Q)ᴴ` is bounded for `|·|_{(-3)}`** (one geometry; the operator of the
right-hand side `-P₀* f` of T. Bałaban, CMP 102 (1985), 277, (133), p. 297, `P₀ = 1 - H₀ Q` of
(131)): under the hypotheses of `norm_euclideanField_conjTranspose_mul_conjTranspose_mulVec_le`,
`‖((1 - H Q)ᴴ f)(z, μ)‖ ≤ (1 + C) B ℓ(z)⁻³`, `C` the constant of that theorem. -/
theorem norm_euclideanField_conjTranspose_one_sub_mul_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    {lam ν : ℝ} (hlam : 0 < lam) (hν : 0 < ν)
    (hνa : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ lam)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (hϱl : 2 + 2 * Real.log L / lam ≤ ϱ)
    (hcond' : 2 * Fintype.card ι * Real.log L ≤ 3 * (lam / 2) / 2 * (ϱ - 1))
    (H : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    {CH : ℝ} (hCH : 0 ≤ CH)
    (hH : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = u) →
      ∀ (x : ι → ZMod n) (μ : ι), ‖euclideanField (H *ᵥ g) (x, μ)‖ ≤
        CH * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (f : ((ι → ZMod n) × ι) × κ → ℂ) {Bf : ℝ} (hBf : 0 ≤ Bf)
    (hf : ∀ y : (ι → ZMod n) × ι, ‖euclideanField f y‖ ≤ Bf * (layerScale L k Ω y.1 ^ 3)⁻¹)
    (z : ι → ZMod n) (μ : ι) :
    ‖euclideanField ((1 - H * Q)ᴴ *ᵥ f) (z, μ)‖ ≤
      (1 + KQ * Real.exp (3 * lam * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        (L * Real.exp (lam / 2 * Fintype.card ι)) ^ 3 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (3 * (lam / 2))) *
        (√(Fintype.card κ : ℝ) * (Fintype.card ι * CH *
          ((L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L ν)))) * Bf *
        (layerScale L k Ω z ^ 3)⁻¹ := by
  have h := norm_euclideanField_conjTranspose_mul_conjTranspose_mulVec_le hgeom hϱ hsep hR Q hKQ
    hB1 hB2b hlam hν hνa hcond hϱl hcond' H hCH hH f hBf hf z μ
  have e : (1 - H * Q)ᴴ *ᵥ f = f - (Qᴴ * Hᴴ) *ᵥ f := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, sub_mulVec, one_mulVec]
  have hsub : euclideanField (f - (Qᴴ * Hᴴ) *ᵥ f) (z, μ) =
      euclideanField f (z, μ) - euclideanField ((Qᴴ * Hᴴ) *ᵥ f) (z, μ) := rfl
  rw [e, hsub]
  refine (norm_sub_le _ _).trans ((add_le_add (hf (z, μ)) h).trans_eq ?_)
  ring

end Projection

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.inv_layerScale_pow_three_mul_exp_neg_layerDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_layerScale_pow_three_mul_exp_neg_layerDist_le

/-- info:
'LatticeGauge.Multiscale.inv_pow_succ_mul_pow_mul_inv_pow_three'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_pow_succ_mul_pow_mul_inv_pow_three

/-- info:
'LatticeGauge.Multiscale.norm_conjTranspose_mulVec_apply_le_of_anchor_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_conjTranspose_mulVec_apply_le_of_anchor_decay

/-- info:
'LatticeGauge.Multiscale.inv_pow_mul_pow_succ_mul_inv_pow_four'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_pow_mul_pow_succ_mul_inv_pow_four

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mul_conjTranspose_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_mul_conjTranspose_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_one_sub_mul_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_conjTranspose_one_sub_mul_mulVec_le
