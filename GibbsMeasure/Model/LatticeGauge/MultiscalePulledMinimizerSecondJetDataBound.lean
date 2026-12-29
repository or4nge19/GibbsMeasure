/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerSecondJetHolderEntry
public import GibbsMeasure.Mathlib.Data.Matrix.SubmatrixMul

/-!
# The bound (103) of `H₁ B`

T. Bałaban, CMP 102 (1985), 277, (103): the columns of `H₁ = G₁ Q* (Q G₁ Q*)⁻¹` with the bounds
(3.133) of CMP 99 (1985), 389, give `|H₁ B| ≤ B₀ (L^j η)⁻¹ |B|` and `|∇ H₁ B| ≤ B₀ (L^j η)⁻² |B|`
on `Ω_j`, `|B| = sup_c m_c^{-d} |B(c)|` (the data of `L^j η Q_j A = B` in the carrier's sum
normalisation, `m_c = L^{j(c)}`, as in `exists_norm_flatVariationalH_le`).

* `norm_linearMap_apply_le_of_levelBond_column_le`: column bounds with the decay of `H` give the
  operator bound with the gain `ℓ(x)⁻¹`, by the count (162);
* `norm_euclideanField_mulVec_le_of_mul_diagonal_column_le`,
  `norm_euclideanField_grad_mulVec_le_of_mul_diagonal_column_le`: the same, read from the columns
  of `H diag(m)` and of their covariant differences;
* `exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds`: (103) at the print's objects, a
  READING as in `exists_pullbackGauge_constrainedMinimizer_sub_column_bounds`;
* `norm_euclideanField_extend_mulVec_le_of_mul_diagonal_column_le` and its gradient form: the
  summation step of (103) on a domain `S` with Dirichlet conditions, from columns on the level bonds
  of `S` (`norm_linearMap_apply_le_of_levelBond_on_column_le`; the torus forms are `S = univ`).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.129), (3.133), pp. 421–422.
* T. Bałaban, *The variational problem and background fields in renormalization group method for
  lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (75), (103), p. 293.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- The term of the count: `V T ≤ W B m⁻¹ ((D + 1) E)` from `T ≤ W M⁻¹ m⁻¹ E` and `M⁻¹ V ≤ B`. -/
theorem mul_le_mul_inv_mul_add_one_mul {V T W M m E B D : ℝ} (hV : 0 ≤ V)
    (hT : T ≤ W * M⁻¹ * m⁻¹ * E) (hv : M⁻¹ * V ≤ B) (hW : 0 ≤ W) (hm : 0 ≤ m⁻¹) (hE : 0 ≤ E)
    (hB : 0 ≤ B) (hD : 0 ≤ D) : V * T ≤ W * B * (m⁻¹ * ((D + 1) * E)) :=
  calc V * T ≤ V * (W * M⁻¹ * m⁻¹ * E) := mul_le_mul_of_nonneg_left hT hV
    _ = W * E * m⁻¹ * (M⁻¹ * V) := by ring
    _ ≤ W * E * m⁻¹ * B := mul_le_mul_of_nonneg_left hv (mul_nonneg (mul_nonneg hW hE) hm)
    _ ≤ W * E * m⁻¹ * B * (D + 1) :=
        le_mul_of_one_le_right (mul_nonneg (mul_nonneg (mul_nonneg hW hE) hm) hB) (by linarith)
    _ = W * B * (m⁻¹ * ((D + 1) * E)) := by ring

/-- From `m t ≤ K M e`, `m > 0` and `e ≤ E e'`: `t ≤ K E M m⁻¹ e'`. -/
theorem le_mul_mul_inv_mul_of_mul_le {t m K M e E e' : ℝ} (hm : 0 < m) (h : m * t ≤ K * M * e)
    (he : e ≤ E * e') (hK : 0 ≤ K) (hM : 0 ≤ M) : t ≤ K * E * M * m⁻¹ * e' := by
  have h1 : t ≤ K * M * e / m := (le_div_iff₀ hm).2 ((mul_comm t m).trans_le h)
  calc t ≤ K * M * e / m := h1
    _ ≤ K * M * (E * e') / m :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hK hM)) hm.le
    _ = K * E * M * m⁻¹ * e' := by ring

/-- `K E B c (l S) ≤ (K' + K'') E c S B l` for `K ≤ K'` and nonnegative factors. -/
theorem mul_mul_mul_mul_le_add_mul_of_le {K K' K'' E B c l S : ℝ} (hK : K ≤ K')
    (hK'' : 0 ≤ K'') (hE : 0 ≤ E) (hB : 0 ≤ B) (hc : 0 ≤ c) (hl : 0 ≤ l) (hS : 0 ≤ S) :
    K * E * B * c * (l * S) ≤ (K' + K'') * E * c * S * B * l := by
  have h : K ≤ K' + K'' := by linarith
  have hX : 0 ≤ E * B * c * l * S :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hE hB) hc) hl) hS
  calc K * E * B * c * (l * S) = K * (E * B * c * l * S) := by ring
    _ ≤ (K' + K'') * (E * B * c * l * S) := mul_le_mul_of_nonneg_right h hX
    _ = (K' + K'') * E * c * S * B * l := by ring

/-- `K l⁻¹ E B c (l⁻¹ S) ≤ (K' + K'') E c S B (l²)⁻¹` for `K ≤ K''` and nonnegative factors. -/
theorem mul_inv_mul_mul_mul_le_add_mul_inv_sq_of_le {K K' K'' E B c l S : ℝ} (hK : K ≤ K'')
    (hK' : 0 ≤ K') (hE : 0 ≤ E) (hB : 0 ≤ B) (hc : 0 ≤ c) (hS : 0 ≤ S) :
    K * l⁻¹ * E * B * c * (l⁻¹ * S) ≤ (K' + K'') * E * c * S * B * (l ^ 2)⁻¹ := by
  have h : K ≤ K' + K'' := by linarith
  have hX : 0 ≤ E * B * c * (l ^ 2)⁻¹ * S :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hE hB) hc) (inv_nonneg.2 (sq_nonneg l))) hS
  calc K * l⁻¹ * E * B * c * (l⁻¹ * S) = K * (E * B * c * (l ^ 2)⁻¹ * S) := by ring
    _ ≤ (K' + K'') * (E * B * c * (l ^ 2)⁻¹ * S) := mul_le_mul_of_nonneg_right h hX
    _ = (K' + K'') * E * c * S * B * (l ^ 2)⁻¹ := by ring

/-- The level bonds of `S` are level bonds of the torus: a sum of nonnegative terms over the former
is at most the sum over the latter. -/
theorem sum_levelBond_le_sum_levelBond_univ {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (S : Finset (ι → ZMod n))
    (g : (Fin (k + 1) × (ι → ZMod n)) × ι → ℝ) (hg : ∀ t, 0 ≤ g t) :
    ∑ c : LevelBond S L k Ω, g c.1 ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, g c.1 := by
  let emb : LevelBond S L k Ω ↪ LevelBond (univ : Finset (ι → ZMod n)) L k Ω :=
    ⟨fun c ↦ ⟨c.1, by
        have h := c.2
        unfold IsLevelBond at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Or.inl (mem_univ _)⟩⟩,
      fun c d h ↦ by
        have h' := congrArg Subtype.val h
        exact Subtype.ext h'⟩
  calc ∑ c : LevelBond S L k Ω, g c.1 = ∑ c ∈ univ.map emb, g c.1 :=
        (Finset.sum_map univ emb fun c ↦ g c.1).symm
    _ ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, g c.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun c _ _ ↦ hg c.1

/-- **Column bounds with the decay of `H` give the operator bound with the gain `ℓ(x)⁻¹`, on the
level bonds of a domain `S`** (`norm_linearMap_apply_le_of_levelBond_column_le` for the data of the
bonds of the levels of `S`, the count (162) over the level bonds of the torus). -/
theorem norm_linearMap_apply_le_of_levelBond_on_column_le [Nonempty ι] {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (S : Finset (ι → ZMod n)) {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : (LevelBond S L k Ω × κ → ℂ) →ₗ[ℂ] E) (x : ι → ZMod n) {W B : ℝ} (hW : 0 ≤ W)
    (hB : 0 ≤ B)
    (hT : ∀ c, ‖T (Pi.single c 1)‖ ≤ W * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      ((L : ℝ) ^ (c.1.1.1.1 : ℕ))⁻¹ * Real.exp (-(a * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond S L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖T v‖ ≤ W * B * Fintype.card κ * ((layerScale L k Ω x)⁻¹ *
      (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) := by
  have hsum := (sum_levelBond_le_sum_levelBond_univ (L := L) (Ω := Ω) S
    (fun t : (Fin (k + 1) × (ι → ZMod n)) × ι ↦ ((L : ℝ) ^ (t.1.1 : ℕ))⁻¹ *
      ((layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω (layerCorner L k Ω x) (if layer k Ω t.1.2 = t.1.1 then t.1.2
            else t.1.2 + (L ^ (t.1.1 : ℕ)) • (Pi.single t.2 1 : ι → ZMod n)) + 1) *
        Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω t.1.2 = t.1.1 then t.1.2
            else t.1.2 + (L ^ (t.1.1 : ℕ)) • (Pi.single t.2 1 : ι → ZMod n))))))
    (fun t ↦ mul_nonneg (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _))
      (mul_nonneg (add_nonneg (layerDist_nonneg (Nat.cast_nonneg L) _ _) zero_le_one)
        (Real.exp_pos _).le))).trans
    (sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ hsep ha hcond x)
  have hv' : v = ∑ c, v c • Pi.single c 1 := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv', map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ c : LevelBond S L k Ω × κ,
      ‖T (v c • Pi.single c 1)‖ ≤ W * B * (((L : ℝ) ^ (c.1.1.1.1 : ℕ))⁻¹ *
        ((layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
            (L : ℝ) k Ω (layerCorner L k Ω x) (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)) + 1) *
          Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))) := by
    intro c
    rw [map_smul, norm_smul]
    exact mul_le_mul_inv_mul_add_one_mul (norm_nonneg _) (hT c) (hv c) hW
      (inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _)) (Real.exp_pos _).le hB
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)
  refine (Finset.sum_le_sum fun c _ ↦ hterm c).trans ?_
  have hκ : ∀ y : ℝ, ∑ _i : κ, y = Fintype.card κ * y := fun y ↦ by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [hκ]
  rw [← Finset.mul_sum, mul_assoc (W * B)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
    (mul_nonneg hW hB)

/-- **Column bounds with the decay of `H` give the operator bound with the gain `ℓ(x)⁻¹`**
(T. Bałaban, CMP 102 (1985), 277, (103), through the count (162)): if a linear map `T` on the data
of the bonds of the levels sends `δ_c` to `‖T δ_c‖ ≤ W m_c^{-d} m_c⁻¹ e^{-a D(y, c₋)}` (`y` the
corner of `x`, `c₋` the anchor of `c`), then
`‖T v‖ ≤ W B |κ| ℓ(x)⁻¹ 2 d L (1 + 2 / a) S(d, L, a / 4)` whenever `m_c^{-d} ‖v(c)‖ ≤ B`, under
the counting condition. -/
theorem norm_linearMap_apply_le_of_levelBond_column_le [Nonempty ι] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (T : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) →ₗ[ℂ] E) (x : ι → ZMod n)
    {W B : ℝ} (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hT : ∀ c, ‖T (Pi.single c 1)‖ ≤ W * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      ((L : ℝ) ^ (c.1.1.1.1 : ℕ))⁻¹ * Real.exp (-(a * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖T v‖ ≤ W * B * Fintype.card κ * ((layerScale L k Ω x)⁻¹ *
      (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) :=
  norm_linearMap_apply_le_of_levelBond_on_column_le hgeom hϱ hsep ha hcond univ T x hW hB hT v hv

/-- **The operator bound from the columns of `H diag(m)`, on the level bonds of a domain `S`**
(`norm_map_mulVec_le_of_mul_diagonal_column_le` for data on the level bonds of `S` and any row
index): columns read by `F` at most `K m_c^{-d} e^{-a D(x, c₋)}` give
`‖F (H v)‖ ≤ K e^{a d} B |κ| ℓ(x)⁻¹ 2 d L (1 + 2 / a) S(d, L, a / 4)` whenever
`m_c^{-d} ‖v(c)‖ ≤ B`. -/
theorem norm_map_mulVec_le_of_mul_diagonal_on_column_le [Nonempty ι] {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (S : Finset (ι → ZMod n)) {ρ E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (F : (ρ → ℂ) →ₗ[ℂ] E) (H : Matrix ρ (LevelBond S L k Ω × κ) ℂ)
    (x : ι → ZMod n) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcol : ∀ c, ‖F ((H * diagonal (fun r : LevelBond S L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1)‖ ≤
      K * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Real.exp (-(a * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond S L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖F (H *ᵥ v)‖ ≤ K * Real.exp (a * Fintype.card ι) * B * Fintype.card κ *
      ((layerScale L k Ω x)⁻¹ *
        (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hgeom.one_le
  refine norm_linearMap_apply_le_of_levelBond_on_column_le hgeom hϱ hsep ha hcond S
    (F ∘ₗ H.mulVecLin) x (mul_nonneg hK (Real.exp_pos _).le) hB (fun c ↦ ?_) v hv
  have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1.1 : ℕ) := pow_pos hL0 _
  have h2 := hcol c
  simp only [map_mul_diagonal_mulVec_single, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hm.le] at h2
  have h3 := (exp_layerDist_layerCorner_le_mul hgeom (-a)
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)) x).2
  have h3' : Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x
      (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
        else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))) ≤
      Real.exp (a * Fintype.card ι) * Real.exp (-(a * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))) := by
    simpa only [neg_mul, abs_neg, abs_of_pos ha] using h3
  exact le_mul_mul_inv_mul_of_mul_le hm h2 h3' hK (inv_nonneg.2 (pow_nonneg hm.le _))

/-- **The operator bound from the columns of `H diag(m)`**, `m_c = L^{j(c)}`: if a linear map `F`
reads the columns of `H diag(m)` at most `K m_c^{-d} e^{-a D(x, c₋)}`, then
`‖F (H v)‖ ≤ K e^{a d} B |κ| ℓ(x)⁻¹ 2 d L (1 + 2 / a) S(d, L, a / 4)` whenever
`m_c^{-d} ‖v(c)‖ ≤ B`, under the counting condition
(`norm_linearMap_apply_le_of_levelBond_column_le` with the decay read at the corner of `x`,
`exp_layerDist_layerCorner_le_mul`). -/
theorem norm_map_mulVec_le_of_mul_diagonal_column_le [Nonempty ι] {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (F : (((ι → ZMod n) × ι) × κ → ℂ) →ₗ[ℂ] E)
    (H : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (x : ι → ZMod n) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcol : ∀ c, ‖F ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1)‖ ≤
      K * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Real.exp (-(a * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖F (H *ᵥ v)‖ ≤ K * Real.exp (a * Fintype.card ι) * B * Fintype.card κ *
      ((layerScale L k Ω x)⁻¹ *
        (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) :=
  norm_map_mulVec_le_of_mul_diagonal_on_column_le hgeom hϱ hsep ha hcond univ F H x hK hB hcol v hv

/-- The operator bound from the columns of `H diag(m)` at the colour vector of the bond `(x, ν)`
(`norm_map_mulVec_le_of_mul_diagonal_column_le`). -/
theorem norm_euclideanField_mulVec_le_of_mul_diagonal_column_le [Nonempty ι] {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (H : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (x : ι → ZMod n) (ν : ι) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcol : ∀ c, ‖euclideanField ((H * diagonal
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
      K * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Real.exp (-(a * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖euclideanField (H *ᵥ v) (x, ν)‖ ≤ K * Real.exp (a * Fintype.card ι) * B * Fintype.card κ *
      ((layerScale L k Ω x)⁻¹ *
        (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) :=
  norm_map_mulVec_le_of_mul_diagonal_column_le hgeom hϱ hsep ha hcond
    (LinearMap.proj (R := ℂ) (φ := fun _ : (ι → ZMod n) × ι ↦ EuclideanSpace ℂ κ) (x, ν) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod n) × ι) κ) H x hK hB hcol v hv

/-- The operator bound from the columns of `H diag(m)` for the covariant differences: the
columns of `U (H diag(m))(·, ν)` at most `K m_c^{-d} ℓ(x)⁻¹ e^{-a D(x, c₋)}` give
`‖(U (H v)(·, ν))(x, μ')‖ ≤ K ℓ(x)⁻¹ e^{a d} B |κ| ℓ(x)⁻¹ 2 d L (1 + 2 / a) S(d, L, a / 4)`
(`norm_map_mulVec_le_of_mul_diagonal_column_le`). -/
theorem norm_euclideanField_grad_mulVec_le_of_mul_diagonal_column_le [Nonempty ι] {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (H : Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (U : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (x : ι → ZMod n) (ν μ' : ι) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcol : ∀ c, ‖euclideanField (U *ᵥ fun s : (ι → ZMod n) × κ ↦ ((H * diagonal
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2)) (x, μ')‖ ≤
      K * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * (layerScale L k Ω x)⁻¹ *
        Real.exp (-(a * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          x (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖euclideanField (U *ᵥ fun s : (ι → ZMod n) × κ ↦ (H *ᵥ v) ((s.1, ν), s.2)) (x, μ')‖ ≤
      K * (layerScale L k Ω x)⁻¹ * Real.exp (a * Fintype.card ι) * B * Fintype.card κ *
        ((layerScale L k Ω x)⁻¹ *
          (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) :=
  norm_map_mulVec_le_of_mul_diagonal_column_le hgeom hϱ hsep ha hcond
    (LinearMap.proj (R := ℂ) (φ := fun _ : (ι → ZMod n) × ι ↦ EuclideanSpace ℂ κ) (x, μ') ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ U.mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun s : (ι → ZMod n) × κ ↦ ((s.1, ν), s.2)))
    H x (mul_nonneg hK (inv_nonneg.2 (layerScale_pos hgeom.one_le x).le)) hB
    (fun c ↦ (hcol c).trans_eq (by ring)) v hv

/-- **(103) on a domain `S` from the columns** (T. Bałaban, CMP 102 (1985), 277, (103), on
`Ω₀ = S` with Dirichlet conditions, CMP 99 (1985), 389, p. 417): for `H` from the data of the level
bonds of `S` to the `1`-forms of `S` (read through the extension by zero), columns of `H diag(m)`
at most `K m_c^{-d} e^{-a D(x, c₋)}` at `(x, ν)` give
`‖(H v)(x, ν)‖ ≤ K e^{a d} B |κ| ℓ(x)⁻¹ 2 d L (1 + 2 / a) S(d, L, a / 4)` whenever
`m_c^{-d} ‖v(c)‖ ≤ B`. -/
theorem norm_euclideanField_extend_mulVec_le_of_mul_diagonal_column_le [Nonempty ι] {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (S : Finset (ι → ZMod n)) (H : Matrix (BondOn S κ) (LevelBond S L k Ω × κ) ℂ)
    (x : ι → ZMod n) (ν : ι) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcol : ∀ c, ‖euclideanField (Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((H * diagonal (fun r : LevelBond S L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) 0) (x, ν)‖ ≤
      K * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * Real.exp (-(a * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond S L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖euclideanField (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (H *ᵥ v) 0) (x, ν)‖ ≤
      K * Real.exp (a * Fintype.card ι) * B * Fintype.card κ * ((layerScale L k Ω x)⁻¹ *
        (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) :=
  norm_map_mulVec_le_of_mul_diagonal_on_column_le hgeom hϱ hsep ha hcond S
    (LinearMap.proj (R := ℂ) (φ := fun _ : (ι → ZMod n) × ι ↦ EuclideanSpace ℂ κ) (x, ν) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ
        Function.ExtendByZero.linearMap ℂ ℂ (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))
    H x hK hB hcol v hv

/-- **(103) for the covariant differences on a domain `S` from the columns**: the columns of
`U (H diag(m))(·, ν)` (extension by zero) at most `K m_c^{-d} ℓ(x)⁻¹ e^{-a D(x, c₋)}` give
`‖(U (H v)(·, ν))(x, μ')‖ ≤ K ℓ(x)⁻¹ e^{a d} B |κ| ℓ(x)⁻¹ 2 d L (1 + 2 / a) S(d, L, a / 4)`. -/
theorem norm_euclideanField_grad_extend_mulVec_le_of_mul_diagonal_column_le [Nonempty ι] {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (S : Finset (ι → ZMod n)) (H : Matrix (BondOn S κ) (LevelBond S L k Ω × κ) ℂ)
    (U : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (x : ι → ZMod n) (ν μ' : ι) {K B : ℝ} (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hcol : ∀ c, ‖euclideanField (U *ᵥ fun s : (ι → ZMod n) × κ ↦ Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((H * diagonal (fun r : LevelBond S L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) 0 ((s.1, ν), s.2)) (x, μ')‖ ≤
      K * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * (layerScale L k Ω x)⁻¹ *
        Real.exp (-(a * layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          x (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n)))))
    (v : LevelBond S L k Ω × κ → ℂ)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ B) :
    ‖euclideanField (U *ᵥ fun s : (ι → ZMod n) × κ ↦ Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) (H *ᵥ v) 0 ((s.1, ν), s.2))
        (x, μ')‖ ≤
      K * (layerScale L k Ω x)⁻¹ * Real.exp (a * Fintype.card ι) * B * Fintype.card κ *
        ((layerScale L k Ω x)⁻¹ *
          (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) :=
  norm_map_mulVec_le_of_mul_diagonal_on_column_le hgeom hϱ hsep ha hcond S
    (LinearMap.proj (R := ℂ) (φ := fun _ : (ι → ZMod n) × ι ↦ EuclideanSpace ℂ κ) (x, μ') ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ U.mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun s : (ι → ZMod n) × κ ↦ ((s.1, ν), s.2)) ∘ₗ
          Function.ExtendByZero.linearMap ℂ ℂ (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))
    H x (mul_nonneg hK (inv_nonneg.2 (layerScale_pos hgeom.one_le x).le)) hB
    (fun c ↦ (hcol c).trans_eq (by ring)) v hv

section Regime

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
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

open scoped Matrix.Norms.L2Operator in
/-- **The bound (103) of `H₁ B`, at the torus reading** (T. Bałaban, CMP 102 (1985), 277, (103):
`|H₁ B| < B₀ (L^j η)⁻¹ |B|`, `|∇ H₁ B| < B₀ (L^j η)⁻² |B|` on `Ω_j`, from (3.133) of CMP 99 (1985),
389; a READING under the hypotheses and readings of
`exists_pullbackGauge_constrainedMinimizer_sub_column_bounds`, not that statement, whose operators
live on `Ω₀` with Dirichlet conditions): there are `B₀ ≥ 0` and thresholds, bound before the
volume, the depth, the geometry, the separation, the background and the multiplier, such that
`H₁ = H(G₁, Qb)` (`Qb H₁ = 1`) has `‖(H₁ v)(x, ν)‖ ≤ B₀ B ℓ(x)⁻¹` and
`‖D_{μ'} (H₁ v)(·, ν)(x)‖ ≤ B₀ B ℓ(x)⁻²` for every datum with `m_c^{-d} ‖v(c)‖ ≤ B` (`|B|` in the
sum normalisation of `Qb`). Proof: the columns of `H₁ diag(m)`
(`exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le`,
`exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le`) at one rate, summed by
`norm_euclideanField_mulVec_le_of_mul_diagonal_column_le` and its gradient form. -/
theorem exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ B₀ Bs εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 < Bs ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → Bφ ≤ Bs → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ → ℂ) (Bv : ℝ),
        0 ≤ Bv → (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
        (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
              (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
            v) (x, ν)‖ ≤ B₀ * Bv * (layerScale L k Ω x)⁻¹) ∧
        ∀ (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
              (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
                v) ((s.1, ν), s.2)) (x, μ')‖ ≤ B₀ * Bv * (layerScale L k Ω x ^ 2)⁻¹ := by
  obtain ⟨μ₁, hμ₁, h₁⟩ := exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le b
    τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨μ₂, hμ₂, h₂⟩ := exists_norm_grad_pullbackGauge_constrainedMinimizer_sub_single_le b τ
    htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨C₀, C₁, C₂, Bs₁, εs₁, εJs₁, ϱs₁, νs₁, hC₀, hC₁, hC₂, hBs₁, hεs₁, hεJs₁, H₁⟩ :=
    h₁ (min μ₁ μ₂) (lt_min hμ₁ hμ₂) (min_le_left _ _)
  obtain ⟨C₃, C₄, C₅, Bs₂, εs₂, εJs₂, ϱs₂, νs₂, hC₃, hC₄, hC₅, hBs₂, hεs₂, hεJs₂, H₂⟩ :=
    h₂ (min μ₁ μ₂) (lt_min hμ₁ hμ₂) (min_le_right _ _)
  have hr : 0 < min μ₁ μ₂ / 8 / 32 :=
    div_pos (div_pos (lt_min hμ₁ hμ₂) (by norm_num)) (by norm_num)
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hS : 0 ≤ 2 * Fintype.card ι * (L * (1 + 2 / (min μ₁ μ₂ / 8 / 32)) *
      layerSumConst (Fintype.card ι) L (min μ₁ μ₂ / 8 / 32 / 4)) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (Nat.cast_nonneg L)
      (add_nonneg zero_le_one (div_nonneg zero_le_two hr.le)))
      (layerSumConst_pos (Fintype.card ι) L hL1 (a := min μ₁ μ₂ / 8 / 32 / 4)
        (div_pos hr (by norm_num))).le)
  have hK₁ : 0 ≤ C₀ + C₁ * min εJs₁ εJs₂ + C₂ * min Bs₁ Bs₂ :=
    add_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ (le_min hεJs₁.le hεJs₂.le)))
      (mul_nonneg hC₂ (le_min hBs₁.le hBs₂.le))
  have hK₂ : 0 ≤ C₃ + C₄ * min εJs₁ εJs₂ + C₅ * min Bs₁ Bs₂ :=
    add_nonneg (add_nonneg hC₃ (mul_nonneg hC₄ (le_min hεJs₁.le hεJs₂.le)))
      (mul_nonneg hC₅ (le_min hBs₁.le hBs₂.le))
  refine ⟨(C₀ + C₁ * min εJs₁ εJs₂ + C₂ * min Bs₁ Bs₂ +
      (C₃ + C₄ * min εJs₁ εJs₂ + C₅ * min Bs₁ Bs₂)) *
      Real.exp (min μ₁ μ₂ / 8 / 32 * Fintype.card ι) * Fintype.card κ *
      (2 * Fintype.card ι * (L * (1 + 2 / (min μ₁ μ₂ / 8 / 32)) *
        layerSumConst (Fintype.card ι) L (min μ₁ μ₂ / 8 / 32 / 4))),
    min Bs₁ Bs₂, min εs₁ εs₂, min εJs₁ εJs₂,
    max (max ϱs₁ ϱs₂) (2 + 16 * Fintype.card ι * Real.log L / (min μ₁ μ₂ / 8 / 32)),
    max νs₁ νs₂,
    mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg hK₁ hK₂) (Real.exp_pos _).le)
      (Nat.cast_nonneg _)) hS,
    lt_min hBs₁ hBs₂, lt_min hεs₁ hεs₂, lt_min hεJs₁ hεJs₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ P hP φm Bφ hBφ0 hBφs hφ hφr Ξ hΞ v Bv hBv hv ↦ ?_⟩
  simp only [max_le_iff] at hϱ hN
  simp only [le_min_iff] at hεs hεJs hBφs
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃⟩ := hϱ
  obtain ⟨hN₁, hN₂⟩ := hN
  obtain ⟨hε₁, hε₂⟩ := hεs
  obtain ⟨hεJ₁, hεJ₂⟩ := hεJs
  obtain ⟨hB₁, hB₂⟩ := hBφs
  have hq : 0 ≤ 16 * Fintype.card ι * Real.log L / (min μ₁ μ₂ / 8 / 32) :=
    div_nonneg (mul_nonneg (by positivity) hlog) hr.le
  have hϱ1 : 1 < ϱ := by linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ min μ₁ μ₂ / 8 / 32 / 4 / 2 * (ϱ - 1) := by
    have h1 : 16 * Fintype.card ι * Real.log L / (min μ₁ μ₂ / 8 / 32) ≤ ϱ - 1 := by linarith
    have h2 := (div_le_iff₀ hr).1 h1
    linarith
  refine ⟨fun x ν ↦ ?_, fun x ν μ' ↦ ?_⟩
  · have hG := norm_euclideanField_mulVec_le_of_mul_diagonal_column_le hgeom hϱ1 hsep hr hcond
      (constrainedMinimizer ((1 - P * Dmᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dmᴴ) +
        Dm * Rℓ * Dmᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb) x ν
      (add_nonneg (add_nonneg hC₀ (mul_nonneg hC₁ hεJ)) (mul_nonneg hC₂ hBφ0)) hBv
      (fun c ↦ H₁ N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hεJ₁ hJ Qb hQb Wb hWb
        Q' hQ' Dm hDm Rℓ hRℓ P hP φm Bφ hBφ0 hB₁ hφ hφr Ξ hΞ c x ν) v hv
    exact hG.trans (mul_mul_mul_mul_le_add_mul_of_le (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_min hεJ₁ hεJ₂) hC₁)) (mul_le_mul_of_nonneg_left
        (le_min hB₁ hB₂) hC₂)) hK₂ (Real.exp_pos _).le hBv (Nat.cast_nonneg _)
      (inv_nonneg.2 (layerScale_pos hL1 x).le) hS)
  · have hG := norm_euclideanField_grad_mulVec_le_of_mul_diagonal_column_le hgeom hϱ1 hsep hr
      hcond
      (constrainedMinimizer ((1 - P * Dmᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dmᴴ) +
        Dm * Rℓ * Dmᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb)
      (torusDiffMatrix (fun l ↦ 𝒜 (W l))) x ν μ'
      (add_nonneg (add_nonneg hC₃ (mul_nonneg hC₄ hεJ)) (mul_nonneg hC₅ hBφ0)) hBv
      (fun c ↦ H₂ N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hε₂ hW εJ hεJ hεJ₂ hJ Qb hQb Wb hWb
        Q' hQ' Dm hDm Rℓ hRℓ P hP φm Bφ hBφ0 hB₂ hφ hφr Ξ hΞ c x ν μ') v hv
    exact hG.trans (mul_inv_mul_mul_mul_le_add_mul_inv_sq_of_le (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_min hεJ₁ hεJ₂) hC₄)) (mul_le_mul_of_nonneg_left
        (le_min hB₁ hB₂) hC₅)) hK₁ (Real.exp_pos _).le hBv (Nat.cast_nonneg _) hS)

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The joint witness of the bound (103) of `H₁ B` at a current-carrying curved background**: the
hypotheses of `exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds` on the background hold
together at one datum (`2 × 2` matrices, depth `K = k = 1`, the uniform geometry, the background of
`exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero`), with `ε > 0` and `ε_J > 0`,
and its conclusion holds there for every datum `v`; for every real multiplier of the class,
`(H - Ξ) P ≠ 0`.

Exercises: (i) premise satisfiability, jointly; (iii) the curvature, `ε_J > 0`, the current nonzero
at every link along `μ₀`, a nonzero real multiplier of the class and `(H - Ξ) P ≠ 0` for every
multiplier of the class are stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0`; `H₁ v ≠ 0`;
a lower bound. -/
theorem pullbackGauge_constrainedMinimizer_sub_mulVec_bounds_current_witness [Nonempty κ]
    {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ Bop : ℝ, 0 ≤ Bop ∧ ∃ (N : ℕ)
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ B₀ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun _ ↦ univ
      0 < ε ∧ 0 < εJ ∧ 0 < B₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      (∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
        (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧
        ∀ c i, ‖φm c i‖ ≤ B₀ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ :=
        diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))
      let Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
          ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ :=
        cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)
      let D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val
      let Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a
      let P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ
      (∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ)
          (Bφ : ℝ), 0 ≤ Bφ → Bφ ≤ B₀ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^
            (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
        let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
            (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
          Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
              (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
                (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                  towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                    ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ))
        (torusHessianMatrix b τᵣ W - Ξ) * P ≠ 0 ∧
        ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ)
          (Bv : ℝ), 0 ≤ Bv →
          (∀ c, (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v c‖ ≤ Bv) →
          (∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
            ‖euclideanField ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
                (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
                  Qb) *ᵥ v) (x, ν)‖ ≤
              Bop * Bv * (layerScale L 1 Ω x)⁻¹) ∧
          ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν μ' : ι),
            ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((constrainedMinimizer
                ((1 - P * Dᴴ)ᴴ * (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) +
                  D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb) *ᵥ v) ((s.1, ν), s.2)) (x, μ')‖ ≤
              Bop * Bv * (layerScale L 1 Ω x ^ 2)⁻¹) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  obtain ⟨Bop, Bs, εs, εJs, ϱs, νs, hBop, hBs, hεs, hεJs, H⟩ :=
    exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds b τ htr hb (ι := ι) (κ := κ) hL
      ha proj hproj
  obtain ⟨N, W, ε, εJ, B₀, hνN, hε, hεε, hεJ, hεJε, hB₀, hB₀B, hW, hcur, hcurv, hJ, hφ₀, hP⟩ :=
    exists_plaquette_current_torusHessianMatrix_sub_mul_landau_ne_zero b τ htr hb hL hμν ha proj
      hproj hεs hεJs hBs νs
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨_, towerSize_eq 1⟩
  exact ⟨Bop, hBop, N, W, ε, εJ, B₀,
    ⟨hε, hεJ, hB₀, hW, hcur, hcurv, hJ, hφ₀, fun φm Bφ hBφ0 hBφ hφ hφr ↦
    ⟨hP φm Bφ hBφ0 hBφ hφ hφr, H (N + 1) 1 1 (fun _ ↦ univ) hgeom le_rfl hνN ϱs le_rfl
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W ε hε.le hεε hW εJ hεJ.le hεJε hcur
      _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl φm Bφ hBφ0 (hBφ.trans hB₀B) hφ hφr _ rfl⟩⟩⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.mul_le_mul_inv_mul_add_one_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_le_mul_inv_mul_add_one_mul

/-- info:
'LatticeGauge.Multiscale.le_mul_mul_inv_mul_of_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_mul_mul_inv_mul_of_mul_le

/-- info:
'LatticeGauge.Multiscale.mul_mul_mul_mul_le_add_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_mul_mul_mul_le_add_mul_of_le

/-- info:
'LatticeGauge.Multiscale.mul_inv_mul_mul_mul_le_add_mul_inv_sq_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_inv_mul_mul_mul_le_add_mul_inv_sq_of_le


/-- info:
'LatticeGauge.Multiscale.norm_linearMap_apply_le_of_levelBond_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_linearMap_apply_le_of_levelBond_column_le

/-- info:
'LatticeGauge.Multiscale.norm_map_mulVec_le_of_mul_diagonal_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_map_mulVec_le_of_mul_diagonal_column_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_mul_diagonal_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_of_mul_diagonal_column_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_grad_mulVec_le_of_mul_diagonal_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_grad_mulVec_le_of_mul_diagonal_column_le

/-- info:
'LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_pullbackGauge_constrainedMinimizer_sub_mulVec_bounds

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_mulVec_bounds_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_mulVec_bounds_current_witness

/-- info:
'LatticeGauge.Multiscale.sum_levelBond_le_sum_levelBond_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_levelBond_le_sum_levelBond_univ

/-- info:
'LatticeGauge.Multiscale.norm_linearMap_apply_le_of_levelBond_on_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_linearMap_apply_le_of_levelBond_on_column_le

/-- info:
'LatticeGauge.Multiscale.norm_map_mulVec_le_of_mul_diagonal_on_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_map_mulVec_le_of_mul_diagonal_on_column_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_mulVec_le_of_mul_diagonal_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_mulVec_le_of_mul_diagonal_column_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_grad_extend_mulVec_le_of_mul_diagonal_column_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_grad_extend_mulVec_le_of_mul_diagonal_column_le
