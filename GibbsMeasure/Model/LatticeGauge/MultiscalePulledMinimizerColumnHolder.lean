/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementGradientHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardHolder

/-!
# The transported Hölder bound of the cut covariant differences of `G̃ = (1 - H Qb) T⁻¹`

T. Bałaban, CMP 99 (1985), 389. The columns of the constrained minimiser of the pulled form are
`H_m e_c + A u - G̃ 𝒲 u`, `G̃ = (1 - H Qb) T⁻¹`, `T = G⁻¹(Qb) + Δ'`. This file bounds the
transported Hölder norm (the seminorm (3.40), p. 397) of the cut covariant differences of `G̃ f`,
in the weights of the third entry of (3.133), p. 422.

* `norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells`: for any `G`, `H` and rows `Q`
  (one geometry), the transported difference for `(1 - H Q) G f` from the value bound of `G f` at
  the weight `ℓ²`, its transported difference, the rows of `Q` and the transported difference of
  the density kernel `H m` on one coarse bond;
* `norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection`: the transported difference for
  a column `H_p diag(m) g` of the constrained minimiser of the pulled form is at most the sum of
  those of `H_m g` and of the two terms `A u`, `G̃ 𝒲 u` of the Ward correction (abstract matrices);
* `exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le`: at the print's objects,
  `G = T⁻¹`, `Q = Qb`, `H = constrainedMinimizer T⁻¹ Qb`, on a source in one cell:
  `C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β M₀ e^{-λ D(y, c)}`;
* `exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow`: the same at a source of `X_p`,
  `C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β A ℓ(y)^p e^{-λ D(y, c₀)}`, by the cell sum;
* `exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow`: the term `G̃ 𝒲 u` of the
  Ward correction on the solutions of `u = s + Θ u`, from the source `𝒲 u ∈ X_{p-1}`:
  `C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β ε_J A' ℓ(y)^{p-1} e^{-(μ/256) D(y, c₀)}`;
* `exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le`: the third entry of
  (3.133) for the columns `H_π m e_c` of the constrained minimiser of the pulled form at the print's
  objects, `(C₀(β) + C₁(β) ε_J) (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-(μ/256) D(y, a_c)}`
  (`mul_add_mul_add_mul_le_of_holder`: its constant);
  `pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_curved_witness`: its hypotheses on the
  background and its conclusion together at a curved background of depth `1`.
* `exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le`,
  `exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le`,
  `exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow_of_le`,
  `exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_le_of_le`: the four bounds with
  one constant for all `0 ≤ β ≤ β₀ < 1` (`C(β₀) ≥ 0`, resp. `C₀(β₀) + C₁(β₀) ε_J`), the print's
  `B₀(β₀)`; the four forms above are these at `β₀ = β`.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypotheses on the background are the plaquettes, in the
place of (3.35); the averages of the `1`-forms are a READING of `Q_j(U)` of (3.15); the constant
`C(β)` is finite for every `β < 1`, where the print has one constant `B₀(β₀)` for all `β ≤ β₀`
(stated in the `_of_le` forms).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40), p. 397, (3.43), p. 398, (3.111)–(3.133), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

open scoped Matrix.Norms.L2Operator in
/-- **The transported Hölder difference of the cut covariant differences of `G̃ f = (1 - H Q) G f`**
(one geometry; the Hölder form of `norm_euclideanField_one_sub_mul_mul_mulVec_le_of_cells`): on a
multiscale geometry separated at `ϱ > 1` with `2 (R + 1) L ≤ ϱ`, for a unitary field `U`, a cutoff
`ζ`, directions `ν`, `μ'`, a site `x`, a word `w` from `x` (`P_w` the transport along `w`) and an
observation site `y`, let `G f` have colour vectors at most `C_G M₀ ℓ(z)² e^{-δ_G D(r(z), c')}` and
`‖P_w (ζ D_μ' (G f)_ν)(x_w) - (ζ D_μ' (G f)_ν)(x)‖ ≤
C_h Z_s ℓ(y)^{1-β} |w|^β M₀ e^{-δ_h D(r(y), c')}`, let the rows `u` of `Q` read only the bonds
within graph distance `R m_u` of their corners with colour blocks at most `K_Q m_u`,
`m_u = L^{j(u)}`, and let the same difference for the density kernel
`H m` be at most `C_H Z_s ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_u^{-d} e^{-ρ_H D(y, a_u)} ‖g‖` for every `g`
living on one coarse bond `u` (`a_u` its anchor). Then for `8 θ ≤ σ`, `0 < σ ≤ ρ_H, δ_G, δ_h` and
the counting condition at `σ/2`, the difference for `G̃ f` is at most
`(C_h e^{(σ/4) d} + C_H A_Q C_G L² (2 d κ_{σ/2})) Z_s ℓ(y)^{1-β} |w|^β M₀ e^{-(σ/4) D(y, c')}`,
`A_Q = d (2 R + 1)^d K_Q L² e^{δ_G R_D}`, `R_D = (R + 1) L + d`. Proof:
`G̃ f = G f - (H m)(m⁻¹ Q G f)` (`mulVec_eq_mul_diagonal_mulVec_diagonal`), the rows of `Q` on `G f`
(`norm_toLp_rows_mulVec_le_of_decay`), the convolution
`norm_le_of_density_mulVec_diagonal_inv_of_decay` at the transported difference (an additive
read-out), and the decay of the first term read at `y` (`exp_neg_mul_layerDist_layerCorner_le`). -/
theorem norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {KQ : ℝ} (hKQ : 0 ≤ KQ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ))
    (H : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (ζ : (ι → ZMod n) → ℂ) (ν μ' : ι) (x : ι → ZMod n) (w : List (ι × Bool)) (y c' : ι → ZMod n)
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
    {CG Ch CH δG δh ρH Zs β M₀ σ : ℝ} (hCG : 0 ≤ CG) (hCh : 0 ≤ Ch) (hCH : 0 ≤ CH)
    (hZs : 0 ≤ Zs) (hM₀ : 0 ≤ M₀)
    (hGv : ∀ (z : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (z, ν')‖ ≤
        CG * M₀ * layerScale L k Ω z ^ 2 *
          Real.exp (-(δG * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c')))
    (hGh : ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          euclideanField (torusDiffMatrix U *ᵥ
            fun s ↦ (G *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ')) -
      ζ x • euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (G *ᵥ f) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      Ch * Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
        Real.exp (-(δh * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω y) c')))
    (hH : ∀ (u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
        (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
        (∀ r, g r ≠ 0 → r.1 = u) →
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
            euclideanField (torusDiffMatrix U *ᵥ
              fun q ↦ ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
                ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ')) -
        ζ x • euclideanField (torusDiffMatrix U *ᵥ
          fun q ↦ ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)
            ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        CH * Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρH * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (hσ : 0 < σ) (hσH : σ ≤ ρH) (hσG : σ ≤ δG) (hσh : σ ≤ δh)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 / 2 * (ϱ - 1)) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          euclideanField (torusDiffMatrix U *ᵥ
            fun s ↦ (((1 - H * Q.submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
            (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ')) -
      ζ x • euclideanField (torusDiffMatrix U *ᵥ
        fun s ↦ (((1 - H * Q.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f)
          ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
      (Ch * Real.exp (σ / 4 * Fintype.card ι) +
        CH * (Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
          Real.exp (δG * (((R : ℝ) + 1) * L + Fintype.card ι))) * CG * (L : ℝ) ^ 2 *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (σ / 2))) *
        Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
        Real.exp (-(σ / 4 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c')) := by
  have hL : 0 < L := hgeom.one_le
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL y
  have hδG : 0 ≤ δG := hσ.le.trans hσG
  have hm : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 :=
    fun c ↦ (pow_pos (by exact_mod_cast hL) _).ne'
  have hrow : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      √(∑ i, ‖(Q *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (u, i)‖ ^ 2) ≤
        Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
          Real.exp (δG * (((R : ℝ) + 1) * L + Fintype.card ι)) * (CG * M₀) *
          ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ (Fintype.card ι + 3) *
          Real.exp (-(δG * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) c')) :=
    fun u ↦ by
      have h := norm_toLp_rows_mulVec_le_of_decay hgeom hsep hR Q hKQ hB1 hB2b
        (mul_nonneg hCG hM₀) hδG c' (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
        (fun b ↦ hGv b.1 b.2) u
      rw [EuclideanSpace.norm_eq] at h
      exact h
  have hsplit : ((1 - H * Q.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) * G) *ᵥ f =
      G *ᵥ f - (H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ
          (Q *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mulVec, ← mulVec_mulVec f (H * _) G,
      ← mulVec_mulVec _ H, submatrix_id_bondOn_univ_mulVec,
      mulVec_eq_mul_diagonal_mulVec_diagonal H hm]
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  have hP : 0 ≤ Fintype.card ι * (2 * R + 1) ^ Fintype.card ι * KQ * (L : ℝ) ^ 2 *
      Real.exp (δG * (((R : ℝ) + 1) * L + Fintype.card ι)) * (CG * M₀) := by positivity
  have hw0 : 0 ≤ Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
      (layerScale L k Ω y ^ 2)⁻¹ :=
    mul_nonneg (mul_nonneg (mul_nonneg hZs (Real.rpow_nonneg hℓ.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (inv_nonneg.2 (pow_nonneg hℓ.le 2))
  have h0 : 0 ≤ Ch * Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCh hZs) (Real.rpow_nonneg hℓ.le _))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hM₀
  have hconv := exp_neg_mul_layerDist_layerCorner_le hgeom (lam := σ / 4) (lam' := δh)
    (by linarith only [hσ]) (by linarith only [hσ, hσh]) y c'
  rw [hsplit]
  generalize H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
    (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at hH ⊢
  generalize G *ᵥ f = Gf at hGh hrow ⊢
  let V : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod n) → EuclideanSpace ℂ κ) :=
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ι → ZMod n ↦ (z, μ')) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
        LinearMap.funLeft ℂ ℂ (fun q : (ι → ZMod n) × κ ↦
          (⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ))
  have hsubV : ∀ v₁ v₂ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
            V (v₁ - v₂) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          ζ x • V (v₁ - v₂) x =
        (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
            V v₁ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • V v₁ x) -
        (((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
            V v₂ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • V v₂ x) := by
    intro v₁ v₂
    simp only [map_sub, Pi.sub_apply, smul_sub]
    abel
  have h1 := hGh.trans (mul_le_mul_of_nonneg_left hconv h0)
  have h2 := norm_le_of_density_mulVec_diagonal_inv_of_decay hgeom hϱ hsep
    (fun g ↦ ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
          V (Hm *ᵥ g) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • V (Hm *ᵥ g) x)
    (fun g₁ g₂ ↦ by
      simp only [mulVec_add, map_add, Pi.add_apply, smul_add]
      abel)
    _ hrs hrc hfib hCH hP hw0 hσ hσH hσG hθ hcond y c'
    (fun u g hg ↦ (hH u g hg).trans_eq (by ring)) (Q *ᵥ fun b ↦ Gf ⟨b, Or.inl (mem_univ _)⟩)
    hrow
  have hF := congrArg Norm.norm (hsubV Gf (Hm *ᵥ
    (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ)) *ᵥ
      (Q *ᵥ fun b ↦ Gf ⟨b, Or.inl (mem_univ _)⟩))))
  refine hF.trans_le ((norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  rw [mul_assoc _ (Zs * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
      (layerScale L k Ω y ^ 2)⁻¹) (layerScale L k Ω y ^ 2),
    inv_mul_cancel_right₀ (pow_ne_zero 2 hℓ.ne')]
  ring

/-- **The transported Hölder difference of the cut covariant differences of a column of the
constrained minimiser of the pulled form, from the density kernel and the Ward correction** (the
Hölder form of `norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection`; the transported
difference of the print's `H` of T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420, reduced to its
two terms, on the whole torus): with the objects and the hypotheses of
`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`, `H_p = H + (P - K Δ P) N (Δ P)ᴴ H`, a
matrix `Dg` on the site fields (in the application the covariant differences), a linear map `P_w` of
the colour space (the transport along a word), a cutoff `ζ` and sites `x'`, `x`, if the difference
`‖P_w (ζ(x') (Dg (H_m g)(·, ν))(x', μ')) - ζ(x) (Dg (H_m g)(·, ν))(x, μ')‖ ≤ B₀` and every solution
`u` of `u = s + Θ u` with the source `s = 𝒲ᴴ H_m g` has the sum of the same differences for `A u`
and `G̃ 𝒲 u` at most `B₁`, then the same difference for `H_p diag(m) g` is at most `B₀ + B₁`.
Proof: `exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`, the linearity of the
components, of `Dg`, of `P_w` and of the multiplication by `ζ`, and the triangle inequality. -/
theorem norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection {n : ℕ} [NeZero n]
    {C : Type*} [Fintype C] [DecidableEq C]
    (Rl Gon N₁ : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs T : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Qb : Matrix C (((ι → ZMod n) × ι) × κ) ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (Hm : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) C ℂ) (m : C → ℝ)
    (Hp : Matrix (((ι → ZMod n) × ι) × κ) C ℂ)
    (Dg : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (hR : Rlᴴ = Rl) (hRR : Rl * Rl = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (hGt : Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
        (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)
    (hHm : Hm.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) id =
      constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ)))
    (hN : (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
      (Hs * P))) * N₁ = Rl)
    (hHp : Hp = constrainedMinimizer T⁻¹ Qb + (P - (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ *
      (Hs * P)) * N₁ * (Hs * P)ᴴ * constrainedMinimizer T⁻¹ Qb)
    (g : C → ℂ) (Pw : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (ζ : (ι → ZMod n) → ℂ)
    (x' x : ι → ZMod n) (ν μ' : ι) (B₀ B₁ : ℝ)
    (hH₀ : ‖Pw (ζ x' • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
        (Hm *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x', μ')) -
      ζ x • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
        (Hm *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤ B₀)
    (hW : ∀ u : (ι → ZMod n) × κ → ℂ,
      u = (fun w : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun b' ↦
            (Hm *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) +
        (fun w : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
            fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
            fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      ‖Pw (ζ x' • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x', μ')) -
        ζ x • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ +
      ‖Pw (ζ x' • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
            (x', μ')) -
        ζ x • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
            (x, μ')‖ ≤ B₁) :
    ‖Pw (ζ x' • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
        ((Hp * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g) ((s.1, ν), s.2)) (x', μ')) -
      ζ x • euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
        ((Hp * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g) ((s.1, ν), s.2)) (x, μ')‖ ≤
      B₀ + B₁ := by
  obtain ⟨u, hu, hc⟩ := exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection Rl Gon N₁ G' Hs
    T D Ds P Qb Gt Hm m hR hRR hG hH hDs hGon hP hGt hHm hN g
  have hsplit : (Hp * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g =
      Hm.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) id *ᵥ g +
        ((D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) -
          fun l' : ((ι → ZMod n) × ι) × κ ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩) := by
    rw [hHp, Matrix.add_mul, add_mulVec, hc, ← hHm]
  have hcomp : (fun s : (ι → ZMod n) × κ ↦
      ((Hp * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g) ((s.1, ν), s.2)) =
      (fun s : (ι → ZMod n) × κ ↦ (Hm *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) +
        ((fun s : (ι → ZMod n) × κ ↦
          (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) -
          fun s : (ι → ZMod n) × κ ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) :=
    funext fun s ↦ congrFun hsplit ((s.1, ν), s.2)
  have e : ∀ a₁ a₂ a₃ b₁ b₂ b₃ : EuclideanSpace ℂ κ,
      a₁ + (a₂ - a₃) - (b₁ + (b₂ - b₃)) = (a₁ - b₁) + ((a₂ - b₂) - (a₃ - b₃)) :=
    fun _ _ _ _ _ _ ↦ by abel
  rw [hcomp, mulVec_add, mulVec_sub]
  simp only [euclideanField_add, euclideanField_sub, smul_add, smul_sub, map_add, map_sub]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add hH₀ ((norm_sub_le _ _).trans (hW u hu)))

/-- **The constant of the transported Hölder difference of a column of the constrained minimiser of
the pulled form**: with `0 ≤ ε_J ≤ ε_J*`, `e₁ ≤ e₂`, `ℓ_m = I` and nonnegative `C₀`, `Z`, `a`, `b`,
`I`, `M`, `e₂`, `C_B`, `C_B'`,
`C₀ Z a b I M e₁ + (C₄ Z a b ((C_B ε_J M + C_B' ε_J M) ℓ_m e₂) + C₅ Z a b (ε_J (C_B ε_J M) ℓ_m e₂))
≤ (C₀ + (|C₄| (C_B + C_B') + |C₅| ε_J* C_B) ε_J) Z a b I M e₂` (the density kernel, and the two
terms of the Ward correction on the solution with the source `C_B ε_J M ℓ⁻¹` and its covariant
differences `C_B' ε_J M ℓ⁻²`). -/
theorem mul_add_mul_add_mul_le_of_holder {C₀ C₄ C₅ Zs a b I M e₁ e₂ ℓm CB CB' εJ εJs : ℝ}
    (hC₀ : 0 ≤ C₀) (hZs : 0 ≤ Zs) (ha : 0 ≤ a) (hb : 0 ≤ b) (hI : 0 ≤ I) (hM : 0 ≤ M)
    (he : e₁ ≤ e₂) (he₂ : 0 ≤ e₂) (hCB : 0 ≤ CB) (hCB' : 0 ≤ CB') (hεJ : 0 ≤ εJ)
    (hεJs : εJ ≤ εJs) (hℓm : ℓm = I) :
    C₀ * Zs * a * b * I * M * e₁ +
      (C₄ * Zs * a * b * ((CB * εJ * M + CB' * εJ * M) * ℓm * e₂) +
        C₅ * Zs * a * b * (εJ * (CB * εJ * M) * ℓm * e₂)) ≤
      (C₀ + (|C₄| * (CB + CB') + |C₅| * εJs * CB) * εJ) * Zs * a * b * I * M * e₂ := by
  rw [hℓm]
  have h1 : C₀ * Zs * a * b * I * M * e₁ ≤ C₀ * Zs * a * b * I * M * e₂ :=
    mul_le_mul_of_nonneg_left he (by positivity)
  have hY : 0 ≤ Zs * a * b * ((CB * εJ * M + CB' * εJ * M) * I * e₂) := by positivity
  have h2 : C₄ * (Zs * a * b * ((CB * εJ * M + CB' * εJ * M) * I * e₂)) ≤
      |C₄| * (Zs * a * b * ((CB * εJ * M + CB' * εJ * M) * I * e₂)) :=
    mul_le_mul_of_nonneg_right (le_abs_self _) hY
  have hY' : 0 ≤ Zs * a * b * (εJ * (CB * εJ * M) * I * e₂) := by positivity
  have hY'' : Zs * a * b * (εJ * (CB * εJ * M) * I * e₂) ≤
      Zs * a * b * (εJs * (CB * εJ * M) * I * e₂) := by
    gcongr
  have h3 : C₅ * (Zs * a * b * (εJ * (CB * εJ * M) * I * e₂)) ≤
      |C₅| * (Zs * a * b * (εJs * (CB * εJ * M) * I * e₂)) :=
    mul_le_mul (le_abs_self _) hY'' hY' (abs_nonneg _)
  calc _ = C₀ * Zs * a * b * I * M * e₁ +
        (C₄ * (Zs * a * b * ((CB * εJ * M + CB' * εJ * M) * I * e₂)) +
          C₅ * (Zs * a * b * (εJ * (CB * εJ * M) * I * e₂))) := by ring
    _ ≤ C₀ * Zs * a * b * I * M * e₂ +
        (|C₄| * (Zs * a * b * ((CB * εJ * M + CB' * εJ * M) * I * e₂)) +
          |C₅| * (Zs * a * b * (εJs * (CB * εJ * M) * I * e₂))) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = _ := by ring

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
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le` (its readings of
the print), with one constant for all exponents up to `β₀` as the print.

**The transported Hölder bound of the cut covariant differences of `G̃ f`, `G̃ = (1 - H Qb) T⁻¹`, on
a source in one cell, at the print's averages and small plaquettes, with one constant `B₀(β₀)` for
all `0 ≤ β ≤ β₀ < 1`** (the form of `exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le`
with the one constant of T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398): for `L ≥ 3`, `a > 0` and
an observation radius `R` there are constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate `λ > 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the background,
`β₀` and `β`, such that under the hypotheses of that theorem its bound holds for every
`0 ≤ β ≤ β₀ < 1` with `C(β₀)`. Proof: the proof of that theorem with
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le` and
`exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le` at `(β₀, β)`. -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
                  ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := by
  have hcbM : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γΦM, εΦM, ϱΦM, hγΦM, hεΦM, hΦM⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcbM
      (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
        (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hCΦM : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQM, hKQM, HQM⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hRM : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  refine (exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_of_le b τ htr hb
    (by omega) ha hΦM hγΦM hεΦM hCΦM R (2 * (Fintype.card ι + 1) * L) hRM hKQM).elim
    fun Cf₁ h ↦ h.elim fun δ₁ h ↦ h.elim fun εs₁' h ↦ h.elim fun ϱs₁' h ↦ h.elim fun q₁ h ↦
      h.elim fun νs₁' H1 ↦ ?_
  refine (exists_laplacian_inv_hessianCurlDefect_le b τ htr hb (by omega) ha hΦM hγΦM hεΦM hCΦM
    (2 * (Fintype.card ι + 1) * L) hRM hKQM).elim fun C₂ h ↦ h.elim fun _ h ↦ h.elim fun δ₂ h2 ↦ ?_
  refine h2.2.2.2.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun q₂ h ↦ h.elim fun νs₂ H2 ↦ ?_
  have hqm : 0 < min q₁ q₂ := lt_min H1.2.2.1 H2.2.1
  refine (HQM (min q₁ q₂) hqm).elim fun αM h ↦ h.elim fun ϱqM h ↦ h.elim fun νqM HQM' ↦ ?_
  obtain ⟨ϱs₁, εs₁, νs₁, hεs₁, gϱ₁, gϱq₁, hεs₁c, hαM₁, mν₁, mνq₁⟩ : ∃ ϱs₁ εs₁ : ℝ, ∃ νs₁ : ℕ,
      0 < εs₁ ∧ ϱs₁' ≤ ϱs₁ ∧ ϱqM ≤ ϱs₁ ∧ εs₁ ≤ εs₁' ∧ εs₁ ≤ αM ∧ νs₁' ≤ νs₁ ∧ νqM ≤ νs₁ :=
    ⟨max ϱs₁' ϱqM, min εs₁' αM, νs₁' + νqM, lt_min H1.2.1 HQM'.1, le_max_left _ _,
      le_max_right _ _, min_le_left _ _, min_le_right _ _, Nat.le_add_right _ _,
      Nat.le_add_left _ _⟩
  refine (exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le b τ htr hb
    (ι := ι) (κ := κ) hL ha R).elim fun Cf₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun εs₃ h ↦
      h.elim fun ϱs₃ h ↦ h.elim fun νs₃ H3 ↦ ?_
  refine (exists_towerLevelLineSum_rows_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    one_pos).elim fun KQ h ↦ h.elim fun _ h7 ↦ ?_
  refine (h7.2.2 1 one_pos).elim fun α₇ h ↦ h.elim fun ϱ₇ h ↦ h.elim fun ν₇ H7 ↦ ?_
  have hδ₁ := H1.1
  have hC₂ := h2.1
  have hδ₂ := h2.2.2.1
  have hlam₃ := H3.1
  have hKQ := h7.1
  have hσ : 0 < min (min lam₃ δ₂) δ₁ := lt_min (lt_min hlam₃ hδ₂) hδ₁
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hlg : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hXd : 0 ≤ 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hlg) hσ.le
  have hX1 : 0 ≤ 8 * Real.log L / min (min lam₃ δ₂) δ₁ :=
    div_nonneg (mul_nonneg (by norm_num) hlg) hσ.le
  have hAQ : 0 ≤ Fintype.card ι * (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) ^
      Fintype.card ι * KQ * (L : ℝ) ^ 2 *
      Real.exp (δ₂ * (((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L + Fintype.card ι)) := by
    positivity
  have hK : 0 ≤ 2 * (Fintype.card ι : ℝ) *
      layerSumConst (Fintype.card ι) L (min (min lam₃ δ₂) δ₁ / 2) :=
    mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (layerSumConst_nonneg _ _ _)
  refine ⟨fun β ↦ Cf₁ β * Real.exp (min (min lam₃ δ₂) δ₁ / 4 * Fintype.card ι) +
      Cf₃ β * (Fintype.card ι * (2 * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) ^
        Fintype.card ι * KQ * (L : ℝ) ^ 2 *
        Real.exp (δ₂ * (((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L +
          Fintype.card ι))) * C₂ * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min (min lam₃ δ₂) δ₁ / 2)),
    min (min lam₃ δ₂) δ₁ / 4, min (min εs₁ εs₂) (min εs₃ α₇),
    max (max (max ϱs₁ ϱs₂) (max ϱs₃ ϱ₇))
      (max (2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L)
        (2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ +
          8 * Real.log L / min (min lam₃ δ₂) δ₁)),
    max (max νs₁ νs₂) (max νs₃ ν₇), div_pos hσ (by norm_num),
    lt_min (lt_min hεs₁ H2.1) (lt_min H3.2.1 H7.1), fun β hβ0 hβ1 ↦
      add_nonneg (mul_nonneg (H1.2.2.2.1 β hβ0 hβ1) (Real.exp_pos _).le)
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (H3.2.2.1 β hβ0 hβ1) hAQ) hC₂)
          (sq_nonneg _)) hK),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb ↦ ?_⟩
  intro T c hc f hf M₀ hM β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hϱ₁ : ϱs₁ ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱs₂ ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱ₃ : ϱs₃ ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱ₇ : ϱ₇ ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_left _ _).trans hϱ)
  have hϱR : 2 * ((((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) + 1) * L ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱr : 2 + 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ +
      8 * Real.log L / min (min lam₃ δ₂) δ₁ ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hN₁ : νs₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN₂ : νs₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hN₃ : νs₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₇ : ν₇ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hε₁ : ε ≤ εs₁ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε ≤ εs₂ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₃ : ε ≤ εs₃ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₇ : ε ≤ α₇ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ1 : 1 < ϱ := by linarith only [hϱr, hXd, hX1]
  have hpos1 : (0 : ℝ) < ϱ - 1 := by linarith only [hϱ1]
  have h8a : 8 * Real.log L / min (min lam₃ δ₂) δ₁ ≤ ϱ - 1 := by linarith only [hϱr, hXd]
  have h8d : 8 * (Fintype.card ι : ℝ) * Real.log L / min (min lam₃ δ₂) δ₁ ≤ ϱ - 1 := by
    linarith only [hϱr, hX1]
  have hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min (min lam₃ δ₂) δ₁ := by
    rw [← mul_div_assoc, div_le_iff₀ hpos1]
    exact (div_le_iff₀' hσ).1 h8a
  have hcond : 2 * Fintype.card ι * Real.log L ≤ min (min lam₃ δ₂) δ₁ / 2 / 2 * (ϱ - 1) := by
    have h := (div_le_iff₀' hσ).1 h8d
    calc 2 * (Fintype.card ι : ℝ) * Real.log L = 8 * Fintype.card ι * Real.log L / 4 := by ring
      _ ≤ min (min lam₃ δ₂) δ₁ * (ϱ - 1) / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = min (min lam₃ δ₂) δ₁ / 2 / 2 * (ϱ - 1) := by ring
  have hW7 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α₇ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hε₇ (sq_nonneg _))
  have Hc := H7.2 N K k Ω hgeom hkK hN₇ ϱ hϱ₇ hsep univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) W hW7 Qb hQb
  have hRows := HQM'.2 N K k Ω hgeom hkK (mνq₁.trans hN₁) ϱ (gϱq₁.trans hϱ₁) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    W (fun pl ↦ (hW pl).trans (div_le_div_of_nonneg_right (hε₁.trans hαM₁) (sq_nonneg _))) Qb hQb
  have HT1 := (H1.2.2.2.2 N K k Ω hgeom hkK (mν₁.trans hN₁) ϱ (gϱ₁.trans hϱ₁) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hε₁.trans hεs₁c) hW (min q₁ q₂)
    ((abs_of_pos hqm).trans_le (min_le_left _ _)) Qb hRows).2 c hc f hf M₀
    hM β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have HT2 := (H2.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep univ.toList (nodup_toList _)
      (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε₂ hW (min q₁ q₂)
    ((abs_of_pos hqm).trans_le (min_le_right _ _)) Qb hRows).2 c hc f hf M₀ hM
  have HT3 := H3.2.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  exact norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells hgeom hϱ1 hsep hϱR
    (fun l ↦ 𝒜 (W l)) T⁻¹ Qb hKQ Hc.1 Hc.2.2.1
    (constrainedMinimizer T⁻¹ (Qb.submatrix id Subtype.val)) ζ ν μ' x w y c f (β := β) hC₂
    (H1.2.2.2.1 β₀ hβ₀0 hβ₀1) (H3.2.2.1 β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ) hM₀
    (fun z ν' ↦ (HT2 z ν').1) HT1
    (fun u g hg ↦ HT3 u g hg β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w) hσ
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (min_le_right _ _) hθ hcond

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le` (all links
of the torus in the place of a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389,
p. 417; the plaquette bound in the place of (3.35); the carrier's reading of the averages (3.15);
`L ≥ 3`; the constant `C(β)`, where the print has one `B₀(β₀)` for `β ≤ β₀`; the cutoff on the
sites with the Hölder constant at the scale `ℓ(y)`), on a source in one cell.

**The transported Hölder bound of the cut covariant differences of `G̃ f`, `G̃ = (1 - H Qb) T⁻¹`, at
the print's averages and small plaquettes, on a source in one cell** (the Hölder form of the
covariant differences of `G̃ f` of `exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le`,
one cell): for `L ≥ 3`, `a > 0` and an observation radius `R` there are constants `C(β) ≥ 0`
(`0 ≤ β < 1`), a rate `λ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the depth, the
geometry, the separation and the background, such that under the hypotheses of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le`, with
`H = constrainedMinimizer T⁻¹ Qb`, for every datum `f` supported in the cell of a corner `c` with
`‖f‖ ≤ M₀`, every `0 ≤ β < 1`, observation site `y`, cutoff `ζ`, directions `ν`, `μ'`, site `x` and
word `w` from `x`: `‖P_w (ζ D_μ' (G̃ f)_ν)(x_w) - (ζ D_μ' (G̃ f)_ν)(x)‖ ≤
C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β M₀ e^{-λ D(y, c)}`. Proof:
`norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells` at `G = T⁻¹`, `Q = Qb`, with the
transported difference of `T⁻¹ f` by
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le` (rate `δ₁`), its value by
`exists_laplacian_inv_hessianCurlDefect_le` (rate `δ₂`), the rows of `Qb` by
`exists_towerLevelLineSum_rows_of_plaquette` (ball `2 (d + 1) L m_u`, blocks `K_Q m_u`) and the
density kernel `H m` by `exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le`
(rate `λ₃`); `σ = min (min λ₃ δ₂) δ₁`, `λ = σ / 4`; the separation threshold also covers
`2 (2 (d + 1) L + 1) L` and `2 + 8 d log L / σ + 8 log L / σ` (`8 θ ≤ σ`, the counting condition at
`σ / 2`). -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (R : ℕ) :
    ∃ Cf : ℝ → ℝ, ∃ lam εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      ∀ (c : ι → ZMod (towerSize L N K)), layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M₀ : ℝ,
      (∀ p, ‖euclideanField (fun y ↦ f ⟨y, Or.inl (mem_univ _)⟩) p‖ ≤ M₀) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
                  ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ f)
              ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * M₀ *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := by
  obtain ⟨Cf, lam, εs, ϱs, νs, h1, h2, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha R
  refine ⟨Cf, lam, εs, ϱs, νs, h1, h2, h3, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb
    hQb ↦ ?_⟩
  intro T c hc f hf M₀ hM β hβ0 hβ1
  exact H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb c hc f hf M₀ hM β β hβ0 le_rfl hβ1

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow` (its readings of
the print), with one constant for all exponents up to `β₀` as the print.

**The transported Hölder bound of the cut covariant differences of `G̃ s`, `G̃ = (1 - H Qb) T⁻¹`,
at a source `s` of `X_p`, at the print's averages and small plaquettes, with one constant `B₀(β₀)`
for all `0 ≤ β ≤ β₀ < 1`** (the form of
`exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow` with the one constant of
T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398): for `L ≥ 3`, `a > 0`, an observation radius `R`
and an integer `p` there are constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate `λ₀ > 0`, `ε_* > 0`, `ϱ_*`
and `ν_*`, bound before `N`, `K`, `k`, `Ω`, `ϱ`, `W`, `ε`, `β₀` and `β`, such that under the
hypotheses of that theorem its bound holds for every `0 ≤ β ≤ β₀ < 1` with `C(β₀)`. Proof: the
proof of that theorem with `exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le` at
`(β₀, β)` for each cell. -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r q ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨q.1.1, q.1.2⟩, q.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ s)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ s)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlg0 : 0 ≤ Real.log L := Real.log_nonneg hL1
  refine (exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le b τ htr hb (ι := ι)
    (κ := κ) hL ha R).elim fun Cf₁ h ↦ h.elim fun δ₀ h ↦ h.elim fun εs h ↦ h.elim fun ϱs h ↦
      h.elim fun νs H ↦ ?_
  have hδ₀ := H.1
  have ha₁ : 0 ≤ 2 * (p.natAbs : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hlg0) hδ₀.le
  have ha₂ : 0 ≤ 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd) hlg0) hδ₀.le
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = Fintype.card ι * (Cf₁ β *
      (L : ℝ) ^ p.natAbs * Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ₀ / 4)) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, δ₀ / 4, εs,
    max ϱs (2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀), νs, div_pos hδ₀ (by norm_num), H.2.1,
    fun β hβ0 hβ1 ↦ ?_, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb ↦ ?_⟩
  · rw [hCf]
    exact mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (H.2.2.1 β hβ0 hβ1)
      (pow_nonneg hL0 _)) (Real.exp_pos _).le) (layerSumConst_nonneg _ _ _))
  intro T lam hlam0 hlam c₀ s A' hs β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hϱs : ϱs ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : 2 + 2 * (p.natAbs : ℝ) * Real.log L / δ₀ +
      16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ := (le_max_right _ _).trans hϱ
  have hϱ1 : 1 < ϱ := by linarith only [hϱ2, ha₁, ha₂]
  have HT := H.2.2.2 N K k Ω hgeom hkK hN ϱ hϱs hsep W ε hε0 hε hW Qb hQb
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  have hA' : 0 ≤ A' := by
    have h0 := (norm_nonneg _).trans (hs 0 (Classical.arbitrary ι))
    have h1 : 0 < layerScale L k Ω 0 ^ p := zpow_pos (layerScale_pos hgeom.one_le 0) p
    exact (mul_nonneg_iff_of_pos_right h1).1
      ((mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0)
  let V : ((((ι → ZMod (towerSize L N K)) × ι) × κ) → ℂ) →ₗ[ℂ]
      ((ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ) :=
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ι → ZMod (towerSize L N K) ↦ (z, μ')) ∘ₗ
      euclideanFieldLinearMap ((ι → ZMod (towerSize L N K)) × ι) κ ∘ₗ
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).mulVecLin ∘ₗ
          LinearMap.funLeft ℂ ℂ (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
            (⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩ :
              BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ)) ∘ₗ
            ((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹).mulVecLin ∘ₗ
              LinearMap.funLeft ℂ ℂ
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ →
                  ((ι → ZMod (towerSize L N K)) × ι) × κ)
  have hK : 0 ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β :=
    mul_nonneg (mul_nonneg (mul_nonneg (H.2.2.1 β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ))
      (Real.rpow_nonneg hℓ.le _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hcell : ∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
      (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (m₀ : ℝ),
      (∀ q, f q ≠ 0 → layerCorner L k Ω q.1.1 = c) → (∀ q, ‖euclideanField f q‖ ≤ m₀) →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              V f (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
          ζ x • V f x‖ ≤
          Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) *
            m₀ := by
    intro c hc f m₀ hf hm
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm (0, Classical.arbitrary ι))
    have Hc := HT c hc (fun b ↦ f b.1) (fun i hi ↦ hf i.1 hi) m₀ (fun q ↦ hm q) β₀ β hβ0
      hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w
    have hconv : Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) ≤
        Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (infLayerDist_cellSites_le hc y)
        hδ₀.le))
    calc _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
          Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c)) := Hc
      _ ≤ Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β * m₀ *
          Real.exp (-(δ₀ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) y)) :=
        mul_le_mul_of_nonneg_left hconv (mul_nonneg hK hm0)
      _ = _ := by ring
  have hsum : 2 * (Fintype.card ι : ℝ) * Real.log L ≤ δ₀ / 4 / 2 * (ϱ - 1) := by
    have h1 : 16 * (Fintype.card ι : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by
      linarith only [hϱ2, ha₁]
    have e : δ₀ / 4 / 2 * (16 * (Fintype.card ι : ℝ) * Real.log L / δ₀) =
        2 * (Fintype.card ι : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact mul_le_mul_of_nonneg_left h1 (by linarith only [hδ₀])
  have hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ₀ - lam - δ₀ / 4) * (ϱ - 1) := by
    have h1 : 2 * (p.natAbs : ℝ) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith only [hϱ2, ha₂]
    have e : δ₀ / 2 * (2 * (p.natAbs : ℝ) * Real.log L / δ₀) =
        (p.natAbs : ℝ) * Real.log L * (δ₀ / δ₀) := by ring
    rw [div_self hδ₀.ne', mul_one] at e
    rw [← e]
    exact (mul_le_mul_of_nonneg_left h1 (by linarith only [hδ₀])).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hlam]) (by linarith only [hϱ1]))
  have key := norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow hgeom hsep hϱ1 V
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
      (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ζ x
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) y hK hcell p hlam0
    (b := δ₀ / 4) (div_pos hδ₀ (by norm_num)) hrate hsum c₀
    (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) hA' hs
  refine key.trans ?_
  have hex : Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) ≤
      Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hlam]) hd)
  have hY : 0 ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
      (w.length : ℝ) ^ β * (L : ℝ) ^ p.natAbs *
      layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) :=
    mul_nonneg hd (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK
      (pow_nonneg hL0 _)) (layerSumConst_nonneg _ _ _)) hA') (zpow_nonneg hℓ.le p))
      (Real.exp_pos _).le)
  rw [hCf β₀]
  calc _ = (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * lam + δ₀ / 4) * Fintype.card ι) := by ring
    _ ≤ (Fintype.card ι : ℝ) * (Cf₁ β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) *
        (w.length : ℝ) ^ β * (L : ℝ) ^ p.natAbs *
        layerSumConst (Fintype.card ι) L (δ₀ / 4) * A' * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) *
        Real.exp ((2 * (δ₀ / 4) + δ₀ / 4) * Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hex hY
    _ = _ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le` (all links of the
torus in the place of a domain with Dirichlet conditions, T. Bałaban, CMP 99 (1985), 389, p. 417;
the plaquette bound in the place of (3.35); the carrier's reading of the averages (3.15); `L ≥ 3`;
the constant `C(β)`, where the print has one `B₀(β₀)` for `β ≤ β₀`). The print states its Hölder
bounds on a source on one cube; here the source is a `1`-form spread over all links with the weight
of `X_p`, and the cells are summed as in the cell summation of T. Bałaban, CMP 96 (1984), Lemma 2.1.

**The transported Hölder bound of the cut covariant differences of `G̃ s`, `G̃ = (1 - H Qb) T⁻¹`,
at a source `s` of `X_p`, at the print's averages and small plaquettes** (the Hölder form of
`exists_norm_grad_constrainedGreen_mulVec_hessianCurlDefect_le_zpow`): for `L ≥ 3`, `a > 0`, an
observation radius `R` and an integer `p` there are constants `C(β) ≥ 0` (`0 ≤ β < 1`), a rate
`λ₀ > 0`, `ε_* > 0`, `ϱ_*` and `ν_*`, bound after `b`, `τ`, `L`, `a`, `R`, `p` and before `N`, `K`,
`k`, `Ω`, `ϱ`, `W`, `ε`, such that under the hypotheses of
`exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le`, with
`H = constrainedMinimizer T⁻¹ Qb`, for every rate `0 ≤ λ ≤ λ₀`, corner `c₀`, source `s` with
`‖s(z, ν)‖ ≤ A ℓ(z)^p e^{-λ D(z, c₀)}`, `0 ≤ β < 1`, observation site `y`, cutoff `ζ`, directions
`ν`, `μ'`, site `x` and word `w` from `x`: `‖P_w (ζ D_μ' (G̃ s)_ν)(x_w) - (ζ D_μ' (G̃ s)_ν)(x)‖ ≤
C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β A ℓ(y)^p e^{-λ D(y, c₀)}`. Proof: the one-cell bound of
`exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le` (rate `δ₀`), its decay read from the
sites of the cell (`infLayerDist_cellSites_le`), and the cell sum
`norm_apply_smul_sub_le_of_forall_cell_oneForm_zpow` at `b = δ₀ / 4`; `λ₀ = δ₀ / 4`; the separation
threshold `2 + 2 |p| log L / δ₀ + 16 d log L / δ₀` covers the two rate conditions of the cell sum
(as `exists_norm_pathHolonomy_smul_covariantDiff_inv_hessianCurlDefect_le_zpow`). -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (R : ℕ) (p : ℤ) :
    ∃ Cf : ℝ → ℝ, ∃ lam₀ εs ϱs : ℝ, ∃ νs : ℕ, 0 < lam₀ ∧ 0 < εs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N →
    ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
    ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r q ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨q.1.1, q.1.2⟩, q.2) :
              ℝ) : ℂ))) →
      let T := multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
          Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (s : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ) (A' : ℝ),
        (∀ (z : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (fun q ↦ s ⟨q, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
            A' * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
              z c₀))) →
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun q ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                  Qb.submatrix id (Subtype.val :
                    BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ s)
                  ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩)
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun q ↦ (((1 - constrainedMinimizer T⁻¹ (Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id (Subtype.val :
                BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) * T⁻¹) *ᵥ s)
              ⟨((q.1, ν), q.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
        Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (A' * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω
            y c₀))) := by
  obtain ⟨Cf, lam₀, εs, ϱs, νs, h1, h2, h3, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha R p
  refine ⟨Cf, lam₀, εs, ϱs, νs, h1, h2, h3, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb
    hQb ↦ ?_⟩
  intro T lam hlam0 hlam c₀ s A' hs β hβ0 hβ1
  exact H N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hε hW Qb hQb lam hlam0 hlam c₀ s A' hs β β hβ0
    le_rfl hβ1

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow` (its
readings of the print), with one constant for all exponents up to `β₀` as the print.

**The transported Hölder bound of the cut covariant differences of the term `G̃ 𝒲 u` of the Ward
correction on the solutions of `u = s + Θ u` at the print's objects, with one constant `B₀(β₀)` for
all `0 ≤ β ≤ β₀ < 1`** (the form of
`exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow` with the one constant of
T. Bałaban, CMP 99 (1985), 389, (3.43), p. 398, in the third entry of (3.133), p. 422, for the term
`G̃ 𝒲 u` of the columns): for `L ≥ 3`, `a > 0`, an observation radius `R` and every integer `p`
with `|p - 1| ≤ 3` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are a function
`C(β) ≥ 0` (`0 ≤ β < 1`), `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, bound before the volume, the
depth, the geometry, the separation, the background, `β₀` and `β`, such that under the hypotheses of
that theorem, for every `0 ≤ β ≤ β₀ < 1`, its bound holds with `C(β₀)`. Proof: the proof of that
theorem with `exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le` at `(β₀, β)`;
`C(β) = 2 C_W C(β, G̃) ≥ 0`. -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow_of_le
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ Cf : ℝ → ℝ, ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ Cf β) ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
        ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
          0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
          (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
          (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
            layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
        ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β₀ * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (εJ * A' * layerScale L k Ω y ^ (p - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  intro p hp
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  refine (exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow b τ htr hb (ι := ι) (κ := κ)
    hL ha proj hproj p hp).elim fun μ₁ h₁ ↦ ?_
  obtain ⟨Cw, lamw, ϱw, εw, νw, hCw, hlamw, hεw, Hw⟩ :=
    exists_norm_gaugeDefect_zpow_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL2 ha proj hproj
      p
  refine (exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le b τ htr hb (ι := ι)
    (κ := κ) hL ha R (p - 1)).elim fun Cg h ↦ h.elim fun lamg h ↦ h.elim fun εg h ↦
      h.elim fun ϱg h ↦ h.elim fun νg Hg ↦ ?_
  refine ⟨min μ₁ (256 * min lamw lamg), lt_min h₁.1 (mul_pos (by norm_num) (lt_min hlamw Hg.1)),
    fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₁.2 μ hμ (hμ₀.trans (min_le_left _ _))).elim
    fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  have hr : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hrl : μ / 8 / 32 ≤ min lamw lamg := by
    linarith only [hμ₀.trans (min_le_right _ _)]
  obtain ⟨Cf, hCf⟩ : ∃ Cf : ℝ → ℝ, ∀ β, Cf β = Cg β * (Cw * 2) := ⟨_, fun _ ↦ rfl⟩
  refine ⟨Cf, min (min εs₁ εw) εg, εs₁, max (max ϱs₁ ϱw) ϱg, max (max νs₁ νw) νg,
    lt_min (lt_min H₁.1 hεw) Hg.2.1, H₁.1, fun β hβ0 hβ1 ↦ by
      rw [hCf]; exact mul_nonneg (Hg.2.2.1 β hβ0 hβ1) (mul_nonneg hCw zero_le_two),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb c₀ u s A' hu hs
      β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have hN₁ : νs₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNw : νw ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNg : νg ≤ N := (le_max_right _ _).trans hN
  have hϱ₁ : ϱs₁ ≤ ϱ := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ
  have hϱw : ϱw ≤ ϱ := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ
  have hϱg : ϱg ≤ ϱ := (le_max_right _ _).trans hϱ
  have hε₁ : ε ≤ εs₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεw' : ε ≤ εw := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεg : ε ≤ εg := hεs.trans (min_le_right _ _)
  have hsepw : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱw * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱw (pow_nonneg (Nat.cast_nonneg L) j))
      (hsep j hj hjk x hx y hy)
  have hu₁ := H₁.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hε₁ hW εJ hεJ hεJs hJ Qb hQb c₀ u s A'
    hu hs
  have hWu := Hw N K k Ω hgeom hkK hNw hsepw W ε hε0 hεw' hW εJ hεJ hJ (μ / 8 / 32) hr
    (hrl.trans (min_le_left _ _)) c₀ u (2 * A') hu₁
  have key := Hg.2.2.2 N K k Ω hgeom hkK hNg ϱ hϱg hsep W ε hε0 hεg hW Qb hQb (μ / 8 / 32) hr
    (hrl.trans (min_le_right _ _)) c₀
    (fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
      ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
        ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
          (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
        fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
            (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
              fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
    (Cw * εJ * (2 * A')) (fun z ν₂ ↦ hWu z ν₂) β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν
    μ' x w
  refine key.trans_eq ?_
  rw [hCf]
  ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; the sources `s` at the weight
`ℓ^p`; the constant `C(β)`, where the print has one `B₀(β₀)` for `β ≤ β₀`; the cutoff and the
Hölder quotient as in `exists_norm_pathHolonomy_smul_grad_inv_landau_sub_le_of_current`.

**The transported Hölder bound of the cut covariant differences of the term `G̃ 𝒲 u` of the Ward
correction on the solutions of `u = s + Θ u` at the print's objects** (the Hölder form of the
second conjunct of `exists_norm_grad_wardCorrection_hessianCurlDefect_le_zpow`; the term `G̃ 𝒲 u`
of the columns `H_m e_c + A u - G̃ 𝒲 u`): for `L ≥ 3`, `a > 0`, an observation radius `R` and
every integer `p` with `|p - 1| ≤ 3` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are a
function `C(β)`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `R`, `p`, `μ`
and the colour algebra with `b`, `τ`, `π`, bound before the volume, the depth, the geometry, the
separation and the background, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, every solution of `u = s + Θ u`
with `‖s(y)‖ ≤ A' ℓ(y)^p e^{-(μ/256) D(y, c₀)}` has, for every `0 ≤ β < 1`, observation site `y`,
cutoff `ζ`, directions `ν`, `μ'`, site `x` and word `w`,
`‖P_w (ζ D_{μ'} (G̃ 𝒲 u)(·, ν))(x_w) - (ζ D_{μ'} (G̃ 𝒲 u)(·, ν))(x)‖ ≤
C(β) (Z_β + Z) ℓ(y)^{1-β} |w|^β ε_J A' ℓ(y)^{p-1} e^{-(μ/256) D(y, c₀)}`. Proof: the value
`‖u‖ ≤ 2 A' ℓ^p e^{…}` (`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub_zpow`), the source
`‖𝒲 u‖ ≤ C_W ε_J 2 A' ℓ^{p-1} e^{…}` (`exists_norm_gaugeDefect_zpow_le_of_plaquette`), and
`exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow` at `p - 1` at the rate `μ/256`;
`μ₀ = min(μ₀(u), 256 λ₀(𝒲), 256 λ₀(G̃))`, `C(β) = 2 C_W C(β, G̃)`. -/
theorem exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow
    [Nonempty ι] [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ}
    (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∀ p : ℤ, (p - 1).natAbs ≤ 3 →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ Cf : ℝ → ℝ, ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < εJs ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ)
          (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                          contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                    contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c
              z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
                      gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ (((1 - constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜
                (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
                    Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
                    * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L
                        N K))) κ → _)))
                            * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                                    contourFamily k Ω W c z 𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
                            contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ β : ℝ, 0 ≤ β → β < 1 →
        ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
          0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
          (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
          (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
            layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
        ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) (fun l ↦ 𝒜 (W l)) x w :
              unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
              fun s' ↦ (((1 - constrainedMinimizer
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
              (Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              Qb.submatrix id
                (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
              (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                    (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                  fun q : (ι → ZMod (towerSize L N K)) × κ ↦
                    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω
                        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ
                        fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨((s'.1, ν), s'.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤
          Cf β * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (εJ * A' * layerScale L k Ω y ^ (p - 1) *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) := by
  intro p hp
  obtain ⟨μ₀, hμ₀, H⟩ :=
    exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow_of_le b τ htr hb
      (ι := ι) (κ := κ) hL ha proj hproj R p hp
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨Cf, εs, εJs, ϱs, νs, h1, h2, -, H'⟩ := H μ hμ hμμ
  exact ⟨Cf, εs, εJs, ϱs, νs, h1, h2, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ
    hεJs hJ Qb hQb c₀ u s A' hu hs β hβ0 hβ1 ↦ H' N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ
    hεJ hεJs hJ Qb hQb c₀ u s A' hu hs β β hβ0 le_rfl hβ1⟩

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le` (its
readings of the print), except the constants: here one `C₀(β₀)`, `C₁(β₀)` for all `β ≤ β₀`, as the
print's one `B₀(β₀)`.

**The third entry of (3.133) for the columns of the constrained minimiser of the pulled form at the
print's objects, with one constant for all `0 ≤ β ≤ β₀ < 1`** (T. Bałaban, CMP 99 (1985), 389,
(3.133), p. 422, `‖ζ ∇H(·, y')‖_β ≤ O(1) (‖ζ‖^ξ_β + |ζ|) (L^jη)^{-1-β} (L^{j'}η)^{-d}
e^{-(1/2) δ₁ d(y, y')}`, whose `O(1)` carries the one constant `B₀(β₀)` of (3.43), p. 398, for
`0 ≤ β ≤ β₀ < 1`): for `L ≥ 3`, `a > 0` and an observation radius `R` there is `μ₀ > 0` such that
for every rate `0 < μ ≤ μ₀` there are `C₀(β), C₁(β) ≥ 0` (`0 ≤ β < 1`), `ε_* > 0`, `ε_J* > 0`,
`ϱ_*` and `ν_*`, bound before the volume, the depth, the geometry, the separation, the background,
`β₀` and `β`, such that under the hypotheses of
`exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le`, for every bond-colour
`c` and every `0 ≤ β ≤ β₀ < 1`, its bound holds with `C₀(β₀) + C₁(β₀) ε_J`. Proof: the proof of that
theorem with `exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le`,
`exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le` and
`exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow_of_le` at `(β₀, β)`. -/
theorem exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_le_of_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₀ C₁ : ℝ → ℝ, ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ,
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ C₀ β ∧ 0 ≤ C₁ β) ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ∀ β₀ β : ℝ, 0 ≤ β → β ≤ β₀ → β₀ < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s : (ι → ZMod (towerSize L N K)) × κ ↦
              ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L N K)) × κ ↦
              ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
              (x, μ')‖ ≤
          (C₀ β₀ + C₁ β₀ * εJ) * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ)
    hL ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun ν₀ hD2 ↦ ?_
  refine (exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le_of_le b τ htr hb
    (ι := ι) (κ := κ) hL ha R).elim fun Cf₃ h ↦ h.elim fun lam₃ h ↦ h.elim fun εs₁ h ↦
      h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b τ htr hb (ι := ι)
    hL ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le b τ htr hb (ι := ι) hL ha
    proj hproj).elim fun μ₃ h₃ ↦ ?_
  refine (exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow_of_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj R (-1) (by norm_num)).elim fun μ₄ h₄ ↦ ?_
  refine (exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow_of_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj R (-1) (by norm_num)).elim fun μ₅ h₅ ↦ ?_
  have hlam₃ := H₁.1
  refine ⟨min (min μ₂ μ₃) (min (min μ₄ μ₅) (256 * lam₃)), lt_min (lt_min h₂.1 h₃.1)
    (lt_min (lt_min h₄.1 h₅.1) (mul_pos (by norm_num) hlam₃)), fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₂.2 μ hμ (hμ₀.trans (min_le_of_left_le (min_le_left _ _)))).elim
    fun CB h ↦ h.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  refine (h₃.2 μ hμ (hμ₀.trans (min_le_of_left_le (min_le_right _ _)))).elim
    fun CB' h ↦ h.elim fun εs₃ h ↦ h.elim fun ϱs₃ h ↦ h.elim fun νs₃ H₃ ↦ ?_
  refine (h₄.2 μ hμ (hμ₀.trans (min_le_of_right_le (min_le_of_left_le (min_le_left _ _))))).elim
    fun Cf₄ h ↦ h.elim fun εs₄ h ↦ h.elim fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦ h.elim fun νs₄ H₄ ↦ ?_
  refine (h₅.2 μ hμ (hμ₀.trans (min_le_of_right_le (min_le_of_left_le (min_le_right _ _))))).elim
    fun Cf₅ h ↦ h.elim fun εs₅ h ↦ h.elim fun εJs₅ h ↦ h.elim fun ϱs₅ h ↦ h.elim fun νs₅ H₅ ↦ ?_
  have hμl : μ / 8 / 32 ≤ lam₃ := by
    linarith only [hμ₀.trans (min_le_of_right_le (min_le_right _ _))]
  have hCB := H₂.1
  have hCB' := H₃.1
  have hJs : 0 < min εJs₄ εJs₅ := lt_min H₄.2.1 H₅.2.1
  refine ⟨Cf₃, fun β ↦ |Cf₄ β| * (CB + CB') + |Cf₅ β| * min εJs₄ εJs₅ * CB,
    min (min (min ε₁ εs₁) (min εs₂ εs₃)) (min εs₄ εs₅), min εJs₄ εJs₅,
    max (max (max ϱ₀ ϱs₁) (max ϱs₂ ϱs₃)) (max ϱs₄ ϱs₅),
    max (max (max ν₀ νs₁) (max νs₂ νs₃)) (max νs₄ νs₅),
    fun β hβ0 hβ1 ↦ ⟨H₁.2.2.1 β hβ0 hβ1, add_nonneg (mul_nonneg (abs_nonneg _)
      (add_nonneg hCB hCB')) (mul_nonneg (mul_nonneg (abs_nonneg _) hJs.le) hCB)⟩,
    lt_min (lt_min (lt_min hD2.1 H₁.2.1) (lt_min H₂.2.1 H₃.2.1)) (lt_min H₄.1 H₅.1), hJs,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ c β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w ↦ ?_⟩
  have hβ₀0 : 0 ≤ β₀ := hβ0.trans hββ₀
  have hN₀ : ν₀ ≤ N := (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))).trans hN
  have hN₁ : νs₁ ≤ N := (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))).trans hN
  have hN₂ : νs₂ ≤ N := (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))).trans hN
  have hN₃ : νs₃ ≤ N := (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))).trans hN
  have hN₄ : νs₄ ≤ N := (le_max_of_le_right (le_max_left _ _)).trans hN
  have hN₅ : νs₅ ≤ N := (le_max_of_le_right (le_max_right _ _)).trans hN
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))).trans hϱ
  have hϱ₁ : ϱs₁ ≤ ϱ := (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))).trans hϱ
  have hϱ₂ : ϱs₂ ≤ ϱ := (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))).trans hϱ
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))).trans hϱ
  have hϱ₄ : ϱs₄ ≤ ϱ := (le_max_of_le_right (le_max_left _ _)).trans hϱ
  have hϱ₅ : ϱs₅ ≤ ϱ := (le_max_of_le_right (le_max_right _ _)).trans hϱ
  have hε₁ : ε ≤ ε₁ := hεs.trans (min_le_of_left_le (min_le_of_left_le (min_le_left _ _)))
  have hεs₁ : ε ≤ εs₁ := hεs.trans (min_le_of_left_le (min_le_of_left_le (min_le_right _ _)))
  have hεs₂ : ε ≤ εs₂ := hεs.trans (min_le_of_left_le (min_le_of_right_le (min_le_left _ _)))
  have hεs₃ : ε ≤ εs₃ := hεs.trans (min_le_of_left_le (min_le_of_right_le (min_le_right _ _)))
  have hεs₄ : ε ≤ εs₄ := hεs.trans (min_le_of_right_le (min_le_left _ _))
  have hεs₅ : ε ≤ εs₅ := hεs.trans (min_le_of_right_le (min_le_right _ _))
  have hεJ₄ : εJ ≤ εJs₄ := hεJs.trans (min_le_left _ _)
  have hεJ₅ : εJ ≤ εJs₅ := hεJs.trans (min_le_right _ _)
  have hD2' := hD2.2 N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₁ (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    Dm hDm Rℓ hRℓ _ rfl _ rfl
  refine hD2'.1.elim fun N₁ hNe ↦ ?_
  have hid := hD2'.2 N₁ hNe
  have hcol := H₂.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hεs₂ hW εJ hεJ hJ Qb hQb c
  have hcolg := H₃.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hεs₃ hW εJ hεJ hJ Qb hQb c
  have H4 := H₄.2.2.2 N K k Ω hgeom hkK hN₄ ϱ hϱ₄ hsep W ε hε0 hεs₄ hW εJ hεJ hεJ₄ hJ Qb hQb
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
  have H5 := H₅.2.2.2 N K k Ω hgeom hkK hN₅ ϱ hϱ₅ hsep W ε hε0 hεs₅ hW εJ hεJ hεJ₅ hJ Qb hQb
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
  have H1 := H₁.2.2.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hεs₁ hW Qb hQb c.1
    (Pi.single c 1) (fun r hr ↦ Classical.byContradiction fun h ↦
      hr (Pi.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)) 1)) β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ
    hZβ hζZ hζy hζβ ν μ' x w
  have hs1 : √(∑ r, ‖(Pi.single c 1 : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L
      k Ω × κ → ℂ) r‖ ^ 2) = 1 := by
    rw [Fintype.sum_eq_single c fun r hr ↦ by
        rw [Pi.single_eq_of_ne hr, norm_zero, zero_pow two_ne_zero],
      Pi.single_eq_same, norm_one, one_pow, Real.sqrt_one]
  subst hWb hQ' hDm hRℓ
  have hB6 := submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq b τ htr hb Ω W
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (L : ℝ) ^ (c.1.1.1.1 : ℕ))
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
        Ω W c z 𝒜)) a
  have hL0 : 0 < L := by omega
  have hm : 0 ≤ (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  have hℓ : 0 < layerScale L k Ω y := layerScale_pos hgeom.one_le y
  have hZ : 0 ≤ Z := (norm_nonneg _).trans (hζZ 0)
  have hℓm : layerScale L k Ω y ^ ((-1 : ℤ) - 1) = (layerScale L k Ω y ^ 2)⁻¹ := by
    rw [show ((-1 : ℤ) - 1) = -2 by norm_num, _root_.zpow_neg, zpow_ofNat]
  have he : Real.exp (-(lam₃ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
      (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
        else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
          (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) ≤
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
        (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
            (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hμl
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))
  refine (norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) N₁
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) (torusHessianMatrix b τᵣ W) _
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ _ Qb ((1 - constrainedMinimizer
        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
            gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
              * (Qb.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N
                  K))) κ → _)))
                      * (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix
                          L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb
                              a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹)
    (constrainedMinimizer (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb
            a +
      (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ (Qb.submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _))
              * diagonal (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ
                  ↦ (((L : ℝ) ^ (c.1.1.1.1 : ℕ) : ℝ) : ℂ)))
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦ (L : ℝ) ^
        (c.1.1.1.1 : ℕ)) _ (torusDiffMatrix (fun l ↦ 𝒜 (W l))) hRp.isSelfAdjoint
    hRp.isIdempotentElem isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) rfl
    rfl rfl hB6.1 hB6.2 hNe hid (Pi.single c 1)
    ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
      (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) ζ
    (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) x ν μ' _ _
    (H1.trans_eq (by rw [hs1, mul_one]))
    (fun u hu ↦ add_le_add
      (H4 u _ (CB * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹)
        (CB' * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) hu hcol
        (fun z ν₁ ↦ (hcolg z ν₁).trans_eq (by rw [show ((-1 : ℤ) - 1) = -2 by norm_num]))
        β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w)
      (H5 u _ (CB * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) hu hcol
        β₀ β hβ0 hββ₀ hβ₀1 y ζ Z Zβ hZβ hζZ hζy hζβ ν μ' x w))).trans ?_
  exact mul_add_mul_add_mul_le_of_holder (H₁.2.2.1 β₀ hβ₀0 hβ₀1) (add_nonneg hZβ hZ)
    (Real.rpow_nonneg hℓ.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (inv_nonneg.2 (pow_nonneg hℓ.le 2)) hm he (Real.exp_pos _).le hCB hCB' hεJ hεJs hℓm

open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current in the place of (3.36); `L ≥ 3`; the data
are normalised by `m = L^{j}` (the density kernel `H_π m`, not converted to the print's weights);
the constants `C₀(β)`, `C₁(β)` are finite for every `β < 1`, where the print has one `B₀(β₀)` for
`β ≤ β₀`; the cutoff `ζ` is a field on the sites vanishing outside `R ℓ(y)` of `y`, with the Hölder
constant `Z_β` at the scale `ℓ(y)`, in the place of `ζ ∈ C₀^∞(Δ̃(y))` and `‖ζ‖^ξ_β`.

**The third entry of (3.133) for the columns of the constrained minimiser of the pulled form at the
print's objects, with the rate and the constants chosen before the plaquette constant and the
constant of the current** (T. Bałaban, CMP 99 (1985), 389, (3.133), p. 422:
`‖ζ ∇H(·, y')‖_β ≤ O(1) (‖ζ‖^ξ_β + |ζ|) (L^jη)^{-1-β} (L^{j'}η)^{-d} e^{-(1/2) δ₁ d(y, y')}` for the
`H` of (3.126), p. 420; the Hölder form of
`exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`): for `L ≥ 3`, `a > 0`
and an observation radius `R` there is `μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are
`C₀(β), C₁(β) ≥ 0` (`0 ≤ β < 1`), `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`,
`a`, `R`, `μ` and the colour algebra with `b`, `τ`, `π`, bound before the volume, the depth, the
geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with
`Qb`, `Wb`, `Q'`, `D`, `R` the print's objects of
`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`, for every bond-colour `c` with anchor
`a_c`, every `0 ≤ β < 1`, observation site `y`, cutoff `ζ`, directions `ν`, `μ'`, site `x` and word
`w` from `x`: `‖P_w (ζ D_μ' (H_π m e_c)_ν)(x_w) - (ζ D_μ' (H_π m e_c)_ν)(x)‖ ≤
(C₀(β) + C₁(β) ε_J) (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)⁻² m_c^{-d} e^{-(μ/256) D(y, a_c)}`,
`H_π = H(G, Qb)`, `m_c = L^{j(c)}`: the weight `ℓ(y)^{-1-β} m_c^{-d}` of the third entry. Proof:
`H_π = H + (P - K Δ P) N (Δ P)ᴴ H` (`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`) and
`norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection`; the density kernel by
`exists_norm_pathHolonomy_smul_grad_constrainedMinimizer_mul_le` (rate `λ₃ ≥ μ/256`), the source
`𝒲ᴴ H_m e_c` and its covariant differences by
`exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le` and
`exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le`, the term `A u` by
`exists_norm_pathHolonomy_smul_grad_landau_of_eq_add_gaugeDefect_zpow` and the term `G̃ 𝒲 u` by
`exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow`, both at `p = -1`, and
`mul_add_mul_add_mul_le_of_holder`: `μ₀ = min(μ₀(columns), μ₀(their differences), μ₀(A u),
μ₀(G̃ 𝒲 u), 256 λ₃)`, `C₀ = C(β)` of the density kernel,
`C₁(β) = |C_A(β)| (C_B + C_B') + |C_G(β)| ε_J* C_B`. -/
theorem exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) (R : ℕ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₀ C₁ : ℝ → ℝ, ∃ εs εJs ϱs : ℝ, ∃ νs : ℕ,
    (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ C₀ β ∧ 0 ≤ C₁ β) ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L N K)) (ζ : (ι → ZMod (towerSize L N K)) → ℂ) (Z Zβ : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L k Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L k Ω y →
          layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s : (ι → ZMod (towerSize L N K)) × κ ↦
              ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L N K)) × κ ↦
              ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
              (x, μ')‖ ≤
          (C₀ β + C₁ β * εJ) * (Zβ + Z) * layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  obtain ⟨μ₀, hμ₀, H⟩ :=
    exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_le_of_le b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj R
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨C₀, C₁, εs, εJs, ϱs, νs, h0, h1, h2, H'⟩ := H μ hμ hμμ
  exact ⟨C₀, C₁, εs, εJs, ϱs, νs, h0, h1, h2, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW
    εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ c β hβ0 hβ1 ↦ H' N K k Ω hgeom hkK hN ϱ hϱ
    hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ c β β hβ0 le_rfl hβ1⟩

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

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds `min ε_* ε_J*` (the `2 × 2` matrices, depth `K = k = 1`), at the
theorem's largest rate `μ = μ₀`.

**The hypotheses of `exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le` on
the background hold together at a curved background, and its conclusion holds there** for every
bond-colour, `0 ≤ β < 1`, cutoff with the support and Hölder hypotheses, pair of directions, site
and word, with the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not (ii).
NOT shown: `ε_J > 0`, a nonzero column, a nonzero cutoff or a lower bound. -/
theorem pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (R : ℕ) :
    ∃ μ : ℝ, ∃ C₀ C₁ : ℝ → ℝ, 0 < μ ∧ (∀ β : ℝ, 0 ≤ β → β < 1 → 0 ≤ C₀ β ∧ 0 ≤ C₁ β) ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩,
              p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) ×
        κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ,
      ∀ β : ℝ, 0 ≤ β → β < 1 →
      ∀ (y : ι → ZMod (towerSize L (N + 1) 1)) (ζ : (ι → ZMod (towerSize L (N + 1) 1)) → ℂ) (Z Zβ
        : ℝ),
        0 ≤ Zβ → (∀ z, ‖ζ z‖ ≤ Z) →
        (∀ z, ζ z ≠ 0 → torusDist y z ≤ R * layerScale L 1 Ω y) →
        (∀ z z', torusDist z z' ≤ layerScale L 1 Ω y →
          layerScale L 1 Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β) →
      ∀ (ν μ' : ι) (x : ι → ZMod (towerSize L (N + 1) 1)) (w : List (ι × Bool)),
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1))
              (fun l ↦ 𝒜 (W l)) x w : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w) •
              euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
                fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
              ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
                (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L (N + 1) 1)) x w, μ')) -
          ζ x • euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
              ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
                D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω
                × κ ↦
                (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2))
              (x, μ')‖ ≤
          (C₀ β + C₁ β * εJ) * (Zβ + Z) * layerScale L 1 Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
            (layerScale L 1 Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y
              (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj R).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C₀ h' ↦ h'.elim fun C₁ h' ↦
    h'.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.2.1 H.2.2.1) proj
  exact ⟨μ, C₀, C₁, h.1, H.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_pathHolonomy_smul_grad_one_sub_mul_mul_mulVec_le_of_cells

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_smul_grad_mul_mulVec_le_add_of_wardCorrection

/-- info:
'LatticeGauge.Multiscale.mul_add_mul_add_mul_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_add_mul_add_mul_le_of_holder

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_le

/-- info:
'LatticeGauge.Multiscale.pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pathHolonomy_smul_grad_pullbackGauge_constrainedMinimizer_curved_witness

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_cell_le_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_le_zpow_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_smul_grad_constrainedGreen_gaugeDefect_zpow_of_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_le_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pathHolonomy_grad_pullbackGauge_constrainedMinimizer_le_of_le
