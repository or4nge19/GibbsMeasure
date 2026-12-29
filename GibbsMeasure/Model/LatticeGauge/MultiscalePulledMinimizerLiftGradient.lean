/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLiftNorm
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerColumnGradient

/-!
# The covariant derivative bound (46) of the lift of the constrained minimiser of the pulled form

T. Bałaban, CMP 102 (1985), 277, (46), p. 285: the operator `H` of the chart has
`|∇ H B| ≤ B₀ (L^j η)⁻² |B|` on `Ω_j`. The difference `∇` is the covariant difference at the
background `U₀` of the section: (19) on p. 281 writes `|∇^η_{U₀} A|`, and Sect. B (p. 281) drops
`U₀` and `η` from the notation ("`R, D` instead of `R(U₀), D^η_{U₀}`"). Here `H` is the lift
`retainedLift S b R H₀` of a matrix `H₀`, and `∇_ν` is the forward covariant difference
`(∇_ν Y)(x, μ) = W(x, ν) Y(x + e_ν, μ) W(x, ν)⋆ - Y(x, μ)` of `covariantGradScaling`.

* `unitaryConj_toFun_retainedLift_sub_eq`: the covariant difference of a lift is the lift of the
  covariant difference of its matrix, `torusDiffMatrix (Ad ∘ W)` times the `μ`-components of `H₀`,
  read at the link `(x, ν)` (`sum_smul_covariantDiffMatrix`);
* `norm_torusDiffMatrix_mul_submatrix_retainedLevelBond_mul_diagonal_le`: the entries of that
  matrix on the column of a retained row, from the covariant differences of the columns of a
  matrix on the bonds of the levels;
* `layerScale_mul_norm_toFun_le_of_entry`: the layered value bound of every operator from the
  entry form of its kernel, at a separation linear in the rate;
* `exists_norm_grad_retainedLift_pullbackGauge_single_le_of_plaquette`: the entry form of the
  covariant differences of the lift of `H_π`, one power `ℓ⁻¹` below the values;
* `exists_norm_grad_retainedLift_pullbackGauge_le_of_plaquette`: **the derivative part of (46)**,
  `ℓ(l)² ‖∇_ν (H w)(l)‖ ≤ (η₀ + η₁ ε_J) ‖w‖`, with the constants chosen before the plaquette
  constant and the constant of the current;
* `pow_linkLayer_le_mul_layerScale`: `L^{j(l)} ≤ L ℓ(l₋)` for the layer `j(l)` of a link;
* `exists_norm_retainedLift_covariantGradScaling_le_of_plaquette`: **(46), both halves**, the
  operator bound of the lift `retainedLift (covariantGradScaling (Pi.single · 1) W w w′) …` into
  the covariant jet space for all weights `w ≤ L^{j(l)}`, `w′ ≤ L^{2 j(l)}` (the norm (43) of the
  print at the background is the equality; the base-site weights `ℓ`, `ℓ²` are among them);
* `retainedLift_covariantGradScaling_norm_le_curved_witness`: its hypotheses and its conclusion in
  the print's norm (43) hold together at a curved background (the witness).

AGAINST THE PRINT, FIRST: the readings of the value part
`exists_norm_retainedLift_pullbackGauge_le_of_plaquette` (the averages a READING of `Q_j(U)`; all
links of the torus; the plaquette bound in the place of (3.35), with the bound `ε_J ℓ⁻³` of the
current; `L ≥ 3`); the weights `ℓ(l) = L^{j(l₋)}` of the base site of a link (the print's layer of
the link is within one of it:
`IsDomainSequence.norm_ofFun_covariantGradScaling_srcScale_le_linkLayer` compares the two norms
with the constant `L²`).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.126), p. 420, (3.133), p. 422.
* T. Bałaban, *The variational problem and background fields in renormalization group method
  for lattice gauge theories*, Comm. Math. Phys. 102 (1985), 277–309, (19), p. 281, (46), p. 285.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **The scale of the layer of a link is at most `L` times the scale of its base site**: on a
multiscale geometry whose domains are separated at `ϱ ≥ 1`, the layers jump by at most one along a
bond (`layer_add_single_le`), so `L^{j(l)} ≤ L ℓ(l₋)`, `j(l)` the layer of the link (`linkLayer`,
the larger layer of its end points; T. Bałaban, CMP 102 (1985), 277, p. 277: a bond lies in `Ω_j`
iff an end point does). With `layerScale_le_pow_linkLayer`: `ℓ(l₋) ≤ L^{j(l)} ≤ L ℓ(l₋)`. -/
theorem pow_linkLayer_le_mul_layerScale {n L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hϱ : 1 ≤ ϱ) (l : LatticeLink (ι → ZMod n) ι) :
    (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) k Ω l ≤
      L * layerScale L k Ω l.site := by
  have h := layer_add_single_le hgeom hsep hϱ l.site l.dir
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  unfold layerScale
  rw [← pow_succ']
  exact pow_le_pow_right₀ hL1 (max_le (Nat.le_succ _) h)

section Lift

variable {A : Type*} [CStarAlgebra A] {L : ℕ} [NeZero L]

/-- **The covariant difference of a lift is the lift of the covariant difference of its matrix**:
for a real basis `b` of `selfAdjoint A`, orthonormal for a trace `τ`, a background `W`, a matrix
`H₀` from the row coordinates to the field coordinates, a datum `w`, a site `x` and directions
`μ`, `ν`, the forward covariant difference in the direction `ν` of the lift at the link `(x, μ)`,
`W(x, ν) Y(x + e_ν, μ) W(x, ν)⋆ - Y(x, μ)`, `Y = retainedLift S b R H₀ w`, is the value at the
link `(x, ν)` of the lift of the matrix `D (H₀ restricted to the μ-components)`,
`D = torusDiffMatrix (Ad ∘ W)` the covariant differences of the `0`-forms in the adjoint
representation in the coordinates of `b` (`selfAdjoint.adjointColour`). Exact. Proof:
`retainedLift_apply`, `Module.Basis.equivFun_symm_apply`, `Matrix.mulVec_mulVec` and
`sum_smul_covariantDiffMatrix`. -/
theorem unitaryConj_toFun_retainedLift_sub_eq [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0) {N K : ℕ} [NeZero N]
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ)
    (w : (j : Fin (K + 1)) → R j → A) (x : ι → ZMod (towerSize L N K)) (μ ν : ι) :
    unitaryConj (W ⟨x, ν⟩)
        (ScaledSup.toFun (retainedLift S b R H₀ w) ⟨x + Pi.single ν 1, μ⟩) -
        ScaledSup.toFun (retainedLift S b R H₀ w) ⟨x, μ⟩ =
      ScaledSup.toFun (retainedLift S b R ((torusDiffMatrix
        (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *
          H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
            ((⟨s.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id).submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) id) w) ⟨x, ν⟩ := by
  obtain ⟨c, hc⟩ : ∃ c : (Σ j : Fin (K + 1), R j) × κ → ℂ,
      c = fun q ↦ b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2 := ⟨_, rfl⟩
  have hv : ∀ a : κ, (((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *
      H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
        ((⟨s.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id).submatrix
      (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) id) *ᵥ c) (⟨x, ν⟩, a) =
      (covariantDiffMatrix (fun μ' ↦ (Pi.single μ' 1 : ι → ZMod (towerSize L N K)))
        (fun _ _ ↦ True) (selfAdjoint.adjointColour b τ hτ hb ∘ W) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (H₀ *ᵥ c) (⟨s.1, μ⟩, s.2)) ((x, ν), a) := by
    intro a
    change ((torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l)) *
      H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
        ((⟨s.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id) *ᵥ c) ((x, ν), a) = _
    rw [← Matrix.mulVec_mulVec]
    rfl
  have h := sum_smul_covariantDiffMatrix b τ hτ hb
    (fun μ' ↦ (Pi.single μ' 1 : ι → ZMod (towerSize L N K))) W
    (fun s : (ι → ZMod (towerSize L N K)) × κ ↦ (H₀ *ᵥ c) (⟨s.1, μ⟩, s.2)) x ν
  rw [CubicalCochain.covariantFwdDiff_apply] at h
  rw [retainedLift_apply, retainedLift_apply, retainedLift_apply, ← hc,
    Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply,
    Module.Basis.equivFun_symm_apply]
  simp only [Module.Basis.ofSelfAdjoint_apply, hv]
  exact h.symm

/-- **The covariant differences of the matrix of a lift on the column of a retained row, from the
covariant differences of the columns of a matrix on the bonds of the levels**: on a domain
sequence, for a matrix `H` from the bonds of the levels (times a colour) to the `1`-forms of the
torus whose columns `H diag(L^i) e_c` have `μ`-components with covariant differences
`D (H diag(L^i) e_c)(·, μ)` of colour norm at most `B (L^{i(c)})^{-d} E(c, x)` at every bond
`(x, ν)`, the entries of `D` times the `μ`-components of
`H₀ = H.submatrix (link, colour) (retainedLevelBond) · diag(L^{d (K - j)})` on the column of a
retained row `p` are at most `B (L^{K - j(p)})⁻¹ E((retainedLevelBond p, c), x)`: the column of
`H₀` is `L^{d (K - j)} L^{-(K - j)}` times the column `H diag(L^i) e_c` of its bond (the level of
the bond of the levels of a row of level `j` is `K - j`). The gradient twin of
`norm_submatrix_retainedLevelBond_mul_diagonal_le`. -/
theorem norm_torusDiffMatrix_mul_submatrix_retainedLevelBond_mul_diagonal_le {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (H : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ) {B : ℝ}
    (E : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ →
      (ι → ZMod (towerSize L N K)) → ℝ)
    (hcol : ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ fun s : (ι → ZMod (towerSize L N K)) × κ ↦
          ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod
            (towerSize L N K))) L K Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
              Pi.single c 1) ((s.1, ν), s.2)) (x, μ')‖ ≤
        B * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * E c x)
    (x : ι → ZMod (towerSize L N K)) (μ ν : ι) (a : κ)
    (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (c : κ) :
    ‖(torusDiffMatrix U * (H.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))).submatrix
          (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
            ((⟨s.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id)
        ((x, ν), a) (p, c)‖ ≤
      B * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * E (retainedLevelBond hΩ p.1 p.2, c) x := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hℓ : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
  have hD : (0 : ℝ) < ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι := pow_pos hℓ _
  have h1 := (norm_le_norm_euclideanField _ (x, ν) a).trans
    (hcol (retainedLevelBond hΩ p.1 p.2, c) x μ ν)
  have h1' : ‖(torusDiffMatrix U *ᵥ fun s : (ι → ZMod (towerSize L N K)) × κ ↦
      ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod
        (towerSize L N K))) L K Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
          Pi.single (retainedLevelBond hΩ p.1 p.2, c) 1) ((s.1, μ), s.2)) ((x, ν), a)‖ ≤
      B * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
        E (retainedLevelBond hΩ p.1 p.2, c) x := h1
  have hcolv : ∀ s : (ι → ZMod (towerSize L N K)) × κ,
      ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
          Pi.single (retainedLevelBond hΩ p.1 p.2, c) 1) ((s.1, μ), s.2) =
        H ((s.1, μ), s.2) (retainedLevelBond hΩ p.1 p.2, c) *
          (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ) := by
    intro s
    rw [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mul_diagonal]
    rfl
  have hrel : (torusDiffMatrix U * (H.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))).submatrix
          (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
            ((⟨s.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id)
        ((x, ν), a) (p, c) * (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ) =
      (torusDiffMatrix U *ᵥ fun s : (ι → ZMod (towerSize L N K)) × κ ↦
        ((H * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod
          (towerSize L N K))) L K Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ
            Pi.single (retainedLevelBond hΩ p.1 p.2, c) 1) ((s.1, μ), s.2)) ((x, ν), a) *
        ((((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι : ℝ) : ℂ) := by
    simp only [hcolv]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.mul_diagonal, id]
    push_cast
    ring
  have hn := congrArg norm hrel
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hℓ.le,
    Real.norm_of_nonneg hD.le] at hn
  have h2 : ‖(torusDiffMatrix U * (H.submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))).submatrix
          (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
            ((⟨s.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id)
        ((x, ν), a) (p, c)‖ * (L : ℝ) ^ (K - (p.1 : ℕ)) ≤
      B * E (retainedLevelBond hΩ p.1 p.2, c) x := by
    rw [hn]
    calc _ ≤ B * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
          E (retainedLevelBond hΩ p.1 p.2, c) x * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι :=
          mul_le_mul_of_nonneg_right h1' hD.le
      _ = B * E (retainedLevelBond hΩ p.1 p.2, c) x := by
          field_simp
  rw [← le_div_iff₀ hℓ] at h2
  refine h2.trans_eq ?_
  rw [div_eq_mul_inv]
  ring

/-- **The layered value bound of an operator from the entry form of its kernel, at a separation
linear in the rate**: on a domain sequence with separation `ϱ ≥ 2 + 64 (d + 1) log L / δ`,
`δ > 0`, if every entry of `H` (the value at a fine link `l` of `H` applied to the datum `w` on one
retained row `p`) is at most `B e^{-δ D(r(l), p₋)} (L^{K-j(p)})⁻¹ ‖w‖` (`r(l)` the corner of the
cell of `l`, `p₋` the anchor of `p`), then `ℓ(l) ‖(H w)(l)‖ ≤ B L C_δ ‖w‖` for every datum `w`, with
`C_δ = L (2 d (L (1 + 2 / (δ/4)) Σ_δ))`, `Σ_δ = layerSumConst d L (δ/16)`. The summation of
`exists_norm_retainedLift_pullbackGauge_le_of_plaquette`, for every operator: the rates
`log L / (ϱ - 1) ≤ δ / 2`, `≤ δ / 4` and `2 d log L ≤ (δ/32) (ϱ - 1)` from the separation,
`norm_layerScale_smul_toFun_le_of_rate_of_entry` at `δ₁ = δ / 2` and
`sum_exp_neg_layerDist_retainedAnchor_le`. -/
theorem layerScale_mul_norm_toFun_le_of_entry [Nonempty ι] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {δ : ℝ} (hδ : 0 < δ) (hϱ : 2 + 64 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ ≤ ϱ)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω)) {B : ℝ} (hB : 0 ≤ B)
    (hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (H fun j b ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
        B * Real.exp (-(δ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    layerScale L K Ω l.site * ‖ScaledSup.toFun (H w) l‖ ≤
      B * L * (L * (2 * Fintype.card ι * ((L : ℝ) * (1 + 2 / (δ / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))) * ‖w‖ := by
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hL1 : 1 ≤ L := hL0
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hb2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = 64 * ((Fintype.card ι : ℝ) + 1) * Real.log L := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact mul_nonneg (by positivity) hlog
  have hc : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hρ2 : 2 + Y / δ ≤ ϱ := by
    rw [hY]
    exact hϱ
  have hX : δ + Y ≤ δ * (ϱ - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hρ2 hδ.le
    rw [mul_add, mul_div_cancel₀ Y hδ.ne'] at h1
    linarith only [h1]
  have hϱ1 : 1 < ϱ := by
    have : 0 ≤ Y / δ := div_nonneg hY0 hδ.le
    linarith only [hρ2, this]
  have hpos : 0 < ϱ - 1 := by linarith only [hϱ1]
  have hθ : Real.log L / (ϱ - 1) ≤ δ - δ / 2 := by
    rw [div_le_iff₀ hpos]
    linarith only [hX, hY, hc, hlog, hδ]
  have hθ' : Real.log L / (ϱ - 1) ≤ δ / 2 / 2 := by
    rw [div_le_iff₀ hpos]
    linarith only [hX, hY, hc, hlog, hδ]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 / 4 / 2 * (ϱ - 1) := by
    linarith only [hX, hY, hc, hlog, hδ]
  obtain ⟨e, he⟩ : ∃ e : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ, e = fun p ↦
      Real.exp (-(δ / 2 * layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
        (layerCorner L K Ω l.site)
        (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := ⟨_, rfl⟩
  have he0 : ∀ p, 0 ≤ e p := fun p ↦ by
    rw [he]
    exact (Real.exp_pos _).le
  have h1 : ‖((layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun (H w) l‖ ≤
      B * L * ∑ p, e p * ‖w p.1 p.2‖ := by
    rw [he]
    exact norm_layerScale_smul_toFun_le_of_rate_of_entry hΩ hϱ1 H hB hθ hker
      (fun p ↦ w p.1 p.2) l
  have h2 : ∑ p, e p ≤ L * (2 * Fintype.card ι * ((L : ℝ) * (1 + 2 / (δ / 2 / 2)) *
      layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))) := by
    rw [he]
    exact sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hb2 hθ' hcond l.site
  have hℓ0 : 0 ≤ layerScale L K Ω l.site := (layerScale_pos hL0 _).le
  have hc0 : 0 ≤ B * (L : ℝ) := mul_nonneg hB hLr.le
  calc layerScale L K Ω l.site * ‖ScaledSup.toFun (H w) l‖
      = ‖((layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun (H w) l‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ0]
    _ ≤ B * L * ∑ p, e p * ‖w p.1 p.2‖ := h1
    _ ≤ B * L * ∑ p, e p * ‖w‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (w p.1) p.2).trans (norm_le_pi_norm w p.1)) (he0 p)) hc0
    _ = B * L * (∑ p, e p) * ‖w‖ := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ B * L * (L * (2 * Fintype.card ι * ((L : ℝ) * (1 + 2 / (δ / 2 / 2)) *
          layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hc0) (norm_nonneg w)

end Lift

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
/-- Said first: as `exists_norm_retainedLift_pullbackGauge_single_le_of_plaquette` (the averages a
READING of `Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35), with the
bound `ε_J ℓ⁻³` of the current; `L ≥ 3`), at the depth `K` of a domain sequence; an ENTRY form, as
there, with one more factor `ℓ(l)⁻¹ = L^{-j(l₋)}` (the covariant differences are one power of the
scale below the values).

**The covariant differences of the lift of the constrained minimiser of the pulled form, in the
entry form, with the rate and the constants chosen before the plaquette constant and the constant
of the current** (the gradient bound of the kernel of the print's `H`, T. Bałaban, CMP 99 (1985),
389, (3.133), p. 422, behind the derivative part of CMP 102 (1985), 277, (46), p. 285, for
`H = H_π` of CMP 99 (3.126), p. 420, on the retained rows; `∇` the covariant difference at the
background, CMP 102 (19), p. 281): for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every
rate `0 < μ ≤ μ₀` there are `B₀, B₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`,
`L`, `a`, `μ` and the colour algebra with `b`, `τ`, `proj`, such that on every domain sequence `Ω`
of depth `K` with `N ≥ ν_*`, `ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with the print's objects at the
depth `K` and `H₀` the matrix of `H_π` on the columns of the retained rows times
`diag(L^{d (K - j)})`, the lift `H = retainedLift S b (retainedBonds L N K Ω) H₀` has, on every
scaled space `S`, for every retained row `p`, value `w`, fine link `l` and direction `ν`,
`‖W(l₋, ν) (H (δ_p w))(l + e_ν) W(l₋, ν)⋆ - (H (δ_p w))(l)‖ ≤
(B₀ + B₁ ε_J) e^{-(μ/256) D(r(l), p₋)} (L^{K-j(p)})⁻¹ ℓ(l)⁻¹ ‖w‖`. Proof:
`unitaryConj_toFun_retainedLift_sub_eq` (the difference is the lift of `D H₀|_μ`, read at
`(l₋, ν)`); its entries by `norm_torusDiffMatrix_mul_submatrix_retainedLevelBond_mul_diagonal_le`
from the column theorem `exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`;
`exists_norm_toFun_retainedLift_single_le`; the decay read at the corner of the cell of `l` by
`exp_layerDist_layerCorner_le_mul` (the factor `e^{(μ/256) d}`). -/
theorem exists_norm_grad_retainedLift_pullbackGauge_single_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ B₀ B₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι),
        ‖unitaryConj (W ⟨l.site, ν⟩) (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω)
            H₀ fun j b' ↦ (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
              ⟨j, b'⟩) ⟨l.site + Pi.single ν 1, l.dir⟩) -
          ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j b' ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l‖ ≤
          (B₀ + B₁ * εJ) * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * (layerScale L K Ω l.site)⁻¹ * ‖w‖ := by
  obtain ⟨C, hC0, HC⟩ := exists_norm_toFun_retainedLift_single_le (ι := ι) (L := L) b
  refine (exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  have hd := Real.exp_pos (μ / 8 / 32 * Fintype.card ι)
  refine ⟨C * C₀ * Real.exp (μ / 8 / 32 * Fintype.card ι),
    C * C₁ * Real.exp (μ / 8 / 32 * Fintype.card ι), εs, εJs, ϱs, νs,
    mul_nonneg (mul_nonneg hC0 H.1) hd.le, mul_nonneg (mul_nonneg hC0 H.2.1) hd.le, H.2.2.1,
    H.2.2.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ H₀ hH₀ S p w l ν ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hℓ : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos (Nat.cast_pos.2 hL0) _
  have hls : (0 : ℝ) < layerScale L K Ω l.site := layerScale_pos hL0 _
  have hG1 := unitaryConj_toFun_retainedLift_sub_eq b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W S (retainedBonds L N K Ω) H₀
    (fun j b' ↦ (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩)
    l.site l.dir ν
  have hentry : ∀ a' c', ‖((torusDiffMatrix (fun l' ↦ 𝒜 (W l')) *
      H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
        ((⟨s.1, l.dir⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id).submatrix
      (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) id)
        (⟨l.site, ν⟩, a') (p, c')‖ ≤ (C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
      ((layerScale L K Ω l.site)⁻¹ * Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          l.site (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))))) := by
    intro a' c'
    rw [hH₀]
    exact norm_torusDiffMatrix_mul_submatrix_retainedLevelBond_mul_diagonal_le hΩ
      (fun l' ↦ 𝒜 (W l')) _ (B := C₀ + C₁ * εJ)
      (fun c x ↦ (layerScale L K Ω x)⁻¹ * Real.exp (-(μ / 8 / 32 * layerDist
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω x
        (if layer K Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
          else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
            (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))))
      (fun c x ν' μ' ↦ (H.2.2.2.2 N K K Ω hgeom le_rfl hN ϱ hϱ hΩ.separated_of_one_le W ε hε0
        hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ c x ν' μ').trans_eq
          (mul_assoc _ _ _)) l.site l.dir ν a' p c'
  have hcorner := (exp_layerDist_layerCorner_le_mul hgeom (-(μ / 8 / 32))
    (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
      towerCorner L N K p.1 p.2.1.site
    else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
      (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) l.site).2
  simp only [neg_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < μ / 8 / 32)] at hcorner
  obtain ⟨e₁, he₁⟩ : ∃ e : ℝ, e = Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω l.site
      (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := ⟨_, rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : ℝ, e = Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
      (layerCorner L K Ω l.site) (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := ⟨_, rfl⟩
  rw [← he₁] at hentry
  rw [← he₁, ← he₂] at hcorner
  rw [← he₂]
  have hB : 0 ≤ C * (C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
      (layerScale L K Ω l.site)⁻¹ * ‖w‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC0 (add_nonneg H.1 (mul_nonneg H.2.1 hεJ)))
      (inv_nonneg.2 hℓ.le)) (inv_nonneg.2 hls.le)) (norm_nonneg w)
  refine (congrArg norm hG1).trans_le ?_
  refine (HC N K S (retainedBonds L N K Ω) _ p w ⟨l.site, ν⟩ _ hentry).trans ?_
  calc C * ((C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
        ((layerScale L K Ω l.site)⁻¹ * e₁)) * ‖w‖ =
        C * (C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * (layerScale L K Ω l.site)⁻¹ * ‖w‖ *
          e₁ := by ring
    _ ≤ C * (C₀ + C₁ * εJ) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * (layerScale L K Ω l.site)⁻¹ * ‖w‖ *
        (Real.exp (μ / 8 / 32 * Fintype.card ι) * e₂) := mul_le_mul_of_nonneg_left hcorner hB
    _ = (C * C₀ * Real.exp (μ / 8 / 32 * Fintype.card ι) +
          C * C₁ * Real.exp (μ / 8 / 32 * Fintype.card ι) * εJ) * e₂ *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * (layerScale L K Ω l.site)⁻¹ * ‖w‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: as `exists_norm_grad_retainedLift_pullbackGauge_single_le_of_plaquette` (the
averages a READING of `Q_j(U)`; all links of the torus; the plaquette bound in the place of (3.35),
with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`), at the depth `K` of a domain sequence; the
DERIVATIVE part of (46), read in the layered units `ℓ(l) = L^{j(l₋)}` of the value part
`exists_norm_retainedLift_pullbackGauge_le_of_plaquette`, with `∇_ν` the forward covariant
difference at the background (CMP 102 (19) and Sect. B, p. 281: `∇ = ∇^η_{U₀}`). The flat
reading of `∇` is false at curved backgrounds
(`not_exists_forall_norm_retainedLift_pullbackGauge_layerCurlScaling_le`).

**The derivative part of (46) for the lift of the constrained minimiser of the pulled form, with
the covariant difference at the background, with the constants chosen before the plaquette
constant and the constant of the current** (T. Bałaban, CMP 102 (1985), 277, (46), p. 285,
`|∇ H B| ≤ B₀ (L^j η)⁻² |B|` on `Ω_j`, for `H = H_π` of CMP 99 (1985), 389, (3.126), p. 420, on
the retained rows): for `L ≥ 3` and `a > 0` there are `η₀, η₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*`
and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`, `τ`, `proj`, such that on
every domain sequence `Ω` of depth `K` with `N ≥ ν_*`, `ϱ ≥ ϱ_*`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with the
print's objects at the depth `K` and `H₀` the matrix of `H_π` on the columns of the retained rows
times `diag(L^{d (K - j)})`, the lift `H = retainedLift S b (retainedBonds L N K Ω) H₀` has
`ℓ(l)² ‖W(l₋, ν) (H w)(l + e_ν) W(l₋, ν)⋆ - (H w)(l)‖ ≤ (η₀ + η₁ ε_J) ‖w‖` on every scaled space
`S`, for every datum `w`, fine link `l` and direction `ν`. Proof: the entry form
`exists_norm_grad_retainedLift_pullbackGauge_single_le_of_plaquette` at its largest rate `μ₀`,
`δ = μ₀ / 256`; for the direction `μ` of `l`, the operator `w ↦ ℓ · (lift of D H₀|_μ) w` into the
layered curl space (values only), whose entries are `ℓ` times the covariant differences
(`unitaryConj_toFun_retainedLift_sub_eq`), summed by `layerScale_mul_norm_toFun_le_of_entry` at
the separation `ϱ_* ≥ 2 + 64 (d + 1) log L / δ`; the values of the lift do not depend on `S`
(`retainedLift_apply`). -/
theorem exists_norm_grad_retainedLift_pullbackGauge_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ η₀ η₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ η₀ ∧ 0 ≤ η₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (ν : ι),
        layerScale L K Ω l.site ^ 2 * ‖unitaryConj (W ⟨l.site, ν⟩)
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w)
              ⟨l.site + Pi.single ν 1, l.dir⟩) -
          ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l‖ ≤
          (η₀ + η₁ * εJ) * ‖w‖ := by
  have hL0 : 0 < L := by omega
  have hL1 : 1 ≤ L := hL0
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  refine (exists_norm_grad_retainedLift_pullbackGauge_single_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ₀ h ↦ ?_
  refine (h.2 μ₀ h.1 le_rfl).elim fun B₀ h' ↦ h'.elim fun B₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  have hδ : 0 < μ₀ / 8 / 32 := div_pos (div_pos h.1 (by norm_num)) (by norm_num)
  have hb4 : 0 < μ₀ / 8 / 32 / 2 / 2 := by positivity
  have hb8 : 0 < μ₀ / 8 / 32 / 2 / 2 / 4 := by positivity
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = (L : ℝ) * (2 * Fintype.card ι * ((L : ℝ) *
      (1 + 2 / (μ₀ / 8 / 32 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (μ₀ / 8 / 32 / 2 / 2 / 4))) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by
    rw [hCs]
    have h2b : 0 ≤ 1 + 2 / (μ₀ / 8 / 32 / 2 / 2) := by
      have := div_pos (two_pos : (0 : ℝ) < 2) hb4
      linarith
    exact mul_nonneg hLr.le (mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hLr.le h2b) (layerSumConst_pos _ _ hL1 hb8).le))
  refine ⟨B₀ * L * Cs, B₁ * L * Cs, εs, εJs,
    max ϱs (2 + 64 * ((Fintype.card ι : ℝ) + 1) * Real.log L / (μ₀ / 8 / 32)), νs,
    mul_nonneg (mul_nonneg H.1 hLr.le) hCs0, mul_nonneg (mul_nonneg H.2.1 hLr.le) hCs0,
    H.2.2.1, H.2.2.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb
      Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ S w l ν ↦ ?_⟩
  have hker := H.2.2.2.2 N K Mc hN ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W ε hε0 hεs hW εJ hεJ
    hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀
  have hB : 0 ≤ B₀ + B₁ * εJ := add_nonneg H.1 (mul_nonneg H.2.1 hεJ)
  obtain ⟨x, μ'⟩ := l
  dsimp only
  have hls : (0 : ℝ) < layerScale L K Ω x := layerScale_pos hL0 _
  obtain ⟨H', hH'⟩ : ∃ H' : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω), ∀ X l',
      ScaledSup.toFun (H' X) l' = ((layerScale L K Ω l'.site : ℝ) : ℂ) •
        ScaledSup.toFun (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω)
          ((torusDiffMatrix (fun l' ↦ 𝒜 (W l')) *
        H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
          ((⟨s.1, μ'⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id).submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) id) X) l' :=
    ⟨(ScaledSup.equiv (layerCurlScaling A L K N Ω)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.pi fun l' : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        ((layerScale L K Ω l'.site : ℝ) : ℂ) • ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A) l').comp
        ((ScaledSup.equiv (layerCurlScaling A L K N Ω)).toContinuousLinearMap.comp
          (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω)
            ((torusDiffMatrix (fun l' ↦ 𝒜 (W l')) *
        H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
          ((⟨s.1, μ'⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id).submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) id)))), fun _ _ ↦ rfl⟩
  have hkerH' : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w' : A)
      (l' : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖ScaledSup.toFun (H' fun j b' ↦
          (Pi.single p w' : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩) l'‖ ≤
        (B₀ + B₁ * εJ) * Real.exp (-(μ₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (layerCorner L K Ω l'.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w'‖ := by
    intro p w' l'
    have hl' : (0 : ℝ) < layerScale L K Ω l'.site := layerScale_pos hL0 _
    have hg := unitaryConj_toFun_retainedLift_sub_eq b τᵣ
      (fun x y ↦ congrArg Complex.re (htr x y)) hb W (layerCurlScaling A L K N Ω)
      (retainedBonds L N K Ω) H₀ (fun j b' ↦
        (Pi.single p w' : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b'⟩)
      l'.site μ' l'.dir
    have hk := hker (layerCurlScaling A L K N Ω) p w' ⟨l'.site, μ'⟩ l'.dir
    have h3 := (congrArg norm hg).symm.trans_le hk
    rw [hH', norm_smul, Complex.norm_real, Real.norm_of_nonneg hl'.le]
    refine (mul_le_mul_of_nonneg_left h3 hl'.le).trans_eq ?_
    field_simp
  have hSH : ∀ l' : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w) l' =
        ScaledSup.toFun (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀
          w) l' := fun l' ↦ by
    rw [retainedLift_apply, retainedLift_apply]
  have hg₀ := unitaryConj_toFun_retainedLift_sub_eq b τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W (layerCurlScaling A L K N Ω)
    (retainedBonds L N K Ω) H₀ w x μ' ν
  have key : layerScale L K Ω x * ‖ScaledSup.toFun (H' w) ⟨x, ν⟩‖ =
      layerScale L K Ω x ^ 2 * ‖ScaledSup.toFun (retainedLift (layerCurlScaling A L K N Ω) b
        (retainedBonds L N K Ω) ((torusDiffMatrix (fun l' ↦ 𝒜 (W l')) *
        H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
          ((⟨s.1, μ'⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id).submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) id) w) ⟨x, ν⟩‖ := by
    rw [hH']
    dsimp only
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hls.le]
    ring
  have hsum := layerScale_mul_norm_toFun_le_of_entry hΩ hδ ((le_max_right _ _).trans hϱ) H' hB
    hkerH' w ⟨x, ν⟩
  rw [hSH, hSH, hg₀]
  calc layerScale L K Ω x ^ 2 * ‖ScaledSup.toFun (retainedLift (layerCurlScaling A L K N Ω) b
        (retainedBonds L N K Ω) ((torusDiffMatrix (fun l' ↦ 𝒜 (W l')) *
        H₀.submatrix (fun s : (ι → ZMod (towerSize L N K)) × κ ↦
          ((⟨s.1, μ'⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι), s.2)) id).submatrix
        (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2)) id) w) ⟨x, ν⟩‖ =
        layerScale L K Ω x * ‖ScaledSup.toFun (H' w) ⟨x, ν⟩‖ := key.symm
    _ ≤ (B₀ + B₁ * εJ) * L * Cs * ‖w‖ := hsum.trans_eq (by rw [hCs])
    _ = (B₀ * L * Cs + B₁ * L * Cs * εJ) * ‖w‖ := by ring

open scoped Matrix.Norms.L2Operator in
/-- Said first: the readings of `exists_norm_retainedLift_pullbackGauge_le_of_plaquette` and of
`exists_norm_grad_retainedLift_pullbackGauge_le_of_plaquette` (the averages a READING of `Q_j(U)`;
all links of the torus; the plaquette bound in the place of (3.35), with the bound `ε_J ℓ⁻³` of the
current; `L ≥ 3`), at the depth `K` of a domain sequence.

**(46) for the lift of the constrained minimiser of the pulled form, both halves, as the operator
bound of the lift in the configuration norm of the print at the background** (T. Bałaban, CMP 102
(1985), 277, (46), p. 285, `|H B| ≤ B₀ (L^j η)⁻¹ |B|` and `|∇ H B| ≤ B₀ (L^j η)⁻² |B|` on `Ω_j`,
i.e. the operator bound of `H` into `max {|·|_{(-1)}, |∇ ·|_{(-2)}}` of (43), `∇ = ∇^η_{U₀}` the
covariant difference at the background ((19) and Sect. B, p. 281); for `H = H_π` of CMP 99 (1985),
389, (3.126), p. 420, on the retained rows): for `L ≥ 3` and `a > 0` there are `η₀, η₁ ≥ 0`,
`ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a` and the colour algebra with `b`,
`τ`, `proj`, such that on every domain sequence `Ω` of depth `K` with `N ≥ ν_*`, `ϱ ≥ ϱ_*`, at
every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`,
`0 ≤ ε_J ≤ ε_J*`, with the print's objects at the depth `K` and `H₀` the matrix of `H_π` on the
columns of the retained rows times `diag(L^{d (K - j)})`, the lift
`H = retainedLift S b (retainedBonds L N K Ω) H₀` into the covariant jet space
`S = covariantGradScaling (Pi.single · 1) W w w′` has `‖H‖ ≤ η₀ + η₁ ε_J` for all weights
`w ≤ L^{j(l)}` on the links and `w′ ≤ L^{2 j(l)}` on the pairs `(l, ν)`, `j(l)` the layer of the
link (`linkLayer`). The print's norm (43) in the fine-field variable is the equality
(`norm_ofFun_covariantGradScaling_pow_ofReal_smul_le_iff`); the weights `w ≤ ℓ(l₋)`,
`w′ ≤ ℓ(l₋)²` of the base site are among them (`layerScale_le_pow_linkLayer`). Proof:
`ScaledSup.norm_le_iff`; the values of the lift do not depend on the scaled space
(`retainedLift_apply`); `L^{j(l)} ≤ L ℓ(l₋)` (`pow_linkLayer_le_mul_layerScale`); the values by
`exists_norm_retainedLift_pullbackGauge_le_of_plaquette`, the covariant differences (the derivative
of `covariantGradScaling` at `(l, ν)`) by
`exists_norm_grad_retainedLift_pullbackGauge_le_of_plaquette`, both at the layered curl space; the
constants `L η₀ + L² η₀′`, `L η₁ + L² η₁′`. -/
theorem exists_norm_retainedLift_covariantGradScaling_le_of_plaquette [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ η₀ η₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ η₀ ∧ 0 ≤ η₁ ∧ 0 < εs ∧ 0 < εJs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εJs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L K Ω l.site ^ 3) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (wt : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) (hwt : ∀ l, 0 < wt l)
        (wd : LatticeLink (ι → ZMod (towerSize L N K)) ι × ι → ℝ) (hwd : ∀ k, 0 ≤ wd k),
        (∀ l, wt l ≤ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          K Ω l) →
        (∀ k, wd k ≤ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
          K Ω k.1) ^ 2) →
        ‖retainedLift (covariantGradScaling
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W wt hwt wd hwd) b
          (retainedBonds L N K Ω) H₀‖ ≤ η₀ + η₁ * εJ := by
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine (exists_norm_retainedLift_pullbackGauge_le_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    ha proj hproj).elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
      h.elim fun ϱs h ↦ h.elim fun νs HV ↦ ?_
  refine (exists_norm_grad_retainedLift_pullbackGauge_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun η₀' h ↦ h.elim fun η₁' h ↦ h.elim fun εs' h ↦
      h.elim fun εJs' h ↦ h.elim fun ϱs' h ↦ h.elim fun νs' HG ↦ ?_
  refine ⟨(L : ℝ) * η₀ + (L : ℝ) ^ 2 * η₀', (L : ℝ) * η₁ + (L : ℝ) ^ 2 * η₁', min εs εs',
    min εJs εJs', max (max ϱs ϱs') 1, max νs νs',
    add_nonneg (mul_nonneg hLr.le HV.1) (mul_nonneg (sq_nonneg _) HG.1),
    add_nonneg (mul_nonneg hLr.le HV.2.1) (mul_nonneg (sq_nonneg _) HG.2.1),
    lt_min HV.2.2.1 HG.2.2.1, lt_min HV.2.2.2.1 HG.2.2.2.1, fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs
      hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ wt hwt wd hwd hwtl hwdl ↦ ?_⟩
  have hϱ1 : 1 ≤ ϱ := (le_max_right _ _).trans hϱ
  have hv := (HV.2.2.2.2 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0 (hεs.trans (min_le_left _ _))
    hW εJ hεJ (hεJs.trans (min_le_left _ _)) hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀).1
  have hg := HG.2.2.2.2 N K Mc ((le_max_right _ _).trans hN) ϱ Ω hΩ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) W ε hε0 (hεs.trans (min_le_right _ _))
    hW εJ hεJ (hεJs.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀
  have hlk : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l ≤
        L * layerScale L K Ω l.site := fun l ↦
    pow_linkLayer_le_mul_layerScale hΩ.isMultiscaleGeometry hΩ.separated_of_one_le hϱ1 l
  have h1 : 0 ≤ η₁' * εJ := mul_nonneg HG.2.1 hεJ
  have h2 : 0 ≤ η₁ * εJ := mul_nonneg HV.2.1 hεJ
  have hA : 0 ≤ (L : ℝ) * (η₀ + η₁ * εJ) := mul_nonneg hLr.le (add_nonneg HV.1 h2)
  have hB : 0 ≤ (L : ℝ) ^ 2 * (η₀' + η₁' * εJ) := mul_nonneg (sq_nonneg _) (add_nonneg HG.1 h1)
  have hsplit : (L : ℝ) * η₀ + (L : ℝ) ^ 2 * η₀' + ((L : ℝ) * η₁ + (L : ℝ) ^ 2 * η₁') * εJ =
      (L : ℝ) * (η₀ + η₁ * εJ) + (L : ℝ) ^ 2 * (η₀' + η₁' * εJ) := by ring
  have hη : 0 ≤ (L : ℝ) * η₀ + (L : ℝ) ^ 2 * η₀' + ((L : ℝ) * η₁ + (L : ℝ) ^ 2 * η₁') * εJ := by
    rw [hsplit]
    exact add_nonneg hA hB
  have hle1 : (L : ℝ) * (η₀ + η₁ * εJ) ≤
      (L : ℝ) * η₀ + (L : ℝ) ^ 2 * η₀' + ((L : ℝ) * η₁ + (L : ℝ) ^ 2 * η₁') * εJ := by
    rw [hsplit]
    linarith only [hB]
  have hle2 : (L : ℝ) ^ 2 * (η₀' + η₁' * εJ) ≤
      (L : ℝ) * η₀ + (L : ℝ) ^ 2 * η₀' + ((L : ℝ) * η₁ + (L : ℝ) ^ 2 * η₁') * εJ := by
    rw [hsplit]
    linarith only [hA]
  have hSH : ∀ X, ScaledSup.toFun (retainedLift (covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W wt hwt wd hwd) b
        (retainedBonds L N K Ω) H₀ X) =
      ScaledSup.toFun (retainedLift (layerCurlScaling A L K N Ω) b (retainedBonds L N K Ω) H₀
        X) := fun X ↦ funext fun l ↦ by
    rw [retainedLift_apply, retainedLift_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ hη fun X ↦ ?_
  refine (ScaledSup.norm_le_iff (mul_nonneg hη (norm_nonneg X))).2 ⟨fun l ↦ ?_, fun k ↦ ?_⟩
  · change wt l * ‖ScaledSup.toFun (retainedLift (covariantGradScaling
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W wt hwt wd hwd) b
            (retainedBonds L N K Ω) H₀ X) l‖ ≤ _
    rw [hSH X]
    refine ((mul_le_mul_of_nonneg_right ((hwtl l).trans (hlk l)) (norm_nonneg _)).trans
      (le_of_eq (mul_assoc _ _ _))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hv (layerCurlScaling A L K N Ω) X l) hLr.le).trans ?_
    exact (mul_assoc (L : ℝ) _ _).symm.trans_le (mul_le_mul_of_nonneg_right hle1 (norm_nonneg X))
  · obtain ⟨l, ν⟩ := k
    change wd (l, ν) * ‖unitaryConj (W ⟨l.site, ν⟩)
      (ScaledSup.toFun (retainedLift (covariantGradScaling
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W wt hwt wd hwd) b
            (retainedBonds L N K Ω) H₀ X)
        ⟨l.site + Pi.single ν 1, l.dir⟩) -
      ScaledSup.toFun (retainedLift (covariantGradScaling
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W wt hwt wd hwd) b
            (retainedBonds L N K Ω) H₀ X) l‖ ≤ _
    rw [hSH X]
    have hw2 : wd (l, ν) ≤ (L : ℝ) ^ 2 * layerScale L K Ω l.site ^ 2 :=
      (hwdl (l, ν)).trans ((pow_le_pow_left₀ (pow_nonneg hLr.le _) (hlk l) 2).trans_eq
        (mul_pow _ _ 2))
    refine ((mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)).trans
      (le_of_eq (mul_assoc _ _ _))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hg (layerCurlScaling A L K N Ω) X l ν)
      (sq_nonneg _)).trans ?_
    exact (mul_assoc ((L : ℝ) ^ 2) _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right hle2 (norm_nonneg X))

end Regime

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

/-- The `2 × 2` complex matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

variable (b : Module.Basis κ ℝ (selfAdjoint 𝕄)) (τ : 𝕄 →ₚ[ℂ] ℂ)
  (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ)) ((b c : 𝕄) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : 𝕄 →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_const_univ`
(the `2 × 2` matrices; depth `K = 1`, the domains `Ω j = univ`, a domain sequence at every `M`,
`ϱ`), at the thresholds of `exists_norm_retainedLift_covariantGradScaling_le_of_plaquette`, in the
print's norm (43) at that background (the weights `L^{j(l)}` on the links and `L^{2 j(l)}` on the
pairs, `j(l)` the layer of the link).

**(46), both halves, holds at a curved background in the configuration norm of the print**: for
`L ≥ 3`, `a > 0` and directions `μ₀ < ν₀` there are `η₀, η₁ ≥ 0`, a volume, a separation, a
background `W` whose plaquette in the plane `(μ₀, ν₀)` is not `1` at any site, `ε > 0` and
`ε_J ≥ 0` such that the domains `Ω = univ` of depth `1` form a domain sequence, the plaquettes of
`W` are within `ε ℓ(p)⁻²` of `1`, its current is at most `ε_J ℓ⁻³`, and, with the print's objects
at the depth `1`, the lift of `H₀` (`retainedLift … b (retainedBonds L N 1 Ω) H₀`) into the
covariant jet space `covariantGradScaling (Pi.single · 1) W L^{j} L^{2j}` has norm at most
`η₀ + η₁ ε_J`.

Exercises: (i) premise satisfiability: the hypotheses of
`exists_norm_retainedLift_covariantGradScaling_le_of_plaquette` on the background and the objects
hold jointly at one background, with its conclusion there; its numeric regime is compiled in its
proof; (iii) non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any
site, so the covariant differences of the norm are not the flat ones) and `ε > 0` are stated in the
same example. Not (ii). NOT shown: a retained row, a nonzero `H`, `ε_J > 0`. -/
theorem retainedLift_covariantGradScaling_norm_le_curved_witness [Nonempty κ] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ η₀ η₁ : ℝ, 0 ≤ η₀ ∧ 0 ≤ η₁ ∧
    ∃ (N : ℕ) (ϱ : ℝ) (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄)
      (ε εJ : ℝ), (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧ 0 < ε ∧
      0 ≤ εJ ∧ ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)), Ω = (fun _ ↦ univ) →
      IsDomainSequence L (N + 1) 1 1 ϱ Ω ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      ∀ hΩ : IsDomainSequence L (N + 1) 1 1 ϱ Ω,
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
            (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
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
      ∀ H₀ : Matrix (levelCoordIndex ι κ L (N + 1) 1)
          ((Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer
          (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb).submatrix (fun c : levelCoordIndex ι κ L (N + 1) 1 ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (1 + 1), retainedBonds L (N + 1) 1 Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (1 - (q.1.1 : ℕ)))) →
      ‖retainedLift (covariantGradScaling
          (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) W
          (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))
            1 Ω l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
          (fun d ↦ ((L : ℝ) ^ linkLayer
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) 1 Ω d.1) ^ 2)
          (fun _ ↦ sq_nonneg _)) b
        (retainedBonds L (N + 1) 1 Ω) H₀‖ ≤ η₀ + η₁ * εJ := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_retainedLift_covariantGradScaling_le_of_plaquette b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun η₀ h ↦ h.elim fun η₁ h ↦ h.elim fun εs h ↦
      h.elim fun εJs h ↦ h.elim fun ϱs h ↦ h.elim fun νs HN ↦ ?_
  obtain ⟨W, ε, εJ, hε, hεm, hJ0, hJm, hW, hJ, hcurv⟩ :=
    exists_curved_plaquette_current_const_univ (n := towerSize L (νs + 1) 1) (L := L) hμν
      (lt_min HN.2.2.1 HN.2.2.2.1) proj
  refine ⟨η₀, η₁, HN.1, HN.2.1, νs, ϱs, W, ε, εJ, hcurv, hε, hJ0, fun Ω hΩu ↦ ?_⟩
  subst hΩu
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
      fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, hW, hJ,
    fun hΩ Qb hQb Wb hWb Q' hQ' Dm hDm Rℓ hRℓ H₀ hH₀ ↦ ?_⟩
  exact HN.2.2.2.2 (νs + 1) 1 1 (Nat.le_succ _) ϱs _ hΩ le_rfl W ε hε.le
    (hεm.trans (min_le_left _ _)) hW εJ hJ0 (hJm.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q'
    hQ' Dm hDm Rℓ hRℓ H₀ hH₀ _ _ _ _ (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)

end Witness

/-- info:
'LatticeGauge.Multiscale.unitaryConj_toFun_retainedLift_sub_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unitaryConj_toFun_retainedLift_sub_eq

/-- info:
'LatticeGauge.Multiscale.norm_torusDiffMatrix_mul_submatrix_retainedLevelBond_mul_diagonal_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_torusDiffMatrix_mul_submatrix_retainedLevelBond_mul_diagonal_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_retainedLift_pullbackGauge_single_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_grad_retainedLift_pullbackGauge_single_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.layerScale_mul_norm_toFun_le_of_entry'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms layerScale_mul_norm_toFun_le_of_entry

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_retainedLift_pullbackGauge_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_grad_retainedLift_pullbackGauge_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.pow_linkLayer_le_mul_layerScale'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pow_linkLayer_le_mul_layerScale

/-- info:
'LatticeGauge.Multiscale.exists_norm_retainedLift_covariantGradScaling_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_retainedLift_covariantGradScaling_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.retainedLift_covariantGradScaling_norm_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retainedLift_covariantGradScaling_norm_le_curved_witness

end LatticeGauge.Multiscale
