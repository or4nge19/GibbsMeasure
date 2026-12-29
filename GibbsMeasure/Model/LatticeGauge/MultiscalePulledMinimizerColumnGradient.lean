/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledWardGradient

/-!
# The covariant differences of the columns of the constrained minimiser of the pulled form

T. Bałaban, CMP 99 (1985), 389. The columns of the constrained minimiser of the pulled form are
`H_m e_c + A u - G̃ 𝒲 u` (`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`). This file
bounds their covariant differences at the print's objects, one power of the scale below the values
(`exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`), with hypotheses on the
background's plaquettes and current only.

* `norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection`: the differences of a column of the
  constrained minimiser of the pulled form are at most those of the density kernel plus those of
  `A u` and `G̃ 𝒲 u` on the solutions of `u = s + Θ u` (abstract matrices on the torus);
* `mul_mul_add_add_le_mul_mul_mul`: the constant of a column;
* `exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`:
  `‖D_{μ'} (H_π diag(m) e_c)(·, ν)(x)‖ ≤ (C₀ + C₁ ε_J) m_c^{-d} ℓ(x)⁻¹ e^{-(μ/256) D(x, a_c)}` at
  every rate `μ ≤ μ₀`, uniformly in `ε ≤ ε_*` and `ε_J ≤ ε_J*`;
  `grad_pullbackGauge_constrainedMinimizer_single_le_curved_witness`: its hypotheses
  together at a curved background.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypotheses on the background are the plaquettes, in the
place of (3.35), and the bound `ε_J ℓ⁻³` of the current; the averages of the `1`-forms are a
READING of `Q_j(U)` of (3.15); the data are normalised by `m = L^{j}`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.133), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Layer

variable {n : ℕ} [NeZero n]

/-- **The covariant differences of a column of the constrained minimiser of the pulled form, from
the density kernel and the Ward correction** (the gradient form of
`norm_euclideanField_mul_mulVec_le_add_of_wardCorrection`; the differences of the print's `H` of
T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420, reduced to its two terms, on the whole torus):
with the objects and the hypotheses of `exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`,
`H_p = H + (P - K Δ P) N (Δ P)ᴴ H` and a matrix `Dg` on the site fields (in the application the
covariant differences), if the `ν`-component of `H_m g` has `‖(Dg (H_m g)(·, ν))(x, μ')‖ ≤ B₀(x)`
and every solution `u` of `u = s + Θ u` with the source `s = 𝒲ᴴ H_m g` has
`‖(Dg (A u)(·, ν))(x, μ')‖ + ‖(Dg (G̃ 𝒲 u)(·, ν))(x, μ')‖ ≤ B₁(x)`, then
`‖(Dg (H_p diag(m) g)(·, ν))(x, μ')‖ ≤ B₀(x) + B₁(x)`. Proof:
`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`, the linearity of the components and of
`Dg`, and the triangle inequality. -/
theorem norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection {C : Type*} [Fintype C]
    [DecidableEq C]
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
    (g : C → ℂ) (B₀ B₁ : (ι → ZMod n) → ℝ)
    (hH₀ : ∀ x ν μ', ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
      (Hm *ᵥ g) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩) (x, μ')‖ ≤ B₀ x)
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
      ∀ x ν μ', ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) ((s.1, ν), s.2)) (x, μ')‖ +
        ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨((s.1, ν), s.2), Or.inl (mem_univ _)⟩)
            (x, μ')‖ ≤
        B₁ x)
    (x : ι → ZMod n) (ν μ' : ι) :
    ‖euclideanField (Dg *ᵥ fun s : (ι → ZMod n) × κ ↦
      ((Hp * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g) ((s.1, ν), s.2)) (x, μ')‖ ≤
      B₀ x + B₁ x := by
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
  rw [hcomp, mulVec_add, mulVec_sub, euclideanField_add, euclideanField_sub]
  exact (norm_add_le _ _).trans
    (add_le_add (hH₀ x ν μ') ((norm_sub_le _ _).trans (hW u hu x ν μ')))

end Layer

/-- **The constant of the covariant differences of a column of the constrained minimiser of the
pulled form**: with `z = y`, `0 ≤ ε_J ≤ ε_J*` and nonnegative `C₄`, `C_B`, `M`, `y`, `e`,
`C (y M) (E e) + (C₃ (C_B ε_J M + C_B′ ε_J M) z e + C₄ ε_J (C_B ε_J M) z e) ≤
(C E + (C₃ (C_B + C_B′) + C₄ ε_J* C_B) ε_J) M y e` (the density kernel at the constant `C`, the two
terms of the Ward correction on the solution with the source `C_B ε_J M ℓ⁻¹ e` and its covariant
differences `C_B′ ε_J M ℓ⁻² e`). -/
theorem mul_mul_add_add_le_mul_mul_mul {C y M E e C₃ CB CB' C₄ εJ εJs z : ℝ} (hz : z = y)
    (hC₄ : 0 ≤ C₄) (hCB : 0 ≤ CB) (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs) (hM : 0 ≤ M) (hy : 0 ≤ y)
    (he : 0 ≤ e) :
    C * (y * M) * (E * e) + (C₃ * (CB * εJ * M + CB' * εJ * M) * z * e +
        C₄ * εJ * (CB * εJ * M) * z * e) ≤
      (C * E + (C₃ * (CB + CB') + C₄ * εJs * CB) * εJ) * M * y * e := by
  rw [hz]
  have h : C₄ * εJ * (CB * εJ * M) * y * e ≤ C₄ * εJs * (CB * εJ * M) * y * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hεJs hC₄) (mul_nonneg (mul_nonneg hCB hεJ) hM)) hy) he
  exact (add_le_add le_rfl (add_le_add le_rfl h)).trans_eq (by ring)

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
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current (no bound of `D⋆ ∂` of the represented
background is assumed: `exists_norm_grad_torusDiffMatrix_inv_landau_le_of_current`); `L ≥ 3`; the
data are normalised by `m = L^{j}`.

**The covariant differences of the columns of the constrained minimiser of the pulled form at the
print's objects, with the rate and the constants chosen before the plaquette constant and the
constant of the current** (the gradient part of the bound of the constrained minimiser `H` of the
pulled form `G⁻¹ = Δ_π + D R D* + Q* a Q`, T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420; the
print bounds `H₀` in (3.133), p. 422): for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every
rate `0 < μ ≤ μ₀` there are `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`,
`L`, `a`, `μ` and the colour algebra with `b`, `τ`, `π`, bound before the volume, the depth, the
geometry, the separation and the background, such that at every background with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with `Qb`,
`Wb`, `Q'`, `D`, `R` the print's objects of
`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`,
for every bond-colour `c` with anchor `a_c`, every site `x` and directions `ν`, `μ'`:
`‖D_{μ'} (H_π diag(m) e_c)(·, ν)(x)‖ ≤ (C₀ + C₁ ε_J) m_c^{-d} ℓ(x)⁻¹ e^{-(μ/256) D(x, a_c)}`,
`H_π = H(G, Qb)`, `m_c = L^{j(c)}`: one power of the scale below the value bound
`exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`. Proof:
`H_π = H + (P - K Δ P) N (Δ P)ᴴ H` (`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`) and
`norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection` with `H` and `K` read on the bonds of
the torus (`submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq`); the covariant
differences of the density kernel by
`exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` (its rate `λ₁ ≥ μ/256`, read
at the site by `exp_neg_mul_layerDist_layerCorner_le`), the source `𝒲ᴴ H_m e_c` and its covariant
differences by `exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le` and
`exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le`, the Ward correction on the solution by
`exists_norm_grad_wardCorrection_hessianCurlDefect_le`, and `mul_mul_add_add_le_mul_mul_mul`:
`μ₀ = min(μ₀(columns), μ₀(their differences), μ₀(correction), 256 λ₁)`,
`C₀ = C e^{(μ/256) d}`, `C₁ = C₃ (C_B + C_B′) + C₄ ε_J* C_B`. -/
theorem exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₀ C₁ εs εJs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 < εs ∧ 0 < εJs ∧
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
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (x : ι → ZMod (towerSize L N K)) (ν μ' : ι),
        ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
          fun s : (ι → ZMod (towerSize L N K)) × κ ↦
          ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2)) (x, μ')‖ ≤
          (C₀ + C₁ * εJ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            (layerScale L k Ω x)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ)
    hL ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun ν₀ hD2 ↦ ?_
  refine (exists_norm_grad_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb
    (ι := ι) (κ := κ) hL ha).elim fun lam₁ h ↦ h.elim fun C hH₁ ↦ ?_
  refine hH₁.2.2.elim fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b τ htr hb (ι := ι)
    hL ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_rate_norm_grad_gaugeDefect_conjTranspose_column_le b τ htr hb (ι := ι) hL ha
    proj hproj).elim fun μ₃ h₃ ↦ ?_
  refine (exists_norm_grad_wardCorrection_hessianCurlDefect_le b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₄ h₄ ↦ ?_
  have hlam₁ := hH₁.1
  have hC := hH₁.2.1
  refine ⟨min (min μ₂ μ₃) (min μ₄ (256 * lam₁)), lt_min (lt_min h₂.1 h₃.1)
    (lt_min h₄.1 (mul_pos (by norm_num) hlam₁)), fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun CB h ↦ h.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  refine (h₃.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun CB' h ↦ h.elim fun εs₃ h ↦ h.elim fun ϱs₃ h ↦ h.elim fun νs₃ H₃ ↦ ?_
  refine (h₄.2 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))).elim
    fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun εs₄ h ↦ h.elim fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦
      h.elim fun νs₄ H₄ ↦ ?_
  have hμl : μ / 8 / 32 ≤ lam₁ := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  have hμ8 : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hCB := H₂.1
  have hCB' := H₃.1
  have hC₃ := H₄.1
  have hC₄ := H₄.2.1
  have hεJs₄ := H₄.2.2.2.1
  refine ⟨C * Real.exp (μ / 8 / 32 * Fintype.card ι), C₃ * (CB + CB') + C₄ * εJs₄ * CB,
    min (min ε₁ εs₁) (min εs₂ (min εs₃ εs₄)), εJs₄, max (max ϱ₀ ϱs₁) (max ϱs₂ (max ϱs₃ ϱs₄)),
    max (max ν₀ νs₁) (max νs₂ (max νs₃ νs₄)), mul_nonneg hC (Real.exp_pos _).le,
    add_nonneg (mul_nonneg hC₃ (add_nonneg hCB hCB')) (mul_nonneg (mul_nonneg hC₄ hεJs₄.le) hCB),
    lt_min (lt_min hD2.1 H₁.1) (lt_min H₂.2.1 (lt_min H₃.2.1 H₄.2.2.1)), hεJs₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ c x ν μ' ↦ ?_⟩
  have hN₀ : ν₀ ≤ N := (le_max_left ν₀ νs₁).trans ((le_max_left _ _).trans hN)
  have hN₁ : νs₁ ≤ N := (le_max_right ν₀ νs₁).trans ((le_max_left _ _).trans hN)
  have hN₂ : νs₂ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hN₃ : νs₃ ≤ N :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hN)
  have hN₄ : νs₄ ≤ N :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hN)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left ϱ₀ ϱs₁).trans ((le_max_left _ _).trans hϱ)
  have hϱ₁ : ϱs₁ ≤ ϱ := (le_max_right ϱ₀ ϱs₁).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱs₂ ≤ ϱ := (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ₃ : ϱs₃ ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hϱ)
  have hϱ₄ : ϱs₄ ≤ ϱ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans ((le_max_right _ _).trans hϱ)
  have hε₁ : ε ≤ ε₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεs₁ : ε ≤ εs₁ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεs₂ : ε ≤ εs₂ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs₃ : ε ≤ εs₃ :=
    hεs.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεs₄ : ε ≤ εs₄ :=
    hεs.trans (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _))
  have hD2' := hD2.2 N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₁ (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    Dm hDm Rℓ hRℓ _ rfl _ rfl
  refine hD2'.1.elim fun N₁ hNe ↦ ?_
  have hid := hD2'.2 N₁ hNe
  have hcol := H₂.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hεs₂ hW εJ hεJ hJ Qb hQb c
  have hcolg := H₃.2.2 N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hεs₃ hW εJ hεJ hJ Qb hQb c
  have H4 := H₄.2.2.2.2 N K k Ω hgeom hkK hN₄ ϱ hϱ₄ hsep W ε hε0 hεs₄ hW εJ hεJ hεJs hJ Qb hQb
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
  have H1 := H₁.2 N K k Ω hgeom hkK hN₁ ϱ hϱ₁ hsep W ε hε0 hεs₁ hW Qb hQb c.1 (Pi.single c 1)
    (fun r hr ↦ Classical.byContradiction fun h ↦
      hr (Pi.single_eq_of_ne (fun e ↦ h (congrArg Prod.fst e)) 1))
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
  refine (norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection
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
    (fun x' ↦ C * ((layerScale L k Ω x')⁻¹ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
      (Real.exp (μ / 8 / 32 * Fintype.card ι) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))))))
    (fun x' ↦ C₃ * (CB * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ +
          CB' * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        layerScale L k Ω x' ^ (-1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) +
      C₄ * εJ * (CB * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        layerScale L k Ω x' ^ (-1 : ℤ) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))))
    (fun x' ν' μ'' ↦ ((H1 x' ν' μ'').trans_eq (by rw [hs1, mul_one])).trans
      (mul_le_mul_of_nonneg_left (exp_neg_mul_layerDist_layerCorner_le hgeom hμ8 hμl x' _)
        (mul_nonneg hC (mul_nonneg (inv_nonneg.2 (layerScale_pos hL0 x').le) hm))))
    (fun u hu x' ν' μ'' ↦ (H4 u _ _ _ hu hcol hcolg x' ν' μ'').elim fun h1 h2 ↦ add_le_add h1 h2)
    x ν μ').trans ?_
  exact mul_mul_add_add_le_mul_mul_mul (_root_.zpow_neg_one _) hC₄ hCB hεJ hεJs hm
    (inv_nonneg.2 (layerScale_pos hL0 x).le) (Real.exp_pos _).le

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

**The hypotheses of `exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`
on the background hold together at a curved background, and its conclusion holds there**
for every bond-colour,
site and pair of directions, with the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature, `ε > 0` and a coarse bond are stated in the same example. Not (ii).
NOT shown: `ε_J > 0`, a nonzero column, or a lower bound. -/
theorem grad_pullbackGauge_constrainedMinimizer_single_le_curved_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ C₀ C₁ : ℝ, 0 < μ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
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
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) (((ι →
        ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ, Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^
        (Fintype.card ι * (r.1.1.1.1 : ℕ)) * LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 -
        r.1.1.1.1)) (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1)) (⟨towerIndex L (N + 1) 1
        (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))) → ∀ Wb : Matrix
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) (LevelBond (univ :
        Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ, Wb = diagonal (fun r : LevelBond
        univ L 1 Ω × κ ↦ ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) → ∀ Q' : Matrix
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ, Q' =
        cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)
        → ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) {x : (ι → ZMod (towerSize L (N
        + 1) 1)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ, D =
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val → ∀ Rℓ : Matrix {x : (ι → ZMod
        (towerSize L (N + 1) 1)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} {x
        : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N +
        1) 1)))} ℂ, Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a → ∀ (c :
        LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) (x : ι → ZMod
        (towerSize L (N + 1) 1)) (ν μ' : ι), ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
        fun s : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦ ((constrainedMinimizer
        (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ((s.1, ν), s.2)) (x, μ')‖ ≤ (C₀ +
        C₁ * εJ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * (layerScale L 1 Ω x)⁻¹ *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single
        μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1
        then c.1.1.1.2 else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod
        (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le
    b τ htr hb (ι := ι) (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C₀ h' ↦ h'.elim fun C₁ h' ↦
    h'.elim fun εs h' ↦ h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.2.2.1 H.2.2.2.1) proj
  exact ⟨μ, C₀, C₁, h.1, H.1, H.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0 (hJs'.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_grad_euclideanField_mul_mulVec_le_add_of_wardCorrection

/-- info:
'LatticeGauge.Multiscale.mul_mul_add_add_le_mul_mul_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mul_mul_add_add_le_mul_mul_mul

/-- info:
'LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_grad_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le

/-- info:
'LatticeGauge.Multiscale.grad_pullbackGauge_constrainedMinimizer_single_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.grad_pullbackGauge_constrainedMinimizer_single_le_curved_witness
