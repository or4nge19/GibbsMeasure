/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementValueGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementValueAPriori

/-!
# The solution operator `N₀` and the values of the terms of the print's `G` at the carrier objects

T. Bałaban, CMP 99 (1985), 389. The print's `G` (below (3.122), p. 420) is read from
`G₀ = (Δ + D R D* + Q* a Q)⁻¹` through a two-sided inverse `N₀` of `R - Θ₀` on the corner of the
Landau projection `R`, `Θ₀ = Pᴴ 𝒲 - 𝒲ᴴ G₀ 𝒲`, `P = D G′ R`, `𝒲 = Δ P`
(`inv_gaugeComplementHessian_add_mulVec_eq`). Here the solutions of `u = s + Θ₀ u` are bounded
in the weighted sup norms `Y_p` for a uniformly averaging frame and rows in the class. The bounds
of `G₀` and `𝒲ᴴ` are in `MultiscaleGaugeComplementValueGreen`, the a priori bound in
`MultiscaleGaugeComplementValueAPriori`. Each class theorem is followed by its instance at the
carrier's objects (an `example`). The curved joint witnesses are in
`MultiscaleGaugeComplementValueWitness`.

* `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub`: the a priori bound with the rate and
  the constants chosen before the plaquette constant and the current constant (the regime
  discharged), print-uniform;
* `exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq`: with the same constants, the bound of
  every two-sided `N₀` on the range of `R` (`N₀ (R x)` solves `u = R x + Θ₀ u`).

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the smallness of the current as in the class of rows; the averages of the
`1`-forms are a READING of `Q_j(U)` of (3.15).

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.111)–(3.132), pp. 417–422.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- **The solution operator on the range of an idempotent solves the fixed-point equation**: for an
idempotent `R` (`R R = R`) and `N` with `(R - Θ) N = R` and `N (R - Θ) = R`, the field
`t = N (R x)` solves `t = R x + Θ t` for every `x`. Proof: `N R = N (R - Θ) N = R N`, so
`R t = R N R x = N R R x = t`, and `(R - Θ) t = R R x = R x`. -/
theorem _root_.Matrix.mulVec_mulVec_eq_add_mulVec_of_sub_mul_eq {σ 𝕜 : Type*} [Fintype σ]
    [Ring 𝕜] {R Θ N : Matrix σ σ 𝕜} (hRR : R * R = R) (h₁ : (R - Θ) * N = R)
    (h₂ : N * (R - Θ) = R) (x : σ → 𝕜) :
    N *ᵥ (R *ᵥ x) = R *ᵥ x + Θ *ᵥ (N *ᵥ (R *ᵥ x)) := by
  have hNR : N * R = R * N :=
    calc N * R = N * ((R - Θ) * N) := by rw [h₁]
      _ = N * (R - Θ) * N := (Matrix.mul_assoc _ _ _).symm
      _ = R * N := by rw [h₂]
  have hfix : R *ᵥ (N *ᵥ (R *ᵥ x)) = N *ᵥ (R *ᵥ x) := by
    have e : R * (N * R) = N * R := by rw [hNR, ← Matrix.mul_assoc, hRR]
    simp only [mulVec_mulVec, e]
  have h3 : (R - Θ) *ᵥ (N *ᵥ (R *ᵥ x)) = R *ᵥ x := by
    have e : (R - Θ) * (N * R) = R := by rw [← Matrix.mul_assoc, h₁, hRR]
    simp only [mulVec_mulVec, e]
  rw [sub_mulVec, hfix] at h3
  exact sub_eq_iff_eq_add.1 h3

/-- **The field `N₀ (R x)` solves `u = s + Θ₀ u` in the functional form, read on the sites** (the
solution operator `N₀` through which the print's `G`, T. Bałaban, CMP 99 (1985), 389, below
(3.122), p. 420, is read from `G₀`; on the whole torus): with `R`, `G′`, `Δ`, `D`,
`P = D_univ (G′_univ)⁻¹ R` as in `gaugeDefect_sub_eq_submatrix_mulVec`, `R² = R`, a matrix `G̃` on
the bonds of `univ` whose reading on the links is `G`, and `N₀` with `(R - Θ₀) N₀ = R` and
`N₀ (R - Θ₀) = R`, `Θ₀ = Pᴴ (Δ P) - (Δ P)ᴴ G (Δ P)`: for every `x`, the fields `u = N₀ (R x)` and
`s = R x`, read on the sites, solve `u = s + Θ₀ u` with `Θ₀` in the functional form of
`exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette` (`G̃` in the place of `T_c⁻¹`).
Proof: `Matrix.mulVec_mulVec_eq_add_mulVec_of_sub_mul_eq`, `gaugeDefect_sub_eq_submatrix_mulVec`
and the reindexing `Matrix.submatrix_mulVec_equiv`. -/
theorem mulVec_mulVec_eq_add_gaugeDefect_sub_of_sub_mul_eq {n : ℕ} [NeZero n]
    (Rl Gon N₀ : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs Gl : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (hR : Rlᴴ = Rl) (hRR : Rl * Rl = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (hGl : Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) = Gl)
    (h₁ : (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * Gl * (Hs * P))) * N₀ = Rl)
    (h₂ : N₀ * (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * Gl * (Hs * P))) = Rl)
    (x : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (u : (ι → ZMod n) × κ → ℂ)
    (hu : u = fun w : (ι → ZMod n) × κ ↦ (N₀ *ᵥ (Rl *ᵥ x)) ⟨w, mem_univ _⟩) :
    u = (fun w : (ι → ZMod n) × κ ↦ (Rl *ᵥ x) ⟨w, mem_univ _⟩) + (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) := by
  rw [gaugeDefect_sub_eq_submatrix_mulVec Rl Gon G' Hs D Ds P Gt hR hG hH hDs hGon hP u, hGl]
  have hfix := Matrix.mulVec_mulVec_eq_add_mulVec_of_sub_mul_eq hRR h₁ h₂ x
  have hsub : (Pᴴ * (Hs * P) - (Hs * P)ᴴ * Gl * (Hs * P)).submatrix
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) *ᵥ
        (fun w : (ι → ZMod n) × κ ↦ (N₀ *ᵥ (Rl *ᵥ x)) ⟨w, mem_univ _⟩) =
      fun w : (ι → ZMod n) × κ ↦
        ((Pᴴ * (Hs * P) - (Hs * P)ᴴ * Gl * (Hs * P)) *ᵥ (N₀ *ᵥ (Rl *ᵥ x))) ⟨w, mem_univ _⟩ :=
    submatrix_mulVec_equiv (Pᴴ * (Hs * P) - (Hs * P)ᴴ * Gl * (Hs * P))
      (fun w : (ι → ZMod n) × κ ↦ (N₀ *ᵥ (Rl *ᵥ x)) ⟨w, mem_univ _⟩)
      (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (Equiv.subtypeUnivEquiv fun v : (ι → ZMod n) × κ ↦ mem_univ v.1).symm
  subst hu
  rw [hsub]
  funext w
  exact congrFun hfix ⟨w, mem_univ _⟩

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
/-- **The a priori bound of `N₀ = (1 - Θ₀)⁻¹` for a uniformly averaging frame and rows in the
class, with the rate and the constants chosen before the plaquette constant** (`Θ₀`, `T_c` as in
`exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette`; all links of the torus; the
current bounded by `ε_J ℓ⁻³` with the threshold of the plaquette constant): for `Φ` uniformly
averaging at `Ad`, `L ≥ 2`, `a > 0`, `|p - 1| ≤ 3`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such
that for every `0 < μ ≤ μ₀` there are `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*`, bound before the
volume, the depth, the geometry, the separation, the background and the rows, such that for every
order, contour choice and `Qb` in `IsLevelBondRows` at the kernel of `Φ`, `R`, `|q| ≤ q₀` and
`K_Q`, every solution of `u = s + Θ₀ u` with `‖s(y)‖ ≤ A ℓ(y)^p e^{-(μ/256) D(y, c₀)}` has
`‖u(z)‖ ≤ 2 A ℓ(z)^p e^{-(μ/256) D(z, c₀)}`. Proof: that theorem at the row parameter `q₀` of
`exists_pos_rowsBudget_smallness` (`IsLevelBondRows.mono`), its regime discharged as in
`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_sub`; the current by
`exists_pos_forall_add_mul_sq_mul_le_half` at the rate `μ / 8`. -/
theorem exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
        u = s + (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W
                              * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ (torusDiffMatrix (fun l ↦ 𝒜
                                  (W l)) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
                                          a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦ ((multiscaleLandauProjection univ L k Ω
                (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
                    *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) *ᵥ fun y ↦
                  ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l))
                      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹ *ᵥ
                          ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
            fun l' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
              fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦
                ((torusHessianMatrix b τᵣ W
                    * torusDiffMatrix (fun l ↦ 𝒜 (W l))) *ᵥ ((multiscaleOperator L k Ω (fun l ↦ 𝒜
                        (W l)) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)⁻¹
                            *ᵥ fun q : (ι → ZMod (towerSize L N
                                K)) × κ ↦
                  ((multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k
                      Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) *ᵥ fun
                          y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
        (∀ y, ‖euclideanField s y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hd : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hL1 : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by omega)
  refine (exists_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub_of_plaquette b τ htr hb hL ha hΦ hγ
    hε₁ hC₀ proj hproj p hp R hR hKQ).elim fun Cρ h ↦ h.elim fun cH hX ↦ ?_
  have hCρ := hX.1
  have hcH := hX.2.1
  refine hX.2.2.elim fun K₀ h ↦ h.elim fun c_p h ↦ h.elim fun δ h ↦ h.elim fun c_g h ↦
    h.elim fun c_K h ↦ h.elim fun lam h ↦ h.elim fun lamK h ↦ h.elim fun K₀' h ↦
    h.elim fun c_g' h ↦ h.elim fun c_K' h ↦ h.elim fun lam' h ↦ h.elim fun lamK' h ↦
    h.elim fun C₁ h ↦ h.elim fun C₂ h ↦ h.elim fun lam₀ hY ↦ ?_
  have hK₀ := hY.1
  have hcp := hY.2.1
  have hδ := hY.2.2.1
  have hcg := hY.2.2.2.1
  have hcK := hY.2.2.2.2.1
  have hlam := hY.2.2.2.2.2.1
  have hlamK := hY.2.2.2.2.2.2.1
  have hK₀' := hY.2.2.2.2.2.2.2.1
  have hcg' := hY.2.2.2.2.2.2.2.2.1
  have hcK' := hY.2.2.2.2.2.2.2.2.2.1
  have hlam' := hY.2.2.2.2.2.2.2.2.2.2.1
  have hlamK' := hY.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₁ := hY.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hC₂ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hlam₀ := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have H := hY.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨ν, ϱν, hν, hνl, hνK, hϱν1, Hν⟩ :=
    exists_rate_forall_log_div_sub_one_le hd hL1 (lt_min hlam hlam') (lt_min hlamK hlamK')
  have hK4 : 0 < min (4 * K₀)⁻¹ (4 * K₀')⁻¹ :=
    lt_min (inv_pos.2 (by positivity)) (inv_pos.2 (by positivity))
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκν' := layerSumConst_pos (Fintype.card ι) L (by omega) hν
  obtain ⟨qr, ε₅, hqr, hε₅, HR⟩ := exists_pos_rowsRightInverse_smallness (Fintype.card ι) L
    R ν Cρ
  obtain ⟨q₂, ε₃, B₀, hq₂, hq₂r, hε₃, hB₀, HQ⟩ := exists_pos_rowsBudget_smallness ha.le
    (X := 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
      Real.exp (ν * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2)
    (by positivity) (γ := (L : ℝ) * √(Fintype.card κ)) (by positivity) hK4 hcH (le_refl (0 : ℝ))
    hqr
  refine (H q₂ hq₂).elim fun εP h ↦ h.elim fun ϱP h ↦ h.elim fun νP hZ ↦ ?_
  have hεP := hZ.1
  have H' := hZ.2
  have hεc : 0 < min (min εP ε₃) ε₅ := lt_min (lt_min hεP hε₃) hε₅
  have hYB : 0 ≤ (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hYB' : 0 ≤ (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K' * layerSumConst (Fintype.card ι) L ν) := by positivity
  have hP : 0 ≤ Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν) := by positivity
  obtain ⟨t, ht0, ht1, htν, HB⟩ := exists_pos_decayRate_smallness (Fintype.card ι)
    (M := min ((4 * K₀)⁻¹ / 4) ((4 * K₀')⁻¹ / 4)) (ε₀ := min (min εP ε₃) ε₅)
    (e₀ := cH * min (min εP ε₃) ε₅) (β := 4 * Fintype.card ι * (L : ℝ) ^ 2) (C := Cρ)
    (P := Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν))
    (Y := (√(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + ν) * (((R : ℝ) + 1) * L +
          Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν)) ^ 2 +
      ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
        (c_g' * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K' * layerSumConst (Fintype.card ι) L ν)))
    (γ := (L : ℝ) * √(Fintype.card κ))
    (δ := Real.exp (2 * ν * ((R : ℝ) * L +
      2 * Fintype.card ι)))
    (δ' := layerSumConst (Fintype.card ι) L ν) hν
    (lt_min (div_pos (inv_pos.2 (by positivity)) four_pos)
      (div_pos (inv_pos.2 (by positivity)) four_pos))
    hεc.le (mul_nonneg hcH hεc.le) (by positivity) hCρ hP (by positivity) (by positivity)
    (by positivity) hκν
  have hR := HR _ hεc.le (min_le_right _ _)
  obtain ⟨cs, Hcs⟩ := exists_forall_rowsRightInverseEnergy_le (Fintype.card ι) L hCρ ha hq₂.le
    (Real.sqrt_nonneg _) (lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hq₂r (Real.sqrt_nonneg _))) hR)
  have hcs : 0 < cs := (Hcs 0 le_rfl hεc.le).2.1.trans_le (Hcs 0 le_rfl hεc.le).2.2
  have hκt := layerSumConst_pos (Fintype.card ι) L (by omega) (half_pos ht0)
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : ℝ, y₀ = √(2 * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp ((t / 2 + ν) * (((R : ℝ) + 1) * L +
        Fintype.card ι)) * ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L ν) :=
    ⟨_, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℝ, a₀ = 2 * (4 * K₀') * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (t / 2) := ⟨_, rfl⟩
  have hy₀0 : 0 < y₀ := by
    rw [hy₀]
    positivity
  have ha₀0 : 0 < a₀ := by
    rw [ha₀]
    positivity
  have hZ0 : 0 < y₀ ^ 2 * a₀ := by positivity
  have htS : 0 < min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    lt_min (by positivity) (div_pos (by positivity) (by positivity))
  refine ⟨min t (min (δ / 8) (min (ν / 2) (min (4 * min (t / 2 / 2)
      (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀)))) (256 * lam₀)))),
    lt_min ht0 (lt_min (by positivity) (lt_min (half_pos hν) (lt_min (by positivity)
      (by positivity)))), fun μ hμ hμ₀ ↦ ?_⟩
  have hμt : μ ≤ t := hμ₀.trans (min_le_left _ _)
  have hμδ : μ ≤ δ / 8 := hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hμν : μ ≤ ν / 2 :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hμS : μ ≤ 4 * min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))) :=
    hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hμl : μ ≤ 256 * lam₀ := hμ₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hμ8 : 0 < μ / 8 := div_pos hμ (by norm_num)
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L (μ / 4)
  obtain ⟨εJs, hεJs, HJ⟩ := exists_pos_forall_add_mul_sq_mul_le_half hC₁ hC₂
    (Real.exp ((μ / 8 / 32 + μ / 8 / 32) * Fintype.card ι) *
      (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) * (1 + √(Fintype.card ι)
      * (2 / (4 * K₀)⁻¹ *
          Real.exp (2 * Fintype.card ι * t)) *
          (√a * KQ * √((L : ℝ) ^ (Fintype.card ι + 2)) *
              √(2 * a * (1 + q₂ ^ 2 * (L : ℝ) ^ 2)) *
              Real.exp (2 * μ * (((R : ℝ) + 1) * L
                  + Fintype.card ι)) *
              (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L ν *
                Real.exp (ν * (((R : ℝ) + 1) * L
                    + Fintype.card ι))) +
            c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) *
            (c_K * layerSumConst (Fintype.card ι) L ν) *
            (c_g * L * layerSumConst (Fintype.card ι) L ν) *
            layerSumConst (Fintype.card ι) L μ ^ 2 + a) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι
              + 2))) *
        (L : ℝ) ^ (p - 1).natAbs * layerSumConst (Fintype.card ι) L (μ / 8 / 64)))
  obtain ⟨ε₄, B₄, hε₄, hB₄, HS⟩ := exists_pos_bootstrapSmallness_local_le hcp hκμ
    (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (L : ℝ)) hCρ
    (Nat.cast_nonneg (Fintype.card κ)) (Real.sqrt_nonneg (Fintype.card κ)) hcH (le_refl (0 : ℝ))
    (x := μ / 4 * (2 * Fintype.card ι + 2))
    (y := μ / 4 * ((R : ℝ) * L + 2 * Fintype.card ι))
  refine ⟨min (min (min εP ε₃) ε₅) (min ε₄ εJs),
    max (max (max ϱP ϱν) (max (1 + 16 * Fintype.card ι * Real.log L / μ)
        (1 + 4 * Fintype.card ι * Real.log L / (μ / 8))))
      (max (max (max (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 2))
          (1 + 4 * Fintype.card ι * Real.log L / (t / 2)))
        (max (1 + 2 * |1 - (Fintype.card ι : ℝ) / 2| * Real.log L /
            min (t / 2 / 2) (Real.exp 1 * (t / 2) / (4 * cs * (y₀ ^ 2 * a₀))))
          (1 + 2 * 8 * Real.log L / (μ / 4))))
        (max (max (1 + 2 * 8 * Real.log L / (μ / 16))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 4 / 2)))
          (max (1 + 2 * 3 * Real.log L / (μ / 8 / 32))
            (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 64))))),
    q₂, νP, lt_min hεc (lt_min hε₄ hεJs), hq₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hεs hW εJ hεJ0 hεJs' hJ q hq Qb hQb ↦
      ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨⟨hϱP, hϱν⟩, hϱμ, hϱ8⟩, ⟨⟨hϱH, hϱ'⟩, hϱS, hϱ8θ⟩, ⟨hϱ8G, hϱG⟩, hϱ3, hϱ64⟩ := hϱ
  have hε' : ε ≤ min (min εP ε₃) ε₅ := hεs.trans (min_le_left _ _)
  have hεP' : ε ≤ εP := hε'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ ε₃ := hε'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄' : ε ≤ ε₄ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεJ' : εJ ≤ εJs := hεJs'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hϱ1 : 1 < ϱ := hϱν1.trans_le hϱν
  obtain ⟨hθ, hcondν⟩ := Hν ϱ hϱν
  obtain ⟨hθμ, hcondμ⟩ := Multiscale.bootstrap_rate_conditions_of_one_add_le hd hL1 hμ hϱμ
  have hcond8 := counting_le_of_one_add_le (Fintype.card ι) hμ8 hϱ8
  have hcH8 := counting_le_of_one_add_le (Fintype.card ι) (half_pos hμ8) hϱH
  have hcond' := counting_le_of_one_add_le (Fintype.card ι) (half_pos ht0) hϱ'
  have hθS := mul_log_div_sub_one_le_half_of_one_add_le htS hϱ1 hϱS
  have h8a : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ four_pos) hϱ1 hϱ8θ).trans_eq
      (by ring)
  have h8G : 8 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 4 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ (by norm_num)) hϱ1 hϱ8G).trans_eq
      (by ring)
  have hcG := counting_le_of_one_add_le (Fintype.card ι)
    (div_pos (div_pos hμ8 four_pos) two_pos) hϱG
  have h3 : 3 * (Real.log L / (ϱ - 1)) ≤ μ / 8 / 64 :=
    (mul_log_div_sub_one_le_half_of_one_add_le (div_pos hμ8 (by norm_num)) hϱ1 hϱ3).trans_eq
      (by ring)
  have hc64 := counting_le_of_one_add_le (Fintype.card ι) (div_pos hμ8 (by norm_num)) hϱ64
  have hHc := Hcs ε hε0 hε'
  have hst := min_div_four_mul_mul_le_of_le (half_pos ht0).le hHc.2.1 hHc.2.2 hZ0
  have hμ8C := (show μ / 8 ≤ min (t / 2 / 2) (Real.exp 1 * (t / 2) /
      (4 * cs * (y₀ ^ 2 * a₀))) / 2 by linarith only [hμS]).trans
    (div_le_div_of_nonneg_right hst (by norm_num))
  have hrH := min_eq_left hμ8C
  have key := H' N K k Ω hgeom hkK hN ϱ hϱP hsep o ho ho' F hF W ε hε0 hεP' hW ν hν
    (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) (hνl.trans (min_le_right _ _))
    (hνK.trans (min_le_right _ _)) hθ hcondν
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_left _ _))
    (by simpa only [zero_mul, add_zero] using
      (HQ ε 0 hε0 hε₃' le_rfl hB₀.le).trans (min_le_right _ _))
    t ht0 ht1 htν
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_right hYB') _)
      (min_le_left _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    (decayBudget_le_of_le ht0.le hP (add_le_add_right (le_add_of_nonneg_left hYB) _)
      (min_le_right _ _) (HB ε (cH * ε) hε0 hε' (mul_nonneg hcH hε0)
        (mul_le_mul_of_nonneg_left hε' hcH)))
    μ hμ hμt (by linarith only [hμδ]) (by linarith only [hμν]) hθμ hcondμ
    (by simpa only [zero_mul, add_zero] using HS ε 0 hε0 hε₄' le_rfl hB₄.le) hcond8
    _ _ rfl rfl hHc.1 hcond' _ y₀ a₀ rfl hy₀ ha₀
    (hθS.trans (div_le_div_of_nonneg_right hst (by norm_num))) (le_min h8a (h8a.trans hμ8C))
    (by rw [hrH]; exact hcH8) (by rw [hrH]; exact h8G) (by rw [hrH]; exact hcG)
    (by rw [hrH]; exact h3) (by rw [hrH]; exact hc64) εJ hεJ0 hJ
    (by rw [hrH]; linarith only [hμl]) (by rw [hrH]; exact HJ εJ hεJ0 hεJ') Qb
    (hQb.mono (q' := q₂) (hq.trans (le_abs_self q₂)))
  exact hrH ▸ key

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (u s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A' : ℝ),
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
            fun l' ↦ ((multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z
                    𝒜)) Qb a +
            (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ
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
        ∀ z, ‖euclideanField u z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨μ₀, hμ₀, H⟩ := exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj p hp (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨εs, ϱs, q₀, νs, hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨min εs α₁, max ϱs ϱ₂, νs + ν₁, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ0 hεJm hJ Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJm.trans (min_le_left _ _)) hJ q₀ (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

open scoped Matrix.Norms.L2Operator in
/-- **The bound of `N₀` on the range of `R` for a uniformly averaging frame and rows in the class,
with the rate and the constants chosen before the plaquette constant**: for `Φ` uniformly averaging
at `Ad`, `L ≥ 2`, `a > 0`, `|p - 1| ≤ 3`, `R ≥ 2` and `K_Q ≥ 0` there is `μ₀ > 0` such that for
every `0 < μ ≤ μ₀` there are `ε_* > 0`, `ϱ_*`, `q₀ > 0` and `ν_*` (those of
`exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub`) such that, in its regime, with `Wb`,
`Q'` the kernel of `Φ`, `D`, `Rℓ`, `P = D G′⁻¹ Rℓ`, `T = Δ + D Rℓ Dᴴ + Qbᴴ Wb Qb` (T. Bałaban,
CMP 99 (1985), 389, p. 421) and every `N₀` with `(Rℓ - Θ₀) N₀ = Rℓ` and `N₀ (Rℓ - Θ₀) = Rℓ`,
`Θ₀ = Pᴴ (Δ P) - (Δ P)ᴴ T⁻¹ (Δ P)`: `‖(Rℓ x)(y)‖ ≤ A ℓ(y)^p e^{-(μ/256) D(y, c₀)}` at every site
gives `‖(N₀ Rℓ x)(z)‖ ≤ 2 A ℓ(z)^p e^{-(μ/256) D(z, c₀)}`; the existence of `N₀` is a premise.
Proof: `N₀ Rℓ x` solves `u = Rℓ x + Θ₀ u` (`mulVec_mulVec_eq_add_gaugeDefect_sub_of_sub_mul_eq`,
`multiscaleOneFormOperator_add_submatrix_eq`), and the a priori bound of that theorem. -/
theorem exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ (MonoidHom.id (unitary A)) 𝒜 a γ ε₁ ϱ₁ C₀ Φ)
    (hγ : 0 < γ) (hε₁ : 0 < ε₁) (hC₀ : 0 ≤ C₀)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) (R : ℕ) (hR : 2 ≤ R) {KQ : ℝ} (hKQ : 0 ≤ KQ) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs q₀ : ℝ, ∃ νs : ℕ, 0 < εs ∧ 0 < q₀ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W l‖ ≤
          εJ / layerScale L k Ω l.site ^ 3) →
      ∀ q : ℝ, |q| ≤ q₀ →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      IsLevelBondRows L k Ω o (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F W (layer k Ω c) x)) a R q KQ Qb →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z) →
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
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (x : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A' : ℝ),
        (∀ y, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (Rℓ *ᵥ x) ⟨w, mem_univ _⟩) y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩) z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  obtain ⟨μ₀, hμ₀, H⟩ := exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub b τ htr hb hL
    ha hΦ hγ hε₁ hC₀ proj hproj p hp R hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨εs, ϱs, q₀, νs, hεs, hq₀, H'⟩ := H μ hμ hμμ
  refine ⟨εs, ϱs, q₀, νs, hεs, hq₀, fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hεs'
    hW εJ hεJ0 hεJs hJ q hq Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP T hT N₀ h₁ h₂ c₀ x A' hs z ↦ ?_⟩
  subst hWb hQ' hD hRℓ
  have key := H' N K k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' F hF W ε hε0 hεs' hW εJ hεJ0 hεJs hJ q hq
    Qb hQb c₀
  have hTc : multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val =
      T.submatrix Subtype.val Subtype.val := by
    rw [hT]
    exact multiscaleOneFormOperator_add_submatrix_eq L k Ω (fun l ↦ 𝒜 (W l)) _ Qb a
      (torusHessianMatrix b τᵣ W)
  let e : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ≃
      ((ι → ZMod (towerSize L N K)) × ι) × κ :=
    Equiv.subtypeUnivEquiv fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      (Or.inl (mem_univ q.1.1) : q.1.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))) ∨
        q.1.1 + Pi.single q.1.2 1 ∈ (univ : Finset (ι → ZMod (towerSize L N K))))
  have hinv : (T.submatrix Subtype.val Subtype.val)⁻¹ = T⁻¹.submatrix Subtype.val Subtype.val :=
    inv_submatrix_equiv T e e
  have hGl : (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
      (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z))
      Qb a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹.submatrix
        (fun l : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
        (fun l : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) = T⁻¹ := by
    rw [hTc, hinv]
    ext i j
    rfl
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a
  have hfix := mulVec_mulVec_eq_add_gaugeDefect_sub_of_sub_mul_eq
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F W (layer k Ω c) z)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) N₀
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ Φ N K F W (layer k Ω c) z)) a) (torusHessianMatrix b τᵣ W) T⁻¹
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ P _ hRp.isSelfAdjoint hRp.isIdempotentElem
    isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) rfl rfl hP hGl h₁ h₂ x
    _ rfl
  exact key _ _ A' hfix hs z

open scoped Matrix.Norms.L2Operator in
/-- The (0.4) instance of `exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq`. -/
example [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) (hp : (p - 1).natAbs ≤ 3) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
      ∀ T : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      T = torusHessianMatrix b τᵣ W + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb →
      ∀ N₀ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
          {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
        (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ * T⁻¹ *
          (torusHessianMatrix b τᵣ W * P))) * N₀ = Rℓ →
        N₀ * (Rℓ - (Pᴴ * (torusHessianMatrix b τᵣ W * P) - (torusHessianMatrix b τᵣ W * P)ᴴ *
          T⁻¹ * (torusHessianMatrix b τᵣ W * P))) = Rℓ →
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (x : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ) (A' : ℝ),
        (∀ y, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (Rℓ *ᵥ x) ⟨w, mem_univ _⟩) y‖ ≤ A' * layerScale L k Ω y ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
        ∀ z, ‖euclideanField (fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (N₀ *ᵥ (Rℓ *ᵥ x)) ⟨w, mem_univ _⟩) z‖ ≤ 2 * A' * layerScale L k Ω z ^ p *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  have hcb : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hcb
    (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb) (by omega : 2 ≤ L) ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨KQ, hKQ, HQ⟩ := exists_isLevelBondRows_towerLevelLineSum_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hR : 2 ≤ 2 * (Fintype.card ι + 1) * L := by
    have h1 : 1 ≤ (Fintype.card ι + 1) * L :=
      Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Nat.succ_ne_zero _) (NeZero.ne L))
    rw [mul_assoc]
    omega
  obtain ⟨μ₀, hμ₀, H⟩ := exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq b τ htr hb
    (by omega) ha hΦ hγ hε₁ hC proj hproj p hp (2 * (Fintype.card ι + 1) * L) hR hKQ
  refine ⟨μ₀, hμ₀, fun μ hμ hμμ ↦ ?_⟩
  obtain ⟨εs, ϱs, q₀, νs, hεs, hq₀, H'⟩ := H μ hμ hμμ
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, HQ'⟩ := HQ q₀ hq₀
  refine ⟨min εs α₁, max ϱs ϱ₂, νs + ν₁, lt_min hεs hα₁,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεm hW εJ hεJ0 hεJm hJ Qb hQb ↦ ?_⟩
  exact H' N K k Ω hgeom hkK (by omega) ϱ ((le_max_left _ _).trans hϱ) hsep univ.toList
      (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ))
    contourFamily isContourChoice_contourFamily W ε hε0 (hεm.trans (min_le_left _ _)) hW εJ hεJ0
    (hεJm.trans (min_le_left _ _)) hJ q₀ (abs_of_pos hq₀).le Qb
    (HQ' N K k Ω hgeom hkK (by omega) ϱ ((le_max_right _ _).trans hϱ) hsep univ.toList
        (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) W
      (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (hεm.trans (min_le_right _ _))
        (sq_nonneg _))) Qb hQb)

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_le_two_mul_of_eq_add_gaugeDefect_inv_sub

/-- info:
'Matrix.mulVec_mulVec_eq_add_mulVec_of_sub_mul_eq' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.mulVec_mulVec_eq_add_mulVec_of_sub_mul_eq

/-- info:
'LatticeGauge.Multiscale.mulVec_mulVec_eq_add_gaugeDefect_sub_of_sub_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.mulVec_mulVec_eq_add_gaugeDefect_sub_of_sub_mul_eq

/-- info:
'LatticeGauge.Multiscale.exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_rate_norm_mulVec_mulVec_le_two_mul_of_sub_mul_eq
