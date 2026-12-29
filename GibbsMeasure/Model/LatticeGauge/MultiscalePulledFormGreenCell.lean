/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledGreenValue
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCovariantHolder

/-!
# The constrained Green operator of the pulled form on the sources of one cell

T. Bałaban, CMP 99 (1985), 389. The constrained Green operator `(1 - H_π Qb) G - P Pᴴ` on
`ker Qb ∩ ker (R D*)` of the pulled form `G⁻¹ = Δ_π + D R D* + Q* a Q` (below (3.122), (3.126),
p. 420) is `K - (P - K 𝒲) N (Pᴴ - 𝒲ᴴ K)` (`exists_pullbackGauge_constrainedGreen_eq_of_plaquette`),
with `K = G̃` the constrained Green operator of `G₀`, `P = A = D G′ R` and `𝒲 = Δ A`. On a source
`f` of one cell its correction is `(A - G̃ 𝒲) t` at the solution `t` of `t = s₀ + Θ t` with the
source `s₀ = Aᴴ f - 𝒲ᴴ G̃ f`.

* `norm_euclideanField_mulVec_le_add_one_sub`: `‖(R v)(x)‖ ≤ ‖v(x)‖ + ‖((1 - R) v)(x)‖`.
* `norm_euclideanField_le_zpow_two_of_layerCorner`: a bound of the shape of `G̃ : X_0 → X_2` at
  the corner of the cell of the site, read at the site.
* `norm_euclideanField_le_zpow_zero_of_cell`: a source of one cell has the weight `ℓ⁰` at every
  rate from its cell; `add_add_le_add_mul_mul_sq_of_le`: the constant of the composite.
* `exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection`: for every datum `f`, the
  correction `(P - K Δ P) N (Pᴴ - (Δ P)ᴴ K) f` is `A u - G̃ 𝒲 u` for a solution `u` of
  `u = s₀ + Θ u` with the source `s₀ = Aᴴ f - 𝒲ᴴ G̃ f` (abstract matrices on the torus; no bound
  on `N`); `norm_euclideanField_mulVec_le_add_of_greenCorrection`: the value of the constrained
  Green operator of the pulled form from the value of `G̃` and the Ward correction.
* `exists_norm_wardSource_hessianCurlDefect_le`: the source `s₀ = Aᴴ f - 𝒲ᴴ G̃ f` of a source `f`
  of one cell with colour vectors of norm at most `m_f`, at the weight `ℓ`:
  `‖s₀(x)‖ ≤ (C₁ + C₂ ε_J) m_f ℓ(x) e^{-(μ/256) D(x, c₀)}`, at every small enough rate, with the
  constants chosen before the plaquette constant and the bound of the current.
* `exists_norm_pullbackGauge_constrainedGreen_mulVec_le`: the constrained Green operator
  `(1 - H_π Qb) G - P Pᴴ` of the pulled form on a source `f` of one cell at the print's objects,
  `‖(𝔊 f)(x, ν)‖ ≤ (C₀ + C₁ ε_J) m_f ℓ(x)² e^{-(μ/256) D(x, c₀)}`, at every small enough rate,
  uniformly in `ε ≤ ε_*` and in the constant `ε_J ≤ ε_J*` of the current;
  `pullbackGauge_constrainedGreen_mulVec_le_flat_witness`: its hypotheses together at the flat
  field with a nonzero source of one cell.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the bound `ε_J ℓ⁻³` of the current; the averages of the `1`-forms are a
READING of `Q_j(U)` of (3.15); VALUE norms only.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.42), p. 397, (3.116)–(3.126), pp. 418–420.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder Real

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Layer

/-- **The value of a projected field from the field and the complementary projection**: for a
matrix `R` on the colour fields of the sites of `univ`, a field `v` and a site `x`,
`‖(R v)(x)‖ ≤ ‖v(x)‖ + ‖((1 - R) v)(x)‖` (`R v = v - (1 - R) v`). -/
theorem norm_euclideanField_mulVec_le_add_one_sub {X : Type*} [Fintype X] [DecidableEq X]
    (R : Matrix {x : X × κ // x.1 ∈ (univ : Finset X)} {x : X × κ // x.1 ∈ (univ : Finset X)} ℂ)
    (v : X × κ → ℂ) (x : X) :
    ‖euclideanField (fun w : X × κ ↦ (R *ᵥ fun y ↦ v y.1) ⟨w, mem_univ _⟩) x‖ ≤
      ‖euclideanField v x‖ +
        ‖euclideanField (fun w : X × κ ↦ ((1 - R) *ᵥ fun y ↦ v y.1) ⟨w, mem_univ _⟩) x‖ := by
  have he : euclideanField (fun w : X × κ ↦ (R *ᵥ fun y ↦ v y.1) ⟨w, mem_univ _⟩) x =
      euclideanField v x -
        euclideanField (fun w : X × κ ↦ ((1 - R) *ᵥ fun y ↦ v y.1) ⟨w, mem_univ _⟩) x := by
    ext i
    simp [euclideanField, sub_mulVec, one_mulVec]
  rw [he]
  exact norm_sub_le _ _

omit [DecidableEq κ] in
/-- **A bound of the shape of `G̃ : X_0 → X_2` at the corner of the cell, read at the site**: on a
multiscale geometry, if `‖g(x, ν)‖ ≤ C L^{|0|} m ℓ(x)^{0+2} e^{-λ D(r(x), c₀)}` at every bond
(`r(x)` the corner of the cell of `x`), `λ, C, m ≥ 0`, then
`‖g(x, ν)‖ ≤ C e^{λ d} m ℓ(x)² e^{-λ D(x, c₀)}` at every bond, `d = |ι|`
(`exp_neg_mul_layerDist_layerCorner_le`). -/
theorem norm_euclideanField_le_zpow_two_of_layerCorner {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {lam C m : ℝ}
    (hlam : 0 ≤ lam) (hC : 0 ≤ C) (hm : 0 ≤ m) (c₀ : ι → ZMod n)
    (g : ((ι → ZMod n) × ι) × κ → ℂ)
    (h : ∀ (x : ι → ZMod n) (ν : ι), ‖euclideanField g (x, ν)‖ ≤
      C * (L : ℝ) ^ (0 : ℤ).natAbs * m * layerScale L k Ω x ^ ((0 : ℤ) + 2) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) c₀))) :
    ∀ l : (ι → ZMod n) × ι, ‖euclideanField g l‖ ≤
      C * Real.exp (lam * Fintype.card ι) * m * layerScale L k Ω l.1 ^ (2 : ℤ) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω l.1 c₀)) := by
  intro l
  have hx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le l.1
  have he := exp_neg_mul_layerDist_layerCorner_le hgeom hlam le_rfl l.1 c₀
  have h1 := h l.1 l.2
  have e1 : (L : ℝ) ^ (0 : ℤ).natAbs = 1 := by rw [Int.natAbs_zero, pow_zero]
  have e2 : (0 : ℤ) + 2 = 2 := zero_add 2
  rw [e1, e2, mul_one] at h1
  refine (h1.trans (mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg hC hm) (zpow_nonneg hx.le _)))).trans_eq ?_
  ring

omit [DecidableEq κ] in
/-- **A source of one cell has the weight `ℓ⁰` at every rate from its cell**: if `f` is read only
on the bonds based in the cell of `c₀`, with colour vectors of norm at most `m ≥ 0`, then
`‖f(z, ν)‖ ≤ m ℓ(z)⁰ e^{-λ D(r(z), c₀)}` at every bond and every rate `λ` (`r(z)` the corner of the
cell of `z`): on the cell `r(z) = c₀` and `D(c₀, c₀) = 0`, off the cell `f(z, ν) = 0`. -/
theorem norm_euclideanField_le_zpow_zero_of_cell {n : ℕ} [NeZero n] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hL : 0 < L) (c₀ : ι → ZMod n)
    (f : ((ι → ZMod n) × ι) × κ → ℂ) {m lam : ℝ} (hm : 0 ≤ m)
    (hfc : ∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) (hfm : ∀ l, ‖euclideanField f l‖ ≤ m)
    (z : ι → ZMod n) (ν : ι) :
    ‖euclideanField f (z, ν)‖ ≤ m * layerScale L k Ω z ^ (0 : ℤ) *
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω z) c₀)) := by
  by_cases hz : layerCorner L k Ω z = c₀
  · rw [hz, layerDist_self (Nat.cast_nonneg L), zpow_zero, mul_zero, neg_zero, Real.exp_zero,
      mul_one, mul_one]
    exact hfm (z, ν)
  · have h0 : euclideanField f (z, ν) = 0 := by
      ext i
      have hi : f ((z, ν), i) = 0 := by
        by_contra hne
        exact hz (hfc ((z, ν), i) hne)
      simp [euclideanField, hi]
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg hm (zpow_nonneg (layerScale_pos hL z).le _))
      (Real.exp_pos _).le

/-- **The constant of the constrained Green operator on a source of one cell** (real arithmetic):
for `C₄, C₂ ≥ 0`, `0 ≤ ε_J ≤ ε_J*`, `m, ℓ, e ≥ 0`,
`C E m ℓ² e + (C₃ (C₁ + C₂ ε_J) m ℓ^{1+1} e + C₄ ε_J (C₁ + C₂ ε_J) m ℓ^{1+1} e) ≤
(C E + C₃ C₁ + (C₃ C₂ + C₄ C₁ + C₄ C₂ ε_J*) ε_J) m ℓ² e`. -/
theorem add_add_le_add_mul_mul_sq_of_le {C E m C₁ C₂ C₃ C₄ εJ εJs ℓ e : ℝ} (hC₂ : 0 ≤ C₂)
    (hC₄ : 0 ≤ C₄) (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs) (hm : 0 ≤ m) (hℓ : 0 ≤ ℓ) (he : 0 ≤ e) :
    C * E * m * ℓ ^ (2 : ℤ) * e + (C₃ * ((C₁ + C₂ * εJ) * m) * ℓ ^ ((1 : ℤ) + 1) * e +
      C₄ * εJ * ((C₁ + C₂ * εJ) * m) * ℓ ^ ((1 : ℤ) + 1) * e) ≤
      (C * E + C₃ * C₁ + (C₃ * C₂ + C₄ * C₁ + C₄ * C₂ * εJs) * εJ) * m * ℓ ^ 2 * e := by
  rw [show (1 : ℤ) + 1 = 2 by norm_num, zpow_two, sq]
  have h := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC₄ hC₂) hεJ)
    (sub_nonneg.2 hεJs)) hm) (mul_nonneg (mul_nonneg hℓ hℓ) he)
  nlinarith [h]

end Layer

section Ward

variable {n : ℕ} [NeZero n]

/-- **The correction of the constrained Green operator of the pulled form on a datum is the Ward
correction of a solution of `u = s₀ + Θ u`** (the second term of the constrained Green operator
`K - (P - K Δ P) N (Pᴴ - (Δ P)ᴴ K)` of the pulled form of T. Bałaban, CMP 99 (1985), 389,
(3.126), p. 420, written through the objects of `G₀ = T⁻¹`, on the whole torus): with `R`, `G′`,
`Δ`, `D`, `P = D_univ (G′_univ)⁻¹ R` as in `gaugeDefect_sub_eq_submatrix_mulVec` and `R² = R`, a
`G̃` read on the bonds of the torus as `K = (1 - H Qb) T⁻¹`, `H = H(T⁻¹, Qb)`, and `N` with
`(R - Θ) N = R`, `Θ = Pᴴ (Δ P) - (Δ P)ᴴ K (Δ P)`: for every datum `f` on the bonds some `u` solves
`u = s₀ + Θ u` (the functional form) with the source
`s₀ = Aᴴ f - 𝒲ᴴ G̃ f = R G′⁻¹ Dᴴ f - R G′⁻¹ (Δ D)ᴴ G̃ f`, and
`(P - K (Δ P)) N (Pᴴ - (Δ P)ᴴ K) f = A u - G̃ 𝒲 u`, `A u = D G′⁻¹ R u`, `𝒲 u = Δ D G′⁻¹ R u`. No
bound on `N` is used: `u` is `R N (Pᴴ - (Δ P)ᴴ K) f` read on the sites. Proof: as for
`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`, with `R Pᴴ = Pᴴ` as well, and
`gaugeDefect_conjTranspose_eq_submatrix_mulVec` at `Δ = 1` for the term `Aᴴ f`. -/
theorem exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection {C : Type*} [Fintype C]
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
    (hR : Rlᴴ = Rl) (hRR : Rl * Rl = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (hGt : Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
        (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)
    (hN : (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
      (Hs * P))) * N₁ = Rl)
    (f : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∃ u : (ι → ZMod n) × κ → ℂ,
      u = ((fun w : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ (Dᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
          fun w : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun l' ↦
              (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
                ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) +
        (fun w : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
            fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
            fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) ∧
      ((P - (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ * (Hs * P)) * N₁ *
          (Pᴴ - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹))) *ᵥ f =
        D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩) -
          fun l' : ((ι → ZMod n) × ι) × κ ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩ := by
  obtain ⟨K, hK⟩ : ∃ K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      K = (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hGt hN ⊢
  have hc2 : ∀ x : ((ι → ZMod n) × ι) × κ → ℂ,
      (fun l' : ((ι → ZMod n) × ι) × κ ↦
        (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ x j.1) ⟨l', Or.inl (mem_univ _)⟩) =
        K *ᵥ x := fun x ↦ by
    rw [← hGt]
    exact (submatrix_mulVec_equiv Gt x
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm).symm
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      Θ = Pᴴ * (Hs * P) - (Hs * P)ᴴ * K * (Hs * P) := ⟨_, rfl⟩
  rw [← hΘ] at hN
  have hPR : P * Rl = P := by
    rw [hP, Matrix.mul_assoc (Ds * Gon⁻¹) Rl Rl, hRR]
  have hRP : Rl * (Hs * P)ᴴ = (Hs * P)ᴴ := by
    rw [hP]
    simp only [conjTranspose_mul, hR, ← Matrix.mul_assoc, hRR]
  have hRP' : Rl * Pᴴ = Pᴴ := by
    rw [hP]
    simp only [conjTranspose_mul, hR, ← Matrix.mul_assoc, hRR]
  have hΘR : Θ * Rl = Θ := by
    rw [hΘ, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hPR]
  have hMR : (P - K * (Hs * P)) * Rl = P - K * (Hs * P) := by
    rw [Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hPR]
  obtain ⟨v, hv⟩ : ∃ v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      v = (Pᴴ - (Hs * P)ᴴ * K) *ᵥ f := ⟨_, rfl⟩
  have hRv : Rl *ᵥ v = v := by
    rw [hv, mulVec_mulVec, Matrix.mul_sub, ← Matrix.mul_assoc, hRP', hRP]
  obtain ⟨t, ht⟩ : ∃ t : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      t = Rl *ᵥ (N₁ *ᵥ v) := ⟨_, rfl⟩
  have hRt : Rl *ᵥ t = t := by
    rw [ht, mulVec_mulVec, hRR]
  have hfix : t = v + Θ *ᵥ t := by
    have h1 : Rl *ᵥ (N₁ *ᵥ v) - Θ *ᵥ (N₁ *ᵥ v) = v := by
      rw [← sub_mulVec, mulVec_mulVec, hN, hRv]
    have h2 : Θ *ᵥ t = Θ *ᵥ (N₁ *ᵥ v) := by
      rw [ht, mulVec_mulVec, hΘR]
    rw [h2, ht]
    exact sub_eq_iff_eq_add.1 h1
  have hcorr : ((P - K * (Hs * P)) * N₁ * (Pᴴ - (Hs * P)ᴴ * K)) *ᵥ f =
      (P - K * (Hs * P)) *ᵥ t := by
    rw [ht, hv, mulVec_mulVec, hMR]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hs : ((fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ (Dᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
      fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun l' ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) =
      fun w : (ι → ZMod n) × κ ↦ v ⟨w, mem_univ _⟩ := by
    have h1 := gaugeDefect_conjTranspose_eq_submatrix_mulVec Rl Gon G' 1 D Ds P hR hG
      conjTranspose_one hDs hGon hP f
    have h2 := gaugeDefect_conjTranspose_eq_submatrix_mulVec Rl Gon G' Hs D Ds P hR hG hH hDs
      hGon hP (fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
        ⟨l', Or.inl (mem_univ _)⟩)
    simp only [Matrix.one_mul] at h1
    have h2' := h2.trans (congrArg (fun z : ((ι → ZMod n) × ι) × κ → ℂ ↦
      (Hs * P)ᴴ.submatrix (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩) id *ᵥ z) (hc2 f))
    refine (congrArg₂ (· - ·) h1 h2').trans ?_
    rw [hv]
    funext w
    simp only [Pi.sub_apply, sub_mulVec, ← mulVec_mulVec]
    rfl
  have hΘu : ∀ u : (ι → ZMod n) × κ → ℂ, (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) =
      fun w : (ι → ZMod n) × κ ↦ (Θ *ᵥ fun y ↦ u y.1) ⟨w, mem_univ _⟩ := by
    intro u
    have h := gaugeDefect_sub_eq_submatrix_mulVec Rl Gon G' Hs D Ds P Gt hR hG hH hDs hGon hP u
    rw [hGt, ← hΘ] at h
    refine h.trans ?_
    exact submatrix_mulVec_equiv Θ u (fun w : (ι → ZMod n) × κ ↦ ⟨w, mem_univ _⟩)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1).symm
  have hinv : Gon⁻¹ = G'⁻¹.submatrix Subtype.val Subtype.val := by
    rw [hGon]
    exact inv_submatrix_equiv G' (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hPt : P *ᵥ t = Ds *ᵥ (Gon⁻¹ *ᵥ t) := by
    rw [hP, ← mulVec_mulVec, ← mulVec_mulVec, hRt]
  have hG1 : Gon⁻¹ *ᵥ t =
      fun y ↦ (G'⁻¹ *ᵥ fun w : (ι → ZMod n) × κ ↦ t ⟨w, mem_univ _⟩) y.1 := by
    rw [hinv]
    exact submatrix_mulVec_equiv G'⁻¹ t Subtype.val
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hD1 : ∀ z : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      Ds *ᵥ z = D *ᵥ fun w : (ι → ZMod n) × κ ↦ z ⟨w, mem_univ _⟩ := by
    intro z
    rw [hDs]
    exact submatrix_mulVec_equiv D z id
      (Equiv.subtypeUnivEquiv fun x : (ι → ZMod n) × κ ↦ mem_univ x.1)
  have hA : P *ᵥ t = D *ᵥ (G'⁻¹ *ᵥ fun w : (ι → ZMod n) × κ ↦ t ⟨w, mem_univ _⟩) :=
    hPt.trans ((congrArg (fun z ↦ Ds *ᵥ z) hG1).trans (hD1 _))
  have hHP : (Hs * P) *ᵥ t =
      (Hs * D) *ᵥ (G'⁻¹ *ᵥ fun w : (ι → ZMod n) × κ ↦ t ⟨w, mem_univ _⟩) := by
    rw [← mulVec_mulVec, hA, mulVec_mulVec]
  have hGw : (K * (Hs * P)) *ᵥ t = fun l' : ((ι → ZMod n) × ι) × κ ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun w : (ι → ZMod n) × κ ↦ t ⟨w, mem_univ _⟩)) j.1)
        ⟨l', Or.inl (mem_univ _)⟩ :=
    ((mulVec_mulVec t K (Hs * P)).symm.trans (congrArg (fun z ↦ K *ᵥ z) hHP)).trans (hc2 _).symm
  have hq : (fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ t) ⟨q, mem_univ _⟩) =
      fun w : (ι → ZMod n) × κ ↦ t ⟨w, mem_univ _⟩ :=
    funext fun q ↦ congrFun hRt ⟨q, mem_univ _⟩
  refine ⟨fun w ↦ t ⟨w, mem_univ _⟩, ?_, ?_⟩
  · refine funext fun w ↦ (congrFun hfix ⟨w, mem_univ _⟩).trans ?_
    exact congrArg₂ (· + ·) (congrFun hs w).symm
      (congrFun (hΘu fun w : (ι → ZMod n) × κ ↦ t ⟨w, mem_univ _⟩) w).symm
  · rw [hcorr, sub_mulVec]
    exact congrArg₂ (· - ·)
      (hA.trans (congrArg (fun z : (ι → ZMod n) × κ → ℂ ↦ D *ᵥ (G'⁻¹ *ᵥ z)) hq.symm))
      (hGw.trans (congrArg (fun z : (ι → ZMod n) × κ → ℂ ↦ fun l' : ((ι → ZMod n) × ι) × κ ↦
        (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
          ((Hs * D) *ᵥ (G'⁻¹ *ᵥ z)) j.1) ⟨l', Or.inl (mem_univ _)⟩) hq.symm))


/-- **The value of the constrained Green operator of the pulled form on a datum, from the value of
`G̃` and the Ward correction** (the value bound of the constrained Green operator
`K - (P - K Δ P) N (Pᴴ - (Δ P)ᴴ K)` of the pulled form of T. Bałaban, CMP 99 (1985), 389,
(3.126), p. 420, reduced to its two terms, on the whole torus): with the objects and the
hypotheses of `exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection`, if
`G_p = K - (P - K Δ P) N (Pᴴ - (Δ P)ᴴ K)` (the identity
`exists_pullbackGauge_constrainedGreen_eq_of_plaquette`), `‖(G̃ f)(x, ν)‖ ≤ B₀(x)` at every bond,
and every solution `u` of `u = s₀ + Θ u` with the source `s₀ = Aᴴ f - 𝒲ᴴ G̃ f` has
`‖(A u)(x, ν)‖ + ‖(G̃ 𝒲 u)(x, ν)‖ ≤ B₁(x)` at every bond, then
`‖(G_p f)(x, ν)‖ ≤ B₀(x) + B₁(x)`. Proof:
`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection`, `G̃` read on the bonds, and the
triangle inequality. -/
theorem norm_euclideanField_mulVec_le_add_of_greenCorrection {C : Type*} [Fintype C]
    [DecidableEq C]
    (Rl Gon N₁ : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs T Gp : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Ds P : Matrix (((ι → ZMod n) × ι) × κ)
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Qb : Matrix C (((ι → ZMod n) × ι) × κ) ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (hR : Rlᴴ = Rl) (hRR : Rl * Rl = Rl) (hG : G'ᴴ = G') (hH : Hsᴴ = Hs)
    (hDs : Ds = D.submatrix id Subtype.val) (hGon : Gon = G'.submatrix Subtype.val Subtype.val)
    (hP : P = Ds * Gon⁻¹ * Rl)
    (hGt : Gt.submatrix (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩) =
        (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)
    (hN : (Rl - (Pᴴ * (Hs * P) - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *
      (Hs * P))) * N₁ = Rl)
    (hGp : Gp = (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ -
      (P - (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ * (Hs * P)) * N₁ *
        (Pᴴ - (Hs * P)ᴴ * ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹)))
    (f : ((ι → ZMod n) × ι) × κ → ℂ) (B₀ B₁ : (ι → ZMod n) → ℝ)
    (hK₀ : ∀ x ν, ‖euclideanField (fun b' : ((ι → ZMod n) × ι) × κ ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
        ⟨b', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ B₀ x)
    (hW : ∀ u : (ι → ZMod n) × κ → ℂ,
      u = ((fun w : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ (Dᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
          fun w : (ι → ZMod n) × κ ↦
            (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun l' ↦
              (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1)
                ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) +
        (fun w : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (G'⁻¹ *ᵥ
            fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
            ⟨w, mem_univ _⟩ -
          (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ
            fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) →
      ∀ x ν, ‖euclideanField (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ +
        ‖euclideanField (fun l' : ((ι → ZMod n) × ι) × κ ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        B₁ x)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (Gp *ᵥ f) (x, ν)‖ ≤ B₀ x + B₁ x := by
  obtain ⟨u, hu, hc⟩ := exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection Rl Gon N₁ G'
    Hs T D Ds P Qb Gt hR hRR hG hH hDs hGon hP hGt hN f
  have hK : (fun l' : ((ι → ZMod n) × ι) × κ ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1) ⟨l', Or.inl (mem_univ _)⟩) =
      ((1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹) *ᵥ f := by
    rw [← hGt]
    exact (submatrix_mulVec_equiv Gt f
      (fun l : ((ι → ZMod n) × ι) × κ ↦ ⟨l, Or.inl (mem_univ _)⟩)
      (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ b.1.1) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm).symm
  have hsplit : Gp *ᵥ f = (fun l' : ((ι → ZMod n) × ι) × κ ↦
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ f j.1) ⟨l', Or.inl (mem_univ _)⟩) -
        ((D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) -
          fun l' : ((ι → ZMod n) × ι) × κ ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩) := by
    rw [hGp, sub_mulVec, hc, ← hK]
  rw [hsplit, euclideanField_sub, euclideanField_sub]
  exact (norm_sub_le _ _).trans (add_le_add (hK₀ x ν) ((norm_sub_le _ _).trans (hW u hu x ν)))

end Ward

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
/-- Said first: as for `exists_norm_wardCorrection_hessianCurlDefect_le_zpow` (the print's
averages (3.15) read as the carrier's tower block-sum averages, a READING of `Q_j(U)`, T. Bałaban,
CMP 99 (1985), 389; all links of the torus in the place of a domain with Dirichlet conditions,
p. 417; the plaquette bound in the place of (3.35), with the bound `ε_J ℓ⁻³` of the current;
`L ≥ 3`; VALUE norms only).

**The source `s₀ = Aᴴ f - 𝒲ᴴ G̃ f` of the correction of the constrained Green operator of the
pulled form, for a source `f` of one cell, at the weight `ℓ`, at every small enough rate, with the
constants chosen before the plaquette constant and the bound of the current** (the objects of
`exists_norm_wardCorrection_hessianCurlDefect_le_zpow`; `Aᴴ = R G′⁻¹ Dᴴ`, `𝒲ᴴ = R G′⁻¹ (Δ D)ᴴ`;
the source of the correction `(A - G̃ 𝒲) t`, `t = s₀ + Θ t`, of the constrained Green operator
`K - (P - K 𝒲) N (Pᴴ - 𝒲ᴴ K)` of the pulled form of (3.126), p. 420, written in
`exists_pullbackGauge_constrainedGreen_eq_of_plaquette`; a step of a value bound of the shape of
the first entry of (3.42), p. 397, stated there for `G′`, for that operator): for `L ≥ 3` and
`a > 0` there is `μ₀ > 0` such that for every `0 < μ ≤ μ₀` there are `C₁, C₂ ≥ 0`, `ε_* > 0`,
`ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `μ`
and the colour algebra with `b`, `τ`, `π`, bound before the volume, the depth, the geometry, the
separation and the background, such that at every background with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `ε_J ≥ 0`, every bond field `f` read only on the
bonds based in the cell of a corner `c₀`, with colour vectors of norm at most `m_f`, has
`‖s₀(x)‖ ≤ (C₁ + C₂ ε_J) m_f ℓ(x) e^{-(μ/256) D(x, c₀)}` at every site. Proof: `G′⁻¹ Dᴴ f` by the
rough-divergence bound of one cell
(`exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell` at the cell average of
the contour frame), read at the site (`exp_neg_mul_layerDist_layerCorner_le`), and `R` through
`1 - R` at the weight `ℓ`
(`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`,
`norm_euclideanField_mulVec_le_add_one_sub`); `G̃ f` by
`exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` at `p = 0` (a source of one cell
has the weight `ℓ⁰` at every rate from its cell), read at the site
(`norm_euclideanField_le_zpow_two_of_layerCorner`), and `𝒲ᴴ` from `ℓ²` to `ℓ`
(`IsUniformAveragingFrame.exists_norm_gaugeDefect_conjTranspose_zpow_le` at `q = 2`), all at the
rate `μ/256`; `μ₀ = min(μ₀(G̃), 256 δ, 256 λ_P, 256 λ_W)`, `C₁ = (1 + C_P) B e^{(μ/256) d}`,
`C₂ = C_W C_G̃ e^{(μ/256) d}`. -/
theorem exists_norm_wardSource_hessianCurlDefect_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∃ C₁ C₂ εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ →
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
      ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
      ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (mf : ℝ), 0 ≤ mf →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ mf) →
      ∀ x : ι → ZMod (towerSize L N K),
        ‖euclideanField ((fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
          fun w : (ι → ZMod (towerSize L N K)) × κ ↦
            (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦
                ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
                  (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
                      fun l' ↦ (((1 - constrainedMinimizer
                        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                          (cellKernelMatrix L k Ω
                            (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
                        (Qb.submatrix id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                        Qb.submatrix id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)) *
                        (multiscaleOneFormOperator univ L k Ω (fun l ↦ 𝒜 (W l))
                          (cellKernelMatrix L k Ω
                            (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a +
                          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
                        fun j : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ ↦ f j.1)
                          ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) x‖ ≤
          (C₁ + C₂ * εJ) * mf * layerScale L k Ω x *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCad : 0 ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖ := by positivity
  have hρ := selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCad hρ hL2 ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) *
      gaugeAverageConst (Fintype.card ι) * (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨B₀, δ₀, ϱ₂, hB₀, hδ₀, H0⟩ :=
    exists_norm_euclideanField_inv_multiscaleOperatorW_conjTranspose_le_cell ι κ L ha.le le_rfl
      hγ
  refine (hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₀ hC hCad hρ hL2 ha
    1).elim fun C₇ h ↦ h.elim fun lam₇ h ↦ h.elim fun ϱ₇ h ↦ h.elim fun ε₇ h ↦
      h.elim fun ν₇ H7 ↦ ?_
  refine (hΦ.exists_norm_gaugeDefect_conjTranspose_zpow_le b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL2 ha 2).elim
      fun CW h ↦ h.elim fun lamW h ↦ h.elim fun ϱW h ↦ h.elim fun εW h ↦ h.elim fun νW HW ↦ ?_
  obtain ⟨μ₃, hμ₃, H3⟩ := exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha
  have hC₇ := H7.1
  have hlam₇ := H7.2.1
  have hε₇ := H7.2.2.1
  have hCW := HW.1
  have hlamW := HW.2.1
  have hεW := HW.2.2.1
  refine ⟨min (min μ₃ (256 * δ₀)) (min (256 * lam₇) (256 * lamW)),
    lt_min (lt_min hμ₃ (by positivity)) (lt_min (by positivity) (by positivity)),
    fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C, εs₃, ϱs₃, νs₃, hC0, hεs₃, H3'⟩ :=
    H3 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hμ8 : 0 ≤ μ / 8 / 32 := by positivity
  have hμδ : μ / 8 / 32 ≤ δ₀ := by
    linarith only [hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have hμ7 : μ / 8 / 32 ≤ lam₇ := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have hμW : μ / 8 / 32 ≤ lamW := by
    linarith only [hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _))]
  refine ⟨(1 + C₇) * (B₀ * Real.exp (μ / 8 / 32 * Fintype.card ι)),
    CW * (C * Real.exp (μ / 8 / 32 * Fintype.card ι)), min (min ε₀ ε₇) (min εW εs₃),
    max (max ϱ₁ ϱ₂) (max (max ϱ₇ ϱW) ϱs₃), max (max ν₇ νW) νs₃, by positivity, by positivity,
    lt_min (lt_min hε₀ hε₇) (lt_min hεW hεs₃),
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hJ Qb hQb c₀ hc₀ f mf hmf hfc
      hfm x ↦ ?_⟩
  have hsep' : ∀ r : ℝ, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun r hr j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr
      (pow_nonneg (Nat.cast_nonneg L) j)) (hsep j hj hjk x hx y hy)
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_left ϱ₁ ϱ₂).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱ₂ ≤ ϱ := (le_max_right ϱ₁ ϱ₂).trans ((le_max_left _ _).trans hϱ)
  have hϱ₇ : ϱ₇ ≤ ϱ :=
    (le_max_left ϱ₇ ϱW).trans ((le_max_left _ ϱs₃).trans ((le_max_right _ _).trans hϱ))
  have hϱW : ϱW ≤ ϱ :=
    (le_max_right ϱ₇ ϱW).trans ((le_max_left _ ϱs₃).trans ((le_max_right _ _).trans hϱ))
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_right (max ϱ₇ ϱW) ϱs₃).trans ((le_max_right _ _).trans hϱ)
  have hN₇ : ν₇ ≤ N := (le_max_left ν₇ νW).trans ((le_max_left _ _).trans hN)
  have hNW : νW ≤ N := (le_max_right ν₇ νW).trans ((le_max_left _ _).trans hN)
  have hN₃ : νs₃ ≤ N := (le_max_right (max ν₇ νW) νs₃).trans hN
  have hε₀' : ε ≤ ε₀ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₇' : ε ≤ ε₇ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεW' : ε ≤ εW := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃' : ε ≤ εs₃ := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hQ := (hΦ N K k Ω hgeom hkK (Nat.zero_le _) (hsep' ϱ₁ hϱ₁) univ.toList (nodup_toList _)
    (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily isContourChoice_contourFamily W ε hε0 hε₀'
    hW).2
  have hv : ∀ y : ι → ZMod (towerSize L N K),
      ‖euclideanField ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
          ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ f)) y‖ ≤
        B₀ * Real.exp (μ / 8 / 32 * Fintype.card ι) * mf * layerScale L k Ω y ^ (1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀)) := by
    intro y
    have hy := layerScale_pos (k := k) (Ω := Ω) hL0 y
    have h0 := H0 (towerSize L N K) k Ω ϱ hgeom hϱ₂ hsep (fun l ↦ 𝒜 (W l)) _ hQ
      (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) c₀ hc₀ f mf hmf hfc hfm y
    have he := exp_neg_mul_layerDist_layerCorner_le hgeom hμ8 hμδ y c₀
    refine (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
      (mul_nonneg hB₀ hy.le)) hmf)).trans_eq ?_
    rw [zpow_one]
    ring
  have hP := (H7.2.2.2 N K k Ω hgeom hkK (Nat.zero_le _) hN₇ (hsep' ϱ₇ hϱ₇) univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hε₇' hW (μ / 8 / 32) hμ8 hμ7 c₀ _ _ hv x).1
  have hG := H3' N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃' hW Qb hQb 0 (by norm_num) c₀
    (fun j ↦ f j.1) mf (μ / 8 / 32) le_rfl
    (norm_euclideanField_le_zpow_zero_of_cell hL0 c₀ f hmf hfc hfm)
  have hY := HW.2.2.2 N K k Ω hgeom hkK (Nat.zero_le _) hNW (hsep' ϱW hϱW) univ.toList
    (nodup_toList _) (fun μ ↦ mem_toList.2 (mem_univ μ)) contourFamily
    isContourChoice_contourFamily W ε hε0 hεW' hW εJ hεJ hJ (μ / 8 / 32) hμ8 hμW c₀ _ _
    (norm_euclideanField_le_zpow_two_of_layerCorner hgeom hμ8 hC0 hmf c₀ _ hG) x
  have hX := norm_euclideanField_mulVec_le_add_one_sub (multiscaleLandauProjection univ L k Ω
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)
    ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
        ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ f)) x
  refine ((congrArg (fun z : EuclideanSpace ℂ κ ↦ ‖z‖) (euclideanField_sub _ _ x)).trans_le
    (norm_sub_le _ _)).trans ((add_le_add (hX.trans (add_le_add (hv x) hP)) hY).trans_eq ?_)
  rw [zpow_one, show (2 : ℤ) - 1 = 1 by norm_num, zpow_one]
  ring


open scoped Matrix.Norms.L2Operator in
/-- Said first: the print's averages (3.15) at the contour family are read as the carrier's tower
block-sum averages (a READING of `Q_j(U)`, T. Bałaban, CMP 99 (1985), 389); all links of the torus
stand in the place of a domain with Dirichlet conditions (p. 417) and the plaquette bound in the
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; VALUE norms only; a source of
one cell, the decay read at the site.

**The constrained Green operator of the pulled form on a source of one cell at the print's
objects, with the rate and the constants chosen before the plaquette constant and the constant of
the current** (a value bound of the shape of the first entry of (3.42), p. 397, stated there for
`G′`, here for the constrained Green operator `(1 - H_π Qb) G - P Pᴴ` on `ker Qb ∩ ker (R Dᴴ)` of
the pulled form `G⁻¹ = Δ_π + D R D* + Q* a Q` of (3.126), p. 420): for `L ≥ 3` and `a > 0` there
is `μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`,
`ϱ_*` and `ν_*`, depending on `d`, `L`,
`a`, `μ` and the colour algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the
geometry, the separation and the background, such that on every multiscale geometry `(k, Ω)` of
the tower torus with `k ≤ K`, `N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background `W` with
`‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`, `0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with `Qb`,
`Wb`, `Q'`, `D`, `R`, `P` the print's objects of
`exists_pullbackGauge_constrainedGreen_eq_of_plaquette`, every bond field `f` read only on the
bonds based in the cell of a corner `c₀`, with colour vectors of norm at most `m_f`, has
`‖(((1 - H_π Qb) G - P Pᴴ) f)(x, ν)‖ ≤ (C₀ + C₁ ε_J) m_f ℓ(x)² e^{-(μ/256) D(x, c₀)}` at every
bond. Proof: `(1 - H_π Qb) G - P Pᴴ = K - (P - K Δ P) N (Pᴴ - (Δ P)ᴴ K)`
(`exists_pullbackGauge_constrainedGreen_eq_of_plaquette`) and
`norm_euclideanField_mulVec_le_add_of_greenCorrection`, with `K` read on the bonds of the torus
(`submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq`); `K f` by
`exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow` at `p = 0`
(`norm_euclideanField_le_zpow_zero_of_cell`), read at the site
(`norm_euclideanField_le_zpow_two_of_layerCorner`); the source by
`exists_norm_wardSource_hessianCurlDefect_le`; the Ward correction on the solution by
`exists_norm_wardCorrection_hessianCurlDefect_le_zpow` at `p = 1`; and
`add_add_le_add_mul_mul_sq_of_le`: `μ₀ = min(μ₀(G̃), μ₀(correction), μ₀(source))`,
`C₀ = C e^{(μ/256) d} + C₃ C₁′`, `C₁ = C₃ C₂′ + C₄ C₁′ + C₄ C₂′ ε_J*`. -/
theorem exists_norm_pullbackGauge_constrainedGreen_mulVec_le [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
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
      ∀ P : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      P = D * (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ c₀ : ι → ZMod (towerSize L N K), layerCorner L k Ω c₀ = c₀ →
      ∀ (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (mf : ℝ), 0 ≤ mf →
      (∀ e, f e ≠ 0 → layerCorner L k Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ mf) →
      ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) (x, ν)‖ ≤
          (C₀ + C₁ * εJ) * mf * layerScale L k Ω x ^ 2 *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL0 : 0 < L := by omega
  refine (exists_pullbackGauge_constrainedGreen_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ) hL
    ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun ν₀ hS3 ↦ ?_
  obtain ⟨μ₃, hμ₃, H3⟩ := exists_norm_constrainedGreen_mulVec_hessianCurlDefect_le_zpow b τ htr hb
    (ι := ι) (κ := κ) hL ha
  obtain ⟨μ₅, hμ₅, H5⟩ := exists_norm_wardSource_hessianCurlDefect_le b τ htr hb (ι := ι) hL ha
    proj hproj
  obtain ⟨μ₄, hμ₄, H4⟩ := exists_norm_wardCorrection_hessianCurlDefect_le_zpow b τ htr hb
    (ι := ι) hL ha proj hproj 1 (by norm_num)
  refine ⟨min μ₃ (min μ₄ μ₅), lt_min hμ₃ (lt_min hμ₄ hμ₅), fun μ hμ hμ₀ ↦ ?_⟩
  obtain ⟨C, εs₃, ϱs₃, νs₃, hC0, hεs₃, H3'⟩ := H3 μ hμ (hμ₀.trans (min_le_left _ _))
  refine (H5 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_right _ _)))).elim
    fun C₁c h ↦ h.elim fun C₂c h ↦ h.elim fun εs₅ h ↦ h.elim fun ϱs₅ h ↦ h.elim fun νs₅ H₅ ↦ ?_
  refine (H4 μ hμ (hμ₀.trans ((min_le_right _ _).trans (min_le_left _ _)))).elim
    fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun εs₄ h ↦ h.elim fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦
      h.elim fun νs₄ H₄ ↦ ?_
  have hC₁c := H₅.1
  have hC₂c := H₅.2.1
  have hεs₅ := H₅.2.2.1
  have hC₃ := H₄.1
  have hC₄ := H₄.2.1
  have hεs₄ := H₄.2.2.1
  have hεJs₄ := H₄.2.2.2.1
  have hμ8 : 0 ≤ μ / 8 / 32 := by positivity
  refine ⟨C * Real.exp (μ / 8 / 32 * Fintype.card ι) + C₃ * C₁c,
    C₃ * C₂c + C₄ * C₁c + C₄ * C₂c * εJs₄, min (min ε₁ εs₃) (min εs₄ εs₅), εJs₄,
    max (max ϱ₀ ϱs₃) (max ϱs₄ ϱs₅), max (max ν₀ νs₃) (max νs₄ νs₅), by positivity,
    by positivity, lt_min (lt_min hS3.1 hεs₃) (lt_min hεs₄ hεs₅), hεJs₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ Pm hPm c₀ hc₀ f mf hmf hfc hfm x ν ↦ ?_⟩
  have hN₀ : ν₀ ≤ N := (le_max_left ν₀ νs₃).trans ((le_max_left _ _).trans hN)
  have hN₃ : νs₃ ≤ N := (le_max_right ν₀ νs₃).trans ((le_max_left _ _).trans hN)
  have hN₄ : νs₄ ≤ N := (le_max_left νs₄ νs₅).trans ((le_max_right _ _).trans hN)
  have hN₅ : νs₅ ≤ N := (le_max_right νs₄ νs₅).trans ((le_max_right _ _).trans hN)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left ϱ₀ ϱs₃).trans ((le_max_left _ _).trans hϱ)
  have hϱ₃ : ϱs₃ ≤ ϱ := (le_max_right ϱ₀ ϱs₃).trans ((le_max_left _ _).trans hϱ)
  have hϱ₄ : ϱs₄ ≤ ϱ := (le_max_left ϱs₄ ϱs₅).trans ((le_max_right _ _).trans hϱ)
  have hϱ₅ : ϱs₅ ≤ ϱ := (le_max_right ϱs₄ ϱs₅).trans ((le_max_right _ _).trans hϱ)
  have hε₁ : ε ≤ ε₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₃ : ε ≤ εs₃ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε₄ : ε ≤ εs₄ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₅ : ε ≤ εs₅ := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hS := hS3.2 N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₁ (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    Dm hDm Rℓ hRℓ Pm hPm _ rfl
  refine hS.1.elim fun N₁ hNe ↦ ?_
  have hid := hS.2 N₁ hNe
  have hG := H3' N K k Ω hgeom hkK hN₃ ϱ hϱ₃ hsep W ε hε0 hε₃ hW Qb hQb 0 (by norm_num) c₀
    (fun j ↦ f j.1) mf (μ / 8 / 32) le_rfl
    (norm_euclideanField_le_zpow_zero_of_cell hL0 c₀ f hmf hfc hfm)
  have hK₀ := norm_euclideanField_le_zpow_two_of_layerCorner hgeom hμ8 hC0 hmf c₀ _ hG
  have hs := H₅.2.2.2 N K k Ω hgeom hkK hN₅ ϱ hϱ₅ hsep W ε hε0 hε₅ hW εJ hεJ hJ Qb hQb c₀ hc₀
    f mf hmf hfc hfm
  subst hWb hQ' hDm hRℓ hPm
  have hB6 := submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq b τ htr hb Ω W
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) Qb a
    (fun c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
      (L : ℝ) ^ (c.1.1.1.1 : ℕ))
  have hRp := isStarProjection_multiscaleLandauProjection' (L := L) (k := k) (Ω := Ω) univ
    (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k
        Ω W c z 𝒜)) a
  have hx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  refine (norm_euclideanField_mulVec_le_add_of_greenCorrection
    (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)
    (multiscaleOperatorOn univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) N₁
    (multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω (fun c z ↦
        gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a) (torusHessianMatrix b τᵣ W) _ _
    (torusDiffMatrix (fun l ↦ 𝒜 (W l))) _ _ Qb _ hRp.isSelfAdjoint hRp.isIdempotentElem
    isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) rfl rfl rfl hB6.1 hNe
    hid f
    (fun x' ↦ C * Real.exp (μ / 8 / 32 * Fintype.card ι) * mf * layerScale L k Ω x' ^ (2 : ℤ) *
      Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x' c₀)))
    (fun x' ↦ C₃ * ((C₁c + C₂c * εJ) * mf) * layerScale L k Ω x' ^ ((1 : ℤ) + 1) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x' c₀)) +
      C₄ * εJ * ((C₁c + C₂c * εJ) * mf) * layerScale L k Ω x' ^ ((1 : ℤ) + 1) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x' c₀)))
    (fun x' ν' ↦ hK₀ (x', ν'))
    (fun u hu x' ν' ↦ (H₄.2.2.2.2 N K k Ω hgeom hkK hN₄ ϱ hϱ₄ hsep W ε hε0 hε₄ hW εJ hεJ hεJs hJ
      Qb hQb c₀ u _ ((C₁c + C₂c * εJ) * mf) hu (fun y ↦ (hs y).trans_eq (by rw [zpow_one])) x'
      ν').elim
        fun h1 h2 ↦ add_le_add h1 h2) x ν).trans ?_
  exact add_add_le_add_mul_mul_sq_of_le hC₂c hC₄ hεJ hεJs hmf hx.le (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of
`pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness` (the whole torus as every
domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family) and the source
`f = δ_{((r(z), μ'), i)}` on one bond based at the corner `r(z)` of the cell of a site `z`, one
colour.

**The hypotheses of `exists_norm_pullbackGauge_constrainedGreen_mulVec_le` hold together at the
flat field with a nonzero source of one cell**: for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such
that for every rate `0 < μ ≤ μ₀` there are `C₀ ≥ 0` and `ν₀` such that on every tower torus with
`N ≥ ν₀` and every depth `k ≤ K`, at the geometry whose domains are the whole torus, the flat field
and `ε = ε_J = 0`, for every site `z`, direction `μ'` and colour `i` the source
`f = δ_{((r(z), μ'), i)}` is nonzero, is read only on the bonds based in the cell of the corner
`r(z)` (`r(r(z)) = r(z)`) and has colour vectors of norm at most `1`, and the bound of that theorem
reads `‖(((1 - H_π Qb) G - P Pᴴ) f)(x, ν)‖ ≤ C₀ ℓ(x)² e^{-(μ/256) D(x, r(z))}`.

Exercises: (i) premise satisfiability, jointly, at one background, with a nonzero source of one
cell; the hypotheses of that theorem are on the objects only (the geometry, the separation, the
volume, the plaquettes, the current, the source): its constants are existential and the numeric
regime is compiled in its proof. NOT (ii) and NOT (iii): no bound of the current of a curved field
by its plaquettes is in the imports of this file, so no curved background with a small current is
available here. -/
theorem pullbackGauge_constrainedGreen_mulVec_le_flat_witness [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ C₀ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₀ ∧
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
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
      ∀ (z : ι → ZMod (towerSize L N K)) (μ' : ι) (i : κ),
        (Pi.single ((layerCorner L k Ω z, μ'), i) 1 :
          ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) ≠ 0 ∧
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (((1 - Matrix.constrainedMinimizer
              (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
                Qb * Qb) *
              (gaugeComplementHessian L k Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
                P * Pᴴ) *ᵥ Pi.single ((layerCorner L k Ω z, μ'), i) 1) (x, ν)‖ ≤
            C₀ * layerScale L k Ω x ^ 2 *
              Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
                (layerCorner L k Ω z))) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_norm_pullbackGauge_constrainedGreen_mulVec_le b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨C₀, νs, H.1, fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP z μ' i ↦
    ?_⟩
  subst hΩ hW1
  have hLn : L ^ k ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L hkK) N
  have hgeom := isMultiscaleGeometry_const_univ (ι := ι) hL1n hLn
  have hsep : ∀ j, 1 ≤ j → j < k →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) (j + 1),
        ϱs * (L : ℝ) ^ j < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun _ _ _ x hx ↦ absurd (mem_univ x) hx
  have hW0 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) - 1‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) p.site ^ 2 :=
    fun p ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy]
  have hJ0 : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l‖ ≤
        0 / layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) l.site ^ 3 :=
    fun l ↦ by
      rw [current_one, norm_zero]
      exact div_nonneg le_rfl (pow_nonneg (layerScale_pos hL1n _).le 3)
  have hc := layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block z
  have hs0 : ∀ e, ‖(Pi.single ((layerCorner L k (fun _ ↦ univ) z, μ'), i) (1 : ℂ) :
      ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) e‖ ≤ 1 := fun e ↦ by
    by_cases he : e = ((layerCorner L k (fun _ ↦ univ) z, μ'), i)
    · subst he
      simp
    · rw [Pi.single_eq_of_ne he, norm_zero]
      exact zero_le_one
  have hfc : ∀ e, (Pi.single ((layerCorner L k (fun _ ↦ univ) z, μ'), i) (1 : ℂ) :
      ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) e ≠ 0 →
      layerCorner L k (fun _ ↦ univ) e.1.1 = layerCorner L k (fun _ ↦ univ) z := fun e he ↦ by
    by_cases he' : e = ((layerCorner L k (fun _ ↦ univ) z, μ'), i)
    · rw [he']
      exact hc
    · exact absurd (Pi.single_eq_of_ne he' 1) he
  have hfm : ∀ l : (ι → ZMod (towerSize L N K)) × ι,
      ‖euclideanField (Pi.single ((layerCorner L k (fun _ ↦ univ) z, μ'), i) (1 : ℂ)) l‖ ≤ 1 :=
    fun l ↦ by
      refine (norm_euclideanField_le_sum _ l).trans ?_
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [Pi.single_eq_of_ne (by simp [hj]), norm_zero]) (fun h ↦ absurd (mem_univ _) h)]
      exact hs0 _
  refine ⟨fun h ↦ by simpa using congrFun h ((layerCorner L k (fun _ ↦ univ) z, μ'), i),
    fun x ν ↦ ?_⟩
  have key := H.2.2.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.2.2.1.le
    hW0 0 le_rfl H.2.2.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ P hP _ hc _ 1 zero_le_one hfc
    hfm x ν
  exact key.trans_eq (by rw [mul_zero, add_zero, mul_one])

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

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds (the `2 × 2` matrices, depth `K = k = 1`),
at the theorem's largest rate `μ = μ₀`.

**The hypotheses of
`exists_norm_wardSource_hessianCurlDefect_le`
on the background hold together at a curved background, and its conclusion holds there**, with
the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
lower bound. -/
theorem wardSource_hessianCurlDefect_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ C₁ C₂ : ℝ, 0 < μ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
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
      ∀ c₀ : ι → ZMod (towerSize L (N + 1) 1), layerCorner L 1 Ω c₀ = c₀ →
      ∀ (f : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ) (mf : ℝ), 0 ≤ mf →
      (∀ e, f e ≠ 0 → layerCorner L 1 Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ mf) →
      ∀ x : ι → ZMod (towerSize L (N + 1) 1),
        ‖euclideanField ((fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
            (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦
                ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    ((torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ f)) y.1) ⟨w, mem_univ _⟩) -
          fun w : (ι → ZMod (towerSize L (N + 1) 1)) × κ ↦
            (multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
              (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a *ᵥ fun y ↦
                ((multiscaleOperator L 1 Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L 1 Ω
                  (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)) a)⁻¹ *ᵥ
                    ((torusHessianMatrix b τᵣ W * torusDiffMatrix (fun l ↦ 𝒜 (W l)))ᴴ *ᵥ
                      fun l' ↦ (((1 - constrainedMinimizer
                        (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                          (cellKernelMatrix L 1 Ω
                            (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜))
                                Qb a +
                          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹
                        (Qb.submatrix id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
                        Qb.submatrix id (Subtype.val :
                          BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ → _)) *
                        (multiscaleOneFormOperator univ L 1 Ω (fun l ↦ 𝒜 (W l))
                          (cellKernelMatrix L 1 Ω
                            (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜))
                                Qb a +
                          (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val)⁻¹) *ᵥ
                        fun j : BondOn (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) κ ↦ f j.1)
                          ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) x‖ ≤
          (C₁ + C₂ * εJ) * mf * layerScale L 1 Ω x *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_wardSource_hessianCurlDefect_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C₁ h' ↦ h'.elim fun C₂ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, -, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs H.2.2.1 proj
  exact ⟨μ, C₁, C₂, h.1, H.1, H.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      hεs hW εJ hJ0 hJ⟩

/-- Said first: a WITNESS, at the curved background of `exists_curved_plaquette_current_depth_one`
at the theorem's thresholds (the `2 × 2` matrices, depth `K = k = 1`),
at the theorem's largest rate `μ = μ₀`.

**The hypotheses of
`exists_norm_pullbackGauge_constrainedGreen_mulVec_le`
on the background hold together at a curved background, and its conclusion holds there**, with
the print's objects as defining equalities.

Exercises: (i) premise satisfiability of the theorem's hypotheses on the background and the objects,
jointly, at one curved background; its numeric regime is compiled in its proof; (iii)
non-degeneracy: the curvature (the plaquette in the plane `(μ₀, ν₀)` is not `1` at any site),
`ε > 0` and a bond of the levels are stated in the same example. Not (ii). NOT shown: `ε_J > 0` or a
lower bound. -/
theorem pullbackGauge_constrainedGreen_mulVec_le_curved_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a) (proj : 𝕄 →L[ℂ] 𝕄)
    (hproj : ∀ x y z : 𝕄, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ C₀ C₁ : ℝ, 0 < μ ∧ 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι → unitary 𝕄) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 ≤ εJ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary 𝕄) : 𝕄) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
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
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ((ι → ZMod (towerSize L (N + 1) 1))
          × κ) ℂ,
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
      ∀ P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      P = D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ →
      ∀ c₀ : ι → ZMod (towerSize L (N + 1) 1), layerCorner L 1 Ω c₀ = c₀ →
      ∀ (f : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ) (mf : ℝ), 0 ≤ mf →
      (∀ e, f e ≠ 0 → layerCorner L 1 Ω e.1.1 = c₀) → (∀ l, ‖euclideanField f l‖ ≤ mf) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        ‖euclideanField (((1 - Matrix.constrainedMinimizer
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
              Qb) *
            (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ -
              P * Pᴴ) *ᵥ f) (x, ν)‖ ≤
          (C₀ + C₁ * εJ) * mf * layerScale L 1 Ω x ^ 2 *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  refine (exists_norm_pullbackGauge_constrainedGreen_mulVec_le b τ htr hb (ι := ι)
    (κ := κ) hL ha proj hproj).elim fun μ h ↦ ?_
  refine (h.2 μ h.1 le_rfl).elim fun C₀ h' ↦ h'.elim fun C₁ h' ↦ h'.elim fun εs h' ↦
    h'.elim fun εJs h' ↦ h'.elim fun ϱs h' ↦ h'.elim fun νs H ↦ ?_
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs, hJ0, hJs, hW, hJ, hcurv, hne⟩ :=
    exists_curved_plaquette_current_depth_one (L := L) hμν νs (lt_min H.2.2.1 H.2.2.2.1) proj
  exact ⟨μ, C₀, C₁, h.1, H.1, H.2.1, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ,
    H.2.2.2.2 (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs.trans (min_le_left _ _)) hW εJ hJ0 (hJs.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_add_one_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_add_one_sub

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_zpow_two_of_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_le_zpow_two_of_layerCorner

/-- info:
'LatticeGauge.Multiscale.exists_norm_wardSource_hessianCurlDefect_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_wardSource_hessianCurlDefect_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_zpow_zero_of_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_le_zpow_zero_of_cell

/-- info:
'LatticeGauge.Multiscale.add_add_le_add_mul_mul_sq_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.add_add_le_add_mul_mul_sq_of_le

/-- info:
'LatticeGauge.Multiscale.exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_eq_add_gaugeDefect_sub_and_mulVec_eq_greenCorrection

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_add_of_greenCorrection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_mulVec_le_add_of_greenCorrection

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedGreen_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedGreen_mulVec_le

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_le_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_le_flat_witness

/-- info:
'LatticeGauge.Multiscale.wardSource_hessianCurlDefect_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.wardSource_hessianCurlDefect_le_curved_witness

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_le_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.pullbackGauge_constrainedGreen_mulVec_le_curved_witness
