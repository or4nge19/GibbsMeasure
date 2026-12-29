/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledCoarseKernel
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerValue

/-!
# The columns of the constrained minimiser of the pulled form

T. Bałaban, CMP 99 (1985), 389. The constrained minimiser of the pulled form
`G⁻¹ = Δ_π + D R D* + Q* a Q` (below (3.122), (3.126), p. 420) is `H + (P - K Δ P) N (Δ P)ᴴ H`,
`H = H(T⁻¹, Q)`, `K = (1 - H Q) T⁻¹` (`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`).
This file reads the second term through the Ward correction of the Green operators.

* `exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`: for every datum `g`, the
  correction `(P - K Δ P) N (Δ P)ᴴ H diag(m) g` is `A u - G̃ 𝒲 u` for a solution `u` of
  `u = s + Θ u` with the source `s = 𝒲ᴴ H_m g` (abstract matrices on the torus; no bound on `N`).
* `norm_euclideanField_mul_mulVec_le_add_of_wardCorrection`: the value of a column of the
  constrained minimiser of the pulled form is at most the value of the density kernel plus the
  values of `A u` and `G̃ 𝒲 u` on the solutions of `u = s + Θ u`.
* `exp_neg_mul_layerDist_layerCorner_le`, `add_add_le_mul_mul_of_le`: the decay from the corner
  of the cell at a larger rate read at the site, and the constant of a column.
* `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`: the columns
  `H_π diag(m) e_c` of the constrained minimiser of the pulled form at the print's objects,
  `‖(H_π diag(m) e_c)(x, ν)‖ ≤ (C₀ + C₁ ε_J) m_c^{-d} e^{-(μ/256) D(x, a_c)}`, at every rate
  `μ ≤ μ₀`, uniformly in `ε ≤ ε_*` and in the constant `ε_J ≤ ε_J*` of the current;
  `pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness`: its hypotheses together
  at the flat field.
* `exists_norm_star_pullbackGauge_constrainedMinimizer_dotProduct_le`: the pairing of these
  columns with a field `f` of size `F ℓ⁻³`,
  `|⟨H_π diag(m) e_c, f⟩| ≤ (C₀ + C₁ ε_J) F m_c^{-d} ℓ(a_c)^{d-3}`;
  `exists_norm_star_pullbackGauge_constrainedMinimizer_current_le`: the same at the current in the
  trace coordinates of the basis (`norm_euclideanField_trace_mul_le`), `F = C_b ε_J`.
* `wardCorrection_hessianCurlDefect_le_flat_witness`: the hypotheses of
  `exists_norm_wardCorrection_hessianCurlDefect_le` together at the flat field, with a nonzero
  source.

AGAINST THE PRINT, FIRST: the print's operators are on a domain `Ω₀` with Dirichlet conditions
(p. 417), here all links of the torus; the hypothesis on the background is the plaquettes only, in
the place of (3.35), with the bound of the current; the averages of the `1`-forms are a READING of
`Q_j(U)` of (3.15); the data are normalised by `m = L^{j}`.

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

/-- **The correction of the constrained minimiser of the pulled form is the Ward correction of a
solution of `u = s + Θ u`** (the second term of the print's `H` of T. Bałaban, CMP 99 (1985),
389, (3.126), p. 420, written through the objects of `G₀ = T⁻¹`, on the whole torus): with `R`,
`G′`, `Δ`, `D`, `P = D_univ (G′_univ)⁻¹ R` as in `gaugeDefect_sub_eq_submatrix_mulVec` and
`R² = R`, a `G̃` read on the bonds of the torus as `K = (1 - H Qb) T⁻¹`, `H = H(T⁻¹, Qb)`, a
kernel `H_m` read on the bonds as `H diag(m)`, and `N` with `(R - Θ) N = R`,
`Θ = Pᴴ (Δ P) - (Δ P)ᴴ K (Δ P)`: for every datum `g` some `u` solves `u = s + Θ u` (the
functional form of `exists_norm_le_two_mul_of_eq_add_gaugeDefect_sub_of_plaquette`) with the
source `s = 𝒲ᴴ H_m g = R G′⁻¹ (Δ D)ᴴ H_m g`, and
`(P - K (Δ P)) N (Δ P)ᴴ H diag(m) g = A u - G̃ 𝒲 u`, `A u = D G′⁻¹ R u`, `𝒲 u = Δ D G′⁻¹ R u`.
No bound on `N` is used: `u` is `R N (Δ P)ᴴ H diag(m) g` read on the sites. Proof:
`R (Δ P)ᴴ = (Δ P)ᴴ`, `Θ R = Θ` and `P R = P` from `R² = R`, so that `t = R N v`,
`v = (Δ P)ᴴ H diag(m) g`, has `t = v + Θ t` and `(P - K Δ P) N v = (P - K Δ P) t`;
`gaugeDefect_sub_eq_submatrix_mulVec` and `gaugeDefect_conjTranspose_eq_submatrix_mulVec` read
`Θ` and the source on the sites, and `P = D_univ (G′_univ)⁻¹ R` and `G̃` read on the bonds give
the two terms. -/
theorem exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection {C : Type*} [Fintype C]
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
    (g : C → ℂ) :
    ∃ u : (ι → ZMod n) × κ → ℂ,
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
              ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) ∧
      ((P - (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ * (Hs * P)) * N₁ * (Hs * P)ᴴ *
          constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g =
        D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩) -
          fun l' : ((ι → ZMod n) × ι) × κ ↦
            (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
              ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
                (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩ := by
  obtain ⟨K, hK⟩ : ∃ K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      K = (1 - constrainedMinimizer T⁻¹ Qb * Qb) * T⁻¹ := ⟨_, rfl⟩
  rw [← hK] at hGt hN ⊢
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ,
      Θ = Pᴴ * (Hs * P) - (Hs * P)ᴴ * K * (Hs * P) := ⟨_, rfl⟩
  rw [← hΘ] at hN
  have hPR : P * Rl = P := by
    rw [hP, Matrix.mul_assoc (Ds * Gon⁻¹) Rl Rl, hRR]
  have hRP : Rl * (Hs * P)ᴴ = (Hs * P)ᴴ := by
    rw [hP]
    simp only [conjTranspose_mul, hR, ← Matrix.mul_assoc, hRR]
  have hΘR : Θ * Rl = Θ := by
    rw [hΘ, Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hPR]
  have hMR : (P - K * (Hs * P)) * Rl = P - K * (Hs * P) := by
    rw [Matrix.sub_mul]
    simp only [Matrix.mul_assoc, hPR]
  obtain ⟨v, hv⟩ : ∃ v : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ,
      v = (Hs * P)ᴴ *ᵥ ((constrainedMinimizer T⁻¹ Qb * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g) :=
    ⟨_, rfl⟩
  have hRv : Rl *ᵥ v = v := by
    rw [hv, mulVec_mulVec, hRP]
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
  have hcorr : ((P - K * (Hs * P)) * N₁ * (Hs * P)ᴴ * constrainedMinimizer T⁻¹ Qb *
      diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g = (P - K * (Hs * P)) *ᵥ t := by
    rw [ht, hv, mulVec_mulVec, hMR]
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  have hs : (fun w : (ι → ZMod n) × κ ↦
      (Rl *ᵥ fun y ↦ (G'⁻¹ *ᵥ ((Hs * D)ᴴ *ᵥ fun b' ↦
        (Hm *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) =
      fun w : (ι → ZMod n) × κ ↦ v ⟨w, mem_univ _⟩ := by
    refine (gaugeDefect_conjTranspose_eq_submatrix_mulVec Rl Gon G' Hs D Ds P hR hG hH hDs hGon hP
      (fun b' ↦ (Hm *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩)).trans ?_
    rw [hv, ← hHm]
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

/-- **The value of a column of the constrained minimiser of the pulled form, from the density
kernel and the Ward correction** (the value bound of the print's `H` of T. Bałaban, CMP 99 (1985),
389, (3.126), p. 420, reduced to its two terms, on the whole torus): with the objects and the
hypotheses of `exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection`, if
`H_p = H + (P - K Δ P) N (Δ P)ᴴ H` (the identity
`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`), `‖(H_m g)(x, ν)‖ ≤ B₀(x)` at every
bond, and every solution `u` of `u = s + Θ u` with the source `s = 𝒲ᴴ H_m g` has
`‖(A u)(x, ν)‖ + ‖(G̃ 𝒲 u)(x, ν)‖ ≤ B₁(x)` at every bond, then
`‖(H_p diag(m) g)(x, ν)‖ ≤ B₀(x) + B₁(x)`. Proof:
`exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection` and the triangle inequality. -/
theorem norm_euclideanField_mul_mulVec_le_add_of_wardCorrection {C : Type*} [Fintype C]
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
    (hH₀ : ∀ x ν, ‖euclideanField (fun b' : ((ι → ZMod n) × ι) × κ ↦
      (Hm *ᵥ g) ⟨b', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ B₀ x)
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
      ∀ x ν, ‖euclideanField (D *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
          (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) (x, ν)‖ +
        ‖euclideanField (fun l' : ((ι → ZMod n) × ι) × κ ↦
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (G'⁻¹ *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1) ⟨l', Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        B₁ x)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((Hp * diagonal (fun c ↦ ((m c : ℝ) : ℂ))) *ᵥ g) (x, ν)‖ ≤ B₀ x + B₁ x := by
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
  rw [hsplit, euclideanField_add, euclideanField_sub]
  exact (norm_add_le _ _).trans (add_le_add (hH₀ x ν) ((norm_sub_le _ _).trans (hW u hu x ν)))

end Layer

section Corner

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The decay from the corner of the cell at a larger rate, read from the site**: on a
multiscale geometry, for rates `0 ≤ λ ≤ λ'`,
`e^{-λ' D(r(x), a)} ≤ e^{λ d} e^{-λ D(x, a)}`, `r(x)` the corner of the cell of `x`, `d = |ι|`.
Proof: `layerDist_nonneg` and `exp_layerDist_layerCorner_le_mul` at `τ = -λ`. -/
theorem exp_neg_mul_layerDist_layerCorner_le (hgeom : IsMultiscaleGeometry L k Ω)
    {lam lam' : ℝ} (hlam : 0 ≤ lam) (hll : lam ≤ lam') (x a : ι → ZMod n) :
    Real.exp (-(lam' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) a)) ≤
      Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x a)) := by
  have hD : 0 ≤ layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) a :=
    layerDist_nonneg (Nat.cast_nonneg L) _ _
  have h1 : Real.exp (-(lam' * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) a)) ≤
      Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) a)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hll hD))
  have h2 := (exp_layerDist_layerCorner_le_mul hgeom (-lam) a x).1
  have h3 : Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) a)) ≤
      Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x a)) := by
    simpa only [neg_mul, abs_neg, abs_of_nonneg hlam] using h2
  exact h1.trans h3

end Corner

/-- **The constant of a column of the constrained minimiser of the pulled form**: with
`0 ≤ ε_J ≤ ε_J*` and nonnegative `C₄`, `C_B`, `m`, `e`,
`C m (E e) + (C₃ (C_B ε_J m) e + C₄ ε_J (C_B ε_J m) e) ≤ (C E + C_B (C₃ + C₄ ε_J*) ε_J) m e`
(the density kernel at the constant `C`, the two terms of the Ward correction on the solution with
the source `C_B ε_J m ℓ⁻¹ e`). -/
theorem add_add_le_mul_mul_of_le {C E m CB εJ εJs C₃ C₄ e : ℝ} (hC₄ : 0 ≤ C₄) (hCB : 0 ≤ CB)
    (hεJ : 0 ≤ εJ) (hεJs : εJ ≤ εJs) (hm : 0 ≤ m) (he : 0 ≤ e) :
    C * m * (E * e) + (C₃ * (CB * εJ * m) * e + C₄ * εJ * (CB * εJ * m) * e) ≤
      (C * E + CB * (C₃ + C₄ * εJs) * εJ) * m * e := by
  have h : C₄ * εJ * (CB * εJ * m) * e ≤ C₄ * εJs * (CB * εJ * m) * e :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεJs hC₄)
      (mul_nonneg (mul_nonneg hCB hεJ) hm)) he
  exact (add_le_add le_rfl (add_le_add le_rfl h)).trans_eq (by ring)

section Coordinates

omit [Fintype ι] [LinearOrder ι] [DecidableEq κ] in
/-- **The trace coordinates of a field of the colour algebra on the links**: for a real-linear
functional `τ'` on `A` and `b : κ → A`, the colour field `((x, ν), i) ↦ τ'(b_i V(x, ν))` of a
field `V` on the links has `‖·(x, ν)‖ ≤ (∑_i ‖τ'‖ ‖b_i‖) ‖V(x, ν)‖` (the coordinates in which the
current `V = J` pairs with the columns of the constrained minimiser). Proof:
`norm_euclideanField_le_sum`, `ContinuousLinearMap.le_opNorm` and `norm_mul_le`. -/
theorem norm_euclideanField_trace_mul_le {X A : Type*} [CStarAlgebra A] (τ' : A →L[ℝ] ℝ)
    (bv : κ → A) (V : LatticeLink X ι → A) (x : X) (ν : ι) :
    ‖euclideanField (fun q : (X × ι) × κ ↦ ((τ' (bv q.2 * V ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ)) (x, ν)‖ ≤
      (∑ i, ‖τ'‖ * ‖bv i‖) * ‖V ⟨x, ν⟩‖ := by
  refine (norm_euclideanField_le_sum _ (x, ν)).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  rw [Complex.norm_real, mul_assoc]
  exact (τ'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg τ'))

end Coordinates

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
place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; VALUE norms only, in the
carrier's normalisation of the data (`m = L^{j}`).

**The columns of the constrained minimiser of the pulled form at the print's objects, with the
rate and the constants chosen before the plaquette constant and the constant of the current** (the
value part of the bound of the constrained minimiser `H` of the pulled form
`G⁻¹ = Δ_π + D R D* + Q* a Q`, (3.126), p. 420; the print bounds `H₀` in (3.133), p. 422): for
`L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every rate `0 < μ ≤ μ₀` there are
`C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`, `a`, `μ` and the colour
algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the geometry, the separation and
the background, such that on every multiscale geometry `(k, Ω)` of the tower torus with `k ≤ K`,
`N ≥ ν_*`, separated at `ϱ ≥ ϱ_*`, at every background `W` with `‖W(∂p) - 1‖ ≤ ε ℓ(p)⁻²`,
`0 ≤ ε ≤ ε_*`, and current at most `ε_J ℓ⁻³`, `0 ≤ ε_J ≤ ε_J*`, with `Qb`, `Wb`, `Q'`, `D`, `R` the
print's objects of `exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`, for every
bond-colour `c` with anchor `a_c` and every bond `(x, ν)`:
`‖(H_π diag(m) e_c)(x, ν)‖ ≤ (C₀ + C₁ ε_J) m_c^{-d} e^{-(μ/256) D(x, a_c)}`, `H_π = H(G, Qb)`,
`m_c = L^{j(c)}`. Read at the corner of the cell of `x` the bound costs the factor `e^{(μ/256) d}`
(`exp_layerDist_layerCorner_le_mul`). Proof: `H_π = H + (P - K Δ P) N (Δ P)ᴴ H`
(`exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette`) and
`norm_euclideanField_mul_mulVec_le_add_of_wardCorrection`, with `H` and `K` read on the bonds of
the torus (`submatrix_constrainedGreen_oneFormOperator_add_hessianCurlDefect_eq`); the density
kernel by `exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le` (its rate
`λ₁ ≥ μ/256`, read at the site by `exp_neg_mul_layerDist_layerCorner_le`), the source
`𝒲ᴴ H_m e_c` by `exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le` (the constant
`C_B ε_J m_c^{-d}` at the weight `ℓ⁻¹`), the Ward correction on the solution by
`exists_norm_wardCorrection_hessianCurlDefect_le`, and `add_add_le_mul_mul_of_le`:
`μ₀ = min(μ₀(columns), μ₀(correction), 256 λ₁)`, `C₀ = C e^{(μ/256) d}`,
`C₁ = C_B (C₃ + C₄ ε_J*)`. -/
theorem exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le [Nonempty ι]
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
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
          (C₀ + C₁ * εJ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  refine (exists_pullbackGauge_constrainedMinimizer_eq_of_plaquette b τ htr hb (ι := ι) (κ := κ)
    hL ha).elim fun ϱ₀ h ↦ h.elim fun ε₁ h ↦ h.elim fun ν₀ hD2 ↦ ?_
  refine (exists_norm_constrainedMinimizer_mul_mulVec_hessianCurlDefect_le b τ htr hb (ι := ι)
    (κ := κ) hL ha).elim fun lam₁ h ↦ h.elim fun C hH₁ ↦ ?_
  refine hH₁.2.2.elim fun εs₁ h ↦ h.elim fun ϱs₁ h ↦ h.elim fun νs₁ H₁ ↦ ?_
  refine (exists_rate_norm_gaugeDefect_conjTranspose_constrainedMinimizer_le b τ htr hb (ι := ι)
    hL ha proj hproj).elim fun μ₂ h₂ ↦ ?_
  refine (exists_norm_wardCorrection_hessianCurlDefect_le b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₄ h₄ ↦ ?_
  have hlam₁ := hH₁.1
  have hC := hH₁.2.1
  refine ⟨min (min μ₂ μ₄) (256 * lam₁), lt_min (lt_min h₂.1 h₄.1) (mul_pos (by norm_num) hlam₁),
    fun μ hμ hμ₀ ↦ ?_⟩
  refine (h₂.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_left _ _)))).elim
    fun CB h ↦ h.elim fun εs₂ h ↦ h.elim fun ϱs₂ h ↦ h.elim fun νs₂ H₂ ↦ ?_
  refine (h₄.2 μ hμ (hμ₀.trans ((min_le_left _ _).trans (min_le_right _ _)))).elim
    fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun εs₄ h ↦ h.elim fun εJs₄ h ↦ h.elim fun ϱs₄ h ↦
      h.elim fun νs₄ H₄ ↦ ?_
  have hμl : μ / 8 / 32 ≤ lam₁ := by linarith only [hμ₀.trans (min_le_right _ _)]
  have hμ8 : 0 ≤ μ / 8 / 32 := (div_pos (div_pos hμ (by norm_num)) (by norm_num)).le
  have hCB := H₂.1
  have hC₃ := H₄.1
  have hC₄ := H₄.2.1
  have hεJs₄ := H₄.2.2.2.1
  refine ⟨C * Real.exp (μ / 8 / 32 * Fintype.card ι), CB * (C₃ + C₄ * εJs₄),
    min (min ε₁ εs₁) (min εs₂ εs₄), εJs₄, max (max ϱ₀ ϱs₁) (max ϱs₂ ϱs₄),
    max (max ν₀ νs₁) (max νs₂ νs₄), mul_nonneg hC (Real.exp_pos _).le,
    mul_nonneg hCB (add_nonneg hC₃ (mul_nonneg hC₄ hεJs₄.le)),
    lt_min (lt_min hD2.1 H₁.1) (lt_min H₂.2.1 H₄.2.2.1), hεJs₄,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' Dm
      hDm Rℓ hRℓ c x ν ↦ ?_⟩
  have hN₀ : ν₀ ≤ N := (le_max_left ν₀ νs₁).trans ((le_max_left _ _).trans hN)
  have hN₁ : νs₁ ≤ N := (le_max_right ν₀ νs₁).trans ((le_max_left _ _).trans hN)
  have hN₂ : νs₂ ≤ N := (le_max_left νs₂ νs₄).trans ((le_max_right _ _).trans hN)
  have hN₄ : νs₄ ≤ N := (le_max_right νs₂ νs₄).trans ((le_max_right _ _).trans hN)
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left ϱ₀ ϱs₁).trans ((le_max_left _ _).trans hϱ)
  have hϱ₁ : ϱs₁ ≤ ϱ := (le_max_right ϱ₀ ϱs₁).trans ((le_max_left _ _).trans hϱ)
  have hϱ₂ : ϱs₂ ≤ ϱ := (le_max_left ϱs₂ ϱs₄).trans ((le_max_right _ _).trans hϱ)
  have hϱ₄ : ϱs₄ ≤ ϱ := (le_max_right ϱs₂ ϱs₄).trans ((le_max_right _ _).trans hϱ)
  have hε₁ : ε ≤ ε₁ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεs₁ : ε ≤ εs₁ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεs₂ : ε ≤ εs₂ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs₄ : ε ≤ εs₄ := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hD2' := hD2.2 N K hN₀ k Ω hkK hgeom ϱ hϱ₀ hsep W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hε₁ (sq_nonneg _))) Qb hQb Wb hWb Q' hQ'
    Dm hDm Rℓ hRℓ _ rfl _ rfl
  refine hD2'.1.elim fun N₁ hNe ↦ ?_
  have hid := hD2'.2 N₁ hNe
  have hcol := H₂.2.2 N K k Ω hgeom hkK hN₂ ϱ hϱ₂ hsep W ε hε0 hεs₂ hW εJ hεJ hJ Qb hQb c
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
  have hm : 0 ≤ (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  refine (norm_euclideanField_mul_mulVec_le_add_of_wardCorrection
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
        (c.1.1.1.1 : ℕ)) _ hRp.isSelfAdjoint hRp.isIdempotentElem
    isHermitian_multiscaleOperator (isHermitian_torusHessianMatrix b τᵣ W) rfl rfl rfl hB6.1 hB6.2
    hNe hid (Pi.single c 1)
    (fun x' ↦ C * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      (Real.exp (μ / 8 / 32 * Fintype.card ι) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))))))
    (fun x' ↦ C₃ * (CB * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) +
      C₄ * εJ * (CB * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹) *
        Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x'
          (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
            else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
              (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))))
    (fun x' ν' ↦ ((H1 x' ν').trans_eq (by rw [hs1, mul_one])).trans
      (mul_le_mul_of_nonneg_left (exp_neg_mul_layerDist_layerCorner_le hgeom hμ8 hμl x' _)
        (mul_nonneg hC hm)))
    (fun u hu x' ν' ↦ (H4 u _ _ hu hcol x' ν').elim fun h1 h2 ↦ add_le_add h1 h2) x ν).trans ?_
  exact add_add_le_mul_mul_of_le hC₄ hCB hεJ hεJs hm (Real.exp_pos _).le

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le` (the
print's averages read as the carrier's tower block-sum averages; all links of the torus; the
plaquette bound in the place of (3.35), with the bound `ε_J ℓ⁻³` of the current; `L ≥ 3`; the
carrier's normalisation `m = L^{j}` of the data).

**The pairing of the columns of the constrained minimiser of the pulled form with a field at the
weight `ℓ⁻³`, at the print's objects, with the rate and the constants chosen before the plaquette
constant and the constant of the current** (the pairing that reads the adjoint `H*` of the
constrained minimiser `H` of the pulled form, T. Bałaban, CMP 99 (1985), 389, (3.126), p. 420, on
a field of the size `ℓ⁻³` of the current): for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that
for every rate
`0 < μ ≤ μ₀` there are `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*`, depending on `d`, `L`,
`a`, `μ` and the colour algebra with `b`, `τ`, `proj`, bound before the volume, the depth, the
geometry, the separation and the background, such that, with the hypotheses and the objects of
`exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`, for every bond-colour `c`
with anchor `a_c` and every field `f` on the bonds with `‖f(x, ν)‖ ≤ F ℓ(x)⁻³`:
`|⟨H_π diag(m) e_c, f⟩| ≤ (C₀ + C₁ ε_J) F m_c^{-d} ℓ(a_c)^{d-3}`, `m_c = L^{j(c)}`. Proof:
`exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le` at the rate `μ/256` and
`norm_star_dotProduct_le_of_decay_of_current` at `p = 0`, `r = -3`, with `|d - 3| θ ≤ μ/1024`,
`θ = log L / (ϱ - 1)`, and the counting condition at `μ/1024` from the separation `ϱ_*`
(`mul_log_div_sub_one_le_half_of_one_add_le`, `counting_le_of_one_add_le`);
`C_i = d C_i′ e^{d μ/256} L^{|d-3|} κ_{μ/1024}`. -/
theorem exists_norm_star_pullbackGauge_constrainedMinimizer_dotProduct_le [Nonempty ι]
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
        (f : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (F : ℝ), 0 ≤ F →
        (∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField f (x, ν)‖ ≤ F * layerScale L k Ω x ^ (-3 : ℤ)) →
        ‖star ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ⬝ᵥ f‖ ≤
          (C₀ + C₁ * εJ) * F * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))) ^
              ((Fintype.card ι : ℤ) - 3) := by
  refine (exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb (ι := ι)
    hL ha proj hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  have hlam : 0 < μ / 8 / 32 := div_pos (div_pos hμ (by norm_num)) (by norm_num)
  have hX : 0 ≤ Real.exp (2 * Fintype.card ι * (μ / 8 / 32 / 2)) *
      (L : ℝ) ^ ((0 : ℤ) + (-3) + Fintype.card ι).natAbs *
      layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 2) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg (Nat.cast_nonneg L) _))
      (layerSumConst_nonneg (Fintype.card ι) L (μ / 8 / 32 / 2 / 2))
  refine ⟨Fintype.card ι * C₀ * (Real.exp (2 * Fintype.card ι * (μ / 8 / 32 / 2)) *
      (L : ℝ) ^ ((0 : ℤ) + (-3) + Fintype.card ι).natAbs *
      layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 2)),
    Fintype.card ι * C₁ * (Real.exp (2 * Fintype.card ι * (μ / 8 / 32 / 2)) *
      (L : ℝ) ^ ((0 : ℤ) + (-3) + Fintype.card ι).natAbs *
      layerSumConst (Fintype.card ι) L (μ / 8 / 32 / 2 / 2)), εs, εJs,
    max (max ϱs 2) (max (1 + 2 * (((0 : ℤ) + (-3) + Fintype.card ι).natAbs : ℝ) *
      Real.log L / (μ / 8 / 32 / 2)) (1 + 4 * Fintype.card ι * Real.log L / (μ / 8 / 32 / 2 / 2))),
    νs, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) H.1) hX,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) H.2.1) hX, H.2.2.1, H.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ c f F hF hf ↦ ?_⟩
  have hϱs : ϱs ≤ ϱ := (le_max_left ϱs 2).trans ((le_max_left _ _).trans hϱ)
  have hϱ1 : 1 < ϱ :=
    lt_of_lt_of_le (by norm_num) ((le_max_right ϱs 2).trans ((le_max_left _ _).trans hϱ))
  have hθ := mul_log_div_sub_one_le_half_of_one_add_le (half_pos hlam) hϱ1
    ((le_max_left _ _).trans ((le_max_right _ _).trans hϱ))
  have hc := counting_le_of_one_add_le (Fintype.card ι) (half_pos (half_pos hlam))
    ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ))
  have hm : 0 ≤ (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  have key := norm_star_dotProduct_le_of_decay_of_current hgeom hϱ1 hsep 0 (-3) hlam hθ hc
    (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
      else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
        (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K)))
    (mul_nonneg (add_nonneg H.1 (mul_nonneg H.2.1 hεJ)) hm) hF _ f
    (fun x ν ↦ (H.2.2.2.2 N K k Ω hgeom hkK hN ϱ hϱs hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb
      Wb hWb Q' hQ' D hD Rℓ hRℓ c x ν).trans_eq (by rw [zpow_zero, mul_one])) hf
  rw [show ((0 : ℤ) + (-3) + Fintype.card ι) = (Fintype.card ι : ℤ) - 3 by ring] at key ⊢
  exact key.trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- Said first: as for `exists_norm_star_pullbackGauge_constrainedMinimizer_dotProduct_le`; the
current is read in the trace coordinates `J_i(x, ν) = τ_r(b_i J(x, ν))` of `b`.

**The pairing of the columns of the constrained minimiser of the pulled form with the current, at
the print's objects, with the rate and the constants chosen before the plaquette constant and the
constant of the current**: for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every rate
`0 < μ ≤ μ₀` there are `C₀, C₁ ≥ 0`, `ε_* > 0`, `ε_J* > 0`, `ϱ_*` and `ν_*` (bound as in
`exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le`) such that, with its
hypotheses and objects, for every bond-colour `c` with anchor `a_c`:
`|⟨H_π diag(m) e_c, J⟩| ≤ (C₀ + C₁ ε_J) ε_J m_c^{-d} ℓ(a_c)^{d-3}`, `J` the current in the trace
coordinates of `b` (`‖J(l)‖ ≤ ε_J ℓ⁻³`). Proof:
`exists_norm_star_pullbackGauge_constrainedMinimizer_dotProduct_le` at `F = C_b ε_J`,
`C_b = ∑_i ‖τ_r‖ ‖b_i‖` (`norm_euclideanField_trace_mul_le`). -/
theorem exists_norm_star_pullbackGauge_constrainedMinimizer_current_le [Nonempty ι]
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
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ,
        ‖star ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
            current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
              ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))‖ ≤
          (C₀ + C₁ * εJ) * εJ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            layerScale L k Ω (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
              else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))) ^
              ((Fintype.card ι : ℤ) - 3) := by
  refine (exists_norm_star_pullbackGauge_constrainedMinimizer_dotProduct_le b τ htr hb (ι := ι)
    hL ha proj hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  have hCb : 0 ≤ ∑ i, ‖τᵣ‖ * ‖(b i : A)‖ :=
    sum_nonneg fun i _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨C₀ * ∑ i, ‖τᵣ‖ * ‖(b i : A)‖, C₁ * ∑ i, ‖τᵣ‖ * ‖(b i : A)‖, εs, εJs, ϱs, νs,
    mul_nonneg H.1 hCb, mul_nonneg H.2.1 hCb, H.2.2.1, H.2.2.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb Q' hQ' D hD
      Rℓ hRℓ c ↦ ?_⟩
  have hf : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
      ‖euclideanField (fun q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ((τᵣ ((b q.2 : A) *
        current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W
          ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ)) (x, ν)‖ ≤
        (∑ i, ‖τᵣ‖ * ‖(b i : A)‖) * εJ * layerScale L k Ω x ^ (-3 : ℤ) := fun x ν ↦ by
    refine (norm_euclideanField_trace_mul_le τᵣ (fun i ↦ (b i : A))
      (current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) proj 1 W) x ν).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hJ ⟨x, ν⟩).trans_eq ?_) hCb
    change εJ / layerScale L k Ω x ^ 3 = εJ * layerScale L k Ω x ^ (-3 : ℤ)
    rw [_root_.zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have key := H.2.2.2.2 N K k Ω hgeom hkK hN ϱ hϱ hsep W ε hε0 hεs hW εJ hεJ hεJs hJ Qb hQb Wb hWb
    Q' hQ' D hD Rℓ hRℓ c _ _ (mul_nonneg hCb hεJ) hf
  exact key.trans_eq (by ring)

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_sub_le_flat_witness` (the whole
torus as every domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family).

**The hypotheses of `exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le` hold
together at the flat field**: for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every rate
`0 < μ ≤ μ₀` there are `C₀ ≥ 0` and `ν₀` such that on every tower torus with `N ≥ ν₀` and every
depth `k ≤ K`, at the geometry whose domains are the whole torus, the flat field and
`ε = ε_J = 0`, the hypotheses of that theorem hold at its separation `ϱ_*`, and its bound reads
`‖(H_π diag(m) e_c)(x, ν)‖ ≤ C₀ m_c^{-d} e^{-(μ/256) D(x, a_c)}`.

Exercises: (i) premise satisfiability, jointly, at one background; the hypotheses of that theorem
are on the objects only (the geometry, the separation, the volume, the plaquettes, the current):
its constants are existential and the numeric regime is compiled in its proof. NOT (ii) and NOT
(iii): no bound of the current of a curved field by its plaquettes is compiled, so no curved
background with a small current is available here. -/
theorem pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness [Nonempty ι]
    [Nonempty κ] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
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
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (x : ι → ZMod (towerSize L N K)) (ν : ι),
        ‖euclideanField ((constrainedMinimizer (gaugeComplementHessian L k Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
          C₀ * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x
              (if layer k Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L N K))))) := by
  have hL1n : 1 ≤ L := by omega
  refine (exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le b τ htr hb (ι := ι)
    hL ha proj hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₀ h ↦ h.elim fun C₁ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨C₀, νs, H.1, fun N K _ hN k hkK Ω hΩ W hW1 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c x ν ↦ ?_⟩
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
  have key := H.2.2.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.2.2.1.le hW0
    0 le_rfl H.2.2.2.1.le hJ0 Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ c x ν
  exact key.trans_eq (by rw [mul_zero, add_zero])

open scoped Matrix.Norms.L2Operator in
/-- Said first: a WITNESS, with the data of `pullbackGauge_coarse_sub_le_flat_witness` (the whole
torus as every domain, the flat field, `ε = ε_J = 0`, the print's averages at the contour family)
and the source `s = δ_{(c₀, i)}` at one site and one colour.

**The hypotheses of `exists_norm_wardCorrection_hessianCurlDefect_le` hold together at the flat
field with a nonzero source**: for `L ≥ 3` and `a > 0` there is `μ₀ > 0` such that for every rate
`0 < μ ≤ μ₀` there are `C₃ ≥ 0` and `ν₀` such that on every tower torus with `N ≥ ν₀` and every
depth `k ≤ K`, at the geometry whose domains are the whole torus, the flat field and
`ε = ε_J = 0`, the source `s = δ_{(c₀, i)} ≠ 0` has `‖s(y)‖ ≤ ℓ(c₀) ℓ(y)⁻¹ e^{-(μ/256) D(y, c₀)}`
and solves `s = s + Θ s` (`Δ D = 0` there: the current vanishes,
`norm_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_le`), so that the bound of that
theorem reads `‖(A s)(x, ν)‖ ≤ C₃ ℓ(c₀) e^{-(μ/256) D(x, c₀)}`.

Exercises: (i) premise satisfiability, jointly, at one background, with a nonzero source (the
conjunct `s ≠ 0` is stated). NOT (ii). NOT (iii) for the background: the field is flat, so
`Θ = 0` and the solution is the source itself; no bound of the current of a curved field by its
plaquettes is compiled, so no curved background with a small current is available here. -/
theorem wardCorrection_hessianCurlDefect_le_flat_witness [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a)
    (proj : A →L[ℂ] A) (hproj : ∀ x y z : A, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ → ∃ C₃ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₃ ∧
    ∀ (N K : ℕ) [NeZero N], ν₀ ≤ N → ∀ k : ℕ, k ≤ K →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), Ω = (fun _ ↦ univ) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A, W = 1 →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (i : κ),
        (Pi.single (c₀, i) 1 : (ι → ZMod (towerSize L N K)) × κ → ℂ) ≠ 0 ∧
        ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι),
          ‖euclideanField (torusDiffMatrix (fun l ↦ 𝒜 (W l)) *ᵥ
            ((multiscaleOperator L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a)⁻¹ *ᵥ
            fun q : (ι → ZMod (towerSize L N K)) × κ ↦
              (multiscaleLandauProjection univ L k Ω (fun l ↦ 𝒜 (W l)) (cellKernelMatrix L k Ω
              (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a *ᵥ fun y ↦
                (Pi.single (c₀, i) 1 : (ι → ZMod (towerSize L N K)) × κ → ℂ) y.1)
                ⟨q, mem_univ _⟩)) (x, ν)‖ ≤
            C₃ * layerScale L k Ω c₀ * Real.exp (-(μ / 8 / 32 *
              layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  have hL1n : 1 ≤ L := by omega
  have hτs : ∀ x : A, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) (star x)).re =
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  refine (exists_norm_wardCorrection_hessianCurlDefect_le b τ htr hb (ι := ι) hL ha proj
    hproj).elim fun μ₀ h ↦ ⟨μ₀, h.1, fun μ hμ hμ₀ ↦ ?_⟩
  refine (h.2 μ hμ hμ₀).elim fun C₃ h ↦ h.elim fun C₄ h ↦ h.elim fun εs h ↦ h.elim fun εJs h ↦
    h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  refine ⟨C₃, νs, H.1, fun N K _ hN k hkK Ω hΩ W hW1 c₀ i ↦ ?_⟩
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
  have hΔD : torusHessianMatrix b τᵣ (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) *
      torusDiffMatrix (fun l ↦ 𝒜 ((1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l)) =
        0 :=
    Matrix.ext fun p g ↦ norm_le_zero_iff.1
      ((norm_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_le b
        (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj 1 p g).trans_eq
          (by rw [current_one, norm_zero, mul_zero]))
  have hs : ∀ y : ι → ZMod (towerSize L N K),
      ‖euclideanField (Pi.single (c₀, i) 1 : (ι → ZMod (towerSize L N K)) × κ → ℂ) y‖ ≤
        layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) c₀ *
          layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) y ^ (-1 : ℤ) *
          Real.exp (-(μ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k
              (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) y c₀)) := fun y ↦ by
    by_cases hy : y = c₀
    · subst hy
      rw [layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero, mul_one,
        _root_.zpow_neg_one, mul_inv_cancel₀ (layerScale_pos hL1n _).ne']
      refine (norm_euclideanField_le_sum _ y).trans (le_of_eq ?_)
      rw [Fintype.sum_eq_single i fun j hj ↦ by
          rw [Pi.single_eq_of_ne (fun e ↦ hj (congrArg Prod.snd e)), norm_zero],
        Pi.single_eq_same, norm_one]
    · refine (norm_euclideanField_le_sum _ y).trans (le_of_eq_of_le
        (sum_eq_zero fun j _ ↦ by
          rw [Pi.single_eq_of_ne (fun e ↦ hy (congrArg Prod.fst e)), norm_zero]) ?_)
      exact mul_nonneg (mul_nonneg (layerScale_pos hL1n _).le
        (zpow_nonneg (layerScale_pos hL1n _).le _)) (Real.exp_pos _).le
  refine ⟨fun h ↦ by simpa using congrFun h (c₀, i), fun x ν ↦ ?_⟩
  exact (H.2.2.2.2 N K k (fun _ ↦ univ) hgeom hkK hN ϱs le_rfl hsep 1 0 le_rfl H.2.2.1.le hW0 0
    le_rfl H.2.2.2.1.le hJ0 _ rfl c₀ _ _ _ (by
      funext w
      simp only [Pi.add_apply, hΔD, conjTranspose_zero, zero_mulVec, sub_self, add_zero]) hs x
    ν).1

end Regime

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_eq_add_gaugeDefect_sub_and_mulVec_eq_wardCorrection

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mul_mulVec_le_add_of_wardCorrection'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mul_mulVec_le_add_of_wardCorrection

/-- info:
'LatticeGauge.Multiscale.exp_neg_mul_layerDist_layerCorner_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exp_neg_mul_layerDist_layerCorner_le

/-- info:
'LatticeGauge.Multiscale.add_add_le_mul_mul_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_add_le_mul_mul_of_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_trace_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_trace_mul_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_pullbackGauge_constrainedMinimizer_mul_mulVec_single_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_star_pullbackGauge_constrainedMinimizer_dotProduct_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_star_pullbackGauge_constrainedMinimizer_dotProduct_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_star_pullbackGauge_constrainedMinimizer_current_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_star_pullbackGauge_constrainedMinimizer_current_le

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_mul_mulVec_single_le_flat_witness

/-- info:
'LatticeGauge.Multiscale.wardCorrection_hessianCurlDefect_le_flat_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.wardCorrection_hessianCurlDefect_le_flat_witness
