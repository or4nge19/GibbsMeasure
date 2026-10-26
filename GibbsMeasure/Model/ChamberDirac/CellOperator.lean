/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ComplexSymbol
public import GibbsMeasure.Model.ChamberDirac.BlockMean
public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift
public import GibbsMeasure.Mathlib.Analysis.Matrix.CexpCurve

/-!
# The block-penalized chamber operator on one unit cell

[TP1] §4, proof of Proposition 4.2: on the Bloch space of one unit cell of `N` fine sites per
side (mesh `τ = 1/N`), in the periodic gauge, at a quasi-momentum `p ∈ ℂ^(n+1)`, the block-penalized
chamber operator is

  `𝒯(p) = N 𝒟(e^{i p/N}) + μ + b Π(p)`

(`AffineSignedPerm.cellOperator`): `𝒟(z)` the massless chamber Dirac matrix of the fine torus
`(ℤ/N)^(n+1)` with the constant complex link field `e^{i p_μ / N}` (`constantLinkC`,
`chamberDiracC`), the factor `N = τ⁻¹` the mesh, and `Π(p)` the mean over the cell and its chamber
labels with the phases `e^{i p · x / N}` (`cellPhase`, `blockMeanUnits`), `x ∈ {0, …, N - 1}^(n+1)`
the box coordinates. At real `p` the link field is unimodular and `Π(p)` is the orthogonal
projection `blockMean` (`cellOperator_ofReal`).

**Derivatives along a coordinate.** Only the external hops of direction `ν` and the phases of
`Π` depend on `p_ν`: the external hop is `diag(e^{i σ p_μ / N}) H` (`chamberDiracC_constantLinkC`,
`bondPhaseC_constantLinkC_last`, `momentumPhase`) and `Π(p) = Φ⁻¹ Π⁰ Φ`. Hence along
`z ↦ 𝒯(p + (z - p_ν) e_ν)` the operator is a constant plus two exponential conjugation curves
(`Matrix.cexpCurve`; `cellOperator_update_eq`), with derivatives
`𝒯_j(p) = -N T^{hop}_j + b T^{Π}_j` (`cellOperatorDeriv`, `hasDerivAt_cellOperator_update`,
`hasDerivAt_cellOperatorDeriv_update`) and the rates `‖a‖ ≤ 1/N` for the hop, `‖λ‖ < 1` for
the block phases (`norm_cellHopRate_le`, `norm_cellBlockRate_le`).

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, proof of Proposition 4.2 (the periodic gauge and
  eq:term-Bloch-derivatives).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell

namespace AffineSignedPerm

variable {n : ℕ}

/-! ### Constant complex link fields -/

/-- The **constant complex link field** `e^{i φ_μ}` on the links of direction `μ`, for a complex
momentum `φ`; at real `φ` it is `constantLink` (`constantLinkC_ofReal`). -/
def constantLinkC {X : Type*} (φ : Fin (n + 1) → ℂ) : CubicalCell X (Fin (n + 1)) 1 → ℂ :=
  fun b ↦ Complex.exp (φ (linkEquiv.symm b).2 * Complex.I)

theorem constantLinkC_linkEquiv {X : Type*} (φ : Fin (n + 1) → ℂ) (l : X × Fin (n + 1)) :
    constantLinkC φ (linkEquiv l) = Complex.exp (φ l.2 * Complex.I) := by
  simp [constantLinkC]

theorem constantLinkC_ofReal {X : Type*} (φ : Fin (n + 1) → ℝ) :
    constantLinkC (X := X) (fun μ ↦ (φ μ : ℂ)) = fun b ↦ ((constantLink φ b : Circle) : ℂ) := by
  funext b
  simp [constantLinkC, constantLink, Circle.coe_exp]

/-- **The external bond phase of a constant complex link field** is the momentum phase
`e^{i σ φ_μ}`, `g e₀ = σ e_μ`. -/
theorem bondPhaseC_constantLinkC_last {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (φ : Fin (n + 1) → ℂ) (x : X × SignedPerm (Fin (n + 1))) :
    bondPhaseC p (constantLinkC φ) x (Fin.last (n + 1)) = momentumPhase φ x.2 := by
  unfold bondPhaseC momentumPhase
  rw [ite_eq_left rfl]
  rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
  · rw [ite_eq_left h, constantLinkC_linkEquiv, h]
    simp
  · rw [ite_eq_right (by rw [h]; decide), constantLinkC_linkEquiv, h, ← Complex.exp_neg]
    simp

theorem bondPhaseC_castSucc {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x : X × SignedPerm (Fin (n + 1))) (j : Fin (n + 1)) :
    bondPhaseC p z x j.castSucc = 1 := by
  unfold bondPhaseC
  rw [ite_eq_right (Fin.castSucc_ne_last j)]

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s]
  [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ)

/-- The **internal part of the chamber Dirac matrix**: the mass and the internal hops, which do
not see the link field. -/
def chamberDiracInternal :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (M : ℂ) • 1 - ∑ j : Fin (n + 1), hoppingMatrix (chamberNeighbor p · j.castSucc) fun x ↦
    bondHopping γ w ρ x.2 j.castSucc

/-- The **external hop without phases**. -/
def chamberHopLast :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  hoppingMatrix (chamberNeighbor p · (Fin.last (n + 1))) fun x ↦
    bondHopping γ w ρ x.2 (Fin.last (n + 1))

/-- **The chamber Dirac matrix of a constant complex link field**:
`𝒟(e^{iφ}) = 𝒟_int - diag(e^{i σ φ_μ}) H_ext`. -/
theorem chamberDiracC_constantLinkC (φ : Fin (n + 1) → ℂ) :
    chamberDiracC p γ w ρ M (constantLinkC φ) = chamberDiracInternal p γ w ρ M -
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ momentumPhase φ a.1.2) *
        chamberHopLast p γ w ρ := by
  have h := diagonal_mul_hoppingMatrix_mul_diagonal
    (fun x : X × SignedPerm (Fin (n + 1)) ↦ momentumPhase φ x.2) (fun _ ↦ (1 : ℂ))
    (chamberNeighbor p · (Fin.last (n + 1))) (fun x ↦ bondHopping γ w ρ x.2 (Fin.last (n + 1)))
  rw [show (diagonal fun _ : (X × SignedPerm (Fin (n + 1))) × s ↦ (1 : ℂ)) = 1 from
    diagonal_one, mul_one] at h
  simp only [mul_one] at h
  rw [chamberDiracC, chamberDiracInternal, chamberHopLast, h, Fin.sum_univ_castSucc,
    sub_add_eq_sub_sub]
  congr 2
  · refine sum_congr rfl fun j _ ↦ ?_
    simp only [bondPhaseC_castSucc, one_smul]
  · funext x
    rw [bondPhaseC_constantLinkC_last]

/-! ### The cell operator -/

section Cell

variable {N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- The **phases of the cell mean** `e^{i p · x / N}` at a complex momentum `p`, `x` the box
coordinates `(x_μ).val ∈ {0, …, N - 1}` of the photon site. -/
def cellPhase (N : ℕ) (p : Fin (n + 1) → ℂ) :
    (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ :=
  fun v ↦ Units.mk0 (Complex.exp ((∑ μ, p μ * ((v.1 μ).val : ℂ)) / N * Complex.I))
    (Complex.exp_ne_zero _)

theorem coe_cellPhase (N : ℕ) (p : Fin (n + 1) → ℂ)
    (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) :
    (cellPhase N p v : ℂ) = Complex.exp ((∑ μ, p μ * ((v.1 μ).val : ℂ)) / N * Complex.I) :=
  rfl

/-- The **unimodular phases of the cell mean** at a real momentum. -/
def cellPhaseCircle (N : ℕ) (p : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle :=
  fun v ↦ Circle.exp ((∑ μ, p μ * ((v.1 μ).val : ℝ)) / N)

theorem cellPhase_ofReal (N : ℕ) (p : Fin (n + 1) → ℝ) :
    cellPhase N (fun μ ↦ (p μ : ℂ)) = fun v ↦ Circle.toUnits (cellPhaseCircle N p v) := by
  funext v
  ext
  simp [coe_cellPhase, cellPhaseCircle, Circle.coe_exp]

/-- **The block-penalized chamber operator of one unit cell** at the complex quasi-momentum `p`
([TP1] proof of Prop. 4.2, `𝒯(p) = D(p) + μ + b Π(p)` in the periodic gauge):
`N 𝒟(e^{i p/N}) + μ + b Π(p)`, `𝒟` the massless chamber Dirac matrix of the fine torus
`(ℤ/N)^(n+1)`, `Π(p)` the mean over the cell with the phases `cellPhase N p`. -/
def cellOperator (μ b : ℝ) (p : Fin (n + 1) → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (N : ℂ) • chamberDiracC pN γ w ρ (ρ / 2 * ∑ i, w i) (constantLinkC fun ν ↦ p ν / N) +
    (μ : ℂ) • 1 + (b : ℂ) • blockMeanUnits (fun _ ↦ ()) (cellPhase N p)

omit [Fintype s] in
/-- **At a real momentum** the cell operator is `N 𝒟(e^{i p/N}) + μ + b Π(p)` with the `U(1)`
link field `constantLink (p/N)` and the orthogonal projection `blockMean`. -/
theorem cellOperator_ofReal (μ b : ℝ) (p : Fin (n + 1) → ℝ) :
    cellOperator pN γ w ρ μ b (fun ν ↦ (p ν : ℂ)) =
      (N : ℂ) • chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i) (constantLink fun ν ↦ p ν / N) +
        (μ : ℂ) • 1 + (b : ℂ) • blockMean (fun _ ↦ ()) (cellPhaseCircle N p) := by
  have hl : (constantLinkC (X := Fin (n + 1) → ZMod N) fun ν ↦ (p ν : ℂ) / N) =
      fun b ↦ ((constantLink (fun ν ↦ p ν / N) b : Circle) : ℂ) := by
    rw [← constantLinkC_ofReal]
    congr 1
    funext ν
    push_cast
    rfl
  rw [cellOperator, hl, chamberDiracC_coe, cellPhase_ofReal]
  rfl

/-! ### The derivatives along a coordinate -/

/-- The **rate of the external hop phase** in `p_ν`: `i σ / N` on the chambers `g e₀ = σ e_ν`,
zero on the others. -/
def cellHopRate (N : ℕ) (ν : Fin (n + 1)) :
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ :=
  fun a ↦ if a.1.2.right 0 = ν then
    (((a.1.2.left (a.1.2.right 0) : ℤ) : ℂ) * Complex.I) / N else 0

/-- The **external hop at the momentum with `p_ν = 0`**. -/
def cellHopCoeff (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  diagonal (fun a ↦ momentumPhase (fun μ ↦ update p ν 0 μ / N) a.1.2) * chamberHopLast pN γ w ρ

/-- The **rate of the cell phase** in `p_ν`: `i x_ν / N`. -/
def cellBlockRate (N : ℕ) (ν : Fin (n + 1)) :
    ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ :=
  fun a ↦ ((a.1.1 ν).val : ℂ) * Complex.I / N

/-- The **cell mean at the momentum with `p_ν = 0`**. -/
def cellBlockCoeff (N : ℕ) [NeZero N] (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockMeanUnits (fun _ ↦ ()) (cellPhase N (update p ν 0))

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem momentumPhase_update_div (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) (z : ℂ)
    (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    momentumPhase (fun μ ↦ update p ν z μ / N) a.1.2 =
      Complex.exp (cellHopRate N ν a * z) * momentumPhase (fun μ ↦ update p ν 0 μ / N) a.1.2 := by
  unfold momentumPhase cellHopRate
  rw [← Complex.exp_add]
  congr 1
  by_cases h : a.1.2.right 0 = ν
  · simp only [h, ite_true, update_self]
    ring
  · simp only [h, ite_false, update_of_ne h]
    ring

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem cellPhase_update (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) (z : ℂ)
    (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) (α : s) :
    (cellPhase N (update p ν z) v : ℂ) =
      Complex.exp (cellBlockRate N ν (v, α) * z) * cellPhase N (update p ν 0) v := by
  rw [coe_cellPhase, coe_cellPhase, ← Complex.exp_add]
  congr 1
  rw [← Finset.add_sum_erase _ _ (mem_univ ν), ← Finset.add_sum_erase _ _ (mem_univ ν),
    update_self, update_self]
  have h : ∀ μ ∈ univ.erase ν, update p ν z μ * ((v.1 μ).val : ℂ) =
      update p ν 0 μ * ((v.1 μ).val : ℂ) := fun μ hμ ↦ by
    rw [update_of_ne (ne_of_mem_erase hμ), update_of_ne (ne_of_mem_erase hμ)]
  rw [sum_congr rfl h, cellBlockRate]
  ring

/-- **The external hop along the coordinate `ν`** is the hop curve:
`diag(e^{i σ p_μ/N}) H = T^{hop}(p_ν)`. -/
theorem diagonal_momentumPhase_mul_chamberHopLast_update (p : Fin (n + 1) → ℂ)
    (ν : Fin (n + 1)) (z : ℂ) :
    diagonal (fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      momentumPhase (fun μ ↦ update p ν z μ / N) a.1.2) * chamberHopLast pN γ w ρ =
      cexpCurve (cellHopRate N ν) 0 (cellHopCoeff pN γ w ρ p ν) 0 z := by
  rw [cexpCurve_zero, cellHopCoeff]
  simp only [Pi.zero_apply, zero_mul, Complex.exp_zero, diagonal_one, mul_one, ← mul_assoc,
    diagonal_mul_diagonal]
  congr 2
  funext a
  exact momentumPhase_update_div p ν z a

omit [Fintype s] in
/-- **The cell mean along the coordinate `ν`** is the block curve:
`Π(p) = diag(e^{-λ p_ν}) Π_0 diag(e^{λ p_ν}) = T^{Π}(p_ν)`. -/
theorem blockMeanUnits_cellPhase_update (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) (z : ℂ) :
    blockMeanUnits (s := s) (fun _ ↦ ()) (cellPhase N (update p ν z)) =
      cexpCurve (-cellBlockRate N ν) (cellBlockRate N ν) (cellBlockCoeff (s := s) N p ν) 0 z := by
  ext i l
  rw [cexpCurve_apply, cellBlockCoeff, blockMeanUnits_apply, blockMeanUnits_apply,
    Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, cellPhase_update p ν z i.1 i.2,
    cellPhase_update p ν z l.1 l.2]
  simp only [Pi.neg_apply, pow_zero, one_mul, mul_inv, ← Complex.exp_neg, Prod.mk.eta]
  split_ifs
  · rw [add_mul, Complex.exp_add, neg_mul]
    ring
  · simp

/-- **The cell operator along the coordinate `ν`**: a constant plus the hop curve and the block
curve, `𝒯(p + (z - p_ν) e_ν) = N 𝒟_int + μ - N T^{hop}(z) + b T^{Π}(z)`. -/
theorem cellOperator_update_eq (μ b : ℝ) (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) (z : ℂ) :
    cellOperator pN γ w ρ μ b (update p ν z) =
      (N : ℂ) • chamberDiracInternal pN γ w ρ (ρ / 2 * ∑ i, w i) + (μ : ℂ) • 1 -
        (N : ℂ) • cexpCurve (cellHopRate N ν) 0 (cellHopCoeff pN γ w ρ p ν) 0 z +
        (b : ℂ) • cexpCurve (-cellBlockRate N ν) (cellBlockRate N ν)
          (cellBlockCoeff (s := s) N p ν) 0 z := by
  rw [cellOperator, chamberDiracC_constantLinkC, blockMeanUnits_cellPhase_update,
    ← diagonal_momentumPhase_mul_chamberHopLast_update]
  simp only [smul_sub]
  abel

/-! ### The rates -/

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem re_cellHopRate (ν : Fin (n + 1))
    (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (cellHopRate N ν a).re = 0 := by
  unfold cellHopRate
  split_ifs <;> simp [Complex.div_re]

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem re_cellBlockRate (ν : Fin (n + 1))
    (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (cellBlockRate N ν a).re = 0 := by
  simp [cellBlockRate, Complex.div_re]

omit [DecidableEq s] in
/-- The hop rate is at most `1/N`. -/
theorem norm_cellHopRate_le (ν : Fin (n + 1)) :
    ‖(cellHopRate (s := s) N ν)‖ ≤ (N : ℝ)⁻¹ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a ↦ ?_
  unfold cellHopRate
  split_ifs
  · rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast]
    rcases Int.units_eq_one_or (a.1.2.left (a.1.2.right 0)) with h | h <;> simp [h]
  · simp

omit [DecidableEq s] in
/-- The block rate is at most `1`: the box coordinates are below `N`. -/
theorem norm_cellBlockRate_le (ν : Fin (n + 1)) : ‖(cellBlockRate (s := s) N ν)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a ↦ ?_
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  rw [cellBlockRate, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_natCast,
    Complex.norm_natCast, div_le_one hN]
  exact_mod_cast (ZMod.val_lt (a.1.1 ν)).le

/-- **The `j`-th derivative of the cell operator in `p_ν`** (`j ≥ 1`):
`𝒯_j(p) = -N T^{hop}_j(p_ν) + b T^{Π}_j(p_ν)`. -/
def cellOperatorDeriv (b : ℝ) (ν : Fin (n + 1)) (j : ℕ) (p : Fin (n + 1) → ℂ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  -((N : ℂ) • cexpCurve (cellHopRate N ν) 0 (cellHopCoeff pN γ w ρ p ν) j (p ν)) +
    (b : ℂ) • cexpCurve (-cellBlockRate N ν) (cellBlockRate N ν) (cellBlockCoeff (s := s) N p ν) j
      (p ν)

theorem cellHopCoeff_update (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) (z : ℂ) :
    cellHopCoeff (s := s) pN γ w ρ (update p ν z) ν = cellHopCoeff pN γ w ρ p ν := by
  rw [cellHopCoeff, cellHopCoeff, update_idem]

omit [Fintype s] in
theorem cellBlockCoeff_update (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) (z : ℂ) :
    cellBlockCoeff (s := s) N (update p ν z) ν = cellBlockCoeff N p ν := by
  rw [cellBlockCoeff, cellBlockCoeff, update_idem]

open scoped Matrix.Norms.L2Operator in
/-- **The first derivative of the cell operator** in `p_ν` is `𝒯₁`. -/
theorem hasDerivAt_cellOperator_update (μ b : ℝ) (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1)) :
    HasDerivAt (fun z ↦ cellOperator pN γ w ρ μ b (update p ν z))
      (cellOperatorDeriv (s := s) pN γ w ρ b ν 1 p) (p ν) := by
  have hfun : (fun z ↦ cellOperator pN γ w ρ μ b (update p ν z)) = fun z ↦
      (N : ℂ) • chamberDiracInternal pN γ w ρ (ρ / 2 * ∑ i, w i) + (μ : ℂ) • 1 -
        (N : ℂ) • cexpCurve (cellHopRate N ν) 0 (cellHopCoeff pN γ w ρ p ν) 0 z +
        (b : ℂ) • cexpCurve (-cellBlockRate N ν) (cellBlockRate N ν)
          (cellBlockCoeff (s := s) N p ν) 0 z :=
    funext fun z ↦ cellOperator_update_eq pN γ w ρ μ b p ν z
  rw [hfun, cellOperatorDeriv]
  have h := (((hasDerivAt_const (p ν) ((N : ℂ) • chamberDiracInternal pN γ w ρ
    (ρ / 2 * ∑ i, w i) + (μ : ℂ) • 1)).sub
    ((hasDerivAt_cexpCurve (cellHopRate N ν) 0 (cellHopCoeff pN γ w ρ p ν) 0 (p ν)).const_smul
      (N : ℂ))).add
    ((hasDerivAt_cexpCurve (-cellBlockRate N ν) (cellBlockRate N ν)
      (cellBlockCoeff (s := s) N p ν) 0 (p ν)).const_smul (b : ℂ)))
  convert h using 1
  simp

open scoped Matrix.Norms.L2Operator in
/-- **The higher derivatives of the cell operator**: `𝒯_j' = 𝒯_{j+1}` in `p_ν`. -/
theorem hasDerivAt_cellOperatorDeriv_update (b : ℝ) (p : Fin (n + 1) → ℂ) (ν : Fin (n + 1))
    (j : ℕ) :
    HasDerivAt (fun z ↦ cellOperatorDeriv (s := s) pN γ w ρ b ν j (update p ν z))
      (cellOperatorDeriv pN γ w ρ b ν (j + 1) p) (p ν) := by
  have hfun : (fun z ↦ cellOperatorDeriv (s := s) pN γ w ρ b ν j (update p ν z)) = fun z ↦
      -((N : ℂ) • cexpCurve (cellHopRate N ν) 0 (cellHopCoeff pN γ w ρ p ν) j z) +
        (b : ℂ) • cexpCurve (-cellBlockRate N ν) (cellBlockRate N ν)
          (cellBlockCoeff (s := s) N p ν) j z := funext fun z ↦ by
    rw [cellOperatorDeriv, cellHopCoeff_update, cellBlockCoeff_update, update_self]
  rw [hfun, cellOperatorDeriv]
  exact (((hasDerivAt_cexpCurve _ _ _ j (p ν)).const_smul (N : ℂ)).neg).add
    ((hasDerivAt_cexpCurve _ _ _ j (p ν)).const_smul (b : ℂ))

end Cell

end AffineSignedPerm
