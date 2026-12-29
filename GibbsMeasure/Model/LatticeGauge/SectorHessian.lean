/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessian

/-!
# The Hessian of Wilson's action at an abelian background, sector by sector

For `U(n)`-valued fields (`A = Matrix n n ℂ`, `τ = re tr`) and a background `W` all of whose link
values are diagonal, `W(l) = diag(e^{i φ_l(k)})` (`diagPhase`), the Hessian at `W`
(`backgroundHessian`) splits into the *sectors* `(j, k)` of the matrix entries: conjugation by a
diagonal unitary multiplies the entry `(j, k)` by a phase. For one plaquette with background
generators `zₐ = i Xₐ`, `Xₐ` self-adjoint (`backgroundGenerators`, `X_a = ± Ad(W_{<a}) Y(l_a)`):

* `neg_reTrace_expProdDeriv₂`: `-re tr (f''(0) W_p) = ∑_{j,k} Re (ω_j ∑_{a ≤ b} c_{ab} X_a(j,k)
  conj X_b(j,k))`, `ω_j` the diagonal of `W_p`, `c_{aa} = 1`, `c_{ab} = 2` for `a < b`
  (`pairCoeff`);
* `sum_sector_symm`: symmetrised over `(j, k) ↔ (k, j)`, using `X_a(k, j) = conj X_a(j, k)`, the
  sector `(j, k)` carries `Re (ρ_{jk} ∑_{a ≤ b} c_{ab} X_a(j,k) conj X_b(j,k))`,
  `ρ_{jk} = (ω_j + conj ω_k)/2` (`sectorForm`).

On a constant curvature background `ρ_{jk} = cos((τ_j + τ_k) θ/2) e^{i (τ_j - τ_k) θ/2}`, `θ` the
plaquette flux: the sector `(j, k)` is a field of charge `τ_j - τ_k` in the magnetic field.
-/

@[expose] public section

open Complex Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace LatticeGauge

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### Diagonal unitaries -/

/-- The diagonal unitary `diag (e^{i φ_k})`. -/
noncomputable def diagPhase (φ : n → ℝ) : unitary (Matrix n n ℂ) :=
  ⟨diagonal fun k ↦ exp ((φ k : ℂ) * I), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    funext k
    simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero]⟩

theorem coe_diagPhase (φ : n → ℝ) :
    (diagPhase φ : Matrix n n ℂ) = diagonal fun k ↦ exp ((φ k : ℂ) * I) :=
  rfl

theorem diagPhase_mul (φ ψ : n → ℝ) : diagPhase φ * diagPhase ψ = diagPhase (φ + ψ) := by
  ext1
  simp only [Submonoid.coe_mul, coe_diagPhase, diagonal_mul_diagonal, Pi.add_apply,
    Complex.ofReal_add, add_mul, Complex.exp_add]

theorem diagPhase_inv (φ : n → ℝ) : (diagPhase φ)⁻¹ = diagPhase (-φ) := by
  rw [inv_eq_iff_mul_eq_one, diagPhase_mul, add_neg_cancel]
  ext1
  simp [coe_diagPhase]

/-- **Conjugation by a diagonal unitary multiplies the entry `(j, k)` by `e^{i (φ_j - φ_k)}`.** -/
theorem unitaryConj_diagPhase_apply (φ : n → ℝ) (Y : Matrix n n ℂ) (j k : n) :
    unitaryConj (diagPhase φ) Y j k = exp (((φ j - φ k : ℝ) : ℂ) * I) * Y j k := by
  rw [unitaryConj_apply, coe_diagPhase, star_eq_conjTranspose, diagonal_conjTranspose,
    mul_diagonal, diagonal_mul]
  simp only [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  rw [mul_comm _ (Y j k), mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

/-! ### The trace of the second-order term -/

/-- The coefficients of `f''(0) = ∑ xₐ² + 2 ∑_{a<b} xₐ x_b`. -/
def pairCoeff (a b : Fin 4) : ℝ :=
  if a = b then 1 else if a < b then 2 else 0

/-- The pairing `∑_{j,k} ω_j X(j,k) conj Z(j,k)` of two matrices against a diagonal. -/
noncomputable def diagPairing (ω : n → ℂ) (X Z : Matrix n n ℂ) : ℂ :=
  ∑ j, ∑ k, ω j * (X j k * conj (Z j k))

theorem trace_mul_mul_diagonal (X Z : Matrix n n ℂ) (ω : n → ℂ) (hZ : Zᴴ = Z) :
    (X * Z * diagonal ω).trace = diagPairing ω X Z := by
  simp only [Matrix.trace, Matrix.diag, diagPairing]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h := congrFun (congrFun hZ k) j
  rw [conjTranspose_apply] at h
  rw [← h]
  simp only [RCLike.star_def]
  ring

/-- **The second-order term of a plaquette under the trace**: for self-adjoint `X₀, …, X₃` and a
diagonal `W = diag ω`, `-re tr (f''(0) W) = Re ∑_{a,b} c_{ab} ∑_{j,k} ω_j Xₐ(j,k) conj X_b(j,k)`,
`f(t) = e^{i t X₀} ⋯ e^{i t X₃}`. -/
theorem neg_reTrace_expProdDeriv₂ (X : Fin 4 → Matrix n n ℂ) (hX : ∀ a, (X a)ᴴ = X a)
    (ω : n → ℂ) :
    -reTrace n (List.expProdDeriv₂ [I • X 0, I • X 1, I • X 2, I • X 3] * diagonal ω) =
      (∑ a, ∑ b, (pairCoeff a b : ℂ) * diagPairing ω (X a) (X b)).re := by
  have hre : (∑ a, ∑ b, (pairCoeff a b : ℂ) * diagPairing ω (X a) (X b)).re =
      ∑ a, ∑ b, pairCoeff a b * (diagPairing ω (X a) (X b)).re := by
    simp only [Complex.re_sum, Complex.re_ofReal_mul]
  rw [hre]
  simp only [Fin.sum_univ_four, pairCoeff, Fin.isValue, ↓reduceIte, Fin.reduceEq, Fin.reduceLT,
    one_mul, zero_mul, add_zero, zero_add]
  simp only [List.expProdDeriv₂, List.sum_cons, List.sum_nil, add_zero, mul_zero,
    smul_mul_smul_comm, I_mul_I, neg_one_smul, mul_add, add_mul, neg_mul, reTrace_apply,
    Matrix.trace_add, Matrix.trace_neg, Complex.add_re, Complex.neg_re,
    trace_mul_mul_diagonal _ _ ω (hX _)]
  ring

/-! ### Symmetrising the sectors -/

omit [Fintype n] [DecidableEq n] in
theorem sum_comm_four {α β γ δ M : Type*} [AddCommMonoid M] [Fintype α] [Fintype β] [Fintype γ]
    [Fintype δ] (F : α → β → γ → δ → M) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d :=
  calc ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ a, ∑ c, ∑ b, ∑ d, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, F a b c d :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, F a b c d := Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- **The sector form**: `Re (ρ ∑_{a,b} c_{ab} wₐ conj w_b)` for the amplitudes `w` of a sector
and the phase `ρ`. -/
noncomputable def sectorForm (ρ : ℂ) (w : Fin 4 → ℂ) : ℝ :=
  (ρ * ∑ a, ∑ b, (pairCoeff a b : ℂ) * (w a * conj (w b))).re

omit [DecidableEq n] in
/-- **The sectors of the second-order term**: if `Xₐ(k, j) = conj Xₐ(j, k)`, the sum over the
entries `(j, k)` of `Re (ω_j ∑ c_{ab} Xₐ(j,k) conj X_b(j,k))` is the sum of the sector forms with
`ρ_{jk} = (ω_j + conj ω_k)/2`. -/
theorem sum_sector_symm (X : Fin 4 → Matrix n n ℂ) (hX : ∀ a, (X a)ᴴ = X a) (ω : n → ℂ) :
    (∑ a, ∑ b, (pairCoeff a b : ℂ) * diagPairing ω (X a) (X b)).re =
      ∑ j, ∑ k, sectorForm ((ω j + conj (ω k)) / 2) fun a ↦ X a j k := by
  have hc (a : Fin 4) (j k : n) : X a k j = conj (X a j k) := by
    have h := congrFun (congrFun (hX a) k) j
    rw [conjTranspose_apply] at h
    rw [← h]
    rfl
  -- the entrywise terms
  set F : n → n → ℝ := fun j k ↦
    (ω j * ∑ a, ∑ b, (pairCoeff a b : ℂ) * (X a j k * conj (X b j k))).re with hF
  have hsum : (∑ a, ∑ b, (pairCoeff a b : ℂ) * diagPairing ω (X a) (X b)).re =
      ∑ j, ∑ k, F j k := by
    have h4 : ∑ a, ∑ b, (pairCoeff a b : ℂ) * diagPairing ω (X a) (X b) =
        ∑ j, ∑ k, ω j * ∑ a, ∑ b, (pairCoeff a b : ℂ) * (X a j k * conj (X b j k)) := by
      calc _ = ∑ a, ∑ b, ∑ j, ∑ k,
            (pairCoeff a b : ℂ) * (ω j * (X a j k * conj (X b j k))) := by
            simp only [diagPairing, Finset.mul_sum]
        _ = ∑ j, ∑ k, ∑ a, ∑ b,
            (pairCoeff a b : ℂ) * (ω j * (X a j k * conj (X b j k))) := by
            exact sum_comm_four _
        _ = _ := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [h4, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Complex.re_sum _ _
  have hswap : ∑ j, ∑ k, F k j = ∑ j, ∑ k, F j k := Finset.sum_comm
  have hpair (j k : n) : F j k + F k j =
      2 * sectorForm ((ω j + conj (ω k)) / 2) fun a ↦ X a j k := by
    have hkj : F k j = (conj (ω k) * ∑ a, ∑ b, (pairCoeff a b : ℂ) *
        (X a j k * conj (X b j k))).re := by
      simp only [hF, hc _ j k]
      rw [← Complex.conj_re]
      simp only [map_mul, map_sum, Complex.conj_ofReal, Complex.conj_conj]
    rw [hkj, hF, sectorForm, ← Complex.add_re, ← Complex.re_ofReal_mul]
    congr 1
    push_cast
    ring
  have htwo : 2 * ∑ j, ∑ k, F j k =
      2 * ∑ j, ∑ k, sectorForm ((ω j + conj (ω k)) / 2) fun a ↦ X a j k := by
    calc 2 * ∑ j, ∑ k, F j k = ∑ j, ∑ k, (F j k + F k j) := by
          rw [two_mul]
          nth_rewrite 2 [← hswap]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib).symm
      _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ hpair j k
  rw [hsum]
  linarith

end LatticeGauge
