/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CellStrip
public import GibbsMeasure.Model.ChamberDirac.FreePressure
public import GibbsMeasure.Mathlib.Analysis.Matrix.SchattenFour
public import GibbsMeasure.Mathlib.Data.Matrix.Block
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import GibbsMeasure.Mathlib.Algebra.Module.ZLattice.Summable

/-!
# The Schatten 4-norm of the unit-cell comparison resolvent

The comparison inverse `(N 𝒟 + 1)⁻¹` has a Schatten `4`-norm bounded uniformly in the number `N`
of fine sites per side, although the cell has `N^(n+1)` sites (`n + 1 ≤ 3`).
`CellSchattenStrip` transfers this bound to the unit-cell inverse in [TP1, eq:term-Bloch-Schatten].

* **The fine Bloch decomposition.** The normalized Bloch matrix `V` of the fine torus
  (`cellBlochMatrix`, rows the Bloch coefficients `f̂_P(a)`, `ZMod.blochCoeff`, through
  `blochMatrix`) is an isometry, `Vᴴ V = 1` (Parseval), and conjugates the chamber operator of a
  constant link field to the block diagonal of the free symbols at the fine momenta
  `φ + 2π P / N` (`cellBlochMatrix_mul_chamberDirac`, from `blochCoeff_chamberDirac_mulVec`).
* **The comparison resolvent.** For `S = N 𝒟 + 1` this gives `S⁻¹ = Vᴴ (⊕ (X_P + 1)⁻¹) V`
  with `X_P = N 𝒟(q_P)` (`isUnit_and_inv_eq_of_mul_eq_one`), and
  `‖(X_P + 1)⁻¹‖² ≤ (1 + c_nz² N² |q̃_P|²)⁻¹` from the symbol no-zero estimate
  (`exists_pos_mul_sum_sq_mul_le_sum_norm_chamberSymbol_mulVec_sq`) and `Re X_P ≥ 0`, `q̃_P` the
  representative of `q_P` in `[-π, π]^(n+1)`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §4, proof of Proposition 4.2, eq:term-Bloch-Schatten.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- The **normalized Bloch matrix** of the fine torus `(ℤ/N)^(n+1)`: the row `(a, P)` takes
`N^{-(n+1)/2} f̂_P(a)` (`blochMatrix`, the Bloch coefficients `ZMod.blochCoeff`). -/
def cellBlochMatrix (N : ℕ) [NeZero N] :
    Matrix (((Unit × SignedPerm (Fin (n + 1))) × s) × (Fin (n + 1) → ZMod N))
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  of fun r c ↦ ((Real.sqrt ((N : ℝ) ^ (n + 1)))⁻¹ : ℂ) * blochMatrix (r.2, r.1) c

theorem cellBlochMatrix_mulVec (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (a : (Unit × SignedPerm (Fin (n + 1))) × s) (P : Fin (n + 1) → ZMod N) :
    (cellBlochMatrix (n := n) (s := s) N *ᵥ f) (a, P) =
      ((Real.sqrt ((N : ℝ) ^ (n + 1)))⁻¹ : ℂ) * blochCoeff P f a := by
  rw [← blochMatrix_mulVec]
  simp only [mulVec, dotProduct, cellBlochMatrix, of_apply, mul_assoc, ← mul_sum]

/-- **Parseval for the normalized Bloch matrix**: `‖V f‖² = ‖f‖²`. -/
theorem sum_norm_cellBlochMatrix_mulVec_sq
    (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) :
    ∑ r, ‖(cellBlochMatrix (n := n) (s := s) N *ᵥ f) r‖ ^ 2 = ∑ a, ‖f a‖ ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) ^ (n + 1) := pow_pos (Nat.cast_pos.2 (NeZero.pos N)) _
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [cellBlochMatrix_mulVec, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hN.le, inv_pow]
  simp_rw [← mul_sum]
  rw [sum_sum_norm_blochCoeff_sq, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]

/-- The normalized Bloch matrix is a contraction. -/
theorem l2_opNorm_cellBlochMatrix_le : ‖cellBlochMatrix (n := n) (s := s) N‖ ≤ 1 :=
  l2_opNorm_le_of_sum_norm_mulVec_sq_le zero_le_one fun f ↦ by
    rw [sum_norm_cellBlochMatrix_mulVec_sq, one_pow, one_mul]

/-- **The normalized Bloch matrix is an isometry**: `Vᴴ V = 1`. -/
theorem conjTranspose_cellBlochMatrix_mul_self :
    (cellBlochMatrix (n := n) (s := s) N)ᴴ * cellBlochMatrix (n := n) (s := s) N = 1 := by
  set V := cellBlochMatrix (n := n) (s := s) N
  set A := Vᴴ * V - 1
  have hA : ∀ f, star f ⬝ᵥ (A *ᵥ f) = 0 := fun f ↦ by
    have h1 : star f ⬝ᵥ ((Vᴴ * V) *ᵥ f) = star (V *ᵥ f) ⬝ᵥ (V *ᵥ f) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
    rw [sub_mulVec, one_mulVec, dotProduct_sub, h1, star_dotProduct_self_eq,
      star_dotProduct_self_eq, sum_norm_cellBlochMatrix_mulVec_sq, sub_self]
  have hT : toEuclideanLin A = 0 := (inner_map_self_eq_zero _).1 fun x ↦ by
    have hx : (toEuclideanLin A x).ofLp = A *ᵥ x.ofLp := rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, hx, star_dotProduct, hA,
      star_zero]
  have hA0 : A = 0 := toEuclideanLin.injective (by rw [hT, map_zero])
  exact sub_eq_zero.1 hA0

/-- **The fine Bloch decomposition of the chamber operator**: the normalized Bloch matrix
conjugates the chamber operator of a constant link field `e^{iφ}` to the block diagonal of the
free symbols at the fine momenta `φ + 2π P / N`. -/
theorem cellBlochMatrix_mul_chamberDirac {pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M' : ℝ) (φ : Fin (n + 1) → ℝ) :
    cellBlochMatrix (n := n) (s := s) N * chamberDirac pN γ w ρ M' (constantLink φ) =
      blockDiagonal (fun P ↦ chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ M'
        (constantLink (blochMomentum φ P))) * cellBlochMatrix N := by
  refine (toLin' : Matrix _ _ ℂ ≃ₗ[ℂ] _).injective (LinearMap.ext fun f ↦ ?_)
  simp only [toLin'_apply, ← mulVec_mulVec]
  funext ⟨a, P⟩
  rw [cellBlochMatrix_mulVec, blochCoeff_chamberDirac_mulVec hp]
  rw [blockDiagonal_mulVec_apply]
  simp only [mulVec, dotProduct]
  rw [mul_sum]
  refine sum_congr rfl fun a' _ ↦ ?_
  have h := cellBlochMatrix_mulVec (n := n) (s := s) (N := N) f a' P
  simp only [mulVec, dotProduct] at h
  rw [h]
  ring

/-! ### The fibres -/

/-- The **reduced momentum**: the representative of `q` in `(-π, π]^(n+1)`. -/
def reducedMomentum (q : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun μ ↦ toIocMod Real.two_pi_pos (-Real.pi) (q μ)

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem abs_reducedMomentum_le (q : Fin (n + 1) → ℝ) (μ : Fin (n + 1)) :
    |reducedMomentum q μ| ≤ Real.pi := by
  have h := toIocMod_mem_Ioc Real.two_pi_pos (-Real.pi) (q μ)
  rw [abs_le, reducedMomentum]
  constructor <;> [linarith [h.1]; linarith [h.2]]

omit [NeZero N] [DecidableEq s] [Fintype s] in
theorem constantLink_reducedMomentum {X : Type*} (q : Fin (n + 1) → ℝ) :
    constantLink (X := X) (reducedMomentum q) = constantLink q := by
  funext b
  simp only [constantLink, reducedMomentum]
  conv_rhs => rw [← toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi)
    (q (linkEquiv.symm b).2)]
  exact (Circle.periodic_exp.zsmul _ _).symm

/-- **The fibre estimate** ([TP1] proof of Prop. 4.2): for the massless free symbol at the
momentum `q`, scaled by `N`, `‖(N 𝒟(q) + 1) u‖² ≥ (1 + c N² |q̃|²) ‖u‖²`, `q̃` the reduced
momentum: the no-zero estimate and `Re 𝒟 ≥ 0`. -/
theorem exists_pos_one_add_mul_le_sum_norm_fibre_sq {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ c > 0, ∀ (N : ℝ) (q : Fin (n + 1) → ℝ) (u : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ),
      0 ≤ N → (1 + c * N ^ 2 * ∑ μ, reducedMomentum q μ ^ 2) * ∑ a, ‖u a‖ ^ 2 ≤
        ∑ a, ‖(((N : ℂ) • chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ
          (ρ / 2 * ∑ i, w i) (constantLink q) + 1) *ᵥ u) a‖ ^ 2 := by
  obtain ⟨c, hc, hnz⟩ := exists_pos_mul_sum_sq_mul_le_sum_norm_chamberSymbol_mulVec_sq hγ hγγ hw
    hρ hw0
  refine ⟨c, hc, fun N q u hN ↦ ?_⟩
  set D := chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ (ρ / 2 * ∑ i, w i)
    (constantLink q)
  have hD : D = chamberSymbol γ w ρ 0 (reducedMomentum q) := by
    rw [chamberSymbol, zero_add]
    change D = chamberDirac _ γ w ρ _ (constantLink (reducedMomentum q))
    rw [constantLink_reducedMomentum]
  have h1 := hnz 0 le_rfl (reducedMomentum q) (abs_reducedMomentum_le q) u
  rw [← hD] at h1
  -- the real part
  have hre : 0 ≤ (star u ⬝ᵥ (D *ᵥ u)).re := by
    have h := re_star_dotProduct_chamberDirac_mulVec (0 : (Fin (n + 1) → ℤ) →+ Unit)
      (constantLink q) hγ w ρ (ρ / 2 * ∑ i, w i) u
    rw [sub_self, zero_mul, zero_add] at h
    rw [h]
    have hE : 0 ≤ chamberEnergy (0 : (Fin (n + 1) → ℤ) →+ Unit) (constantLink q) w u :=
      sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hw0 i]) (sum_nonneg fun _ _ ↦ by positivity)
    positivity
  -- the expansion `‖N D u + u‖² = N² ‖D u‖² + 2 N Re ⟨u, D u⟩ + ‖u‖²`
  have hsq : ∀ v : (Unit × SignedPerm (Fin (n + 1))) × s → ℂ,
      ∑ a, ‖v a‖ ^ 2 = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.norm_sq_eq]
  have hexp : ∑ a, ‖(((N : ℂ) • D + 1) *ᵥ u) a‖ ^ 2 =
      N ^ 2 * ∑ a, ‖(D *ᵥ u) a‖ ^ 2 + 2 * N * (star u ⬝ᵥ (D *ᵥ u)).re + ∑ a, ‖u a‖ ^ 2 := by
    rw [add_mulVec, smul_mulVec, one_mulVec, hsq, hsq, hsq, WithLp.toLp_add, norm_add_sq (𝕜 := ℂ),
      WithLp.toLp_smul, norm_smul, EuclideanSpace.inner_toLp_toLp, Complex.norm_real,
      Real.norm_of_nonneg hN, mul_pow]
    congr 2
    simp only [WithLp.ofLp_smul, star_smul, dotProduct_smul,
      RCLike.re_to_complex, Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
      Complex.re_ofReal_mul]
    have heq : u ⬝ᵥ star (D *ᵥ u) = star (star u ⬝ᵥ (D *ᵥ u)) := by
      rw [star_dotProduct, star_star, dotProduct_comm]
    rw [heq, Complex.star_def, Complex.conj_re]
    ring
  rw [hexp]
  have hN2 : 0 ≤ N ^ 2 := sq_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left h1 hN2, mul_nonneg hN hre]

/-! ### The sum over the fine momenta -/

omit [DecidableEq s] [Fintype s] in
/-- **The fine momenta in the lattice**: `N q̃_P = p'' + 2π l_P` with `p''` the reduced momentum of
`p'` and an integer label `l_P`, injective in `P`. -/
theorem exists_injective_label (p : Fin (n + 1) → ℝ) :
    ∃ l : (Fin (n + 1) → ZMod N) → (Fin (n + 1) → ℤ), Function.Injective l ∧ ∀ P μ,
      N * reducedMomentum (blochMomentum (fun ν ↦ p ν / N) P) μ =
        reducedMomentum p μ + 2 * Real.pi * l P μ := by
  set k₀ : Fin (n + 1) → ℤ := fun μ ↦ toIocDiv Real.two_pi_pos (-Real.pi) (p μ)
  set k : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ := fun P μ ↦
    toIocDiv Real.two_pi_pos (-Real.pi) (blochMomentum (fun ν ↦ p ν / N) P μ)
  refine ⟨fun P μ ↦ (P μ).val - N * k P μ + k₀ μ, fun P P' h ↦ funext fun μ ↦ ?_, fun P μ ↦ ?_⟩
  · have h' := congrFun h μ
    have hc : (((P μ).val : ℤ) : ZMod N) = (((P' μ).val : ℤ) : ZMod N) := by
      have : ((P μ).val : ℤ) = (P' μ).val + N * (k P μ - k P' μ) := by simp only at h'; linarith
      rw [this]
      push_cast
      simp
    simpa using hc
  · have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
    have h1 := self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi)
      (blochMomentum (fun ν ↦ p ν / N) P μ)
    have h2 := self_sub_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) (p μ)
    dsimp only [reducedMomentum]
    rw [← h1, ← h2]
    simp only [blochMomentum, zsmul_eq_mul, k, k₀]
    push_cast
    field_simp
    ring

/-! ### The comparison resolvent -/

/-- **[TP1] eq:term-Bloch-Schatten for the comparison operator**: for `n + 1 ≤ 3`, there is `K`
with `‖(N 𝒟 + 1)⁻¹‖₄⁴ ≤ K` for the massless chamber operator `𝒟` of the fine torus `(ℤ/N)^(n+1)`
at every constant real link field `e^{i p/N}`, uniformly in `N` and `p`: the Bloch blocks have
`‖(X_P + 1)⁻¹‖⁴ ≤ (1 + c π² ‖l_P‖²)⁻²` with injective integer labels `l_P`, and
`∑_{l ∈ ℤ^(n+1)} (1 + c π² ‖l‖²)⁻² < ∞`. -/
theorem exists_schattenNorm_four_inv_cellComparison_le {γ : Fin (n + 1) → Matrix s s ℂ}
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hn : n ≤ 2) :
    ∃ K : ℝ, ∀ (N : ℕ) [NeZero N] (pN : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, pN (Pi.single μ 1) = Pi.single μ 1) → ∀ p : Fin (n + 1) → ℝ,
      IsUnit ((N : ℂ) • chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i)
          (constantLink fun ν ↦ p ν / N) + 1) ∧
        LinearMap.schattenNorm (𝕜 := ℂ)
          (E := EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
          (F := EuclideanSpace ℂ (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s))
          (toEuclideanLin (((N : ℂ) • chamberDirac pN γ w ρ
          (ρ / 2 * ∑ i, w i) (constantLink fun ν ↦ p ν / N) + 1)⁻¹)) 4 ^ 4 ≤ K := by
  obtain ⟨c, hc, hfib⟩ := exists_pos_one_add_mul_le_sum_norm_fibre_sq (s := s) hγ hγγ hw hρ hw0
  set a := c * Real.pi ^ 2 with ha
  have ha0 : 0 < a := by positivity
  set h : (Fin (n + 1) → ℤ) → ℝ := fun l ↦ ((1 + a * ‖l‖ ^ 2) ^ 2)⁻¹
  have hsum : Summable h := by
    have hd : (Fintype.card (Fin (n + 1)) : ℝ) < 2 * (2 : ℝ) := by
      rw [Fintype.card_fin]
      exact_mod_cast (by omega : n + 1 < 2 * 2)
    refine (summable_one_add_mul_norm_sq_rpow ha0 hd).congr fun l ↦ ?_
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
  refine ⟨Fintype.card ((Unit × SignedPerm (Fin (n + 1))) × s) * ∑' l, h l,
    fun N _ pN hp p ↦ ?_⟩
  set D := chamberDirac pN γ w ρ (ρ / 2 * ∑ i, w i) (constantLink fun ν ↦ p ν / N)
  set F : (Fin (n + 1) → ZMod N) → Matrix ((Unit × SignedPerm (Fin (n + 1))) × s)
      ((Unit × SignedPerm (Fin (n + 1))) × s) ℂ := fun P ↦
    (N : ℂ) • chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ (ρ / 2 * ∑ i, w i)
      (constantLink (blochMomentum (fun ν ↦ p ν / N) P)) + 1
  set V := cellBlochMatrix (n := n) (s := s) N
  -- the fibres are invertible, with the decay of their inverses
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set aP : (Fin (n + 1) → ZMod N) → ℝ := fun P ↦
    c * (N : ℝ) ^ 2 * ∑ μ, reducedMomentum (blochMomentum (fun ν ↦ p ν / N) P) μ ^ 2
  have haP : ∀ P, 0 ≤ aP P := fun P ↦ by
    have : 0 ≤ ∑ μ, reducedMomentum (blochMomentum (fun ν ↦ p ν / N) P) μ ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    positivity
  have hF : ∀ P, IsUnit (F P) ∧ ‖(F P)⁻¹‖ ≤ Real.sqrt ((1 + aP P)⁻¹) := fun P ↦ by
    refine isUnit_and_l2_opNorm_inv_le_of_sum_norm_sq_le (Real.sqrt_nonneg _) fun u ↦ ?_
    have h1 := hfib N (blochMomentum (fun ν ↦ p ν / N) P) u hN0
    rw [Real.sq_sqrt (inv_nonneg.2 (by linarith [haP P]))]
    rw [← le_div_iff₀' (by linarith [haP P] : 0 < 1 + aP P), div_eq_inv_mul] at h1
    exact h1
  -- the factorization of the comparison operator
  have hVS : V * ((N : ℂ) • D + 1) = blockDiagonal F * V := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      cellBlochMatrix_mul_chamberDirac hp]
    simp only [F]
    conv_rhs =>
      change blockDiagonal ((N : ℂ) • (fun P ↦ chamberDirac
        (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ (ρ / 2 * ∑ i, w i)
        (constantLink (blochMomentum (fun ν ↦ p ν / N) P))) + 1) * V
    rw [blockDiagonal_add, blockDiagonal_smul, blockDiagonal_one, Matrix.add_mul,
      Matrix.one_mul, Matrix.smul_mul]
  have hBB : blockDiagonal (fun P ↦ (F P)⁻¹) * blockDiagonal F = 1 := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    congr 1
    funext P
    exact nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hF P).1)
  obtain ⟨hU, hinv⟩ := isUnit_and_inv_eq_of_mul_eq_one
    (conjTranspose_cellBlochMatrix_mul_self (n := n) (s := s) (N := N)) hVS hBB
  refine ⟨hU, ?_⟩
  rw [hinv]
  have h1 := schattenNorm_conjTranspose_mul_mul_le (l2_opNorm_cellBlochMatrix_le (n := n) (s := s)
    (N := N)) (blockDiagonal fun P ↦ (F P)⁻¹) (by norm_num : (0 : ℝ) < 4)
  have h2 := schattenNorm_four_pow_blockDiagonal_le fun P ↦ (F P)⁻¹
  refine (pow_le_pow_left₀ (LinearMap.schattenNorm_nonneg _) h1 4).trans (h2.trans ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  -- the sum over the fine momenta
  obtain ⟨l, hl, hlab⟩ := exists_injective_label (N := N) p
  have hterm : ∀ P, ‖(F P)⁻¹‖ ^ 4 ≤ h (l P) := fun P ↦ by
    have h4 : ‖(F P)⁻¹‖ ^ 4 ≤ ((1 + aP P)⁻¹) ^ 2 := by
      calc ‖(F P)⁻¹‖ ^ 4 ≤ Real.sqrt ((1 + aP P)⁻¹) ^ 4 :=
            pow_le_pow_left₀ (norm_nonneg _) (hF P).2 4
        _ = _ := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
            Real.sq_sqrt (inv_nonneg.2 (by linarith [haP P]))]
    refine h4.trans ?_
    rw [inv_pow]
    refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 2)
    -- `a ‖l_P‖² ≤ aP P`
    have hlow : ∀ μ, Real.pi ^ 2 * ((l P μ : ℤ) : ℝ) ^ 2 ≤
        ((N : ℝ) * reducedMomentum (blochMomentum (fun ν ↦ p ν / N) P) μ) ^ 2 := fun μ ↦ by
      rw [hlab P μ]
      have hp' := abs_reducedMomentum_le p μ
      have hpi := Real.pi_pos
      rcases eq_or_ne (l P μ) 0 with h0 | h0
      · simpa only [h0, Int.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero] using
          sq_nonneg (reducedMomentum p μ)
      · have h1' : (1 : ℝ) ≤ |((l P μ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
        have h2' : Real.pi * |((l P μ : ℤ) : ℝ)| ≤
            |reducedMomentum p μ + 2 * Real.pi * l P μ| := by
          have := abs_sub_abs_le_abs_sub (2 * Real.pi * l P μ) (-reducedMomentum p μ)
          rw [abs_neg, sub_neg_eq_add, add_comm, abs_mul, abs_mul, abs_two,
            abs_of_pos hpi] at this
          nlinarith
        rw [← sq_abs (reducedMomentum p μ + _), ← sq_abs ((l P μ : ℤ) : ℝ), ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h2' 2
    have hnorm : ‖l P‖ ^ 2 ≤ ∑ μ, ((l P μ : ℤ) : ℝ) ^ 2 := by
      obtain ⟨μ, hμ⟩ : ∃ μ, ‖l P‖ = |((l P μ : ℤ) : ℝ)| := by
        obtain ⟨μ, -, hμ⟩ := Finset.exists_max_image univ (fun i ↦ |((l P i : ℤ) : ℝ)|)
          univ_nonempty
        refine ⟨μ, le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_) ?_⟩
        · rw [Int.norm_eq_abs, ← Int.cast_abs]; exact_mod_cast hμ i (mem_univ _)
        · simpa only [Int.norm_eq_abs, Int.cast_abs] using norm_le_pi_norm (l P) μ
      rw [hμ, sq_abs]
      exact single_le_sum (f := fun i ↦ ((l P i : ℤ) : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (mem_univ μ)
    have hsumμ : Real.pi ^ 2 * ∑ μ, ((l P μ : ℤ) : ℝ) ^ 2 ≤
        (N : ℝ) ^ 2 * ∑ μ, reducedMomentum (blochMomentum (fun ν ↦ p ν / N) P) μ ^ 2 := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun μ _ ↦ (hlow μ).trans (le_of_eq (by ring))
    simp only [aP, a]
    nlinarith [mul_le_mul_of_nonneg_left hnorm (by positivity : (0 : ℝ) ≤ c * Real.pi ^ 2),
      mul_le_mul_of_nonneg_left hsumμ hc.le]
  calc ∑ P, ‖(F P)⁻¹‖ ^ 4 ≤ ∑ P, h (l P) := sum_le_sum fun P _ ↦ hterm P
    _ = ∑ l' ∈ univ.image l, h l' := (sum_image fun P _ P' _ e ↦ hl e).symm
    _ ≤ ∑' l', h l' := hsum.sum_le_tsum _ (fun _ _ ↦ by positivity)

end AffineSignedPerm
