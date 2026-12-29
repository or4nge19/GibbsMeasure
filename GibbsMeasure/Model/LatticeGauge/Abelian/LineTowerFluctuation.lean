/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineTowerGaussian
public import GibbsMeasure.Mathlib.Algebra.Order.Field.SumSqMidpoint

/-!
# The fluctuation curvatures of the photon tower and the curvature of `H_k Q_k`

For a fine field `A₀` on `(ℤ/L^k N)^ι` (odd `L`), the curvature of `A₀` and that of the
background `H_k Q_k A₀` differ by the **fluctuation part** of the curvature: in the photon tower
`A₀ ∼ A_0^↓(Q_k A₀, ζ)`,

  `curl A₀ - curl H_k Q_k A₀ = ∑_c ⟨curl A₀ - f, T e_c⟩ T e_c`

(`curl_sub_curl_lineLandauMinimizer_iterLineAverage_eq_sum`), the sum over the fluctuation
coordinates `c` of every level, `T e_c = curl A_0^↓(0, e_c)` the fluctuation curvatures
(`towerFluctCurvature`), and `f` **any constant curvature** (one constant per orientation). This
is the algebraic half of the statement "a field of constant curvature `f` near a point gives a
background of curvature `f` to first order near that point" ([CA] Lemma 10.4
`lem-coefficient-bounds` (iii), via (II)): the right side reads `curl A₀ - f` only, and its
decay comes from that of the fluctuation curvatures.

* `sum_mul_curl_eq_zero` (**the pairing**): a constant curvature is orthogonal to every exact
  curvature of a finite torus, `∑_p f(p) (curl A)(p) = 0`, the plaquettes of one orientation being
  permuted by the translations.
* `curl_towerField_zero` : the tower without fluctuations has the curvature of `H_k`,
  `curl A_0^↓(A, 0) = curl H_k A` (the energy identity, the minimality of `H_k` and the midpoint
  of the two fields).
* `sum_curl_towerField_mul_curl_towerField_zero` : the curvatures of the terminal and the
  fluctuation parts are orthogonal.
* `sum_curl_towerOfCoord_mul` : the polarised energy identity
  `⟨T x, T y⟩ = ⟨Q x, y⟩` in tower coordinates.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Constant curvatures are orthogonal to exact ones -/

section Pairing

variable {X : Type*} [AddCommGroup X]

/-- The translation of each plaquette by a vector depending on its orientation. -/
def plaquetteTranslate (v : ι → ι → X) : LatticePlaquette X ι ≃ LatticePlaquette X ι where
  toFun p := ⟨p.site + v p.dir1 p.dir2, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  invFun p := ⟨p.site - v p.dir1 p.dir2, p.dir1, p.dir2, p.dir1_lt_dir2⟩
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

/-- **A constant curvature is orthogonal to every exact curvature** of a finite lattice:
`∑_p f(dir p) (curl A)(p) = 0`. -/
theorem sum_mul_curl_eq_zero [Fintype X] (e : ι → X) (f : ι → ι → ℝ)
    (A : LatticeLink X ι → ℝ) :
    ∑ p : LatticePlaquette X ι, f p.dir1 p.dir2 * curl e A p = 0 := by
  have h₁ := Equiv.sum_comp (plaquetteTranslate fun _ ν ↦ e ν)
    fun p ↦ f p.dir1 p.dir2 * A ⟨p.site, p.dir1⟩
  have h₂ := Equiv.sum_comp (plaquetteTranslate fun μ _ ↦ e μ)
    fun p ↦ f p.dir1 p.dir2 * A ⟨p.site, p.dir2⟩
  simp only [plaquetteTranslate, Equiv.coe_fn_mk] at h₁ h₂
  have e₀ : ∑ p : LatticePlaquette X ι, f p.dir1 p.dir2 * curl e A p =
      (∑ p : LatticePlaquette X ι, f p.dir1 p.dir2 * A ⟨p.site, p.dir1⟩ -
        ∑ p : LatticePlaquette X ι, f p.dir1 p.dir2 * A ⟨p.site + e p.dir2, p.dir1⟩) +
      (∑ p : LatticePlaquette X ι, f p.dir1 p.dir2 * A ⟨p.site + e p.dir1, p.dir2⟩ -
        ∑ p : LatticePlaquette X ι, f p.dir1 p.dir2 * A ⟨p.site, p.dir2⟩) := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [curl_apply]
    ring
  rw [e₀, h₁, h₂, sub_self, sub_self, add_zero]

end Pairing

/-! ### The tower without fluctuations has the curvature of `H_k` -/


section Tower

variable {L : ℕ} [NeZero L]

/-- **The tower without fluctuations has the curvature of `H_k`**:
`curl A_0^↓(A, 0) = curl H_k A`. -/
theorem curl_towerField_zero (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) :
    curl (Pi.single · 1) (towerField ι L k N A 0) =
      curl (Pi.single · 1) (lineLandauMinimizer L N k A) := by
  set T := towerField ι L k N A 0
  set H := lineLandauMinimizer L N k A
  have hE : ∑ p, curl (Pi.single · 1) T p ^ 2 = ∑ p, curl (Pi.single · 1) H p ^ 2 := by
    rw [sum_sq_curl_towerField hL, towerEnergy_zero_fluct, add_zero]
  have hQ : iterLineAverage L N k ((1 / 2 : ℝ) • (T + H)) = A := by
    rw [map_smul, map_add, iterLineAverage_towerField hL, iterLineAverage_lineLandauMinimizer,
      ← two_smul ℝ A, smul_smul]
    norm_num
  have hmin := (isLeast_lineLandauMinimizer k A).2 ⟨_, hQ, rfl⟩
  dsimp only at hmin
  refine Fintype.eq_of_sum_sq_le_sum_sq_midpoint hE (hmin.trans_eq ?_)
  refine sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_add]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- **The curvatures of the terminal part and of the fluctuations are orthogonal**:
`⟨curl A_0^↓(A, 0), curl A_0^↓(0, ζ)⟩ = 0`. -/
theorem sum_curl_towerField_mul_curl_towerField_zero (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N k) :
    ∑ p, curl (Pi.single · 1) (towerField ι L k N A 0) p *
      curl (Pi.single · 1) (towerField ι L k N 0 ζ) p = 0 := by
  have hsplit : towerField ι L k N A ζ = towerField ι L k N A 0 + towerField ι L k N 0 ζ := by
    rw [← towerField_add, add_zero, zero_add]
  have h₁ := sum_sq_curl_towerField hL k N A ζ
  have h₂ := sum_sq_curl_towerField hL k N A 0
  have h₃ := sum_sq_curl_towerField hL k N 0 ζ
  rw [towerEnergy_zero_fluct, add_zero] at h₂
  rw [map_zero, map_zero] at h₃
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sum_const_zero, zero_add] at h₃
  rw [hsplit, map_add] at h₁
  have e : ∑ p, (curl (Pi.single · 1) (towerField ι L k N A 0) +
        curl (Pi.single · 1) (towerField ι L k N 0 ζ)) p ^ 2 =
      ∑ p, curl (Pi.single · 1) (towerField ι L k N A 0) p ^ 2 +
        ∑ p, curl (Pi.single · 1) (towerField ι L k N 0 ζ) p ^ 2 +
        2 * ∑ p, curl (Pi.single · 1) (towerField ι L k N A 0) p *
          curl (Pi.single · 1) (towerField ι L k N 0 ζ) p := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  linarith

end Tower

/-! ### The polarised energy identity in tower coordinates -/

section Coordinates

variable {L : ℕ} [NeZero L]

/-- **The polarised energy identity**: `⟨curl A_0^↓(x), curl A_0^↓(y)⟩ = ⟨Q x, y⟩`. -/
theorem sum_curl_towerOfCoord_mul (k N : ℕ) [NeZero N] (hL : Odd L)
    (x y : TowerCoord ι L N k → ℝ) :
    ∑ p, curl (Pi.single · 1) (towerOfCoord ι L k N x) p *
      curl (Pi.single · 1) (towerOfCoord ι L k N y) p =
      towerCoordProjection ι L k N x ⬝ᵥ y := by
  have hx := sum_sq_curl_towerOfCoord k N hL x
  have hy := sum_sq_curl_towerOfCoord k N hL y
  have hxy := sum_sq_curl_towerOfCoord k N hL (x + y)
  rw [towerOfCoord_add, map_add, towerCoordProjection_add] at hxy
  have e₁ : ∑ p, (curl (Pi.single · 1) (towerOfCoord ι L k N x) +
        curl (Pi.single · 1) (towerOfCoord ι L k N y)) p ^ 2 =
      ∑ p, curl (Pi.single · 1) (towerOfCoord ι L k N x) p ^ 2 +
        ∑ p, curl (Pi.single · 1) (towerOfCoord ι L k N y) p ^ 2 +
        2 * ∑ p, curl (Pi.single · 1) (towerOfCoord ι L k N x) p *
          curl (Pi.single · 1) (towerOfCoord ι L k N y) p := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.add_apply]
    ring
  have e₂ : (towerCoordProjection ι L k N x + towerCoordProjection ι L k N y) ⬝ᵥ
      (towerCoordProjection ι L k N x + towerCoordProjection ι L k N y) =
      towerCoordProjection ι L k N x ⬝ᵥ towerCoordProjection ι L k N x +
        towerCoordProjection ι L k N y ⬝ᵥ towerCoordProjection ι L k N y +
        2 * (towerCoordProjection ι L k N x ⬝ᵥ towerCoordProjection ι L k N y) := by
    rw [add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm (towerCoordProjection ι L k N y) (towerCoordProjection ι L k N x)]
    ring
  rw [← dotProduct_towerCoordProjection k N hL x y]
  linarith

/-- **The orthogonal projection of the tower coordinates is idempotent.** -/
theorem towerCoordProjection_towerCoordProjection (k N : ℕ) [NeZero N] (hL : Odd L)
    (x : TowerCoord ι L N k → ℝ) :
    towerCoordProjection ι L k N (towerCoordProjection ι L k N x) =
      towerCoordProjection ι L k N x := by
  funext c
  rcases c with l | ⟨i, l⟩
  · change (towerTerminalProjection ι L N k *ᵥ
        (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L x)) l = _
    rw [mulVec_mulVec, towerTerminalProjection, supportProjection_mul_self]
    rfl
  · have key : ∀ {M : ℕ} [NeZero M] (v : LatticeLink (ι → ZMod (L * M)) ι → ℝ),
        sliceProjection ι L M *ᵥ (sliceProjection ι L M *ᵥ v) = sliceProjection ι L M *ᵥ v :=
      fun v ↦ by rw [mulVec_mulVec, sliceProjection_mul_self hL]
    exact congrFun (key (M := towerSize L N i) (towerFluctCoord ι L x i)) l

/-- `towerOfCoord` as a linear map. -/
def towerOfCoordₗ (k N : ℕ) [NeZero N] :
    (TowerCoord ι L N k → ℝ) →ₗ[ℝ] LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ where
  toFun := towerOfCoord ι L k N
  map_add' := towerOfCoord_add k N
  map_smul' := towerOfCoord_smul k N

/-- **The curvature of the tower is the sum of the curvatures of the coordinates**:
`curl A_0^↓(x) = ∑_c x_c curl A_0^↓(e_c)`. -/
theorem curl_towerOfCoord_eq_sum (k N : ℕ) [NeZero N] (x : TowerCoord ι L N k → ℝ) :
    curl (Pi.single · 1) (towerOfCoord ι L k N x) =
      ∑ c, x c • curl (Pi.single · 1) (towerOfCoord ι L k N (Pi.single c 1)) := by
  classical
  have hx : x = ∑ c, x c • (Pi.single c 1 : TowerCoord ι L N k → ℝ) := by
    conv_lhs => rw [← Finset.univ_sum_single x]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  change curl (Pi.single · 1) (towerOfCoordₗ k N x) =
    ∑ c, x c • curl (Pi.single · 1) (towerOfCoordₗ k N (Pi.single c 1))
  conv_lhs => rw [hx]
  rw [map_sum, map_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [map_smul, map_smul]

end Coordinates

/-! ### The fluctuation curvatures -/

section Fluctuation

variable {L : ℕ} [NeZero L]

variable (ι L) in
/-- **The fluctuation curvature** `T e_c = curl A_0^↓(0, e_c)` of a fluctuation coordinate `c`. -/
def towerFluctCurvature (k N : ℕ) [NeZero N] (c : TowerFluctCoord ι L N k) :
    LatticePlaquette (ι → ZMod (towerSize L N k)) ι → ℝ :=
  curl (Pi.single · 1) (towerOfCoord ι L k N (Pi.single (.inr c) 1))

/-- The fluctuation curvature is the curvature of a tower with zero terminal field. -/
theorem towerFluctCurvature_eq (k N : ℕ) [NeZero N] (c : TowerFluctCoord ι L N k) :
    towerFluctCurvature ι L k N c = curl (Pi.single · 1)
      (towerField ι L k N 0 (towerFluctCoord ι L (Pi.single (.inr c) 1))) := by
  rw [towerFluctCurvature, towerOfCoord]
  congr 3
  have : towerTerminalCoord ι L (Pi.single (.inr c) 1 : TowerCoord ι L N k → ℝ) = 0 := by
    funext l
    simp [towerTerminalCoord]
  rw [this, mulVec_zero]

/-- **The curvature of `H_k` is orthogonal to the fluctuation curvatures.** -/
theorem sum_curl_lineLandauMinimizer_mul_towerFluctCurvature (hL : Odd L) (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (c : TowerFluctCoord ι L N k) :
    ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k A) p * towerFluctCurvature ι L k N c p =
      0 := by
  rw [← curl_towerField_zero hL, towerFluctCurvature_eq]
  exact sum_curl_towerField_mul_curl_towerField_zero hL k N A _

/-- **The curvature of `A₀` minus that of `H_k Q_k A₀` is the sum of its fluctuation
components**, each read against `curl A₀ - f` for a constant curvature `f`:
`curl A₀ - curl H_k Q_k A₀ = ∑_c ⟨curl A₀ - f, T e_c⟩ T e_c`. -/
theorem curl_sub_curl_lineLandauMinimizer_iterLineAverage_eq_sum (hL : Odd L) (k N : ℕ)
    [NeZero N] (A₀ : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) (f : ι → ι → ℝ) :
    curl (Pi.single · 1) A₀ -
        curl (Pi.single · 1) (lineLandauMinimizer L N k (iterLineAverage L N k A₀)) =
      ∑ c : TowerFluctCoord ι L N k,
        (∑ q, (curl (Pi.single · 1) A₀ q - f q.dir1 q.dir2) * towerFluctCurvature ι L k N c q) •
          towerFluctCurvature ι L k N c := by
  classical
  obtain ⟨χ, hχ, hG⟩ := exists_isTowerGauge_sub_gradient (ι := ι) (L := L) k N A₀
  obtain ⟨ζ, hζ⟩ := exists_eq_towerField hL k N _ hG
  set B := iterLineAverage L N k A₀
  have hB : iterLineAverage L N k (A₀ - gradient (Pi.single · 1) χ) = B := by
    rw [map_sub, iterLineAverage_gradient, hχ, map_zero, sub_zero]
  rw [hB] at hζ
  -- the fluctuation coordinates of `A₀`
  let y : TowerCoord ι L N k → ℝ
    | .inl _ => 0
    | .inr ⟨i, l⟩ => ζ i l
  have hy : towerOfCoord ι L k N y = towerField ι L k N 0 ζ := by
    rw [towerOfCoord]
    have h0 : towerTerminalCoord ι L y = 0 := rfl
    rw [h0, mulVec_zero]
    rfl
  -- `curl A₀ = curl H_k B + curl A_0^↓(y)`
  have hcurl : curl (Pi.single · 1) A₀ =
      curl (Pi.single · 1) (lineLandauMinimizer L N k B) +
        curl (Pi.single · 1) (towerOfCoord ι L k N y) := by
    have h1 : curl (Pi.single · 1) A₀ =
        curl (Pi.single · 1) (A₀ - gradient (Pi.single · 1) χ) := by
      rw [map_sub, curl_gradient, sub_zero]
    rw [h1, hζ, hy, ← curl_towerField_zero hL, ← map_add, ← towerField_add, add_zero, zero_add]
  have hE : curl (Pi.single · 1) A₀ - curl (Pi.single · 1) (lineLandauMinimizer L N k B) =
      curl (Pi.single · 1) (towerOfCoord ι L k N y) := by
    rw [hcurl, add_sub_cancel_left]
  -- `curl A_0^↓(y) = curl A_0^↓(Q y)`
  set Qy := towerCoordProjection ι L k N y
  have hQ : curl (Pi.single · 1) (towerOfCoord ι L k N y) =
      curl (Pi.single · 1) (towerOfCoord ι L k N Qy) := by
    have h := sum_sq_curl_towerOfCoord k N hL (y + (-1 : ℝ) • Qy)
    have hz : towerCoordProjection ι L k N (y + (-1 : ℝ) • Qy) = 0 := by
      rw [towerCoordProjection_add, towerCoordProjection_smul,
        towerCoordProjection_towerCoordProjection k N hL, neg_one_smul, add_neg_cancel]
    rw [hz, dotProduct_zero, towerOfCoord_add, towerOfCoord_smul, map_add, map_smul] at h
    have h0 := (sum_eq_zero_iff_of_nonneg fun p _ ↦ sq_nonneg _).1 h
    funext p
    have := pow_eq_zero_iff two_ne_zero |>.1 (h0 p (mem_univ p))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  -- the coefficients
  have hcoef : ∀ c : TowerCoord ι L N k,
      Qy c = ∑ q, curl (Pi.single · 1) (towerOfCoord ι L k N y) q *
        curl (Pi.single · 1) (towerOfCoord ι L k N (Pi.single c 1)) q := fun c ↦ by
    rw [sum_curl_towerOfCoord_mul k N hL, dotProduct_single, mul_one]
  have hterm : ∀ l, Qy (.inl l) = 0 := fun l ↦ by
    change (towerTerminalProjection ι L N k *ᵥ towerTerminalCoord ι L y) l = 0
    have h0 : towerTerminalCoord ι L y = 0 := rfl
    rw [h0, mulVec_zero, Pi.zero_apply]
  rw [hE, hQ, curl_towerOfCoord_eq_sum, Fintype.sum_sum_type]
  simp only [hterm, zero_smul, sum_const_zero, zero_add]
  refine sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [hcoef, ← hE]
  have hpair := sum_mul_curl_eq_zero (Pi.single · (1 : ZMod (towerSize L N k))) f
    (towerOfCoord ι L k N (Pi.single (.inr c) 1))
  have hH := sum_curl_lineLandauMinimizer_mul_towerFluctCurvature hL k N B c
  rw [towerFluctCurvature] at hH ⊢
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, hH, hpair, sub_zero]

end Fluctuation

end LatticeGauge.Abelian
