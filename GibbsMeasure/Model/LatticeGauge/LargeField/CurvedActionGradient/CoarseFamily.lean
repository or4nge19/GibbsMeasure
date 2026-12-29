/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CoarseBound

/-!
# The row families of the pairings (88)–(89) at the lift of `H_π`

T. Bałaban, CMP 102 (1985), 277, (88)–(89), p. 291: tested on one retained row `p`, the pairings
of the bilinear `Δ_π` form through the lift `H` of `H_π` are of order `s_p^{d-4}`,
`s_p = L^{K-j(p)}`, with the constants chosen before the volume: the family sizes that the
transposed clause of the kernel package reads at `r = d - 4`.

* `exists_norm_bilinear_retainedLift_single_le_of_plaquette`:
  `‖P(H w)(H δ_p u)‖ ≤ C ‖w‖ s_p^{d-4} ‖u‖` on every scaled space, the family of (89);
* `exists_norm_bilinear_toFun_retainedLift_single_le_of_plaquette`:
  `‖P(A′)(H δ_p u)‖ ≤ C ‖A′‖ s_p^{d-4} ‖u‖` on every scaled space with link weights at least `ℓ`,
  the family of the transposed term of (88);
* `exists_sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le_of_plaquette`: the rows of the
  print's line sums on a field of order `ℓ⁻¹` are of order `m_c^d`.
-/

@[expose] public section

open scoped Matrix in
/-- A dot product with a vector supported on the block `{p} × κ` of a product index is bounded by
the euclidean norms of the two vectors on that block. -/
theorem Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne {P κ : Type*} [Fintype P] [Fintype κ]
    {z y : P × κ → ℂ} {p : P} (hz : ∀ q, q.1 ≠ p → z q = 0) :
    ‖z ⬝ᵥ y‖ ≤ √(∑ i, ‖z (p, i)‖ ^ 2) * √(∑ i, ‖y (p, i)‖ ^ 2) := by
  have h1 : z ⬝ᵥ y = ∑ i, z (p, i) * y (p, i) := by
    rw [dotProduct, Fintype.sum_prod_type]
    exact Finset.sum_eq_single p (fun q _ hq ↦ Finset.sum_eq_zero fun i _ ↦ by
      rw [hz (q, i) hq, zero_mul]) (fun h ↦ absurd (Finset.mem_univ p) h)
  rw [h1]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i ↦ ‖z (p, i)‖) (fun i ↦ ‖y (p, i)‖)

open scoped Matrix in
/-- The rows `e q` of `diag(d) M_{e,e} diag(d)` act through the extension by zero:
`((diag(d) M_{e,e} diag(d)) u)_q = d_q (M (extend e (d u) 0))_{e q}` for injective `e`. -/
theorem Matrix.diagonal_mul_submatrix_mul_diagonal_mulVec_apply {n o R : Type*} [Fintype n]
    [Fintype o] [DecidableEq n] [CommSemiring R] (M : Matrix o o R) {e : n → o}
    (he : Function.Injective e) (d u : n → R) (q : n) :
    ((Matrix.diagonal d * M.submatrix e e * Matrix.diagonal d) *ᵥ u) q =
      d q * (M *ᵥ Function.extend e (fun q ↦ d q * u q) 0) (e q) := by
  have h1 : (M.submatrix e e * Matrix.diagonal d) *ᵥ u =
      fun q ↦ ((M.submatrix id e * Matrix.diagonal d) *ᵥ u) (e q) := by
    funext q
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq]
  rw [Matrix.mul_assoc (Matrix.diagonal d), ← Matrix.mulVec_mulVec u (Matrix.diagonal d),
    Matrix.mulVec_diagonal, h1, Matrix.submatrix_mul_diagonal_mulVec_eq_mulVec_extend M he]

open scoped Matrix in
/-- **A coarse pairing tested on one row.** For `X` on `B × κ`, an injective `e : P → B`, weights
`m` with `‖m (p, i)‖ ≤ μ` and a vector `x` supported on `{p} × κ`,
`‖x ⬝ (diag(m) X_{e,e} diag(m)) y‖ ≤ ‖x_p‖ μ ‖(X (extend (m y) 0))_{e p}‖`. -/
theorem Matrix.norm_dotProduct_diagonal_mul_submatrix_mul_diagonal_mulVec_le {P B κ : Type*}
    [Fintype P] [Fintype B] [Fintype κ] [DecidableEq P] [DecidableEq κ]
    (X : Matrix (B × κ) (B × κ) ℂ) {e : P → B} (he : Function.Injective e) {m x y : P × κ → ℂ}
    {p : P} {μ : ℝ} (hx : ∀ q, q.1 ≠ p → x q = 0) (hμ : 0 ≤ μ) (hm : ∀ i, ‖m (p, i)‖ ≤ μ) :
    ‖x ⬝ᵥ ((Matrix.diagonal m * X.submatrix (fun q : P × κ ↦ (e q.1, q.2))
        (fun q : P × κ ↦ (e q.1, q.2)) * Matrix.diagonal m) *ᵥ y)‖ ≤
      √(∑ i, ‖x (p, i)‖ ^ 2) * (μ * √(∑ i, ‖(X *ᵥ Function.extend
        (fun q : P × κ ↦ (e q.1, q.2)) (fun q ↦ m q * y q) 0) (e p, i)‖ ^ 2)) := by
  have hinj : Function.Injective fun q : P × κ ↦ (e q.1, q.2) := fun q q' h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (he h1) h2
  refine (Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne hx).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have h1 : ∀ i, ‖((Matrix.diagonal m * X.submatrix (fun q : P × κ ↦ (e q.1, q.2))
      (fun q : P × κ ↦ (e q.1, q.2)) * Matrix.diagonal m) *ᵥ y) (p, i)‖ ^ 2 ≤
      μ ^ 2 * ‖(X *ᵥ Function.extend (fun q : P × κ ↦ (e q.1, q.2)) (fun q ↦ m q * y q) 0)
        (e p, i)‖ ^ 2 := fun i ↦ by
    rw [Matrix.diagonal_mul_submatrix_mul_diagonal_mulVec_apply X hinj, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm i) 2) (sq_nonneg _)
  refine (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ h1 i)).trans_eq ?_
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ]

open scoped Matrix in
/-- A dot product with the extension by zero, along `(q, i) ↦ (e q, i)`, of a vector supported on
`{p} × κ` is bounded by the euclidean norms of the two vectors at the block of `e p`. -/
theorem Matrix.norm_dotProduct_extend_le {P B κ : Type*} [Fintype B] [Fintype κ]
    (y : B × κ → ℂ) {e : P → B} (he : Function.Injective e) {x : P × κ → ℂ} {p : P}
    (hx : ∀ q, q.1 ≠ p → x q = 0) :
    ‖y ⬝ᵥ Function.extend (fun q : P × κ ↦ (e q.1, q.2)) x 0‖ ≤
      √(∑ i, ‖y (e p, i)‖ ^ 2) * √(∑ i, ‖x (p, i)‖ ^ 2) := by
  have hinj : Function.Injective fun q : P × κ ↦ (e q.1, q.2) := fun q q' h ↦ by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (he h1) h2
  have hp : ∀ i, Function.extend (fun q : P × κ ↦ (e q.1, q.2)) x 0 (e p, i) = x (p, i) :=
    fun i ↦ hinj.extend_apply x 0 (p, i)
  rw [dotProduct_comm]
  refine (Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne (p := e p) fun q hq ↦ ?_).trans_eq ?_
  · by_cases h : ∃ a : P × κ, (e a.1, a.2) = q
    · obtain ⟨a, rfl⟩ := h
      rw [hinj.extend_apply]
      exact hx a fun ha ↦ hq (by rw [ha])
    · exact Function.extend_apply' _ _ _ h
  · simp only [hp]
    exact mul_comm _ _

open scoped Matrix in
/-- `Hᴴ Δ H` is symmetric for a symmetric `Δ` and a real `H`. -/
theorem Matrix.IsSymm.conjTranspose_mul_mul_of_map_starRingEnd {m n : Type*} [Fintype m]
    {Δ : Matrix m m ℂ} (hΔ : Δ.IsSymm) {H : Matrix m n ℂ} (hH : H.map (starRingEnd ℂ) = H) :
    (Hᴴ * Δ * H).IsSymm := by
  have hT : Hᴴ = Hᵀ := by
    ext i j
    have h := congrFun (congrFun hH j) i
    rw [Matrix.map_apply, starRingEnd_apply] at h
    rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, h]
  rw [Matrix.IsSymm, hT, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hΔ.eq, Matrix.mul_assoc]

namespace LatticeGauge

open Finset Multiscale
open scoped _root_.Matrix ComplexOrder

attribute [local instance] Multiscale.instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- The field of the lift does not depend on the scaled space. -/
theorem toFun_retainedLift_eq {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] [FiniteDimensional ℂ A] {L N K : ℕ} [NeZero L] [NeZero N]
    {P P' : Type*}
    [Fintype P] [Fintype P']
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (S' : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P' A)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (H₀ : Matrix (levelCoordIndex ι κ L N K) ((Σ j : Fin (K + 1), R j) × κ) ℂ)
    (w : (j : Fin (K + 1)) → R j → A) :
    ScaledSup.toFun (retainedLift S b R H₀ w) = ScaledSup.toFun (retainedLift S' b R H₀ w) :=
  funext fun l ↦ (retainedLift_apply S b R H₀ w l).trans (retainedLift_apply S' b R H₀ w l).symm

/-- The extension by zero of `diag(L^{d (K - j)}) c(w)` to the bonds of the levels has colour
vectors of norm at most `m_c^d C_b ‖w‖`, `m_c = L^{j(c)}`. -/
theorem sqrt_sum_norm_sq_extend_retainedLevelBond_le {ι A κ : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] [Fintype κ] {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (b : Module.Basis κ ℝ (selfAdjoint A)) {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hrepr : ∀ x : A, √(∑ i, ‖b.ofSelfAdjoint.repr x i‖ ^ 2) ≤ Cb * ‖x‖)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω) :
    √(∑ i, ‖Function.extend
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) * b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)
        0 (c, i)‖ ^ 2) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * (Cb * ‖w‖) := by
  have hinj : Function.Injective fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2) := by
    intro q q' hq
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    exact Prod.ext (retainedLevelBond_injective hΩ h1) h2
  by_cases hc : ∃ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      retainedLevelBond hΩ s.1 s.2 = c
  · obtain ⟨s, rfl⟩ := hc
    have hx : ∀ i, Function.extend
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) * b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)
        0 (retainedLevelBond hΩ s.1 s.2, i) =
          (L : ℂ) ^ (Fintype.card ι * (K - (s.1 : ℕ))) * b.ofSelfAdjoint.repr (w s.1 s.2) i :=
      fun i ↦ hinj.extend_apply _ _ (s, i)
    have hlev : ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ) = K - (s.1 : ℕ) := rfl
    have hm : ‖(L : ℂ) ^ (Fintype.card ι * (K - (s.1 : ℕ)))‖ =
        ((L : ℝ) ^ ((retainedLevelBond hΩ s.1 s.2).1.1.1 : ℕ)) ^ Fintype.card ι := by
      rw [hlev, norm_pow, Complex.norm_natCast, pow_mul']
    have h1 := congrArg Real.sqrt (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hx i))
    refine h1.trans_le ?_
    simp only [norm_mul, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hm]
    exact mul_le_mul_of_nonneg_left ((hrepr _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (w s.1) s.2).trans (norm_le_pi_norm w s.1)) hCb)) (by positivity)
  · have hx : ∀ i, Function.extend
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2))
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) * b.ofSelfAdjoint.repr (w q.1.1 q.1.2) q.2)
        0 (c, i) = 0 := fun i ↦
      Function.extend_apply' _ _ _ (by
        rintro ⟨q, hq⟩
        exact hc ⟨q.1, congrArg Prod.fst hq⟩)
    have h1 := congrArg Real.sqrt (Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦
      congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) (hx i))
    refine h1.trans_le ?_
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, Real.sqrt_zero]
    exact mul_nonneg (by positivity) (mul_nonneg hCb (norm_nonneg _))

/-- **A row of the print's line sums on a field of order `ℓ⁻¹`** (one geometry): if every link
has `ℓ(l) ‖Z(l)‖ ≤ β`, the row of a bond `c` of the levels has
`‖(Q v(Z))_c‖ ≤ √|κ| 2 d |κ| L χ Λ (∑_a ‖b_a‖) C_b m_c^d β`: it reads the `2 m_c^d` sites of the
two blocks of `c`, of layer at least `j(c) - 1`, with entries at most `χ Λ (∑_a ‖b_a‖) m_c`. -/
theorem sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le {ι A κ : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {L N K : ℕ} [NeZero L]
    [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {k : ℕ} (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {χ Λ : ℝ} (hχ : 0 ≤ χ)
    (hΛ : 0 ≤ Λ) (hb : ∀ z : selfAdjoint A, ∑ a, b.repr z a ^ 2 ≤ χ ^ 2 * ‖(z : A)‖ ^ 2)
    (hpair : ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
      (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A),
      ‖(towerBlockSumAverageNormalized contourFamily U (K - c.1.1.1) Y
          ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩ : A)‖ ≤
        Λ * (((L : ℝ) ^ (Fintype.card ι * (c.1.1.1 : ℕ)))⁻¹ *
          blockPairSum (towerIndex L N K (K - c.1.1.1)) (fun l ↦ ‖Y l‖)
            ⟨towerIndex L N K (K - c.1.1.1) c.1.1.2, c.1.2⟩))
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)))
    {Cb : ℝ} (hCb : 0 ≤ Cb)
    (hrepr : ∀ x : A, √(∑ i, ‖b.ofSelfAdjoint.repr x i‖ ^ 2) ≤ Cb * ‖x‖)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {β : ℝ} (hβ : 0 ≤ β)
    (hZ : ∀ l, layerScale L k Ω l.site * ‖Z l‖ ≤ β)
    (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω) :
    √(∑ i, ‖(Q *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2) (c, i)‖ ^ 2) ≤
      √(Fintype.card κ : ℝ) * (2 * Fintype.card ι * Fintype.card κ * L *
        (χ * Λ * ∑ a, ‖b a‖) * Cb) * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β := by
  classical
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.le_of_lt_succ c.1.1.1.2
  have hLn : L ^ (c.1.1.1 : ℕ) ∣ towerSize L N K :=
    (pow_dvd_pow L (hjk.trans hkK)).trans ⟨N, towerSize_eq K⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = χ * Λ * ∑ a, ‖b a‖ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact mul_nonneg (mul_nonneg hχ hΛ) (Finset.sum_nonneg fun a _ ↦ norm_nonneg _)
  have hM0 : 0 ≤ E * Cb * L * β := by positivity
  have hent : ∀ (i : κ) (p : ((ι → ZMod (towerSize L N K)) × ι) × κ),
      ‖Q (c, i) p * b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2‖ ≤
        if blockCorner L c.1.1.1 p.1.1 = c.1.1.2 ∨ blockCorner L c.1.1.1 p.1.1 = c.1.1.2 +
            (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))
        then E * Cb * L * β else 0 := by
    intro i p
    split_ifs with hpos
    · have hQe := norm_towerLevelLineSumMatrix_apply_le_of_pair b hkK U hχ hΛ hb hpair Q hQ
        (c, i) p
      have hlay := (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk c.2 hpos).1
      have hpow : (L : ℝ) ^ (c.1.1.1 : ℕ) ≤ L * layerScale L k Ω p.1.1 :=
        (pow_le_mul_pow_sub_one hL1 _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hL1 hlay) (by positivity))
      have hcoord : ‖b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2‖ ≤ Cb * ‖Z ⟨p.1.1, p.1.2⟩‖ :=
        ((Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt
          (Finset.single_le_sum (f := fun j ↦ ‖b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) j‖ ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ p.2)))).trans (hrepr _)
      have hZl := hZ ⟨p.1.1, p.1.2⟩
      rw [norm_mul]
      calc ‖Q (c, i) p‖ * ‖b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2‖
          ≤ (E * (L : ℝ) ^ (c.1.1.1 : ℕ)) * (Cb * ‖Z ⟨p.1.1, p.1.2⟩‖) := by
            rw [hE]
            exact mul_le_mul hQe hcoord (norm_nonneg _) (by positivity)
        _ = E * Cb * ((L : ℝ) ^ (c.1.1.1 : ℕ) * ‖Z ⟨p.1.1, p.1.2⟩‖) := by ring
        _ ≤ E * Cb * ((L * layerScale L k Ω p.1.1) * ‖Z ⟨p.1.1, p.1.2⟩‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
              (mul_nonneg hE0 hCb)
        _ = E * Cb * L * (layerScale L k Ω p.1.1 * ‖Z ⟨p.1.1, p.1.2⟩‖) := by ring
        _ ≤ E * Cb * L * β := mul_le_mul_of_nonneg_left hZl (by positivity)
    · have h0 : Q (c, i) p = 0 := by
        by_contra h
        exact hpos (blockCorner_eq_or_eq_add_of_towerLevelLineSumMatrix_ne_zero b hkK U Q hQ
          (c, i) p h)
      rw [h0, zero_mul, norm_zero]
  obtain ⟨Sx, hSx⟩ : ∃ Sx : Finset (ι → ZMod (towerSize L N K)), Sx = univ.filter fun x ↦
      blockCorner L c.1.1.1 x = c.1.1.2 ∨ blockCorner L c.1.1.1 x = c.1.1.2 +
        (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K)) := ⟨_, rfl⟩
  have hcardx : (Sx.card : ℝ) ≤ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by
    have h := card_filter_blockCorner_eq_or_eq_add_le hL0 hLn c.2.1 c.1.2
    rw [← hSx] at h
    exact_mod_cast h
  have hsub : (univ.filter fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      blockCorner L c.1.1.1 p.1.1 = c.1.1.2 ∨ blockCorner L c.1.1.1 p.1.1 = c.1.1.2 +
        (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))) ⊆
      (Sx ×ˢ (univ : Finset ι)) ×ˢ (univ : Finset κ) := fun p hp ↦ by
    rw [hSx]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact hp
  have hcard : ((univ.filter fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      blockCorner L c.1.1.1 p.1.1 = c.1.1.2 ∨ blockCorner L c.1.1.1 p.1.1 = c.1.1.2 +
        (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))).card : ℝ) ≤
      2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * Fintype.card ι * Fintype.card κ := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ] at h
    have h' : ((univ.filter fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        blockCorner L c.1.1.1 p.1.1 = c.1.1.2 ∨ blockCorner L c.1.1.1 p.1.1 = c.1.1.2 +
          (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))).card : ℝ) ≤
        (Sx.card : ℝ) * Fintype.card ι * Fintype.card κ := by exact_mod_cast h
    refine h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardx
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hrow : ∀ i : κ, ‖(Q *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2) (c, i)‖ ≤
      2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * Fintype.card ι * Fintype.card κ *
        (E * Cb * L * β) := by
    intro i
    calc ‖(Q *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2) (c, i)‖
        = ‖∑ p, Q (c, i) p * b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2‖ := rfl
      _ ≤ ∑ p, ‖Q (c, i) p * b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2‖ := norm_sum_le _ _
      _ ≤ ∑ p : ((ι → ZMod (towerSize L N K)) × ι) × κ,
            if blockCorner L c.1.1.1 p.1.1 = c.1.1.2 ∨ blockCorner L c.1.1.1 p.1.1 = c.1.1.2 +
              (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))
            then E * Cb * L * β else 0 := Finset.sum_le_sum fun p _ ↦ hent i p
      _ = ((univ.filter fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            blockCorner L c.1.1.1 p.1.1 = c.1.1.2 ∨ blockCorner L c.1.1.1 p.1.1 = c.1.1.2 +
              (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))).card :
              ℝ) * (E * Cb * L * β) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hM0
  have hsq : ∑ i, ‖(Q *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2) (c, i)‖ ^ 2 ≤
      Fintype.card κ * (2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * Fintype.card ι *
        Fintype.card κ * (E * Cb * L * β)) ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (Real.sqrt_le_sqrt hsq).trans_eq ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity), hE]
  ring

/-- **The rows of the print's line sums on a field of order `ℓ⁻¹`, uniform in the volume**: there
are `C`, `ε_*`, `ϱ_*`, `ν_*`, chosen before the volume, such that at every background with
plaquettes within `ε_* ℓ(p)⁻²` of `1`, every field `Z` with `ℓ(l) ‖Z(l)‖ ≤ β` has
`‖(Qb v(Z))_c‖ ≤ C m_c^d β` at every bond `c` of the levels. -/
theorem exists_sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le_of_plaquette {ι A κ : Type*}
    [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
    [FiniteDimensional ℂ A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L] (hL : 3 ≤ L) :
    ∃ C εs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C ∧ 0 < εs ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → νs ≤ N → ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          εs / layerScale L k Ω p.site ^ 2) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (β : ℝ), 0 ≤ β →
      (∀ l, layerScale L k Ω l.site * ‖Z l‖ ≤ β) →
      ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        √(∑ i, ‖(Qb *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          b.ofSelfAdjoint.repr (Z ⟨p.1.1, p.1.2⟩) p.2) (c, i)‖ ^ 2) ≤
          C * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β := by
  classical
  refine (exists_norm_towerBlockSumAverageNormalized_le_pair_of_plaquette (ι := ι) (A := A)
    hL).elim fun Λ h ↦ h.elim fun εs h ↦ h.elim fun ϱs h ↦ h.elim fun νs H ↦ ?_
  obtain ⟨χ, hχ, hχb⟩ := exists_norm_sq_le_sum_repr_sq b
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  have hΛ := H.1
  refine ⟨√(Fintype.card κ : ℝ) * (2 * Fintype.card ι * Fintype.card κ * L *
      (χ * Λ * ∑ a, ‖b a‖) * Cb), εs, max ϱs (4 * Fintype.card ι * L), νs, by positivity, H.2.1,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep W hW Qb hQb Z β hβ hZ c ↦ ?_⟩
  exact sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le b hkK hgeom
    ((le_max_right _ _).trans hϱ) hsep W hχ.le hΛ (fun z ↦ (hχb z).2)
    (H.2.2 N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep W hW) Qb hQb hCb hrepr Z hβ
    hZ c

/-- **The family of (89) at the lift of `H_π`**: with the constants chosen before the volume, at
every background with plaquettes within `ε ℓ(p)⁻²` of `1` and current at most `ε_J ℓ⁻³`, for the
bilinear `Δ_π` form `P` and the lift `H` of `H_π` on every scaled space,
`‖P(H w)(H δ_p u)‖ ≤ C ‖w‖ s_p^{d-4} ‖u‖`, `s_p = L^{K-j(p)}`: the size of the family
`P(H w)(H δ_p ·)` that the transposed clause of the kernel package reads at `r = d - 4`. -/
theorem exists_norm_bilinear_retainedLift_single_le_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ C₉ : ℝ, 0 ≤ C₉ ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ),
        (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
      ∀ (Pd : Type*) [Fintype Pd]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Pd A)
        (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
        ‖P (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ w))
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j c ↦
              (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
          C₉ * ‖w‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖ := by
  obtain ⟨ϱ₀, ε₀, ν₀, hε₀, HP⟩ :=
    exists_dotProduct_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  refine (exists_norm_pullbackGauge_coarse_inv_sub_mulVec_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C h ↦ ?_
  refine h.2.elim fun ε₁ h' ↦ h'.elim fun ϱ₁ h' ↦ h'.elim fun ν₁ HB ↦ ?_
  have hC := h.1
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  refine ⟨C * Cb * Cb, by positivity, min ε₀ ε₁, max ϱ₀ ϱ₁, max ν₀ ν₁, lt_min hε₀ HB.1,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ P hP Pd _ S w p u ↦ ?_⟩
  obtain ⟨S₀, -⟩ : ∃ S₀ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A, True :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, trivial⟩
  have hpair := HP N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W
    (fun q ↦ (hW q).trans (div_le_div_of_nonneg_right (hεs.trans (min_le_left _ _))
      (sq_nonneg _))) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ H₀ hH₀ S₀ (fun _ ↦ 0)
    (fun j c ↦ (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) w
  have hsym := (isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer b τ htr hb a N K K
    Ω W Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ).1
  have hB := HB.2 N K K Ω hΩ.isMultiscaleGeometry le_rfl ((le_max_right _ _).trans hN) ϱ
    ((le_max_right _ _).trans hϱ) hΩ.separated_of_one_le W ε hε0 (hεs.trans (min_le_right _ _))
    hW εJ hεJ0 (hεJs.trans (min_le_right _ _)) hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ _
    (Cb * ‖w‖) (mul_nonneg hCb (norm_nonneg _))
    (sqrt_sum_norm_sq_extend_retainedLevelBond_le hΩ b hCb hrepr w) (retainedLevelBond hΩ p.1 p.2)
  have hlev : ((retainedLevelBond hΩ p.1 p.2).1.1.1 : ℕ) = K - (p.1 : ℕ) := rfl
  rw [hlev] at hB
  have hs : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hz : ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) =
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 4)⁻¹ := by
    rw [zpow_sub₀ hs.ne', zpow_natCast, zpow_ofNat, div_eq_mul_inv]
  rw [toFun_retainedLift_eq S S₀, toFun_retainedLift_eq S S₀, hP, hsym.dotProduct_mulVec_comm,
    hpair.2.2]
  refine le_trans (Matrix.norm_dotProduct_diagonal_mul_submatrix_mul_diagonal_mulVec_le _
    (e := fun s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ retainedLevelBond hΩ s.1 s.2)
    (retainedLevelBond_injective hΩ) (p := p)
    (μ := ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι) (fun q hq ↦ ?_) (by positivity)
    (fun i ↦ ?_)) ?_
  · simp only [Sigma.eta, Pi.single_eq_of_ne hq, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  · simp only [norm_pow, Complex.norm_natCast]
    exact (pow_mul' _ _ _).le
  · refine (mul_le_mul ((le_of_eq ?_).trans (hrepr u)) (mul_le_mul_of_nonneg_left hB
      (by positivity)) (by positivity) (mul_nonneg hCb (norm_nonneg u))).trans_eq ?_
    · simp only [Sigma.eta, Pi.single_eq_same]
    · rw [hz]
      ring

/-- **The family of the transposed term of (88) at the lift of `H_π`**: with the constants chosen
before the volume, at every background with plaquettes within `ε ℓ(p)⁻²` of `1` and current at
most `ε_J ℓ⁻³`, for the bilinear `Δ_π` form `P` and the lift `H` of `H_π` on every scaled space
with link weights at least `ℓ`, `‖P(A′)(H δ_p u)‖ ≤ C ‖A′‖ s_p^{d-4} ‖u‖`: the size of the family
`P(A′)(H δ_p ·)` that the transposed clause of the kernel package reads at `r = d - 4`. -/
theorem exists_norm_bilinear_toFun_retainedLift_single_le_of_plaquette
    {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Fintype κ] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    [FiniteDimensional ℂ A] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
    (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
        if c = c' then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
      (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * proj z) =
        Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) (⁅x, y⁆ * z)) :
    ∃ C₈ : ℝ, 0 ≤ C₈ ∧ ∃ εs ϱs : ℝ, ∃ νs : ℕ, 0 < εs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ εs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      ∀ εJ : ℝ, 0 ≤ εJ → εJ ≤ εs →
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
      Wb = Matrix.diagonal (fun r : LevelBond univ L K Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z
        (selfAdjoint.adjointColour b (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
          (fun x y ↦ congrArg Complex.re (htr x y)) hb)) →
      ∀ D : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))}
        {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L K Ω (fun l ↦ selfAdjoint.adjointColour b
        (Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
          (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)))
        (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)) Q' a →
      ∀ H₀ : Matrix (levelCoordIndex ι κ L N K)
          ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ℂ,
      H₀ = (Matrix.constrainedMinimizer (gaugeComplementHessian L K Ω b τ htr hb W Q' a +
          D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb).submatrix
          (fun c : levelCoordIndex ι κ L N K ↦ ((c.1.site, c.1.dir), c.2))
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        Matrix.diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ)))) →
      ∀ (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ),
        (∀ Z Z', P Z Z' = (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (Z ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
          (gaugeComplementHessian L K Ω b τ htr hb W Q' a *ᵥ
            fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              b.ofSelfAdjoint.repr (Z' ⟨r.1.1, r.1.2⟩) r.2)) →
      ∀ (Pd : Type*) [Fintype Pd]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) Pd A),
        (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
        ∀ (A' : ScaledSup S) (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
        ‖P (ScaledSup.toFun A')
            (ScaledSup.toFun (retainedLift S b (retainedBonds L N K Ω) H₀ fun j c ↦
              (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
          C₈ * ‖A'‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖ := by
  obtain ⟨ϱ₀, ε₀, ν₀, hε₀, HP⟩ :=
    exists_dotProduct_mulVec_repr_toFun_retainedLift_pullbackGauge_eq_of_plaquette b τ htr hb
      (ι := ι) (κ := κ) hL ha
  obtain ⟨ϱ₂, ε₂, ν₂, hε₂, H87⟩ :=
    exists_gaugeComplementHessian_mul_pullbackGauge_constrainedMinimizer_eq_of_plaquette b τ htr
      hb (ι := ι) (κ := κ) hL ha
  refine (exists_norm_pullbackGauge_coarse_inv_sub_mulVec_le_of_plaquette b τ htr hb
    (ι := ι) (κ := κ) hL ha proj hproj).elim fun C h ↦ ?_
  refine h.2.elim fun ε₁ h' ↦ h'.elim fun ϱ₁ h' ↦ h'.elim fun ν₁ HB ↦ ?_
  have hC := h.1
  obtain ⟨CR, εR, ϱR, νR, hCR, hεR, HR⟩ :=
    exists_sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le_of_plaquette (ι := ι) b hL
  obtain ⟨Cb, hCb, hrepr⟩ := Module.Basis.exists_sqrt_sum_norm_sq_repr_le b.ofSelfAdjoint
  refine ⟨C * CR * Cb, by positivity, min (min ε₀ ε₁) (min ε₂ εR),
    max (max ϱ₀ ϱ₁) (max ϱ₂ ϱR), max (max ν₀ ν₁) (max ν₂ νR),
    lt_min (lt_min hε₀ HB.1) (lt_min hε₂ hεR),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW εJ hεJ0 hεJs hJ Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
      H₀ hH₀ P hP Pd _ S hSw A' p u ↦ ?_⟩
  have hεa : ε ≤ ε₀ := hεs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₁ := hεs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε ≤ ε₂ := hεs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεd : ε ≤ εR := hεs.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hWε : ∀ ε', ε ≤ ε' → ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W q : unitary A) : A) - 1‖ ≤
        ε' / layerScale L K Ω q.site ^ 2 := fun ε' h q ↦
    (hW q).trans (div_le_div_of_nonneg_right h (sq_nonneg _))
  obtain ⟨S₀, -⟩ : ∃ S₀ : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A, True :=
    ⟨⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, trivial⟩
  have hpair := HP N K Mc (((le_max_left _ _).trans (le_max_left _ _)).trans hN) ϱ Ω hΩ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hϱ) W (hWε ε₀ hεa) Qb hQb Wb hWb Q' hQ'
    D hD Rℓ hRℓ H₀ hH₀ S₀ (ScaledSup.toFun A')
    (fun j c ↦ (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩)
    (fun _ _ ↦ 0)
  have e := H87 N K (((le_max_left _ _).trans (le_max_right _ _)).trans hN) K Ω le_rfl
    hΩ.isMultiscaleGeometry ϱ (((le_max_left _ _).trans (le_max_right _ _)).trans hϱ)
    hΩ.separated_of_one_le W (hWε ε₂ hεc) Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
  have hr := isSymm_and_map_starRingEnd_pullbackGauge_constrainedMinimizer b τ htr hb a N K K
    Ω W Qb hQb Wb hWb Q' hQ' D hD Rℓ hRℓ
  have hX := e.2 ▸ Matrix.IsSymm.conjTranspose_mul_mul_of_map_starRingEnd hr.1 hr.2.2
  have hZ : ∀ l, layerScale L K Ω l.site * ‖ScaledSup.toFun A' l‖ ≤ ‖A'‖ := fun l ↦
    (mul_le_mul_of_nonneg_right (hSw l) (norm_nonneg _)).trans (ScaledSup.weight_mul_norm_le A' l)
  have hQv := HR N K K Ω hΩ.isMultiscaleGeometry le_rfl
    (((le_max_right _ _).trans (le_max_right _ _)).trans hN) ϱ
    (((le_max_right _ _).trans (le_max_right _ _)).trans hϱ) hΩ.separated_of_one_le W
    (hWε εR hεd) Qb hQb (ScaledSup.toFun A') ‖A'‖ (norm_nonneg _) hZ
  have hB := HB.2 N K K Ω hΩ.isMultiscaleGeometry le_rfl
    (((le_max_right _ _).trans (le_max_left _ _)).trans hN) ϱ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hϱ) hΩ.separated_of_one_le W ε hε0 hεb
    hW εJ hεJ0 (hεJs.trans ((min_le_left _ _).trans (min_le_right _ _))) hJ Qb hQb Wb hWb Q' hQ'
    D hD Rℓ hRℓ _ (CR * ‖A'‖) (mul_nonneg hCR (norm_nonneg _))
    (fun c ↦ (hQv c).trans_eq (by ring)) (retainedLevelBond hΩ p.1 p.2)
  have hlev : ((retainedLevelBond hΩ p.1 p.2).1.1.1 : ℕ) = K - (p.1 : ℕ) := rfl
  rw [hlev] at hB
  have hs : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hz : ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) =
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 4)⁻¹ := by
    rw [zpow_sub₀ hs.ne', zpow_natCast, zpow_ofNat, div_eq_mul_inv]
  have h2 : √(∑ i, ‖(L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ))) *
      b.ofSelfAdjoint.repr u i‖ ^ 2) ≤
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (Cb * ‖u‖) := by
    simp only [norm_mul, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), norm_pow,
      Complex.norm_natCast, pow_mul']
    exact mul_le_mul_of_nonneg_left (hrepr u) (by positivity)
  have hinj : Function.Injective fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
      (retainedLevelBond hΩ q.1.1 q.1.2, q.2) := fun q q' hq ↦ by
    have h1 := congrArg Prod.fst hq
    have h2 := congrArg Prod.snd hq
    exact Prod.ext (retainedLevelBond_injective hΩ h1) h2
  rw [toFun_retainedLift_eq S S₀, hP, hpair.1,
    Matrix.submatrix_mul_diagonal_mulVec_eq_mulVec_extend _ hinj, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hX.eq]
  refine le_trans (Matrix.norm_dotProduct_extend_le _
    (e := fun s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ retainedLevelBond hΩ s.1 s.2)
    (retainedLevelBond_injective hΩ) (p := p) fun q hq ↦ ?_) ?_
  · simp only [Sigma.eta, Pi.single_eq_of_ne hq, map_zero, Finsupp.coe_zero, Pi.zero_apply,
      mul_zero]
  · refine (mul_le_mul hB ((le_of_eq ?_).trans h2) (Real.sqrt_nonneg _)
      (by positivity)).trans_eq ?_
    · simp only [Sigma.eta, Pi.single_eq_same]
    · rw [hz]
      ring

/-- info:
'Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne

/-- info:
'Matrix.diagonal_mul_submatrix_mul_diagonal_mulVec_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.diagonal_mul_submatrix_mul_diagonal_mulVec_apply

/-- info:
'Matrix.norm_dotProduct_diagonal_mul_submatrix_mul_diagonal_mulVec_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_dotProduct_diagonal_mul_submatrix_mul_diagonal_mulVec_le

/-- info:
'Matrix.norm_dotProduct_extend_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_dotProduct_extend_le

/-- info:
'Matrix.IsSymm.conjTranspose_mul_mul_of_map_starRingEnd'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.IsSymm.conjTranspose_mul_mul_of_map_starRingEnd

/-- info:
'LatticeGauge.toFun_retainedLift_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toFun_retainedLift_eq

/-- info:
'LatticeGauge.sqrt_sum_norm_sq_extend_retainedLevelBond_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sqrt_sum_norm_sq_extend_retainedLevelBond_le

/-- info:
'LatticeGauge.sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le

/-- info:
'LatticeGauge.exists_sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sqrt_sum_norm_sq_towerLevelLineSumMatrix_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.exists_norm_bilinear_retainedLift_single_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_retainedLift_single_le_of_plaquette

/-- info:
'LatticeGauge.exists_norm_bilinear_toFun_retainedLift_single_le_of_plaquette'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_bilinear_toFun_retainedLift_single_le_of_plaquette

end LatticeGauge
