/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.Cluster
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Block means with gauge phases

The averaging penalties of FBM1 §§1, 3.1 use the means of the chamber fields over the unit blocks
and the `L`-blocks of photon sites, together with the cluster mean, with the gauge phases at
nonzero connection: `Π₁ = J Q_kᵀ(-A) Q_k(A) J*`, `Π_L = J Q_kᵀ(-A) Qᵀ(-A) Q(A) Q_k(A) J*`. Both
are of the form

  `(Π f)(v, α) = φ(v)⁻¹ |E|⁻¹ ∑_{v' ∈ E} φ(v') f(v', α)`,  `E = β⁻¹(β v)`,

for a partition `β : V → B` of the sites `V` (for chamber fields, the chamber sites over the
blocks of photon sites, which includes the cluster mean) and phases `φ : V → U(1)` (`blockMean`):
`φ(z, c)` for `Π₁`, `U(z', z) φ(z, c)` for `Π_L`. The means act spin by spin.

## Main results

* `blockMean_eq_mul`: `Π = Φᴴ Π⁰ Φ`, `Φ` the diagonal of the phases, `Π⁰` the mean without
  phases.
* `isHermitian_blockMean`, `blockMean_mul_self`: `Π` is an orthogonal projection.
* `blockMean_comp_mul_blockMean`: for a coarser partition `π ∘ β` and phases `(ψ ∘ β) φ` that
  differ from `φ` by a phase constant on the fine blocks, `Π_L Π₁ = Π_L`.
* `kronecker_one_mul_blockMean`: the means commute with every spin matrix `1 ⊗ Γ`, in particular
  with `γ₅`.
* `blockMean_one_mulVec`: without phases, `(Π⁰ f)(v, α) = |E|⁻¹ ∑_{v' ∈ E} f(v', α)`.
* `blockAverage` (`Q`), `blockLift` (`Q♯`): `Q Q♯ = 1` (`blockAverage_mul_blockLift`),
  `Q♯ Q = Π` (`blockLift_mul_blockAverage`), `Qᴴ = N⁻¹ Q♯` for blocks of `N` sites
  (`conjTranspose_blockAverage`); along nested partitions the averages and their reverses
  compose with the product of the phases (`blockAverage_mul_blockAverage`,
  `blockLift_mul_blockLift`), FBM1's phase cocycle `φ_A(z, c)`; with reversed phases,
  `Q(φ⁻¹)ᵀ = N⁻¹ Q♯(φ)` and `N Q(φ⁻¹)ᵀ Q(φ) = Π` (`transpose_blockAverage_inv`,
  `smul_transpose_blockAverage_inv_mul_blockAverage`), FBM1's `𝒜♯ = 𝒜(-A)ᵀ` in
  `K_k = 𝒟_k + b_L 𝒜♯ 𝒜` (`ExteriorAlgebra.blockIntegration_eq`).

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (`Π₁`, `Π_L`) and §3.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace AffineSignedPerm

variable {V B B' s : Type*} [Fintype V] [DecidableEq B] [DecidableEq B']

/-- **The block mean with phases** of a partition `β : V → B` of the sites, spin by spin:
`(Π f)(v, α) = φ(v)⁻¹ |E|⁻¹ ∑_{v' ∈ E} φ(v') f(v', α)`, `E = β⁻¹(β v)`. -/
def blockMean [DecidableEq s] (β : V → B) (φ : V → Circle) : Matrix (V × s) (V × s) ℂ :=
  of fun a b ↦ if β a.1 = β b.1 ∧ a.2 = b.2 then
    (starRingEnd ℂ (φ a.1) * φ b.1) * ((#{v | β v = β a.1} : ℕ) : ℂ)⁻¹ else 0

variable (β : V → B) (φ : V → Circle)

theorem card_filter_pos (v : V) : 0 < #{v' | β v' = β v} :=
  Finset.card_pos.2 ⟨v, by simp⟩

theorem filter_fst_eq_map (e : B) (α : s) [DecidableEq s] [Fintype s] :
    ({c : V × s | β c.1 = e ∧ c.2 = α} : Finset (V × s)) =
      ({v | β v = e} : Finset V).map ⟨fun v ↦ (v, α), fun _ _ h ↦ (Prod.ext_iff.1 h).1⟩ := by
  ext c
  simp only [mem_filter, mem_univ, true_and, mem_map]
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨c.1, h, Prod.ext rfl h'.symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨hv, rfl⟩

theorem card_filter_fst (e : B) (α : s) [DecidableEq s] [Fintype s] :
    #{c : V × s | β c.1 = e ∧ c.2 = α} = #{v | β v = e} := by
  rw [filter_fst_eq_map, card_map]

variable [DecidableEq s]

theorem blockMean_apply (a b : V × s) :
    blockMean (s := s) β φ a b = if β a.1 = β b.1 ∧ a.2 = b.2 then
      (starRingEnd ℂ (φ a.1) * φ b.1) * ((#{v | β v = β a.1} : ℕ) : ℂ)⁻¹ else 0 :=
  rfl

@[simp]
theorem blockMean_one_apply (a b : V × s) :
    blockMean (s := s) β 1 a b =
      if β a.1 = β b.1 ∧ a.2 = b.2 then ((#{v | β v = β a.1} : ℕ) : ℂ)⁻¹ else 0 := by
  simp [blockMean_apply]

theorem isHermitian_blockMean_one : (blockMean (s := s) β 1).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, blockMean_one_apply]
  by_cases h : β a.1 = β b.1 ∧ a.2 = b.2
  · rw [ite_eq_left ⟨h.1.symm, h.2.symm⟩, ite_eq_left h, h.1, star_inv₀, star_natCast]
  · rw [ite_eq_right fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩, ite_eq_right h, star_zero]

variable [Fintype s] [DecidableEq V]

/-- **The mean is the mean without phases conjugated by the phases**: `Π = Φᴴ Π⁰ Φ`. -/
theorem blockMean_eq_mul :
    blockMean (s := s) β φ = (diagonal fun a : V × s ↦ (φ a.1 : ℂ))ᴴ * blockMean β 1 *
      diagonal fun a : V × s ↦ (φ a.1 : ℂ) := by
  ext a b
  rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, blockMean_apply, blockMean_one_apply]
  split_ifs <;> simp [mul_comm, mul_left_comm]

omit [DecidableEq V] in
/-- `(Π⁰ Y)(a, b) = |E|⁻¹ ∑_{c : β c = β a, c spin = a spin} Y(c, b)`. -/
theorem blockMean_one_mul_apply (Y : Matrix (V × s) (V × s) ℂ) (a b : V × s) :
    (blockMean (s := s) β 1 * Y) a b =
      ((#{v | β v = β a.1} : ℕ) : ℂ)⁻¹ *
        ∑ c ∈ {c : V × s | β c.1 = β a.1 ∧ c.2 = a.2}, Y c b := by
  simp only [mul_apply, blockMean_one_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr (by ext c; simp [eq_comm]) fun c _ ↦ rfl

omit [DecidableEq V] in
/-- **The mean without phases is idempotent.** -/
theorem blockMean_one_mul_self : blockMean (s := s) β 1 * blockMean β 1 = blockMean β 1 := by
  ext a b
  rw [blockMean_one_mul_apply]
  have h : ∀ c ∈ ({c : V × s | β c.1 = β a.1 ∧ c.2 = a.2} : Finset (V × s)),
      blockMean (s := s) β 1 c b = blockMean β 1 a b := fun c hc ↦ by
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [blockMean_one_apply, hc.1, hc.2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_filter_fst, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (card_filter_pos β a.1).ne'), one_mul]

/-- The diagonal of the phases is unitary. -/
theorem diagonal_mul_conjTranspose_diagonal :
    (diagonal fun a : V × s ↦ (φ a.1 : ℂ)) * (diagonal fun a : V × s ↦ (φ a.1 : ℂ))ᴴ = 1 := by
  rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

omit [Fintype s] [DecidableEq V] in
/-- **The block mean is Hermitian.** -/
theorem isHermitian_blockMean : (blockMean (s := s) β φ).IsHermitian := by
  ext a b
  simp only [conjTranspose_apply, blockMean_apply]
  by_cases h : β a.1 = β b.1 ∧ a.2 = b.2
  · rw [ite_eq_left ⟨h.1.symm, h.2.symm⟩, ite_eq_left h, h.1, star_mul', star_mul',
      star_inv₀, star_natCast]
    simp only [Complex.star_def, Complex.conj_conj]
    ring
  · rw [ite_eq_right fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩, ite_eq_right h, star_zero]

omit [DecidableEq V] in
/-- **The block mean is idempotent.** -/
theorem blockMean_mul_self : blockMean (s := s) β φ * blockMean β φ = blockMean β φ := by
  classical
  rw [blockMean_eq_mul]
  set Φ := diagonal fun a : V × s ↦ (φ a.1 : ℂ)
  calc Φᴴ * blockMean β 1 * Φ * (Φᴴ * blockMean β 1 * Φ) =
        Φᴴ * blockMean β 1 * (Φ * Φᴴ) * blockMean β 1 * Φ := by simp only [Matrix.mul_assoc]
    _ = Φᴴ * blockMean β 1 * Φ := by
        rw [diagonal_mul_conjTranspose_diagonal, Matrix.mul_one, Matrix.mul_assoc (Φᴴ),
          blockMean_one_mul_self]

omit [DecidableEq V] in
/-- The fine mean without phases fixes the coarse one: `Π⁰₁ Π⁰_L = Π⁰_L`. -/
theorem blockMean_one_mul_blockMean_one_comp (π : B → B') :
    blockMean (s := s) β 1 * blockMean (π ∘ β) 1 = blockMean (π ∘ β) 1 := by
  ext a b
  rw [blockMean_one_mul_apply]
  have h : ∀ c ∈ ({c : V × s | β c.1 = β a.1 ∧ c.2 = a.2} : Finset (V × s)),
      blockMean (s := s) (π ∘ β) 1 c b = blockMean (π ∘ β) 1 a b := fun c hc ↦ by
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [blockMean_one_apply, Function.comp_apply, hc.1, hc.2]
  rw [Finset.sum_congr rfl h, Finset.sum_const, card_filter_fst, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (card_filter_pos β a.1).ne'), one_mul]

omit [DecidableEq V] in
/-- The coarse mean without phases absorbs the fine one: `Π⁰_L Π⁰₁ = Π⁰_L`. -/
theorem blockMean_one_comp_mul_blockMean_one (π : B → B') :
    blockMean (s := s) (π ∘ β) 1 * blockMean β 1 = blockMean (π ∘ β) 1 := by
  have h := congrArg conjTranspose (blockMean_one_mul_blockMean_one_comp (s := s) β π)
  rwa [conjTranspose_mul, (isHermitian_blockMean_one (s := s) β).eq,
    (isHermitian_blockMean_one (s := s) (π ∘ β)).eq] at h

omit [DecidableEq V] in
/-- **The coarse mean absorbs the fine one** (FBM1: `Π_L Π₁ = Π_L`): for the coarser partition
`π ∘ β` with phases `(ψ ∘ β) φ`, a phase constant on the fine blocks times the fine phases. -/
theorem blockMean_comp_mul_blockMean (π : B → B') (ψ : B → Circle) :
    blockMean (s := s) (π ∘ β) (fun v ↦ ψ (β v) * φ v) * blockMean β φ =
      blockMean (π ∘ β) (fun v ↦ ψ (β v) * φ v) := by
  classical
  rw [blockMean_eq_mul (π ∘ β), blockMean_eq_mul β φ]
  set Φ := diagonal fun a : V × s ↦ (φ a.1 : ℂ)
  set Ψ := diagonal fun a : V × s ↦ (ψ (β a.1) : ℂ)
  have hΦL : (diagonal fun a : V × s ↦ ((ψ (β a.1) * φ a.1 : Circle) : ℂ)) = Ψ * Φ := by
    rw [diagonal_mul_diagonal]
    simp only [Circle.coe_mul]
  have hΨ : Ψ * blockMean (s := s) β 1 = blockMean β 1 * Ψ := by
    ext a b
    rw [diagonal_mul, mul_diagonal, blockMean_apply]
    split_ifs with h
    · rw [h.1]
      ring
    · simp
  rw [hΦL]
  calc (Ψ * Φ)ᴴ * blockMean (π ∘ β) 1 * (Ψ * Φ) * (Φᴴ * blockMean β 1 * Φ) =
        (Ψ * Φ)ᴴ * blockMean (π ∘ β) 1 * Ψ * (Φ * Φᴴ) * blockMean β 1 * Φ := by
        simp only [Matrix.mul_assoc]
    _ = (Ψ * Φ)ᴴ * blockMean (π ∘ β) 1 * (blockMean β 1 * Ψ) * Φ := by
        rw [diagonal_mul_conjTranspose_diagonal, Matrix.mul_one, ← hΨ]
        simp only [Matrix.mul_assoc]
    _ = (Ψ * Φ)ᴴ * blockMean (π ∘ β) 1 * (Ψ * Φ) := by
        rw [← Matrix.mul_assoc _ (blockMean β 1), Matrix.mul_assoc _ (blockMean (π ∘ β) 1),
          blockMean_one_comp_mul_blockMean_one]
        simp only [Matrix.mul_assoc]

omit [Fintype s] [DecidableEq V] in
/-- The block mean acts on the sites only: `Π = Π_V ⊗ 1`. -/
theorem blockMean_eq_kronecker :
    blockMean (s := s) β φ = (of fun v v' : V ↦ if β v = β v' then
      (starRingEnd ℂ (φ v) * φ v') * ((#{x | β x = β v} : ℕ) : ℂ)⁻¹ else 0) ⊗ₖ 1 := by
  ext a b
  rw [blockMean_apply, kroneckerMap_apply, of_apply, one_apply]
  by_cases h1 : β a.1 = β b.1 <;> by_cases h2 : a.2 = b.2 <;> simp [h1, h2]

/-- **The block means commute with the spin matrices** `1 ⊗ Γ`. -/
theorem kronecker_one_mul_blockMean (Γ : Matrix s s ℂ) :
    ((1 : Matrix V V ℂ) ⊗ₖ Γ) * blockMean β φ = blockMean β φ * ((1 : Matrix V V ℂ) ⊗ₖ Γ) := by
  rw [blockMean_eq_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]

omit [DecidableEq V] in
/-- Without phases the block mean averages over the block: `(Π⁰ f)(v, α) = |E|⁻¹ ∑_{v' ∈ E}
f(v', α)`. -/
theorem blockMean_one_mulVec (f : V × s → ℂ) (a : V × s) :
    (blockMean (s := s) β 1 *ᵥ f) a =
      ((#{v | β v = β a.1} : ℕ) : ℂ)⁻¹ * ∑ v ∈ {v | β v = β a.1}, f (v, a.2) := by
  simp only [mulVec, dotProduct, blockMean_one_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  rw [Finset.filter_congr (p := fun c : V × s ↦ β a.1 = β c.1 ∧ a.2 = c.2)
    (q := fun c : V × s ↦ β c.1 = β a.1 ∧ c.2 = a.2)
    fun c _ ↦ ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩,
    filter_fst_eq_map, sum_map]
  rfl

/-! ### The block average `Q` and its reverse `Q♯` -/

/-- **The block average with phases** `Q` (FBM1 `Q_k(A) J*`, `Q(A)`): from the sites to the
blocks, `(Q f)(e, α) = |E_e|⁻¹ ∑_{v ∈ E_e} φ(v) f(v, α)`. -/
def blockAverage (β : V → B) (φ : V → Circle) : Matrix (B × s) (V × s) ℂ :=
  of fun a b ↦ if β b.1 = a.1 ∧ b.2 = a.2 then
    (φ b.1 : ℂ) * ((#{v | β v = a.1} : ℕ) : ℂ)⁻¹ else 0

/-- **The reverse of the block average** `Q♯` (FBM1 `J Q_kᵀ(-A)`, `Qᵀ(-A)`): from the blocks to
the sites, `(Q♯ g)(v, α) = φ(v)⁻¹ g(β v, α)`. -/
def blockLift (β : V → B) (φ : V → Circle) : Matrix (V × s) (B × s) ℂ :=
  of fun a b ↦ if β a.1 = b.1 ∧ a.2 = b.2 then starRingEnd ℂ (φ a.1) else 0

omit [Fintype s] [DecidableEq V] in
theorem blockAverage_apply (a : B × s) (b : V × s) :
    blockAverage (s := s) β φ a b = if β b.1 = a.1 ∧ b.2 = a.2 then
      (φ b.1 : ℂ) * ((#{v | β v = a.1} : ℕ) : ℂ)⁻¹ else 0 :=
  rfl

omit [Fintype V] [Fintype s] [DecidableEq V] in
theorem blockLift_apply (a : V × s) (b : B × s) :
    blockLift (s := s) β φ a b = if β a.1 = b.1 ∧ a.2 = b.2 then starRingEnd ℂ (φ a.1) else 0 :=
  rfl

omit [DecidableEq V] in
/-- **`Q Q♯ = 1`** (FBM1 (block-algebra)) on the blocks met by the partition. -/
theorem blockAverage_mul_blockLift (hβ : Function.Surjective β) :
    blockAverage (s := s) β φ * blockLift (s := s) β φ = 1 := by
  ext a b
  rw [mul_apply, one_apply]
  have hterm : ∀ c : V × s, blockAverage (s := s) β φ a c * blockLift β φ c b =
      if β c.1 = a.1 ∧ c.2 = a.2 then
        (if a = b then ((#{v | β v = a.1} : ℕ) : ℂ)⁻¹ else 0) else 0 := fun c ↦ by
    rw [blockAverage_apply, blockLift_apply]
    by_cases hc : β c.1 = a.1 ∧ c.2 = a.2
    · rw [ite_eq_left hc, ite_eq_left hc]
      by_cases hab : a = b
      · subst hab
        rw [ite_eq_left ⟨hc.1, hc.2⟩, ite_eq_left rfl, mul_right_comm, Complex.mul_conj,
          Circle.normSq_coe, Complex.ofReal_one, one_mul]
      · rw [ite_eq_right hab, ite_eq_right fun h ↦ hab (Prod.ext (hc.1.symm.trans h.1)
          (hc.2.symm.trans h.2)), mul_zero]
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_filter, Finset.sum_const,
    card_filter_fst]
  obtain ⟨v, hv⟩ := hβ a.1
  split_ifs with hab
  · rw [nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by
      rw [← hv]; exact (card_filter_pos β v).ne'))]
  · rw [smul_zero]

omit [DecidableEq V] in
/-- **`Q♯ Q = Π`** (FBM1 (block-algebra)): the reverse of the average after the average is the
block mean. -/
theorem blockLift_mul_blockAverage [Fintype B] :
    blockLift (s := s) β φ * blockAverage (s := s) β φ = blockMean β φ := by
  ext a b
  rw [mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (β a.1)]
  · rw [Finset.sum_eq_single a.2]
    · rw [blockLift_apply, blockAverage_apply, blockMean_apply, ite_eq_left ⟨rfl, rfl⟩]
      by_cases h : β a.1 = β b.1 ∧ a.2 = b.2
      · rw [ite_eq_left ⟨h.1.symm, h.2.symm⟩, ite_eq_left h]
        ring
      · rw [ite_eq_right fun h' ↦ h ⟨h'.1.symm, h'.2.symm⟩, ite_eq_right h, mul_zero]
    · intro α _ hα
      rw [blockLift_apply, ite_eq_right fun h ↦ hα h.2.symm, zero_mul]
    · simp
  · intro e _ he
    exact Finset.sum_eq_zero fun α _ ↦ by
      rw [blockLift_apply, ite_eq_right fun h ↦ he h.1.symm, zero_mul]
  · simp

omit [DecidableEq V] [Fintype s] in
/-- **The reverse is the adjoint of the average up to the block size** (FBM1: `Q♯` is the
adjoint of `Q` for the pairings of measures `η³` and `1`): if every block has `N` sites,
`Qᴴ = N⁻¹ Q♯`. -/
theorem conjTranspose_blockAverage {N : ℕ} (hN : ∀ e, #{v | β v = e} = N) :
    (blockAverage (s := s) β φ)ᴴ = ((N : ℂ)⁻¹) • blockLift (s := s) β φ := by
  ext a b
  rw [conjTranspose_apply, blockAverage_apply, Matrix.smul_apply, blockLift_apply, smul_eq_mul,
    hN]
  by_cases h : β a.1 = b.1 ∧ a.2 = b.2
  · rw [ite_eq_left h, ite_eq_left h, star_mul', star_inv₀, star_natCast, Complex.star_def,
      mul_comm]
  · rw [ite_eq_right h, ite_eq_right h, star_zero, mul_zero]

omit [DecidableEq V] [Fintype s] in
/-- **The transpose of the average with reversed phases is the reverse up to the block size**
(FBM1 `𝒜♯ = 𝒜(-A)ᵀ`): if every block has `N` sites, `Q(φ⁻¹)ᵀ = N⁻¹ Q♯(φ)`. -/
theorem transpose_blockAverage_inv {N : ℕ} (hN : ∀ e, #{v | β v = e} = N) :
    (blockAverage (s := s) β fun v ↦ (φ v)⁻¹)ᵀ = ((N : ℂ)⁻¹) • blockLift (s := s) β φ := by
  ext a b
  rw [transpose_apply, blockAverage_apply, Matrix.smul_apply, blockLift_apply, smul_eq_mul, hN]
  by_cases h : β a.1 = b.1 ∧ a.2 = b.2
  · rw [ite_eq_left h, ite_eq_left h, Circle.coe_inv_eq_conj, mul_comm]
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

omit [DecidableEq V] in
/-- **FBM1's `K_k = 𝒟 + b_L 𝒜♯ 𝒜`**: with `𝒜 = Q(φ)`, `𝒜' = Q(φ⁻¹)` and blocks of `N` sites,
`N 𝒜'ᵀ 𝒜 = Π`. -/
theorem smul_transpose_blockAverage_inv_mul_blockAverage [Fintype B] {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{v | β v = e} = N) :
    (N : ℂ) • ((blockAverage (s := s) β fun v ↦ (φ v)⁻¹)ᵀ * blockAverage β φ) = blockMean β φ := by
  rw [transpose_blockAverage_inv β φ hN, Matrix.smul_mul, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN0), one_smul, blockLift_mul_blockAverage]

omit [Fintype V] [DecidableEq V] in
/-- **The reverses compose along nested partitions** (the phase cocycle of FBM1 §1):
`Q♯_β Q♯_π = Q♯_{π ∘ β}` with the phases `(ψ ∘ β) φ`. -/
theorem blockLift_mul_blockLift [Fintype B] (π : B → B') (ψ : B → Circle) :
    blockLift (s := s) β φ * blockLift π ψ =
      blockLift (π ∘ β) (fun v ↦ ψ (β v) * φ v) := by
  ext a b
  rw [mul_apply, Finset.sum_eq_single (β a.1, a.2)]
  · rw [blockLift_apply, blockLift_apply, blockLift_apply, ite_eq_left ⟨rfl, rfl⟩]
    simp only [Function.comp_apply, Circle.coe_mul, map_mul]
    split_ifs <;> ring
  · intro c _ hc
    rw [blockLift_apply, ite_eq_right fun h ↦ hc (Prod.ext h.1.symm h.2.symm), zero_mul]
  · simp

omit [DecidableEq V] in
/-- **The averages compose along nested partitions** (the phase cocycle of FBM1 §1): if every
fine block has `N` sites, `Q_π Q_β = Q_{π ∘ β}` with the phases `(ψ ∘ β) φ`. -/
theorem blockAverage_mul_blockAverage [Fintype B] {N : ℕ} (hN : ∀ e, #{v | β v = e} = N)
    (π : B → B') (ψ : B → Circle) :
    blockAverage (s := s) π ψ * blockAverage β φ =
      blockAverage (π ∘ β) (fun v ↦ ψ (β v) * φ v) := by
  have hcard : ∀ e', #{v | π (β v) = e'} = #{e | π e = e'} * N := fun e' ↦ by
    rw [Finset.card_eq_sum_card_fiberwise (f := β) (t := ({e | π e = e'} : Finset B))
      (fun v hv ↦ by simpa using hv)]
    rw [Finset.sum_congr rfl (g := fun _ ↦ N) fun e he ↦ ?_, sum_const, smul_eq_mul]
    simp only [mem_filter, mem_univ, true_and] at he
    rw [← hN e]
    congr 1
    ext v
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.2, fun hv ↦ ⟨by rw [hv, he], hv⟩⟩
  ext a b
  rw [mul_apply, Finset.sum_eq_single (β b.1, b.2)]
  · rw [blockAverage_apply (β := β) φ (β b.1, b.2) b, ite_eq_left ⟨rfl, rfl⟩,
      blockAverage_apply, blockAverage_apply]
    simp only [Function.comp_apply]
    rw [hcard, hN]
    split_ifs
    · push_cast
      rw [mul_inv]
      ring
    · rw [zero_mul]
  · intro c _ hc
    rw [blockAverage_apply (β := β), ite_eq_right fun h ↦ hc (Prod.ext h.1.symm h.2.symm),
      mul_zero]
  · simp

end AffineSignedPerm
