/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedDecay
public import GibbsMeasure.Model.ChamberDirac.InteriorEstimate
public import GibbsMeasure.Mathlib.Analysis.Matrix.OrthogonalProjections

/-!
# The blocked chamber operator at zero field: the decaying sup bound

FBM1 Proposition 3.1 (`prop:zero-blocked-inverse`), (zero-blocked-holder), the sup part.

## Main results

* `abs_sub_le_mul_sum_abs_of_step`: a function changing by at most `δ` along the unit steps
  changes by at most `δ ‖v‖₁` along `v`.
* `apply_eq_intCast_of_single`: the projection `ℤ^d → (ℤ/N)^d` sending the unit vectors to the
  unit vectors is the coordinatewise reduction.
* `card_photonCube`, `le_of_injective_photonCubeSite`, `exists_eq_add_of_mem_photonCube`: the
  size, the embedding condition and the diameter of an embedded cube.
* `finsum_chamberDirac_mul_comp`: the chamber Dirac matrix of the covering lattice applied to
  the lift of a field of the torus is the lift of the torus chamber Dirac matrix applied to it.
* `norm_penaltyPiece_mulVec_apply_le`: the penalty pieces are bounded pointwise by the block
  `L²` norm, with the factor `N₁^{-1/2}` of the unit block.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1, proof of Proposition 3.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Weights changing slowly along the unit steps -/

/-- **A function changing by at most `δ` along the unit steps** `p eμ` changes by at most
`δ ∑_μ |v_μ|` along `p v`. -/
theorem abs_sub_le_mul_sum_abs_of_step {G : Type*} [AddCommGroup G] {d : ℕ}
    (p : (Fin d → ℤ) →+ G) {ψ : G → ℝ} {δ : ℝ}
    (h : ∀ x μ, |ψ (x + p (Pi.single μ 1)) - ψ x| ≤ δ) (x : G) (v : Fin d → ℤ) :
    |ψ (x + p v) - ψ x| ≤ δ * ∑ μ, |(v μ : ℝ)| := by
  have h1 : ∀ x μ (k : ℕ), |ψ (x + p ((k : ℤ) • Pi.single μ 1)) - ψ x| ≤ δ * k := by
    intro x μ k
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      have e : x + p (((k + 1 : ℕ) : ℤ) • Pi.single μ 1) =
          (x + p ((k : ℤ) • Pi.single μ 1)) + p (Pi.single μ 1) := by
        rw [Nat.cast_succ, add_smul, one_smul, map_add, add_assoc]
      rw [e]
      calc _ ≤ |ψ ((x + p ((k : ℤ) • Pi.single μ 1)) + p (Pi.single μ 1)) -
              ψ (x + p ((k : ℤ) • Pi.single μ 1))| +
            |ψ (x + p ((k : ℤ) • Pi.single μ 1)) - ψ x| := abs_sub_le _ _ _
        _ ≤ δ + δ * k := add_le_add (h _ μ) (ih x)
        _ = δ * ((k + 1 : ℕ) : ℝ) := by push_cast; ring
  have h2 : ∀ x μ (k : ℤ), |ψ (x + p (k • Pi.single μ 1)) - ψ x| ≤ δ * |(k : ℝ)| := by
    intro x μ k
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
    · simpa using h1 x μ m
    · have := h1 (x + p (-(m : ℤ) • Pi.single μ 1)) μ m
      have e : x + p (-(m : ℤ) • Pi.single μ 1) + p ((m : ℤ) • Pi.single μ 1) = x := by
        rw [add_assoc, ← map_add, neg_smul, neg_add_cancel, map_zero, add_zero]
      rw [e, abs_sub_comm] at this
      simpa using this
  have h3 : ∀ (S : Finset (Fin d)) x, |ψ (x + p (∑ μ ∈ S, v μ • Pi.single μ 1)) - ψ x| ≤
      δ * ∑ μ ∈ S, |(v μ : ℝ)| := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro x; simp
    | @insert a S ha ih =>
      intro x
      rw [sum_insert ha, sum_insert ha, map_add, ← add_assoc, mul_add]
      calc _ ≤ |ψ (x + p (v a • Pi.single a 1) + p (∑ μ ∈ S, v μ • Pi.single μ 1)) -
              ψ (x + p (v a • Pi.single a 1))| + |ψ (x + p (v a • Pi.single a 1)) - ψ x| :=
            abs_sub_le _ _ _
        _ ≤ δ * ∑ μ ∈ S, |(v μ : ℝ)| + δ * |(v a : ℝ)| := add_le_add (ih _) (h2 x a (v a))
        _ = δ * |(v a : ℝ)| + δ * ∑ μ ∈ S, |(v μ : ℝ)| := add_comm _ _
  have hv : v = ∑ μ, v μ • Pi.single μ 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  exact h3 univ x

/-- **The coordinatewise reduction**: an additive map `ℤ^d → (ℤ/N)^d` sending the unit vectors
to the unit vectors reduces each coordinate. -/
theorem apply_eq_intCast_of_single {d N : ℕ} {p : (Fin d → ℤ) →+ (Fin d → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (v : Fin d → ℤ) :
    p v = fun i ↦ ((v i : ℤ) : ZMod N) := by
  have hv : v = ∑ μ, v μ • Pi.single μ 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_zsmul, hp]
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-! ### Embedded cubes -/

section Cube

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- An embedded cube of side `ℓ` has `ℓ^(n+1)` sites. -/
theorem card_photonCube [DecidableEq X] {k₀ : X} {ℓ : ℕ}
    (h : Injective (photonCubeSite p k₀ ℓ)) : #(photonCube p k₀ ℓ) = ℓ ^ (n + 1) := by
  rw [photonCube, card_image_of_injective _ h, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]

/-- Two sites of a cube of side `ℓ` differ by `p v` with `‖v‖₁ ≤ (n + 1) ℓ`. -/
theorem exists_eq_add_of_mem_photonCube [DecidableEq X] {k₀ x x' : X} {ℓ : ℕ}
    (hx : x ∈ photonCube p k₀ ℓ) (hx' : x' ∈ photonCube p k₀ ℓ) :
    ∃ v : Fin (n + 1) → ℤ, x' = x + p v ∧ ∑ μ, |(v μ : ℝ)| ≤ (n + 1) * ℓ := by
  obtain ⟨i, -, rfl⟩ := mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := mem_image.1 hx'
  refine ⟨(fun μ ↦ (j μ : ℤ)) - fun μ ↦ (i μ : ℤ), ?_, ?_⟩
  · simp only [photonCubeSite]
    rw [add_assoc, ← map_add, add_sub_cancel]
  · calc ∑ μ, |((((fun μ ↦ (j μ : ℤ)) - fun μ ↦ (i μ : ℤ)) μ : ℤ) : ℝ)|
        ≤ ∑ _μ : Fin (n + 1), (ℓ : ℝ) := by
          refine sum_le_sum fun μ _ ↦ ?_
          have hi := (i μ).2
          have hj := (j μ).2
          have : |((j μ : ℤ) - (i μ : ℤ))| ≤ ℓ := by
            rw [abs_le]
            constructor <;> omega
          simp only [Pi.sub_apply]
          exact_mod_cast this
      _ = (n + 1) * ℓ := by simp

/-- **An embedded cube fits in the torus**: if the cube of side `ℓ` embeds in `(ℤ/N)^(n+1)`,
then `ℓ ≤ N`. -/
theorem le_of_injective_photonCubeSite {N : ℕ} [NeZero N]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {k₀ : Fin (n + 1) → ZMod N} {ℓ : ℕ}
    (h : Injective (photonCubeSite p k₀ ℓ)) : ℓ ≤ N := by
  by_contra hlt
  rw [not_le] at hlt
  set i : Fin (n + 1) → Fin ℓ := fun _ ↦ ⟨0, by omega⟩
  set j : Fin (n + 1) → Fin ℓ := update i 0 ⟨N, hlt⟩
  have hij : photonCubeSite p k₀ ℓ i = photonCubeSite p k₀ ℓ j := by
    simp only [photonCubeSite]
    congr 1
    rw [apply_eq_intCast_of_single hp, apply_eq_intCast_of_single hp]
    funext μ
    by_cases hμ : μ = 0
    · subst hμ
      simp [i, j]
    · simp [i, j, update_of_ne hμ]
  have := congrArg (fun x ↦ (x 0 : ℕ)) (h hij)
  simp only [i, j, update_self] at this
  exact NeZero.ne N this.symm

end Cube

/-! ### The covering lattice -/

section Cover

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The chamber operator commutes with lifting to the covering lattice**: for the trivial link
field, `(𝒟_ℤ (v ∘ p)) (y) = (𝒟_X v) (p y)`. -/
theorem finsum_chamberDirac_mul_comp {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ) (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ M (fun _ ↦ 1) y z *
        v ((p z.1.1, z.1.2), z.2) =
      (chamberDirac p γ w ρ M (fun _ ↦ 1) *ᵥ v) ((p y.1.1, y.1.2), y.2) := by
  have h2 : (chamberDirac p γ w ρ M (fun _ ↦ 1) *ᵥ v) ((p y.1.1, y.1.2), y.2) =
      ∑ᶠ z, chamberDirac p γ w ρ M (fun _ ↦ 1) ((p y.1.1, y.1.2), y.2) z * v z := by
    rw [finsum_eq_sum_of_fintype]
    rfl
  rw [h2, finsum_chamberDirac_mul (F := fun z ↦ v ((p z.1.1, z.1.2), z.2)),
    finsum_chamberDirac_mul]
  simp only [bondPhase_one, chamberNeighbor_eq, AddMonoidHom.id_apply, map_add]

end Cover

/-! ### The penalty pieces pointwise -/

section Penalty

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The penalty pieces are bounded by the block `L²` norm** (FBM1, proof of Prop. 3.1:
`‖Pen u‖_∞ ≤ 2 b L^{3/2} ‖u‖_{2,E}`): each piece `Q = E_σ (Π₁ - Π_L)` or `E_σ Π_L` is a
Hermitian idempotent with `Q Π₁ = Q` whose rows live on the `L`-blocks, so
`|(Q v)(t)| ≤ N₁^{-1/2} ‖v‖_{2, E(t)}`, `N₁` the size of the unit block of `t`. -/
theorem norm_penaltyPiece_mulVec_apply_le {N : ℕ} [NeZero N] {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] (β : (Fin (n + 1) → ZMod N) → B) (β₁ : (Fin (n + 1) → ZMod N) → B₁)
    (hnest : ∀ x x', β₁ x = β₁ x' → β x = β x')
    (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hL₁ : blockMean (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1)
    {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) (a : Bool × Bool)
    (v : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ)
    (t : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    ‖(penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) a
        *ᵥ v) t‖ ≤
      √((#{v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v'.1 = β₁ t.1.1} : ℝ)⁻¹) *
        √(∑ z ∈ {z | β z.1.1 = β t.1.1}, ‖v z‖ ^ 2) := by
  set S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := 1 ⊗ₖ Γ
  set P₁ := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁
  set PL := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1
  have hS : S.IsHermitian := by
    simp only [S, IsHermitian, conjTranspose_kronecker, conjTranspose_one, hΓ.eq]
  have hSS : S * S = 1 := by
    simp only [S, ← mul_kronecker_mul, Matrix.one_mul, hΓΓ, one_kronecker_one]
  have h₁ : P₁.IsHermitian := isHermitian_blockMean _ _
  have h₁₁ : P₁ * P₁ = P₁ := blockMean_mul_self _ _
  have hL : PL.IsHermitian := isHermitian_blockMean _ _
  have hLL : PL * PL = PL := blockMean_mul_self _ _
  have hS₁ : S * P₁ = P₁ * S := kronecker_one_mul_blockMean _ _ Γ
  have hSL : S * PL = PL * S := kronecker_one_mul_blockMean _ _ Γ
  obtain ⟨hH, hmul⟩ := penaltyPiece_spec hS hSS h₁ h₁₁ hL hLL hL₁ hS₁ hSL
  set Q := penaltyPiece S P₁ PL a
  have hQQ : Q * Q = Q := by simpa using hmul a a
  have hQP : Q * P₁ = Q := by
    simp only [Q, penaltyPiece, Matrix.mul_assoc]
    congr 1
    split_ifs
    · exact hL₁
    · rw [Matrix.sub_mul, h₁₁, hL₁]
  have hrow : ∀ z ∉ ({z | β z.1.1 = β t.1.1} : Finset _), Q t z = 0 := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp only [Q, penaltyPiece, mul_apply]
    refine sum_eq_zero fun u _ ↦ ?_
    by_cases hu : u.1 = t.1
    · have hβu : β u.1.1 ≠ β z.1.1 := fun h ↦ hz (by rw [← h, hu])
      have hY : (if a.2 then PL else P₁ - PL) u z = 0 := by
        have hPL : PL u z = 0 := by
          simp only [PL, blockMean_apply, ite_eq_right_iff]
          exact fun h ↦ (hβu h.1).elim
        have hP₁ : P₁ u z = 0 := by
          simp only [P₁, blockMean_apply, ite_eq_right_iff]
          exact fun h ↦ (hβu (hnest _ _ h.1)).elim
        split_ifs
        · exact hPL
        · rw [Matrix.sub_apply, hPL, hP₁, sub_zero]
      rw [hY, mul_zero]
    · have hE : ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) t u = 0 := by
        have hne : t ≠ u := fun h ↦ hu (by rw [h])
        have hSk : S t u = 0 := by
          change (1 ⊗ₖ Γ) (t.1, t.2) (u.1, u.2) = 0
          rw [kronecker_apply, one_apply_ne (fun h ↦ hu h.symm), zero_mul]
        split_ifs <;> simp [Matrix.smul_apply, Matrix.add_apply, one_apply_ne hne, hSk]
      rw [hE, zero_mul]
  have hdiag : RCLike.re (P₁ t t) =
      (#{v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v'.1 = β₁ t.1.1} : ℝ)⁻¹ := by
    have hφ : starRingEnd ℂ (φ₁ t.1 : ℂ) * (φ₁ t.1 : ℂ) = 1 := by
      rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
    simp [P₁, blockMean_apply, hφ]
  have h2 : ∑ z, ‖Q t z‖ ^ 2 ≤
      (#{v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v'.1 = β₁ t.1.1} : ℝ)⁻¹ := by
    rw [sum_norm_apply_sq_eq_re_apply (hH a) hQQ, ← hdiag]
    exact re_apply_le_of_mul_eq h₁ h₁₁ (hH a) hQQ hQP t
  calc _ ≤ √(∑ z, ‖Q t z‖ ^ 2) * √(∑ z ∈ {z | β z.1.1 = β t.1.1}, ‖v z‖ ^ 2) :=
        norm_mulVec_apply_le_of_row_support hrow v
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)

end Penalty

/-! ### Counting -/

section Count

variable {n : ℕ} {s : Type*} [Fintype s]

/-- The chamber indices over a set of photon sites: `#{z | P z.1.1} = #{x | P x} |O| |s|`. -/
theorem card_filter_chamber_fst_fst {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    #({z : (X × SignedPerm (Fin (n + 1))) × s | P z.1.1} : Finset _) =
      #({x | P x} : Finset X) * Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s := by
  rw [card_filter, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_mul, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : P x <;> simp [h]

/-- The pairs over a set of photon sites: `#{v | P v.1} = #{x | P x} |O|`. -/
theorem card_filter_chamber_fst {X : Type*} [Fintype X] (P : X → Prop) [DecidablePred P] :
    #({v : X × SignedPerm (Fin (n + 1)) | P v.1} : Finset _) =
      #({x | P x} : Finset X) * Fintype.card (SignedPerm (Fin (n + 1))) := by
  rw [card_filter, card_filter, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : P x <;> simp [h]

end Count

/-! ### The scaling of the `L²` constant -/

section Scaling

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]

/-- **The `L²` constant in lattice units**: with `ℓ = L ℓ₁`, lattice mass `m ≤ 1/ℓ₁`, penalty
radius `b/ℓ₁` and coarse gap `κ/ℓ₁`, `K ≤ ℓ₁ K₀`, `K₀` the constant at `ℓ = L`, `m = 1`. -/
theorem blockedInverseConst_le (w : Fin (n + 2) → ℝ) (hw0 : ∀ i, 0 < w i) {L ℓ₁ : ℕ}
    (hℓ₁ : 0 < ℓ₁) {m b κ cb : ℝ} (hm1 : m ≤ 1 / ℓ₁) (hκ : 0 < κ) (hcb : 0 < cb) :
    blockedInverseConst w ((L * ℓ₁ : ℕ) : ℝ) m (b / ℓ₁) (κ / ℓ₁) cb ≤
      ℓ₁ * blockedInverseConst w L 1 b κ cb := by
  have hl : (0 : ℝ) < ℓ₁ := by exact_mod_cast hℓ₁
  have hCP := chamberPoincareConst_nonneg w hw0
  set CP := chamberPoincareConst w
  have h1 : √m + √(b / ℓ₁) ≤ (√1 + √b) / √ℓ₁ := by
    rw [add_div, Real.sqrt_div' _ hl.le, Real.sqrt_one]
    refine add_le_add ?_ le_rfl
    calc √m ≤ √(1 / ℓ₁) := Real.sqrt_le_sqrt hm1
      _ = 1 / √ℓ₁ := by rw [Real.sqrt_div' _ hl.le, Real.sqrt_one]
  have h2 : (√m + √(b / ℓ₁)) ^ 2 ≤ (√1 + √b) ^ 2 / ℓ₁ := by
    calc (√m + √(b / ℓ₁)) ^ 2 ≤ ((√1 + √b) / √ℓ₁) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = (√1 + √b) ^ 2 / ℓ₁ := by rw [div_pow, Real.sq_sqrt hl.le]
  have h3 : √(2 * (CP * ((L * ℓ₁ : ℕ) : ℝ) ^ 2) / cb) = ℓ₁ * √(2 * (CP * (L : ℝ) ^ 2) / cb) := by
    rw [show 2 * (CP * ((L * ℓ₁ : ℕ) : ℝ) ^ 2) / cb = (ℓ₁ : ℝ) ^ 2 * (2 * (CP * (L : ℝ) ^ 2) / cb)
      by push_cast; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hl.le]
  simp only [blockedInverseConst]
  rw [h3, inv_div, mul_add, mul_add]
  refine add_le_add (add_le_add (le_of_eq (by field_simp)) ?_) le_rfl
  calc 2 * (CP * ((L * ℓ₁ : ℕ) : ℝ) ^ 2) * (√m + √(b / ℓ₁)) ^ 2 / cb
      ≤ 2 * (CP * ((L * ℓ₁ : ℕ) : ℝ) ^ 2) * ((√1 + √b) ^ 2 / ℓ₁) / cb := by
        gcongr
    _ = ℓ₁ * (2 * (CP * (L : ℝ) ^ 2) * (√1 + √b) ^ 2 / cb) := by
        push_cast
        field_simp

end Scaling

end AffineSignedPerm
