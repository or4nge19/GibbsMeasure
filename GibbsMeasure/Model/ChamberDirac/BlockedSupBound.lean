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
* `blockedInverseConst_le`: the `L²` constant in lattice units at mesh `1/ℓ₁` is `ℓ₁ K₀`.
* `exists_norm_blockedChamberDirac_inv_mulVec_le` (FBM1 (zero-blocked-holder), the sup part):
  for a source on one unit block and a weight `ψ` changing by at most `a₀/(L ℓ₁)` per step,
  `|F⁻¹ f|(x) ≤ C ℓ₁ e^{-ψ(x)} sup e^ψ |f|`, uniformly in the torus, the mesh, the mass, the
  penalties and the phases. The proof follows FBM1: the weighted `L²` bound
  (`exists_weighted_blockedChamberDirac_inv_le`), the interior estimate on the covering lattice
  at radius `r = L ℓ₁ / 4` with `h = f - Pen u` (`exists_norm_le_interior`,
  `finsum_chamberDirac_mul_comp`) and the pointwise penalty bound; for `L ℓ₁ < 32` the
  pointwise `L²` bound.

In physical units at mesh `a = 1/ℓ₁` (`F = a F_phys`, `f = a f_phys`) the bound reads
`|v(x)| ≤ C e^{-ψ(x)} sup e^ψ |f_phys|`; for `ψ = (a₀/(L ℓ₁)) d(·, x')`, `d` the `ℓ¹` distance
of the torus in lattice steps, this is FBM1's `C₅ e^{-γ₅' d_phys}` with `γ₅' = a₀/L`. The Hölder
half of (zero-blocked-holder) is not proved here.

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

/-- `r^{-(n+1)/2} ℓ^{(n+1)/2} ≤ 8^{(n+1)/2}` for `ℓ ≤ 8 r`. -/
theorem rpow_neg_mul_sqrt_pow_le {n : ℕ} {r l : ℝ} (hr : 0 < r) (hl : 0 ≤ l) (h : l ≤ 8 * r) :
    r ^ (-((n : ℝ) + 1) / 2) * √(l ^ (n + 1)) ≤ 8 ^ (((n : ℝ) + 1) / 2) := by
  have hsq : √(l ^ (n + 1)) = l ^ (((n : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hl]
    push_cast
    ring_nf
  rw [hsq, neg_div, Real.rpow_neg hr.le, ← div_eq_inv_mul, ← Real.div_rpow hl hr.le]
  exact Real.rpow_le_rpow (div_nonneg hl hr.le) ((div_le_iff₀ hr).2 (by linarith))
    (by positivity)

/-- The right side of the interior estimate at a radius `r ≤ L l / 4` with `l ≤ 8 r`, for a
residual `H ≤ K_H E S` and a box norm `B ≤ K_B l l^{(n+1)/2} E S`, is at most
`(L/4 K_H + 8^{(n+1)/2} K_B) l E S`. -/
theorem mul_add_rpow_neg_mul_le {n : ℕ} {r l L H B KH KB E S : ℝ} (hr : 0 < r) (hl : 0 ≤ l)
    (hrL : r ≤ L * l / 4) (hl8 : l ≤ 8 * r) (hKH : 0 ≤ KH) (hKB : 0 ≤ KB) (hE : 0 ≤ E)
    (hS : 0 ≤ S) (hH : H ≤ KH * E * S) (hB : B ≤ KB * l * √(l ^ (n + 1)) * E * S) :
    r * H + r ^ (-((n : ℝ) + 1) / 2) * B ≤
      (L / 4 * KH + 8 ^ (((n : ℝ) + 1) / 2) * KB) * l * E * S := by
  have hrp : 0 ≤ r ^ (-((n : ℝ) + 1) / 2) := Real.rpow_nonneg hr.le _
  have h8 := rpow_neg_mul_sqrt_pow_le (n := n) hr hl hl8
  calc r * H + r ^ (-((n : ℝ) + 1) / 2) * B ≤ L * l / 4 * (KH * E * S) +
        r ^ (-((n : ℝ) + 1) / 2) * (KB * l * √(l ^ (n + 1)) * E * S) :=
        add_le_add ((mul_le_mul_of_nonneg_left hH hr.le).trans
          (mul_le_mul_of_nonneg_right hrL (by positivity)))
          (mul_le_mul_of_nonneg_left hB hrp)
    _ = L / 4 * KH * l * E * S +
        (r ^ (-((n : ℝ) + 1) / 2) * √(l ^ (n + 1))) * (KB * l * E * S) := by ring
    _ ≤ L / 4 * KH * l * E * S + 8 ^ (((n : ℝ) + 1) / 2) * (KB * l * E * S) := by gcongr
    _ = _ := by ring

/-- The arithmetic of the cover bounds (FBM1, proof of Prop. 3.1): with
`H = e₁ E S + 4 (b/l) (l^k O)^{-1/2} e₂ E W`, `W ≤ 2 l K₀ (l^k O sS)^{1/2} S` and
`B ≤ e₁ E W`, both `H` and `B` are bounded in closed form. -/
theorem cover_bound_arith {H B W Ex S l K₀ b O sS e₁ e₂ : ℝ} {k : ℕ} (hl : 0 < l) (hO : 0 < O)
    (hb : 0 ≤ b) (hEx : 0 ≤ Ex) (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (hH : H = e₁ * Ex * S + 4 * (b / l) * √((l ^ k * O)⁻¹) * (e₂ * Ex * W))
    (hW : W ≤ 2 * (l * K₀) * (√(l ^ k * O * sS) * S)) (hB : B ≤ e₁ * Ex * W) :
    H ≤ (e₁ + 8 * b * K₀ * √sS * e₂) * Ex * S ∧
      B ≤ e₁ * (2 * K₀ * √(O * sS)) * l * √(l ^ k) * Ex * S := by
  have hl0 : l ≠ 0 := hl.ne'
  have hroot : √((l ^ k * O)⁻¹) * √(l ^ k * O * sS) = √sS := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  refine ⟨?_, ?_⟩
  · rw [hH]
    calc e₁ * Ex * S + 4 * (b / l) * √((l ^ k * O)⁻¹) * (e₂ * Ex * W)
        ≤ e₁ * Ex * S + 4 * (b / l) * √((l ^ k * O)⁻¹) *
          (e₂ * Ex * (2 * (l * K₀) * (√(l ^ k * O * sS) * S))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW
            (by positivity : (0 : ℝ) ≤ e₂ * Ex))
            (by positivity : (0 : ℝ) ≤ 4 * (b / l) * √((l ^ k * O)⁻¹)))
      _ = Ex * S * (e₁ + 8 * (b / l * l) * K₀ *
          (√((l ^ k * O)⁻¹) * √(l ^ k * O * sS)) * e₂) := by ring
      _ = _ := by
          rw [div_mul_cancel₀ b hl0, hroot]
          ring
  · calc B ≤ e₁ * Ex * W := hB
      _ ≤ e₁ * Ex * (2 * (l * K₀) * (√(l ^ k * O * sS) * S)) :=
          mul_le_mul_of_nonneg_left hW (by positivity)
      _ = _ := by
          rw [show l ^ k * O * sS = l ^ k * (O * sS) by ring, Real.sqrt_mul (by positivity)]
          ring

/-! ### The sup bound -/

section SupBound

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 3.1, the data of the interior estimate**: in the setting of
`exists_norm_blockedChamberDirac_inv_mulVec_le`, for `v = F⁻¹ f` and a site `x`: if
`L ℓ₁ < 32`, `|v(x)| ≤ C_A ℓ₁ e^{-ψ(x)} S` (the pointwise `L²` bound); if `L ℓ₁ ≥ 32`, the lift
`u = v ∘ p` to the covering lattice satisfies `|(D₀ + m) u| ≤ K_H e^{-ψ(x)} S` on the cube of
radius `r = L ℓ₁ / 4` at the lift `c₀` of `x`, and `‖u‖_{2, cube (r + 2)} ≤
K_B ℓ₁ ℓ₁^{(n+1)/2} e^{-ψ(x)} S`. -/
theorem exists_blockedChamberDirac_inv_cover_bounds (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
    ∃ a₀ > 0, ∃ CA KH KB, 0 ≤ CA ∧ 0 ≤ KH ∧ 0 ≤ KB ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ ψ : (Fin (n + 1) → ZMod N) → ℝ,
      (∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤ a₀ / ((L : ℝ) * ℓ₁)) →
      ∀ (e : B₁) (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ),
      (∀ z, β₁ z.1.1 ≠ e → f z = 0) → ∀ S : ℝ, (∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S) →
      ∀ x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      (L * ℓ₁ < 32 → ‖((blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
          (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ *ᵥ f) x‖ ≤
        CA * ℓ₁ * Real.exp (-ψ x.1.1) * S) ∧
      (32 ≤ L * ℓ₁ →
        (∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s,
          ‖y.1.1 - (fun i ↦ ((x.1.1 i).val : ℤ))‖ < ((L * ℓ₁ / 4 : ℕ) : ℝ) →
          ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z *
            ((blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ *ᵥ f)
                ((p z.1.1, z.1.2), z.2)‖ ≤ KH * Real.exp (-ψ x.1.1) * S) ∧
        √(∑ z ∈ chamberBox s (fun i ↦ ((x.1.1 i).val : ℤ)) (L * ℓ₁ / 4 + 2),
          ‖((blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ *ᵥ f)
              ((p z.1.1, z.1.2), z.2)‖ ^ 2) ≤
          KB * ℓ₁ * √((ℓ₁ : ℝ) ^ (n + 1)) * Real.exp (-ψ x.1.1) * S) := by
  obtain ⟨cb, hcb, hweighted⟩ :=
    exists_weighted_blockedChamberDirac_inv_le γ w ρ hγ hγγ hw hρ hw0 (B := B) (B₁ := B₁)
  obtain ⟨cb', -, hL2⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0 (B := B)
  have hCP := chamberPoincareConst_nonneg w hw0
  have hBIC : ∀ ℓ m b κ : ℝ, 0 ≤ κ → 0 ≤ blockedInverseConst w ℓ m b κ cb := fun ℓ m b κ hκ ↦
    add_nonneg (add_nonneg (inv_nonneg.2 hκ) (div_nonneg (mul_nonneg (mul_nonneg zero_le_two
      (mul_nonneg hCP (sq_nonneg _))) (sq_nonneg _)) hcb.le)) (Real.sqrt_nonneg _)
  set K₀ := blockedInverseConst w L 1 b κ cb with hK₀def
  have hK₀ : 0 ≤ K₀ := hBIC _ _ _ _ hκ.le
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  have hcw : 0 ≤ cw := by positivity
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  set X₀ := K₀ * (Real.exp 1 * cw / L + 8 * b * (n + 1) * Real.exp (n + 1)) with hX₀def
  have hX₀ : 0 ≤ X₀ := mul_nonneg hK₀ (by positivity)
  set a₀ := min 1 (1 / (2 * (X₀ + 1))) with ha₀def
  have ha₀0 : 0 < a₀ := lt_min one_pos (by positivity)
  have ha₀1 : a₀ ≤ 1 := min_le_left _ _
  have ha₀X : X₀ * a₀ ≤ 1 / 2 := by
    have h := min_le_right 1 (1 / (2 * (X₀ + 1)))
    calc X₀ * a₀ ≤ X₀ * (1 / (2 * (X₀ + 1))) := mul_le_mul_of_nonneg_left h hX₀
      _ ≤ 1 / 2 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  set O : ℝ := (Fintype.card (SignedPerm (Fin (n + 1))) : ℝ) with hOdef
  set sS : ℝ := (Fintype.card s : ℝ) with hsSdef
  have hO : 0 ≤ O := Nat.cast_nonneg _
  have hsS : 0 ≤ sS := Nat.cast_nonneg _
  set q : ℝ := ((n : ℝ) + 1) / 2 with hqdef
  have hq : 0 ≤ q := by positivity
  set CA := 2 * K₀ * √(32 ^ (n + 1) * O * sS) with hCAdef
  have hCA : 0 ≤ CA := mul_nonneg (mul_nonneg zero_le_two hK₀) (Real.sqrt_nonneg _)
  set KH := Real.exp (n + 1) + 8 * b * K₀ * √sS * Real.exp (2 * (n + 1)) with hKHdef
  have hKH : 0 ≤ KH := add_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (mul_nonneg
    (by positivity) hK₀) (Real.sqrt_nonneg _)) (Real.exp_pos _).le)
  set KB := Real.exp (n + 1) * (2 * K₀ * √(O * sS)) with hKBdef
  have hKB : 0 ≤ KB := mul_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg zero_le_two hK₀)
    (Real.sqrt_nonneg _))
  have hexp : ∀ y : ℝ, 0 ≤ y → Real.exp y - 1 ≤ y * Real.exp y := fun y _ ↦ by
    have h1 := Real.add_one_le_exp (-y)
    have h2 : Real.exp (-y) * Real.exp y = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos y).le
    nlinarith
  refine ⟨a₀, ha₀0, CA, KH, KB, hCA, hKH, hKB, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ
    hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 ψ hψ e f hf S hS x ↦ ?_⟩
  -- the scales
  set ℓ : ℕ := L * ℓ₁ with hℓdef
  have : NeZero ℓ := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁)⟩
  have hℓ₁0 : 0 < ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁r : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast hℓ₁0
  have hℓr : (ℓ : ℝ) = L * ℓ₁ := by simp [ℓ]
  have hℓ₁ℓ : (ℓ₁ : ℝ) ≤ ℓ := by
    rw [hℓr]
    exact le_mul_of_one_le_left (by positivity) hL1
  set δ := a₀ / ((L : ℝ) * ℓ₁) with hδdef
  have hδ0 : 0 ≤ δ := div_nonneg ha₀0.le (by positivity)
  have hδℓ : δ * ℓ = a₀ := by rw [hℓr, hδdef]; field_simp
  have hδ1 : δ ≤ 1 := div_le_one_of_le₀ (ha₀1.trans (one_le_mul_of_one_le_of_one_le hL1 hℓ₁r))
    (by positivity)
  have hψp : ∀ x μ, |ψ (x + p (Pi.single μ 1)) - ψ x| ≤ δ := fun x μ ↦ by
    rw [hp]
    exact hψ x μ
  have hLip := abs_sub_le_mul_sum_abs_of_step p hψp
  have hblock : ∀ x x', β x = β x' → |ψ x - ψ x'| ≤ a₀ * (n + 1) := by
    intro x x' hxx'
    obtain ⟨k₀, -, hk⟩ := hβ x
    have hx : x ∈ photonCube p k₀ ℓ := by rw [← hk]; simp
    have hx' : x' ∈ photonCube p k₀ ℓ := by rw [← hk]; simp [hxx']
    obtain ⟨v, hv, hvs⟩ := exists_eq_add_of_mem_photonCube p hx hx'
    rw [abs_sub_comm, hv]
    calc |ψ (x + p v) - ψ x| ≤ δ * ∑ μ, |(v μ : ℝ)| := hLip x v
      _ ≤ δ * ((n + 1) * ℓ) := mul_le_mul_of_nonneg_left hvs hδ0
      _ = a₀ * (n + 1) := by rw [← hδℓ]; ring
  have hext : ∀ x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      |ψ (chamberNeighbor p x (Fin.last (n + 1))).1 - ψ x.1| ≤ δ := by
    intro x
    rw [chamberNeighbor_last_fst, ← map_zsmul]
    refine (hLip x.1 _).trans (le_of_eq ?_)
    have h1 : ∑ ν, |((((x.2.left (x.2.right 0) : ℤ) • Pi.single (x.2.right 0) (1 : ℤ) :
        Fin (n + 1) → ℤ) ν : ℤ) : ℝ)| = 1 := by
      rw [sum_eq_single (x.2.right 0)]
      · rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> simp [h]
      · intro ν _ hν
        simp [Pi.single_eq_of_ne hν]
      · simp
    rw [h1, mul_one]
  -- the weighted `L²` bound
  set Kc := blockedInverseConst w ((L * ℓ₁ : ℕ) : ℝ) m (b / ℓ₁) (κ / ℓ₁) cb with hKcdef
  have hK : Kc ≤ ℓ₁ * K₀ := blockedInverseConst_le w hw0 hℓ₁0 hm1 hκ hcb
  have hb' : 0 ≤ b / ℓ₁ := div_nonneg hb (Nat.cast_nonneg _)
  have hκ' : 0 < κ / ℓ₁ := div_pos hκ (by positivity)
  have hKc0 : 0 ≤ Kc := hBIC _ _ _ _ hκ'.le
  have ha : 0 ≤ a₀ * (n + 1) := by positivity
  have hsmall : Kc * ((Real.exp δ - 1) * cw + 8 * (b / ℓ₁) * (Real.exp (a₀ * (n + 1)) - 1)) ≤
      1 / 2 := by
    have e1 : Real.exp δ - 1 ≤ δ * Real.exp 1 :=
      (hexp δ hδ0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hδ1) hδ0)
    have e2 : Real.exp (a₀ * (n + 1)) - 1 ≤ a₀ * (n + 1) * Real.exp (n + 1) :=
      (hexp _ ha).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
        (mul_le_of_le_one_left (by positivity) ha₀1)) ha)
    have hnn : 0 ≤ (Real.exp δ - 1) * cw + 8 * (b / ℓ₁) * (Real.exp (a₀ * (n + 1)) - 1) :=
      add_nonneg (mul_nonneg (by linarith [Real.one_le_exp hδ0]) hcw)
        (mul_nonneg (by positivity) (by linarith [Real.one_le_exp ha]))
    calc _ ≤ (ℓ₁ * K₀) * (δ * Real.exp 1 * cw + 8 * (b / ℓ₁) * (a₀ * (n + 1) *
          Real.exp (n + 1))) :=
          mul_le_mul hK (add_le_add (mul_le_mul_of_nonneg_right e1 hcw)
            (mul_le_mul_of_nonneg_left e2 (by positivity))) hnn (by positivity)
      _ = X₀ * a₀ := by
          rw [hX₀def, hδdef]
          field_simp
      _ ≤ 1 / 2 := ha₀X
  have hW := hweighted N p hp β ℓ hβ Γ hΓ hΓΓ β₁ φ₁ hL₁ c (b / ℓ₁) (κ / ℓ₁) hb' hκ' hdisk
    hfine hcoarse m hm0 ψ δ (a₀ * (n + 1)) hδ0 ha hext (fun x x' h ↦ hblock x x' (hnest x x' h))
    (fun x x' h ↦ hblock x x' h) hsmall f
  obtain ⟨-, hU, -⟩ := hL2 N p hp β ℓ hβ Γ hΓ hΓΓ (blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁)
    (isHermitian_blockMean _ _) (blockMean_mul_self _ _) hL₁ (kronecker_one_mul_blockMean _ _ Γ)
    c (b / ℓ₁) (κ / ℓ₁) hb' hκ' hdisk hfine hcoarse m hm0
  -- the equation
  set D := chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) with hDdef
  set Pen := ∑ a, c a • penaltyPiece (1 ⊗ₖ Γ) (blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁)
    (blockMean (fun v ↦ β v.1) 1) a with hPendef
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hFdef
  have hF : F = D + Pen := rfl
  set v := F⁻¹ *ᵥ f with hvdef
  have hFv : F *ᵥ v = f := by
    rw [hvdef, mulVec_mulVec, mul_nonsing_inv F ((isUnit_iff_isUnit_det F).1 hU), one_mulVec]
  have hDv : D *ᵥ v = f - Pen *ᵥ v := by
    rw [← hFv, hF, add_mulVec]
    abel
  -- the weighted norm
  set E := diagonal (fun z : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    (Real.exp (ψ z.1.1) : ℂ)) with hEdef
  set W := √(∑ z, ‖(E *ᵥ v) z‖ ^ 2) with hWdef
  have hEn : ∀ (g : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ) z,
      ‖(E *ᵥ g) z‖ = Real.exp (ψ z.1.1) * ‖g z‖ := fun g z ↦ by
    rw [hEdef, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hWpt : ∀ z, Real.exp (ψ z.1.1) * ‖v z‖ ≤ W := fun z ↦ by
    rw [← hEn]
    exact (Real.le_sqrt (norm_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _)).2
      (single_le_sum (f := fun z ↦ ‖(E *ᵥ v) z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ z))
  have hvpt : ∀ z, ‖v z‖ ≤ Real.exp (-ψ z.1.1) * W := fun z ↦ by
    calc ‖v z‖ = Real.exp (-ψ z.1.1) * (Real.exp (ψ z.1.1) * ‖v z‖) := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (-ψ z.1.1) * W := mul_le_mul_of_nonneg_left (hWpt z) (Real.exp_pos _).le
  have hWset : ∀ (T : Finset (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)) (τ : ℝ),
      (∀ z ∈ T, τ ≤ ψ z.1.1) → √(∑ z ∈ T, ‖v z‖ ^ 2) ≤ Real.exp (-τ) * W := by
    intro T τ hT
    rw [hWdef, ← Real.sqrt_sq (Real.exp_pos (-τ)).le, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [mul_sum]
    calc ∑ z ∈ T, ‖v z‖ ^ 2 ≤ ∑ z ∈ T, Real.exp (-τ) ^ 2 * ‖(E *ᵥ v) z‖ ^ 2 :=
          sum_le_sum fun z hz ↦ by
            rw [hEn, mul_pow, ← mul_assoc, ← mul_pow, ← Real.exp_add]
            have h1 : 1 ≤ Real.exp (-τ + ψ z.1.1) := Real.one_le_exp (by linarith [hT z hz])
            exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ h1)
      _ ≤ ∑ z, Real.exp (-τ) ^ 2 * ‖(E *ᵥ v) z‖ ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
  -- the source
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hS x)
  have hcard₁ : ∀ x₀ : Fin (n + 1) → ZMod N,
      #({x' | β₁ x' = β₁ x₀} : Finset _) = ℓ₁ ^ (n + 1) := fun x₀ ↦ by
    obtain ⟨k₀, hinj, hk⟩ := hβ₁ x₀
    rw [hk, card_photonCube p hinj]
  set src : Finset (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :=
    {z | β₁ z.1.1 = e} with hsrcdef
  have hsrc : (#src : ℝ) ≤ (ℓ₁ : ℝ) ^ (n + 1) * O * sS := by
    rw [hsrcdef, card_filter_chamber_fst_fst (fun x ↦ β₁ x = e)]
    push_cast
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hO) hsS
    by_cases he : ∃ x₀, β₁ x₀ = e
    · obtain ⟨x₀, rfl⟩ := he
      exact_mod_cast (hcard₁ x₀).le
    · have h0 : ({x | β₁ x = e} : Finset (Fin (n + 1) → ZMod N)) = ∅ := by
        ext x'
        simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h ↦ he ⟨x', h⟩
      rw [h0, card_empty, Nat.cast_zero]
      positivity
  have hfz : ∀ z, ‖(E *ᵥ f) z‖ ^ 2 ≤ S ^ 2 := fun z ↦ by
    rw [hEn]
    exact pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hS z) 2
  have hfsum : ∑ z, ‖(E *ᵥ f) z‖ ^ 2 ≤ (ℓ₁ : ℝ) ^ (n + 1) * O * sS * S ^ 2 := by
    have h1 : ∑ z, ‖(E *ᵥ f) z‖ ^ 2 = ∑ z ∈ src, ‖(E *ᵥ f) z‖ ^ 2 := by
      refine (sum_subset (subset_univ _) fun z _ hz ↦ ?_).symm
      have hz' : β₁ z.1.1 ≠ e := by simpa [hsrcdef] using hz
      rw [hEn, hf z hz', norm_zero, mul_zero]
      norm_num
    have h2 : ∑ z ∈ src, ‖(E *ᵥ f) z‖ ^ 2 ≤ ∑ _z ∈ src, S ^ 2 := sum_le_sum fun z _ ↦ hfz z
    rw [h1]
    refine h2.trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hsrc (sq_nonneg _)
  have hWS : W ≤ 2 * (ℓ₁ * K₀) * (√((ℓ₁ : ℝ) ^ (n + 1) * O * sS) * S) := by
    calc W ≤ 2 * Kc * √(∑ z, ‖(E *ᵥ f) z‖ ^ 2) := hW
      _ ≤ 2 * (ℓ₁ * K₀) * (√((ℓ₁ : ℝ) ^ (n + 1) * O * sS) * S) := by
          refine mul_le_mul (by linarith) ?_ (Real.sqrt_nonneg _) (by positivity)
          calc √(∑ z, ‖(E *ᵥ f) z‖ ^ 2) ≤ √((ℓ₁ : ℝ) ^ (n + 1) * O * sS * S ^ 2) :=
                Real.sqrt_le_sqrt hfsum
            _ = √((ℓ₁ : ℝ) ^ (n + 1) * O * sS) * S := by
                rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hS0]
  have hE0 : 0 < Real.exp (-ψ x.1.1) := Real.exp_pos _
  refine ⟨fun hsmallℓ ↦ ?_, fun hℓ32' ↦ ?_⟩
  · -- small blocks: the pointwise `L²` bound
    have hℓ₁32 : (ℓ₁ : ℝ) ^ (n + 1) ≤ 32 ^ (n + 1) := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
      have : (ℓ : ℝ) < 32 := by exact_mod_cast hsmallℓ
      linarith
    calc ‖v x‖ ≤ Real.exp (-ψ x.1.1) * W := hvpt x
      _ ≤ Real.exp (-ψ x.1.1) * (2 * (ℓ₁ * K₀) * (√((ℓ₁ : ℝ) ^ (n + 1) * O * sS) * S)) :=
          mul_le_mul_of_nonneg_left hWS hE0.le
      _ ≤ Real.exp (-ψ x.1.1) * (2 * (ℓ₁ * K₀) * (√(32 ^ (n + 1) * O * sS) * S)) := by
          gcongr
      _ = CA * ℓ₁ * Real.exp (-ψ x.1.1) * S := by
          rw [hCAdef]
          ring
  · -- large blocks: the data of the interior estimate on the covering lattice
    have hℓ32 : 32 ≤ ℓ := hℓ32'
    set r : ℕ := ℓ / 4 with hrdef
    have hr8 : 8 ≤ r := by omega
    have hr4 : 4 * r ≤ ℓ := by omega
    have hr8' : ℓ ≤ 8 * r := by omega
    have hr2 : 2 * (r + 2) < ℓ := by omega
    have hrR : ((r + 2 : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast (by omega : r + 2 ≤ ℓ)
    have hrℓ : (r : ℝ) ≤ ℓ := by exact_mod_cast (by omega : r ≤ ℓ)
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hr4' : (r : ℝ) ≤ (L : ℝ) * ℓ₁ / 4 := by
      rw [← hℓr, le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : r * 4 ≤ ℓ)
    have hℓ₁8 : (ℓ₁ : ℝ) ≤ 8 * r := hℓ₁ℓ.trans (by exact_mod_cast hr8')
    obtain ⟨k₀, hinj, -⟩ := hβ x.1.1
    have hNℓ : ℓ ≤ N := le_of_injective_photonCubeSite hp hinj
    set c₀ : Fin (n + 1) → ℤ := fun i ↦ ((x.1.1 i).val : ℤ) with hc₀def
    have hc₀ : p c₀ = x.1.1 := by
      rw [apply_eq_intCast_of_single hp]
      funext i
      simp [c₀]
    have hψz : ∀ (z : Fin (n + 1) → ℤ) (R : ℝ), ‖z - c₀‖ ≤ R → R ≤ ℓ →
        ψ x.1.1 - (n + 1) ≤ ψ (p z) := by
      intro z R hz hRℓ
      have h1 : p z = x.1.1 + p (z - c₀) := by rw [map_sub, hc₀]; abel
      have h2 : ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ (n + 1) * R := by
        calc ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ ∑ _μ : Fin (n + 1), R := sum_le_sum fun μ _ ↦ by
              have := norm_le_pi_norm (z - c₀) μ
              rw [Int.norm_eq_abs] at this
              exact this.trans hz
          _ = (n + 1) * R := by simp
      have h3 := hLip x.1.1 (z - c₀)
      rw [← h1] at h3
      have hR0 : 0 ≤ R := (norm_nonneg _).trans hz
      have h4 : δ * ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ n + 1 := by
        calc δ * ∑ μ, |(((z - c₀) μ : ℤ) : ℝ)| ≤ δ * ((n + 1) * ℓ) :=
              mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hRℓ
                (by positivity))) hδ0
          _ = a₀ * (n + 1) := by rw [← hδℓ]; ring
          _ ≤ n + 1 := mul_le_of_le_one_left (by positivity) ha₀1
      have := (abs_le.1 h3).1
      linarith
    have hOpos : 0 < O := Nat.cast_pos.2 Fintype.card_pos
    set N₁ : ℝ := (ℓ₁ : ℝ) ^ (n + 1) * O with hN₁def
    have hN₁ : 0 < N₁ := by positivity
    have hcard : ∀ t : Fin (n + 1) → ZMod N,
        (#({v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) | β₁ v'.1 = β₁ t} :
          Finset _) : ℝ) = N₁ := fun t ↦ by
      rw [card_filter_chamber_fst (fun x' ↦ β₁ x' = β₁ t), Nat.cast_mul, hcard₁ t]
      push_cast
      rfl
    have hc : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
      have h := hdisk a
      have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
        h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
      by_cases h0 : ‖c a‖ = 0
      · rw [h0]
        exact hb'
      · exact le_of_mul_le_mul_right (by rwa [sq] at h')
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    have hW0 : 0 ≤ W := Real.sqrt_nonneg _
    set Ex := Real.exp (-ψ x.1.1) with hExdef
    have hEx : 0 < Ex := Real.exp_pos _
    set H := Real.exp (n + 1) * Ex * S + 4 * (b / ℓ₁) * √(N₁⁻¹) *
      (Real.exp (2 * (n + 1)) * Ex * W) with hHdef
    have hH : ∀ y : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s, ‖y.1.1 - c₀‖ < r →
        ‖∑ᶠ z, chamberDirac (AddMonoidHom.id _) γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) y z *
          v ((p z.1.1, z.1.2), z.2)‖ ≤ H := by
      intro y hy
      rw [finsum_chamberDirac_mul_comp γ w ρ p _ v y,
        show chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) = D from rfl, hDv]
      set t : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s :=
        ((p y.1.1, y.1.2), y.2) with htdef
      have hψt : ψ x.1.1 - (n + 1) ≤ ψ t.1.1 := hψz y.1.1 r hy.le hrℓ
      have hft : ‖f t‖ ≤ Real.exp (n + 1) * Ex * S := by
        calc ‖f t‖ = Real.exp (-ψ t.1.1) * (Real.exp (ψ t.1.1) * ‖f t‖) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ Real.exp (-ψ t.1.1) * S := mul_le_mul_of_nonneg_left (hS t) (Real.exp_pos _).le
          _ ≤ Real.exp (n + 1 + -ψ x.1.1) * S :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) hS0
          _ = Real.exp (n + 1) * Ex * S := by rw [Real.exp_add]
      have hQ : ∀ a, ‖c a * (penaltyPiece (1 ⊗ₖ Γ) (blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁)
          (blockMean (fun v ↦ β v.1) 1) a *ᵥ v) t‖ ≤
          b / ℓ₁ * (√(N₁⁻¹) * (Real.exp (2 * (n + 1)) * Ex * W)) := fun a ↦ by
        rw [norm_mul]
        refine mul_le_mul (hc a) ?_ (norm_nonneg _) hb'
        refine (norm_penaltyPiece_mulVec_apply_le β β₁ hnest φ₁ hL₁ hΓ hΓΓ a v t).trans ?_
        rw [hcard t.1.1]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        refine (hWset _ (ψ x.1.1 - 2 * (n + 1)) fun z hz ↦ ?_).trans (le_of_eq ?_)
        · simp only [mem_filter, mem_univ, true_and] at hz
          have h1 := (abs_le.1 (hblock _ _ hz)).1
          have h2 : a₀ * (n + 1) ≤ n + 1 := mul_le_of_le_one_left (by positivity) ha₀1
          linarith
        · rw [hExdef, ← Real.exp_add]
          ring_nf
      have hpen : ‖(Pen *ᵥ v) t‖ ≤ 4 * (b / ℓ₁) * √(N₁⁻¹) * (Real.exp (2 * (n + 1)) * Ex * W) := by
        rw [hPendef, sum_mulVec, Finset.sum_apply]
        simp only [smul_mulVec, Pi.smul_apply, smul_eq_mul]
        refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ ↦ hQ a).trans (le_of_eq ?_))
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        push_cast
        ring
      calc ‖(f - Pen *ᵥ v) t‖ ≤ ‖f t‖ + ‖(Pen *ᵥ v) t‖ := by
            rw [Pi.sub_apply]
            exact norm_sub_le _ _
        _ ≤ H := add_le_add hft hpen
    -- the box
    have hbox : √(∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2) ≤
        Real.exp (n + 1) * Ex * W := by
      set lift : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s →
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s :=
        fun z ↦ ((p z.1.1, z.1.2), z.2) with hliftdef
      have hinj : Set.InjOn lift (chamberBox s c₀ (r + 2)) := by
        intro z hz z' hz' hzz
        simp only [hliftdef, Prod.mk.injEq] at hzz
        obtain ⟨⟨h1, h2⟩, h3⟩ := hzz
        have hb1 := mem_chamberBox.1 hz
        have hb2 := mem_chamberBox.1 hz'
        have hzz1 : z.1.1 = z'.1.1 := by
          funext i
          have hi : ((z.1.1 i : ℤ) : ZMod N) = ((z'.1.1 i : ℤ) : ZMod N) := by
            have := congrFun h1 i
            rwa [apply_eq_intCast_of_single hp, apply_eq_intCast_of_single hp] at this
          have hdvd : (N : ℤ) ∣ z.1.1 i - z'.1.1 i :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (by push_cast; rw [hi, sub_self])
          have a1 := norm_le_pi_norm (z.1.1 - c₀) i
          have a2 := norm_le_pi_norm (z'.1.1 - c₀) i
          rw [Int.norm_eq_abs] at a1 a2
          have b1 : |(z.1.1 - c₀) i| ≤ ((r + 2 : ℕ) : ℤ) := by
            exact_mod_cast a1.trans hb1
          have b2 : |(z'.1.1 - c₀) i| ≤ ((r + 2 : ℕ) : ℤ) := by
            exact_mod_cast a2.trans hb2
          simp only [Pi.sub_apply] at b1 b2
          have habs : |z.1.1 i - z'.1.1 i| < N := by
            rw [abs_lt]
            obtain ⟨b1l, b1u⟩ := abs_le.1 b1
            obtain ⟨b2l, b2u⟩ := abs_le.1 b2
            push_cast at b1l b1u b2l b2u
            constructor <;> omega
          exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hdvd habs)
        exact Prod.ext (Prod.ext hzz1 h2) h3
      have hsum : ∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2 =
          ∑ z' ∈ (chamberBox s c₀ (r + 2)).image lift, ‖v z'‖ ^ 2 :=
        (sum_image (f := fun z' ↦ ‖v z'‖ ^ 2) hinj).symm
      rw [hsum]
      refine (hWset _ (ψ x.1.1 - (n + 1)) fun z' hz' ↦ ?_).trans (le_of_eq ?_)
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 hz'
        exact hψz z.1.1 _ (mem_chamberBox.1 hz) hrR
      · rw [hExdef, ← Real.exp_add]
        ring_nf
    -- the bounds in closed form
    obtain ⟨hHb, hBb⟩ := cover_bound_arith (by positivity : (0 : ℝ) < ℓ₁) hOpos hb hEx.le
      (Real.exp_pos _).le (Real.exp_pos _).le hHdef hWS hbox
    exact ⟨fun y hy ↦ (hH y hy).trans hHb, hBb⟩

/-- **FBM1 Proposition 3.1, the decaying sup bound** (zero-blocked-holder, the first term):
on the torus `(ℤ/N)^(n+1)` in lattice units, with unit blocks of side `ℓ₁` (`β₁`, phases `φ₁`)
inside `L`-blocks of side `L ℓ₁` (`β`), lattice mass `0 ≤ m ≤ 1/ℓ₁`, penalty coefficients with
`|c_a|² ≤ (b/ℓ₁) Re c_a`, `Re c_{σ,fine} ≥ 0`, `Re c_{σ,coarse} ≥ κ/ℓ₁` (FBM1's physical
penalties at mesh `1/ℓ₁`), and a weight `ψ` changing by at most `a₀/(L ℓ₁)` along the unit steps:
if `f` lives on one unit block and `e^ψ |f| ≤ S`, then `v = F⁻¹ f` satisfies
`|v(x)| ≤ C ℓ₁ e^{-ψ(x)} S`, with `a₀ > 0` and `C` depending only on the dimension, the spin
matrices, the weights, `ρ`, `L`, `b` and `κ` (uniform in `N`, `ℓ₁`, `m`, the penalties, the
phases and `ψ`). -/
theorem exists_norm_blockedChamberDirac_inv_mulVec_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] :
    ∃ a₀ > 0, ∃ C, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ ψ : (Fin (n + 1) → ZMod N) → ℝ,
      (∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤ a₀ / ((L : ℝ) * ℓ₁)) →
      ∀ (e : B₁) (f : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℂ),
      (∀ z, β₁ z.1.1 ≠ e → f z = 0) → ∀ S : ℝ, (∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S) →
      ∀ x, ‖((blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ *ᵥ f) x‖ ≤
        C * ℓ₁ * Real.exp (-ψ x.1.1) * S := by
  obtain ⟨a₀, ha₀0, CA, KH, KB, hCA, hKH, hKB, hcov⟩ :=
    exists_blockedChamberDirac_inv_cover_bounds γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s) (B := B)
      (B₁ := B₁)
  obtain ⟨Cint, hCint0, hint⟩ := exists_norm_le_interior γ w ρ hn hγ hγγ hw hρ hw0
  set CB := Cint * ((L / 4) * KH + 8 ^ (((n : ℝ) + 1) / 2) * KB) with hCBdef
  have hCB : 0 ≤ CB := by positivity
  refine ⟨a₀, ha₀0, CA + CB, add_nonneg hCA hCB, fun N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ
    hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 ψ hψ e f hf S hS x ↦ ?_⟩
  obtain ⟨hA, hB⟩ := hcov N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 ψ hψ e f hf S hS x
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hFdef
  set v := F⁻¹ *ᵥ f with hvdef
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) (hS x)
  have hEx : 0 < Real.exp (-ψ x.1.1) := Real.exp_pos _
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  by_cases hsmall : L * ℓ₁ < 32
  · refine (hA hsmall).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCB) (Nat.cast_nonneg _)) hEx.le) hS0)
  · have hℓ32 : 32 ≤ L * ℓ₁ := by omega
    obtain ⟨hH, hbox⟩ := hB hℓ32
    set r : ℕ := L * ℓ₁ / 4 with hrdef
    have hr8 : 8 ≤ r := by omega
    have hrpos : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    have hr4' : (r : ℝ) ≤ (L : ℝ) * ℓ₁ / 4 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (by omega : r * 4 ≤ L * ℓ₁)
    have hℓ₁8 : (ℓ₁ : ℝ) ≤ 8 * r := by
      have h1 : (ℓ₁ : ℝ) ≤ L * ℓ₁ := le_mul_of_one_le_left (by positivity) hL1
      have h2 : ((L * ℓ₁ : ℕ) : ℝ) ≤ 8 * r := by exact_mod_cast (by omega : L * ℓ₁ ≤ 8 * r)
      push_cast at h2
      linarith
    set c₀ : Fin (n + 1) → ℤ := fun i ↦ ((x.1.1 i).val : ℤ) with hc₀def
    have hc₀ : p c₀ = x.1.1 := by
      rw [apply_eq_intCast_of_single hp]
      funext i
      simp [c₀]
    have hm1' : m ≤ 1 := hm1.trans (div_le_one_of_le₀ hℓ₁1 hℓ₁0.le)
    have hI := hint m hm0 hm1' c₀ r hr8 (fun z ↦ v ((p z.1.1, z.1.2), z.2))
      (KH * Real.exp (-ψ x.1.1) * S) hH ((c₀, x.1.2), x.2) (by
        rw [sub_self, norm_zero]
        positivity)
    have hvx : v ((p c₀, x.1.2), x.2) = v x := by rw [hc₀]
    simp only [hvx] at hI
    calc ‖v x‖ ≤ Cint * (r * (KH * Real.exp (-ψ x.1.1) * S) + (r : ℝ) ^ (-((n : ℝ) + 1) / 2) *
          √(∑ z ∈ chamberBox s c₀ (r + 2), ‖v ((p z.1.1, z.1.2), z.2)‖ ^ 2)) := hI
      _ ≤ Cint * (((L : ℝ) / 4 * KH + 8 ^ (((n : ℝ) + 1) / 2) * KB) * ℓ₁ *
          Real.exp (-ψ x.1.1) * S) :=
          mul_le_mul_of_nonneg_left (mul_add_rpow_neg_mul_le hrpos (Nat.cast_nonneg _) hr4'
            hℓ₁8 hKH hKB hEx.le hS0 le_rfl hbox) hCint0
      _ = CB * ℓ₁ * Real.exp (-ψ x.1.1) * S := by
          rw [hCBdef]
          ring
      _ ≤ (CA + CB) * ℓ₁ * Real.exp (-ψ x.1.1) * S := by
          gcongr
          exact le_add_of_nonneg_left hCA

end SupBound

end AffineSignedPerm
