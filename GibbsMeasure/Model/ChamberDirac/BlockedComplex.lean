/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbation
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantHolomorphic
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantPolymer
public import GibbsMeasure.Model.ChamberDirac.ComplexNorm

/-!
# The blocked chamber operator at complex connections

FBM1 §6 at complex connections: the blocked chamber operator `blockedChamberDiracC` of a complex
link field `z` and complex fine means (`Model/ChamberDirac/CoarseResolvent`), its locality and
holomorphy, and the holomorphy of its polymer propagators.

## Main results

* `chamberDiracC_apply`, `torusDist_le_one_of_chamberDiracC_apply_ne_zero`: the complex chamber
  Dirac matrix has range one on the torus; `coe_weightedRowNorm_chamberDiracC_sub_le`: a change
  of the last-bond phases by at most `ε` changes it by at most `e^α ε h` in the weighted row
  norm (the distance `v₁` to a real link field); `coe_weightedRowNorm_blockMeanUnits_sub_le`: a
  change of the complex block phase ratios by at most `δ` changes a block mean by at most `K δ`.
* `differentiableOn_chamberDiracC_apply`, `differentiableOn_blockedChamberDiracC_apply`: along a
  holomorphic, nowhere vanishing curve `t ↦ z(t)` of complex link fields and holomorphic fine
  means `P₁(t)`, `P_L(t)`, the entries of the blocked operator are holomorphic.
* `weightedRowNorm_blockedChamberDiracC_sub_le`,
  `torusDist_le_of_blockedChamberDiracC_apply_ne_zero`: the distance to a real blocked operator
  is at most `v₁ + 4 e v₂` (chamber matrices within `v₁`, penalty pieces within `v₂`, coefficients
  at most `e`), and the range is that of the penalty pieces.
* `differentiableOn_perturbedPolymerKernel_apply`: along a holomorphic curve `t ↦ F'(t)` whose
  local operators are invertible and whose majorants are bounded uniformly (the conclusions of
  `exists_perturbedPolymerKernel_spec`), every entry of every polymer propagator `S'(Z)(t)` is
  holomorphic (`Matrix.differentiableOn_polymerKernel_apply`,
  `Matrix.differentiableOn_ringInverse_apply`).
* `measurable_perturbedParametrixPiece`, `measurable_perturbedParametrixDefect`,
  `mem_blockedRowSupport_of_perturbedPolymerKernel_apply_ne_zero`: measurability in the resolvent
  parameter and row locality of the perturbed propagators.
* `blockedPropagatorC`, `exists_localDeterminant_blockedPropagatorC`: **FBM1 Proposition 6.1
  along a curve of complex connections**. For a holomorphic curve `t ↦ z(t)` of nowhere vanishing
  link fields and holomorphic block maps `𝒬(t)`, `𝒬♯(t)` on an open `U`, within `v₁`, `v₂` of real
  data in the sense above, with the smallness conditions of `exists_perturbedPolymerKernel_spec`
  at `v = v₁ + 4 ℓ₁⁻¹ b v₂`: `δZ(t) = det (b + b_L P_L) exp (∑_Z Ẽ(Z, t))` on `U`, every local
  term `Ẽ(Z, ·)` is holomorphic on `U` (`differentiableOn_localDeterminant`), and
  `|Ẽ(Z, t)| ≤ 2π ℓ₁⁻¹ b² q #rows(Z) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b`, with the constants of
  `exists_parametrix_blockedChamberDirac`.

The complex data are abstract curves: FBM1's covariant block phases of a complex connection
(the axial-gauge phases of `𝒬(A)`) and the domain `𝒢̃_k` are not formalized, so the
identification of `z(t)`, `𝒬(t)` with the data of `t B + 𝒞` is not made here.

## References

* FBM1: *Chamber fermion locality and local integration*, §6, Proposition 6.1 (analyticity).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The complex chamber Dirac matrix -/

section Chamber

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ)

theorem chamberDiracC_apply (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    chamberDiracC p γ w ρ M z a b = (if a = b then (M : ℂ) else 0) -
      ∑ i, if chamberNeighbor p a.1 i = b.1 then
        bondPhaseC p z a.1 i * bondHopping γ w ρ a.1.2 i a.2 b.2 else 0 := by
  simp [chamberDiracC, one_apply, hoppingMatrix_apply, Matrix.sum_apply]

/-- **The complex chamber Dirac matrix is holomorphic** along a holomorphic curve of nowhere
vanishing complex link fields (the backward bonds carry `z⁻¹`). -/
theorem differentiableOn_chamberDiracC_apply {U : Set ℂ}
    {z : ℂ → CubicalCell X (Fin (n + 1)) 1 → ℂ} (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U)
    (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0) (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun t ↦ chamberDiracC p γ w ρ M (z t) a b) U := by
  simp only [chamberDiracC_apply]
  refine (differentiableOn_const _).sub (DifferentiableOn.fun_sum fun i _ ↦ ?_)
  split_ifs
  · refine DifferentiableOn.mul ?_ (differentiableOn_const _)
    unfold bondPhaseC
    split_ifs
    · exact hz _
    · exact (hz _).inv fun t ht ↦ hz0 t ht _
    · exact differentiableOn_const _
  · exact differentiableOn_const _

end Chamber

section Torus

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}

/-- **The complex chamber Dirac matrix has range one**: a nonzero entry joins photon sites at
`ℓ¹` distance at most one. -/
theorem torusDist_le_one_of_chamberDiracC_apply_ne_zero
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {z : CubicalCell (Fin (n + 1) → ZMod N)
      (Fin (n + 1)) 1 → ℂ} {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : chamberDiracC p γ w ρ M z a b ≠ 0) : torusDist a.1.1 b.1.1 ≤ 1 := by
  rw [chamberDiracC_apply] at h
  by_cases hab : a = b
  · rw [hab, torusDist_self]
    exact zero_le_one
  rw [ite_eq_right hab, zero_sub] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 h)
  have hnb : chamberNeighbor p a.1 i = b.1 := by
    by_contra hne
    exact hi (ite_eq_right hne)
  rw [← hnb]
  by_cases hil : i = Fin.last (n + 1)
  · rw [hil]
    exact torusDist_chamberNeighbor_last_le hp a.1
  · rw [chamberNeighbor_fst_of_ne p a.1 hil, torusDist_self]
    exact zero_le_one

/-- **The change of the complex chamber Dirac matrix with the link field** in a weighted row
norm: if the phases of the last bond differ by at most `ε` and the hops have row sums at most `h`,
`‖𝒟(z) - 𝒟(z')‖_w ≤ e^α ε h` for the weight `e^{α d}` (only the last bond changes, and it moves
the photon site by at most one; `sum_norm_chamberDiracC_sub_le`). With `z' = u` a `U(1)` link
field (`chamberDiracC_coe`) this is the distance `v₁` of
`exists_localDeterminant_blockedPropagatorC`. -/
theorem coe_weightedRowNorm_chamberDiracC_sub_le [Fintype s] [Nonempty s]
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {α : ℝ} (hα : 0 ≤ α)
    {z z' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ} {ε h : ℝ} (hε : 0 ≤ ε)
    (hz : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1)) - bondPhaseC p z' x (Fin.last (n + 1))‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') : ℝ) ≤
      Real.exp α * (ε * h) := by
  have hh : 0 ≤ h := (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans
    (hhop (1 : SignedPerm (Fin (n + 1))) (Classical.arbitrary s))
  refine coe_weightedRowNorm_le (by positivity) fun a ↦ ?_
  calc ∑ b, (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a b : ℝ) *
        ‖(chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') a b‖
      ≤ ∑ b, Real.exp α * ‖(chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') a b‖ :=
        Finset.sum_le_sum fun b _ ↦ by
          by_cases h0 : (chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') a b = 0
          · rw [h0, norm_zero, mul_zero, mul_zero]
          · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have hd : torusDist a.1.1 b.1.1 ≤ 1 := by
              rw [Matrix.sub_apply] at h0
              by_cases h1 : chamberDiracC p γ w ρ M z a b = 0
              · rw [h1, zero_sub] at h0
                exact torusDist_le_one_of_chamberDiracC_apply_ne_zero γ w ρ M hp
                  (fun h2 ↦ h0 (by rw [h2, neg_zero]))
              · exact torusDist_le_one_of_chamberDiracC_apply_ne_zero γ w ρ M hp h1
            rw [coe_expWeight, Real.exp_le_exp]
            exact mul_le_of_le_one_right hα hd
    _ = Real.exp α * ∑ b, ‖(chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M z') a b‖ := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp α * (ε * h) := mul_le_mul_of_nonneg_left
        (sum_norm_chamberDiracC_sub_le p γ w ρ M hε hz hhop a) (Real.exp_pos _).le

end Torus

/-! ### Block means at complex phases -/

/-- **The change of a block mean with complex phases**: if the phase ratios
`ψ(v)⁻¹ ψ(v')` change by at most `δ` within each block and the weight is at most `K` on the
blocks, `‖Π(ψ') - Π(ψ)‖_w ≤ K δ` (the distance of the penalty pieces at complex phases, the
`v₂` of `exists_localDeterminant_blockedPropagatorC`, through `penaltyPiece`). -/
theorem coe_weightedRowNorm_blockMeanUnits_sub_le {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] [Fintype s] (β : V → B) (ψ ψ' : V → ℂˣ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hψ : ∀ v v', β v = β v' →
      ‖(((ψ' v)⁻¹ : ℂˣ) : ℂ) * ψ' v' - (((ψ v)⁻¹ : ℂˣ) : ℂ) * ψ v'‖ ≤ δ)
    (ω : V × s → V × s → ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (hω : ∀ a b : V × s, β a.1 = β b.1 → (ω a b : ℝ) ≤ K) :
    (weightedRowNorm ω (blockMeanUnits (s := s) β ψ' - blockMeanUnits β ψ) : ℝ) ≤ K * δ := by
  refine coe_weightedRowNorm_le (by positivity) fun a ↦ ?_
  set Na := (#({v | β v = β a.1} : Finset V) : ℝ) with hNadef
  have hNa : 0 < Na := by
    rw [hNadef]
    exact_mod_cast card_filter_pos β a.1
  have hentry : ∀ b : V × s, β a.1 = β b.1 ∧ a.2 = b.2 →
      ‖(blockMeanUnits (s := s) β ψ' - blockMeanUnits β ψ : Matrix (V × s) (V × s) ℂ) a b‖ ≤
        δ * Na⁻¹ := by
    intro b h
    rw [Matrix.sub_apply, blockMeanUnits_apply, blockMeanUnits_apply, ite_eq_left h,
      ite_eq_left h, ← sub_mul, norm_mul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_right (hψ _ _ h.1) (by positivity)
  have hzero : ∀ b : V × s, ¬ (β a.1 = β b.1 ∧ a.2 = b.2) →
      (blockMeanUnits (s := s) β ψ' - blockMeanUnits β ψ : Matrix (V × s) (V × s) ℂ) a b = 0 :=
    fun b h ↦ by
      rw [Matrix.sub_apply, blockMeanUnits_apply, blockMeanUnits_apply, ite_eq_right h,
        ite_eq_right h, sub_zero]
  calc ∑ b, (ω a b : ℝ) *
        ‖(blockMeanUnits (s := s) β ψ' - blockMeanUnits β ψ : Matrix (V × s) (V × s) ℂ) a b‖
      ≤ ∑ b ∈ ({b : V × s | β b.1 = β a.1 ∧ b.2 = a.2} : Finset _), K * (δ * Na⁻¹) := by
        rw [← sum_filter_add_sum_filter_not univ (fun b : V × s ↦ β b.1 = β a.1 ∧ b.2 = a.2)]
        have h2 : ∑ b ∈ ({b : V × s | ¬ (β b.1 = β a.1 ∧ b.2 = a.2)} : Finset _),
            (ω a b : ℝ) * ‖(blockMeanUnits (s := s) β ψ' - blockMeanUnits β ψ :
              Matrix (V × s) (V × s) ℂ) a b‖ = 0 :=
          sum_eq_zero fun b hb ↦ by
            simp only [mem_filter, mem_univ, true_and] at hb
            rw [hzero b fun h ↦ hb ⟨h.1.symm, h.2.symm⟩, norm_zero, mul_zero]
        rw [h2, add_zero]
        refine sum_le_sum fun b hb ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hb
        exact mul_le_mul (hω a b hb.1.symm) (hentry b ⟨hb.1.symm, hb.2.symm⟩) (norm_nonneg _) hK
    _ = K * δ := by
        rw [sum_const, card_filter_fst, nsmul_eq_mul, ← hNadef]
        field_simp

/-! ### The blocked operator at complex connections -/

section Blocked

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (p : (Fin (n + 1) → ℤ) →+ X) (M : ℝ)

/-- **The blocked operator is holomorphic** along a holomorphic curve of nowhere vanishing link
fields and holomorphic fine means. -/
theorem differentiableOn_blockedChamberDiracC_apply {U : Set ℂ}
    {z : ℂ → CubicalCell X (Fin (n + 1)) 1 → ℂ} (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U)
    (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0)
    (S : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    {P₁ P_L : ℂ → Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ i j, DifferentiableOn ℂ (fun t ↦ P₁ t i j) U)
    (hP_L : ∀ i j, DifferentiableOn ℂ (fun t ↦ P_L t i j) U) (c : Bool × Bool → ℂ)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun t ↦ blockedChamberDiracC γ w ρ p M (z t) S (P₁ t) (P_L t) c a b)
      U := by
  simp only [blockedChamberDiracC, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  refine (differentiableOn_chamberDiracC_apply p γ w ρ M hz hz0 a b).add
    (DifferentiableOn.fun_sum fun x _ ↦ (differentiableOn_const _).mul ?_)
  unfold penaltyPiece
  refine differentiableOn_mul_apply
    (A := fun _ ↦ (1 / 2 : ℂ) • (1 + (if x.1 then (1 : ℂ) else -1) • S))
    (B := fun t ↦ if x.2 then P_L t else P₁ t - P_L t)
    (fun i j ↦ differentiableOn_const _) (fun i j ↦ ?_) a b
  split_ifs
  · exact hP_L i j
  · simp only [Matrix.sub_apply]
    exact (hP₁ i j).fun_sub (hP_L i j)

/-- **The blocked operator at a complex connection is close to a real one**: if the chamber
matrices differ by at most `v₁` and the penalty pieces by at most `v₂` in a weighted row norm,
and the penalty coefficients are at most `e`, the blocked operators differ by at most
`v₁ + 4 e v₂`. -/
theorem weightedRowNorm_blockedChamberDiracC_sub_le
    {ω : ((X × SignedPerm (Fin (n + 1))) × s) → ((X × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {S P₁ P_L P₁' P_L' :
      Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {c : Bool × Bool → ℂ} {v₁ v₂ e : ℝ}
    (hD : (weightedRowNorm ω (chamberDiracC p γ w ρ M z - chamberDirac p γ w ρ M u) : ℝ) ≤ v₁)
    (hP : ∀ a, (weightedRowNorm ω (penaltyPiece S P₁' P_L' a - penaltyPiece S P₁ P_L a) : ℝ) ≤
      v₂) (hc : ∀ a, ‖c a‖ ≤ e) :
    (weightedRowNorm ω (blockedChamberDiracC γ w ρ p M z S P₁' P_L' c -
      blockedChamberDirac γ w ρ p M u S P₁ P_L c) : ℝ) ≤ v₁ + 4 * e * v₂ := by
  have heq : blockedChamberDiracC γ w ρ p M z S P₁' P_L' c -
      blockedChamberDirac γ w ρ p M u S P₁ P_L c =
      (chamberDiracC p γ w ρ M z - chamberDirac p γ w ρ M u) +
        ∑ a, c a • (penaltyPiece S P₁' P_L' a - penaltyPiece S P₁ P_L a) := by
    simp only [blockedChamberDiracC, blockedChamberDirac, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [heq]
  refine (NNReal.coe_le_coe.2 weightedRowNorm_add_le).trans ?_
  push_cast
  refine add_le_add hD ((NNReal.coe_le_coe.2 (weightedRowNorm_sum_le _ _)).trans ?_)
  push_cast
  calc ∑ a, (weightedRowNorm ω (c a • (penaltyPiece S P₁' P_L' a - penaltyPiece S P₁ P_L a)) : ℝ)
      ≤ ∑ _a : Bool × Bool, e * v₂ := Finset.sum_le_sum fun a _ ↦ by
        rw [weightedRowNorm_smul, NNReal.coe_mul, coe_nnnorm]
        exact mul_le_mul (hc a) (hP a) (NNReal.coe_nonneg _) ((norm_nonneg _).trans (hc a))
    _ = 4 * e * v₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          nsmul_eq_mul]
        push_cast
        ring

/-- The blocked operator is continuous in its penalty coefficients. -/
theorem continuous_blockedChamberDiracC_comp (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (S P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    {c : ℝ → Bool × Bool → ℂ} (hc : ∀ a, Continuous fun y ↦ c y a) :
    Continuous fun y ↦ blockedChamberDiracC γ w ρ p M z S P₁ P_L (c y) := by
  unfold blockedChamberDiracC
  exact continuous_const.add (continuous_finsetSum _ fun a _ ↦ (hc a).smul continuous_const)

end Blocked

section BlockedTorus

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}

/-- **The range of the blocked operator at a complex connection**: if the penalty pieces have
range `R ≥ 1`, so does the blocked operator. -/
theorem torusDist_le_of_blockedChamberDiracC_apply_ne_zero
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {z : CubicalCell (Fin (n + 1) → ZMod N)
      (Fin (n + 1)) 1 → ℂ}
    {S P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {c : Bool × Bool → ℂ}
    {R : ℝ} (hR : 1 ≤ R)
    (hPs : ∀ a x e, penaltyPiece S P₁ P_L a x e ≠ 0 → torusDist x.1.1 e.1.1 ≤ R)
    {x e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : blockedChamberDiracC γ w ρ p M z S P₁ P_L c x e ≠ 0) : torusDist x.1.1 e.1.1 ≤ R := by
  rw [blockedChamberDiracC, Matrix.add_apply] at h
  by_cases hD : chamberDiracC p γ w ρ M z x e = 0
  · rw [hD, zero_add, Matrix.sum_apply] at h
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at ha
    exact hPs a x e (right_ne_zero_of_mul ha)
  · exact (torusDist_le_one_of_chamberDiracC_apply_ne_zero γ w ρ M hp hD).trans hR

end BlockedTorus

/-! ### Holomorphy of the polymer propagators -/

section Polymer

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (β : (Fin (n + 1) → ZMod N) → B)
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
  (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (Γ : Matrix s s ℂ)
  (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)

/-- **The polymer propagators of a holomorphic perturbation are holomorphic**: along a curve
`t ↦ F'(t)` with holomorphic entries on the open set `U`, invertible local operators, and
majorants of the local pieces and defects bounded by `C` and `q < 1` uniformly on `U` (the
conclusions of `exists_perturbedPolymerKernel_spec`), every entry of every polymer propagator
`S'(Z)(t)` is holomorphic on `U`. -/
theorem differentiableOn_perturbedPolymerKernel_apply {U : Set ℂ} (hU : IsOpen U)
    {F' : ℂ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF' : ∀ i j, DifferentiableOn ℂ (fun t ↦ F' t i j) U)
    (hloc : ∀ t ∈ U, ∀ k,
      IsUnit (perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixDefect γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k).map (‖·‖)) ≤
        q)
    (hq : q < 1) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ perturbedPolymerKernel γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) X' Z a b) U := by
  have hcst : ∀ (A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) i j,
      DifferentiableOn ℂ (fun _ : ℂ ↦ A i j) U := fun A i j ↦ differentiableOn_const _
  -- the local operators are holomorphic, hence so are their inverses
  have hL : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k i j) U := fun k i j ↦ by
    simp only [perturbedLocalOperator, localOfRef, Matrix.add_apply, rowRestrict_apply,
      Matrix.sub_apply]
    refine (differentiableOn_const _).add ?_
    split_ifs
    · exact (hF' i j).sub (differentiableOn_const _)
    · exact differentiableOn_const _
  have hG : ∀ k i j, DifferentiableOn ℂ (fun t ↦ Ring.inverse
      (perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k) i j) U :=
    fun k ↦ differentiableOn_ringInverse_apply (hL k) fun t ht ↦ hloc t ht k
  have hPd : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k i j) U :=
    fun k i j ↦ differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (hcst _) (hG k) i j) (hcst _) i j
  have hTd : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedParametrixDefect γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k i j) U := by
    intro k i j
    refine differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (fun i j ↦ ?_) (hG k)
      i j) (hcst _) i j
    simp only [Ring.lie_def, Matrix.sub_apply]
    exact (differentiableOn_mul_apply (hcst _) hF' i j).sub
      (differentiableOn_mul_apply hF' (hcst _) i j)
  have hP1 : ∀ t ∈ U, weightedRowNorm ω (∑ k, ((1 : Matrix (((Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
      perturbedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t) k).map (‖·‖)) ≤ C :=
    fun t ht ↦ by simpa only [Matrix.one_mul] using hP t ht
  exact differentiableOn_polymerKernel_apply (D := fun _ ↦ 1)
    (P := fun t ↦ perturbedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t))
    (T := fun t ↦ perturbedParametrixDefect γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c (F' t))
    hU hω0 hωm _ (fun i j ↦ differentiableOn_const _) hPd hTd hP1 hT hq Z a b

end Polymer

/-! ### Measurability in the resolvent parameter and locality -/

section Measurable

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
  {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (β : (Fin (n + 1) → ZMod N) → B)
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
  (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (Γ : Matrix s s ℂ)
  (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
  {c : ℝ → Bool × Bool → ℂ}
  {F' : ℝ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}

theorem continuous_perturbedLocalOperator (hc : ∀ a, Continuous fun y ↦ c y a)
    (hF' : Continuous F') (k : Fin (n + 1) → ZMod K) :
    Continuous fun y ↦
      perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL (c y) (F' y) k := by
  have hR : Continuous fun y ↦ localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
      (fun v ↦ β₁ v.1) M (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL (c y) := by
    unfold localBlockedChamberDirac
    exact continuous_blockedChamberDirac_comp γ w ρ p M _ _ _ _ hc
  unfold perturbedLocalOperator localOfRef
  simp only [rowRestrict_eq_diagonal_mul]
  exact hR.add (continuous_const.mul (hF'.sub hR))

theorem measurable_perturbedParametrixPiece (hc : ∀ a, Continuous fun y ↦ c y a)
    (hF' : Continuous F') (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦
      perturbedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL (c y) (F' y) k := by
  unfold perturbedParametrixPiece
  exact (measurable_const.matrix_mul (continuous_perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ
    φ₁' φ₁ φL hc hF' k).measurable.matrix_ringInverse).matrix_mul measurable_const

theorem measurable_perturbedParametrixDefect (hc : ∀ a, Continuous fun y ↦ c y a)
    (hF' : Continuous F') (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦
      perturbedParametrixDefect γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL (c y) (F' y) k := by
  unfold perturbedParametrixDefect
  have hlie : Continuous fun y ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F' y⁆ := by
    simp only [Ring.lie_def]
    exact (continuous_const.mul hF').sub (hF'.mul continuous_const)
  exact (hlie.measurable.matrix_mul (continuous_perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ
    φ₁' φ₁ φL hc hF' k).measurable.matrix_ringInverse).matrix_mul measurable_const

/-- **The perturbed polymer propagators live on their rows**: a nonzero entry of `S'(Z)` lies in a
row of `blockedRowSupport sc X' Z`. -/
theorem mem_blockedRowSupport_of_perturbedPolymerKernel_apply_ne_zero [NeZero K]
    {κ' : Type*} [DecidableEq κ'] (c' : Bool × Bool → ℂ)
    (A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedPolymerKernel γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c' A X' Z i j ≠ 0) :
    i ∈ blockedRowSupport (s := s) sc X' Z := by
  obtain ⟨k, hk, hc⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (sc := sc) (G := fun k ↦ Ring.inverse
      (perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c' A k)) (A := A) X' Z h).1
  classical
  simp only [blockedRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, hk, hc⟩

end Measurable

/-! ### FBM1 Proposition 6.1 along a curve of complex connections -/

section Proposition

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1's polymer propagator `S_y(Z, A)` at a complex connection**: the polymer propagator of
the blocked operator at the complex link field `z`, fine means `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` and FBM1's
penalty coefficients at `y` (mesh `a`), with the pure-gauge local operators of the real data as
references (`perturbedPolymerKernel`). -/
def blockedPropagatorC {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] [Fintype B₁] (β : (Fin (n + 1) → ZMod N) → B)
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (a b bL : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (Q' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
    (P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  perturbedPolymerKernel γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL (blockPenaltyCoeffs a b bL y)
    (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b bL y))
    X' Z

/-- **FBM1 Proposition 6.1 along a curve of complex connections**, `k ≥ 1`. In the setting of
`exists_perturbedPolymerKernel_spec` with FBM1's penalty coefficients (mesh `ℓ₁⁻¹`, `b = b_k`,
`b_L`), let `t ↦ z(t)` be a holomorphic curve of nowhere vanishing complex link fields and
`t ↦ 𝒬(t)`, `𝒬♯(t)` holomorphic block maps on an open set `U`, with `𝒬♯(t)` intertwining `γ₅`, the
compressed penalty pieces bounded by `q`, the chamber matrix of `z(t)` within `v₁` and the
penalty pieces of `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` within `v₂` of the real data, of range `(n + 1) L ℓ₁`. With
`v = v₁ + 4 ℓ₁⁻¹ b v₂`, if `2 v C ℓ₁ ≤ 1/2` and `2^(n+3) r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`, then
for the polymer propagators `S_y(Z, t)` of the blocked operator at `z(t)` (`blockedPropagatorC`)
and their local determinant terms `Ẽ(Z, t)`:

* `δZ(t) = det (b + b_L P_L - ℓ₁⁻¹ b² 𝒬 F_∞(t)⁻¹ 𝒬♯) = det (b + b_L P_L) exp (∑_Z Ẽ(Z, t))`;
* every `Ẽ(Z, ·)` is holomorphic on `U`;
* `|Ẽ(Z, t)| ≤ 2π ℓ₁⁻¹ b² q · #rows(Z) · 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b` on `U`.

The constants are those of `exists_parametrix_blockedChamberDirac`. -/
theorem exists_localDeterminant_blockedPropagatorC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b bL : ℝ} (hb : 0 < b) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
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
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Su P : Matrix (B₁ × s) (B₁ × s) ℂ), Su.IsHermitian → Su * Su = 1 → P.IsHermitian →
      P * P = P → Su * P = P * Su →
      ∀ (U : Set ℂ), IsOpen U →
      ∀ (z : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ),
      (∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U) → (∀ t ∈ U, ∀ l, z t l ≠ 0) →
      ∀ (Q : ℂ → Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
        (Q' : ℂ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ),
      (∀ i j, DifferentiableOn ℂ (fun t ↦ Q t i j) U) →
      (∀ i j, DifferentiableOn ℂ (fun t ↦ Q' t i j) U) →
      (∀ t ∈ U, ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) * Q' t = Q' t * Su) →
      ∀ q : ℝ, 0 ≤ q → (∀ t ∈ U, ∀ x i j, ‖(Q' t * penaltyPiece Su 1 P x * Q t) i j‖ ≤ q) →
      ∀ v₁ v₂ : ℝ,
      (∀ t ∈ U, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (z t) -
            chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u) : ℝ) ≤ v₁) →
      (∀ t ∈ U, ∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ t ∈ U, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t) a x e ≠ 0 →
        torusDist x.1.1 e.1.1 ≤ (n + 1) * (L * ℓ₁)) →
      (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b) * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b) * v₂)) * (C * ℓ₁) ≤
        1 / 2 →
      (∀ t ∈ U, ((b : ℂ) • 1 + (bL : ℂ) • P - Q t * (blockedChamberDiracC γ w ρ p
          (m + ρ / 2 * ∑ i, w i) (z t) (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t)
            (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ)))⁻¹ * ((((ℓ₁ : ℝ)⁻¹ * b ^ 2 : ℝ) : ℂ) • Q' t)).det =
        ((b : ℂ) • 1 + (bL : ℂ) • P).det * Complex.exp (∑ Z : Finset κ',
          localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) (Q t) (Q' t)
            (blockedPropagatorC γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL
              (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z))) ∧
      (∀ Z : Finset κ', DifferentiableOn ℂ (fun t ↦
        localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) (Q t) (Q' t)
          (blockedPropagatorC γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL
            (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z)) U) ∧
      ∀ Z : Finset κ', ∀ t ∈ U, ‖localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) (Q t) (Q' t)
          (blockedPropagatorC γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL
            (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z)‖ ≤
        2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q * (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_perturbedPolymerKernel_spec γ w ρ hn hγ
    hγγ hw hρ hw0 L hb.le (κ := b * bL / (b + bL)) (by positivity) (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁
    hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL
    hsmall Su P hSu hSuSu hP hPP hSP U hU z hz hz0 Q Q' hQ hQ' hS q hq0 hq v₁ v₂ hV₁ hV₂ hPs hvG
    hrq ↦ ?_⟩
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set v := v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b) * v₂ with hvdef
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hℓ : (0 : ℝ) ≤ (ℓ₁ : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := div_nonneg hϑ.le (Nat.cast_nonneg _)
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hw1 : ∀ i j, 1 ≤ ω i j := fun i j ↦
    one_le_expWeight hϑℓ (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hLℓ : (1 : ℝ) ≤ (n + 1) * (L * ℓ₁ : ℕ) := by
    have h1 : (1 : ℝ) ≤ ((L * ℓ₁ : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
    nlinarith
  -- the fine operator at `t` with penalty coefficients `c'`
  set F' : ℂ → (Bool × Bool → ℂ) → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := fun t c' ↦
    blockedChamberDiracC γ w ρ p Mm (z t) (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t) c' with hF'def
  -- the spec at every point of `U` and admissible coefficients
  have hgo := fun (t : ℂ) (ht : t ∈ U) (c' : Bool × Bool → ℂ)
      (h1 : ∀ a, ‖c' a‖ ^ 2 ≤ b / ℓ₁ * (c' a).re) (h2 : ∀ σ, 0 ≤ (c' (σ, false)).re)
      (h3 : ∀ σ, b * bL / (b + bL) / ℓ₁ ≤ (c' (σ, true)).re) ↦
    hspec N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c' h1 h2 h3 m hm0 hm1 sc K hNK hK hsc κ' X'
      Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall (F' t c') v
      (weightedRowNorm_blockedChamberDiracC_sub_le γ w ρ p Mm (z t) u (hV₁ t ht) (hV₂ t ht)
        fun a ↦ by
          have hre := Complex.re_le_norm (c' a)
          have h0 := norm_nonneg (c' a)
          have h1a := h1 a
          rw [div_eq_inv_mul] at h1a
          nlinarith [mul_nonneg hℓ hb.le])
      (fun x e hxe ↦ torusDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ Mm hp
        (by exact_mod_cast hLℓ) (hPs t ht) hxe |>.trans (le_of_eq (by ring)))
      hvG hrq
  have hbounds := blockPenaltyCoeffs_bounds hℓ hb hbL
  have hy := fun (t : ℂ) (ht : t ∈ U) (y : ℝ) ↦ hgo t ht (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)
    (fun x ↦ by rw [div_eq_inv_mul]; exact (hbounds y).1 x) (hbounds y).2.1
    (fun σ ↦ by rw [div_eq_inv_mul]; exact (hbounds y).2.2 σ)
  have hinf := fun (t : ℂ) (ht : t ∈ U) ↦ hgo t ht (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))
    (fun _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.ofReal_re]
      rw [div_eq_inv_mul]; nlinarith [mul_nonneg hℓ hb.le])
    (fun _ ↦ by rw [Complex.ofReal_re]; positivity)
    (fun _ ↦ by
      rw [Complex.ofReal_re, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ hℓ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hb hbL])
  have hab2 : (0 : ℝ) ≤ (ℓ₁ : ℝ)⁻¹ * b ^ 2 := by positivity
  have hcont : ∀ x, Continuous fun y ↦ blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y x :=
    continuous_blockPenaltyCoeffs _ hb hbL.le
  -- the majorant constants
  set Cp : ℝ := 2 ^ (n + 3) * (C * ℓ₁) with hCp
  set qp : ℝ := 2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) with hqpdef
  have hqp : qp ≤ 1 / 2 := by
    have hrK : 1 ≤ r ^ Kc := one_le_pow₀ hr
    rcases le_or_gt 0 qp with h | h
    · calc qp ≤ r ^ Kc * qp := le_mul_of_one_le_left h hrK
        _ = 2 ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) := by rw [hqpdef]; ring
        _ ≤ 1 / 2 := hrq
    · linarith
  have hqp1 : qp.toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]
    linarith
  -- the propagators: measurable in `y`, summable, entry sums
  set G : Finset κ' → ℂ → ℝ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := fun Z t ↦
    blockedPropagatorC γ w ρ p β β₁ Mm sc u g Γ φ₁' φ₁ φL (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z
    with hGdef
  have hPm : ∀ t ∈ U, ∀ y : ℝ, weightedRowNorm ω (∑ k, (perturbedParametrixPiece γ w ρ p β β₁ Mm
      sc u g Γ φ₁' φ₁ φL (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)
        (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)) k).map (‖·‖)) ≤ Cp.toNNReal :=
    fun t ht y ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hy t ht y).2.2.1
  have hv0 : ∀ t ∈ U, 0 ≤ v := fun t ht ↦ by
    have h1 := (NNReal.coe_nonneg _).trans (hV₁ t ht)
    have h2 := (NNReal.coe_nonneg _).trans (hV₂ t ht (true, true))
    rw [hvdef]
    positivity
  have hTm : ∀ t ∈ U, ∀ y : ℝ, weightedRowNorm ω (∑ k, (perturbedParametrixDefect γ w ρ p β β₁
      Mm sc u g Γ φ₁' φ₁ φL (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)
        (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)) k).map (‖·‖)) ≤ qp.toNNReal :=
    fun t ht y ↦ (Real.le_toNNReal_iff_coe_le (by have := hv0 t ht; rw [hqpdef]; positivity)).2
      (hy t ht y).2.2.2.1
  have hsumm : ∀ t ∈ U, ∀ (y : ℝ) (Z : Finset κ'),
      Summable fun ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        if X' (ω'.2 0) ∪ walkSupport X' ω'.2 = Z then
          (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
            (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
            walkProd (perturbedParametrixPiece γ w ρ p β β₁ Mm sc u g Γ φ₁' φ₁ φL
              (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)))
            (perturbedParametrixDefect γ w ρ p β β₁ Mm sc u g Γ φ₁' φ₁ φL
              (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)))
            ω'.2 else 0 := fun t ht y Z ↦
    summable_polymerKernel hω0 hωm _ 1 _ _ (by simpa only [Matrix.one_mul] using hPm t ht y)
      (hTm t ht y) hqp1 Z
  have hFc : ∀ t, Continuous fun y ↦ F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) := fun t ↦
    continuous_blockedChamberDiracC_comp γ w ρ p Mm (z t) _ _ _ hcont
  have hGm : ∀ Z, ∀ t ∈ U, Measurable (G Z t) := fun Z t ht ↦
    measurable_polymerKernel _ 1 (measurable_perturbedParametrixPiece γ w ρ p β β₁ Mm sc u g Γ φ₁'
      φ₁ φL hcont (hFc t)) (measurable_perturbedParametrixDefect γ w ρ p β β₁ Mm sc u g Γ φ₁' φ₁ φL
      hcont (hFc t)) Z fun y ↦ hsumm t ht y Z
  set T : Finset κ' → ℝ := fun Z ↦ #(blockedRowSupport (s := s) (N := N) sc X' Z) *
    (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z) with hTdef
  have hT : ∀ Z, ∀ t ∈ U, ∀ y : ℝ, 0 < y → ∑ i, ∑ j, ‖G Z t y i j‖ ≤ T Z := fun Z t ht y _ ↦
    (sum_sum_norm_le_card_mul_weightedRowNorm hw1 _ fun i j h ↦
      mem_blockedRowSupport_of_perturbedPolymerKernel_apply_ne_zero γ w ρ p β β₁ Mm sc u g Γ φ₁'
        φ₁ φL _ _ X' Z h).trans
      (mul_le_mul_of_nonneg_left ((hy t ht y).2.2.2.2.1 Z) (Nat.cast_nonneg _))
  refine ⟨fun t ht ↦ ?_, fun Z ↦ ?_, fun Z t ht ↦ ?_⟩
  · have hFinf : IsUnit (F' t (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))).det :=
      (isUnit_iff_isUnit_det _).1 (hinf t ht).1
    have hFy : ∀ y : ℝ, 0 ≤ y → IsUnit (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)).det :=
      fun y _ ↦ (isUnit_iff_isUnit_det _).1 (hy t ht y).1
    have hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ (Finset.univ : Finset (Finset κ')), G Z t y =
        (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))⁻¹ := fun y _ ↦ by
      rw [nonsing_inv_eq_ringInverse]
      exact (hy t ht y).2.2.2.2.2
    exact det_coarse_eq_mul_exp_sum_localDeterminantC γ w ρ p Mm (z t) hb hbL.le (ℓ₁ : ℝ)⁻¹
      (hS t ht) hSu hSuSu hP hPP hSP hFinf hFy hq0 (hq t ht) Finset.univ hsum
      (fun Z _ ↦ hGm Z t ht) T (fun Z _ ↦ hT Z t ht)
  · refine differentiableOn_localDeterminant hU hSu hSuSu hP hPP hSP hb hbL.le _ hQ hQ'
      (fun y _ i j ↦ ?_) (hGm Z) hq0 hq (hT Z)
    have hPd : ∀ i j, DifferentiableOn ℂ (fun t ↦ (Q' t * Q t) i j) U :=
      differentiableOn_mul_apply hQ' hQ
    have hPLd : ∀ i j, DifferentiableOn ℂ (fun t ↦ (Q' t * P * Q t) i j) U :=
      differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (B := fun _ ↦ P) hQ'
        (fun _ _ ↦ differentiableOn_const _) i j) hQ
    exact differentiableOn_perturbedPolymerKernel_apply γ w ρ p β β₁ Mm sc u g Γ φ₁' φ₁ φL _ hU
      (F' := fun t ↦ F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))
      (differentiableOn_blockedChamberDiracC_apply γ w ρ p Mm hz hz0 _ hPd hPLd _)
      (fun t ht ↦ (hy t ht y).2.1) hω0 hωm (fun t ht ↦ hPm t ht y) (fun t ht ↦ hTm t ht y)
      hqp1 X' Z i j
  · exact norm_localDeterminant_le hSu hSuSu hP hPP hSP hb hbL.le hab2 hq0 (hq t ht) (G Z t)
      fun y hy0 ↦ hT Z t ht y hy0

end Proposition

end AffineSignedPerm
