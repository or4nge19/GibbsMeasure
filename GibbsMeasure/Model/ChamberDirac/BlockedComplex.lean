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

* `torusDist_le_one_of_chamberDiracC_apply_ne_zero`: the complex chamber Dirac matrix
  (`chamberDiracC_apply`) has range one on the torus; `coe_weightedRowNorm_chamberDiracC_sub_le`:
  a change of the last-bond phases by at most `ε` changes it by at most `e^α ε h` in the weighted
  row norm (the distance `v₁` to a real link field); `coe_weightedRowNorm_blockMeanUnits_sub_le`: a
  change of the complex block phase ratios by at most `δ` changes a block mean by at most `K δ`.
* `differentiableOn_chamberDiracC_apply`, `differentiableOn_blockedChamberDiracC_apply`: along a
  holomorphic, nowhere vanishing curve `t ↦ z(t)` of complex link fields and holomorphic fine
  means `P₁(t)`, `P_L(t)`, the entries of the blocked operator are holomorphic; so are its folds
  (`differentiableOn_chartFoldLinkField_apply`, `chartFoldLinkField_ne_zero`).
* `differentiableOn_blockAverageUnits_apply`, `differentiableOn_blockLiftUnits_apply`,
  `differentiableOn_blockMeanUnits_apply`: the block maps of holomorphic unit phases.
* `weightedRowNorm_blockedChamberDiracC_sub_le`,
  `torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero`: the distance to a real blocked operator
  is at most `v₁ + 4 e v₂` (chamber matrices within `v₁`, penalty pieces within `v₂`, coefficients
  at most `e`), and the sup range is that of the penalty pieces.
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

/-! ### Block maps of holomorphic phases -/

section Units

variable {V B s : Type*} [Fintype V] [DecidableEq B] [DecidableEq s] {U : Set ℂ}
  {ψ : ℂ → V → ℂˣ}

omit [Fintype V] [DecidableEq B] [DecidableEq s] in
/-- The inverse of a holomorphic unit phase is holomorphic. -/
theorem differentiableOn_coe_inv_units (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U)
    (v : V) : DifferentiableOn ℂ (fun t ↦ (((ψ t v)⁻¹ : ℂˣ) : ℂ)) U := by
  have h : (fun t ↦ (((ψ t v)⁻¹ : ℂˣ) : ℂ)) = fun t ↦ (ψ t v : ℂ)⁻¹ :=
    funext fun t ↦ Units.val_inv_eq_inv_val _
  rw [h]
  exact (hψ v).inv fun t _ ↦ (ψ t v).ne_zero

theorem differentiableOn_blockAverageUnits_apply (β : V → B)
    (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U) (a : B × s) (b : V × s) :
    DifferentiableOn ℂ (fun t ↦ blockAverageUnits (s := s) β (ψ t) a b) U := by
  simp only [blockAverageUnits, Matrix.of_apply]
  split_ifs
  · exact (hψ b.1).mul_const _
  · exact differentiableOn_const _

omit [Fintype V] in
theorem differentiableOn_blockLiftUnits_apply (β : V → B)
    (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U) (a : V × s) (b : B × s) :
    DifferentiableOn ℂ (fun t ↦ blockLiftUnits (s := s) β (ψ t) a b) U := by
  simp only [blockLiftUnits, Matrix.of_apply]
  split_ifs
  · exact differentiableOn_coe_inv_units hψ a.1
  · exact differentiableOn_const _

theorem differentiableOn_blockMeanUnits_apply (β : V → B)
    (hψ : ∀ v, DifferentiableOn ℂ (fun t ↦ (ψ t v : ℂ)) U) (a b : V × s) :
    DifferentiableOn ℂ (fun t ↦ blockMeanUnits (s := s) β (ψ t) a b) U := by
  simp only [blockMeanUnits, Matrix.of_apply]
  split_ifs
  · exact ((differentiableOn_coe_inv_units hψ a.1).mul (hψ b.1)).mul_const _
  · exact differentiableOn_const _

end Units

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

/-- **The sup range of the blocked operator at a complex connection**: if the penalty pieces have
sup range `R ≥ 1`, so does the blocked operator. -/
theorem torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {z : CubicalCell (Fin (n + 1) → ZMod N)
      (Fin (n + 1)) 1 → ℂ}
    {S P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {c : Bool × Bool → ℂ}
    {R : ℕ} (hR : 1 ≤ R)
    (hPs : ∀ a x e, penaltyPiece S P₁ P_L a x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ R)
    {x e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : blockedChamberDiracC γ w ρ p M z S P₁ P_L c x e ≠ 0) :
    ZMod.torusSupDist x.1.1 e.1.1 ≤ R := by
  rw [blockedChamberDiracC, Matrix.add_apply] at h
  by_cases hD : chamberDiracC p γ w ρ M z x e = 0
  · rw [hD, zero_add, Matrix.sum_apply] at h
    obtain ⟨a, -, ha⟩ := exists_ne_zero_of_sum_ne_zero h
    rw [Matrix.smul_apply, smul_eq_mul] at ha
    exact hPs a x e (right_ne_zero_of_mul ha)
  · have h1 : (ZMod.torusSupDist x.1.1 e.1.1 : ℝ) ≤ 1 := (torusSupDist_le_torusDist _ _).trans
      (torusDist_le_one_of_chamberDiracC_apply_ne_zero γ w ρ M hp hD)
    exact (by exact_mod_cast h1 : ZMod.torusSupDist x.1.1 e.1.1 ≤ 1).trans hR

/-- **The penalty pieces of block-local means are block local**: if the means `Q₁`, `Q_L` join
only spinors over one block of `β`, so does every penalty piece with the spin matrix `1 ⊗ Γ`. -/
theorem eq_of_penaltyPiece_ne_zero {V B : Type*} [Fintype V] [DecidableEq V] {β : V → B}
    (Γ : Matrix s s ℂ) {Q₁ Q_L : Matrix (V × s) (V × s) ℂ}
    (h₁ : ∀ a b, Q₁ a b ≠ 0 → β a.1 = β b.1) (hL : ∀ a b, Q_L a b ≠ 0 → β a.1 = β b.1)
    (k : Bool × Bool) {a b : V × s}
    (h : penaltyPiece ((1 : Matrix V V ℂ) ⊗ₖ Γ) Q₁ Q_L k a b ≠ 0) : β a.1 = β b.1 := by
  rw [penaltyPiece, Matrix.mul_apply] at h
  obtain ⟨e, -, he⟩ := exists_ne_zero_of_sum_ne_zero h
  have hE : a.1 = e.1 := by
    by_contra hne
    apply he
    have h0 : ((1 / 2 : ℂ) • (1 + (if k.1 then (1 : ℂ) else -1) •
        ((1 : Matrix V V ℂ) ⊗ₖ Γ))) a e = 0 := by
      rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply]
      change (1 / 2 : ℂ) • ((1 : Matrix (V × s) (V × s) ℂ) (a.1, a.2) (e.1, e.2) +
        (if k.1 then (1 : ℂ) else -1) • ((1 : Matrix V V ℂ) ⊗ₖ Γ) (a.1, a.2) (e.1, e.2)) = 0
      rw [kronecker_apply, one_apply_ne hne, one_apply_ne fun h ↦ hne (Prod.ext_iff.1 h).1]
      simp
    rw [h0, zero_mul]
  have hY := right_ne_zero_of_mul he
  rw [hE]
  split_ifs at hY
  · exact hL e b hY
  · rw [Matrix.sub_apply] at hY
    by_cases h1 : Q₁ e b = 0
    · rw [h1, zero_sub, neg_ne_zero] at hY
      exact hL e b hY
    · exact h₁ e b h1

end BlockedTorus

/-! ### Holomorphy of the polymer propagators -/

section Polymer

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  {N K : ℕ} [NeZero N] [NeZero K] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)

/-- **The polymer propagators of a holomorphic perturbation are holomorphic**: along a curve
`t ↦ F'(t)` with holomorphic entries on the open set `U`, holomorphic auxiliary operators
`t ↦ R(t)`, invertible local operators, and
majorants of the local pieces and defects bounded by `C` and `q < 1` uniformly on `U` (the
conclusions of `exists_perturbedPolymerKernel_spec`), every entry of every polymer propagator
`S'(Z)(t)` is holomorphic on `U`. -/
theorem differentiableOn_perturbedPolymerKernel_apply {U : Set ℂ} (hU : IsOpen U)
    {F' : ℂ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF' : ∀ i j, DifferentiableOn ℂ (fun t ↦ F' t i j) U)
    {R : ℂ → (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : ∀ k i j, DifferentiableOn ℂ (fun t ↦ R t k i j) U)
    (hloc : ∀ t ∈ U, ∀ k, IsUnit (perturbedLocalOperator L ℓ₁ J sc (R t) (F' t) k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixPiece L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k, (perturbedParametrixDefect L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤
        q)
    (hq : q < 1) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ perturbedPolymerKernel L ℓ₁ J sc (R t) (F' t) X' Z a b) U := by
  have hcst : ∀ {l m : Type _} (A : Matrix l m ℂ) i j,
      DifferentiableOn ℂ (fun _ : ℂ ↦ A i j) U := fun A i j ↦ differentiableOn_const _
  have hcst' := @hcst
  -- the local operators are holomorphic, hence so are their inverses
  have hL : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedLocalOperator L ℓ₁ J sc (R t) (F' t) k i j) U := fun k i j ↦ by
    simp only [perturbedLocalOperator, localOfRef, Matrix.add_apply, rowRestrict_apply,
      Matrix.sub_apply]
    refine (hR k i j).add ?_
    split_ifs
    · exact (differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst' _) hF' i j)
        (hcst' _) i j).sub (hR k i j)
    · exact differentiableOn_const _
  have hG : ∀ k i j, DifferentiableOn ℂ (fun t ↦ chartInverse
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperator L ℓ₁ J sc (R t) (F' t) k) i j) U := fun k i j ↦ by
    simp only [chartInverse]
    exact differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst _)
      (differentiableOn_ringInverse_apply (hL k) fun t ht ↦ hloc t ht k) i j) (hcst _) i j
  have hPd : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedParametrixPiece L ℓ₁ J sc (R t) (F' t) k i j) U :=
    fun k i j ↦ differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (hcst _) (hG k) i j) (hcst _) i j
  have hTd : ∀ k i j, DifferentiableOn ℂ (fun t ↦
      perturbedParametrixDefect L ℓ₁ J sc (R t) (F' t) k i j) U := by
    intro k i j
    refine differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (fun i j ↦ ?_) (hG k)
      i j) (hcst _) i j
    simp only [Ring.lie_def, Matrix.sub_apply]
    exact (differentiableOn_mul_apply (hcst _) hF' i j).sub
      (differentiableOn_mul_apply hF' (hcst _) i j)
  have hP1 : ∀ t ∈ U, weightedRowNorm ω (∑ k, ((1 : Matrix (((Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1))) × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
      perturbedParametrixPiece L ℓ₁ J sc (R t) (F' t) k).map (‖·‖)) ≤ C :=
    fun t ht ↦ by simpa only [Matrix.one_mul] using hP t ht
  exact differentiableOn_polymerKernel_apply (D := fun _ ↦ 1)
    (P := fun t ↦ perturbedParametrixPiece L ℓ₁ J sc (R t) (F' t))
    (T := fun t ↦ perturbedParametrixDefect L ℓ₁ J sc (R t) (F' t))
    hU hω0 hωm _ (fun i j ↦ differentiableOn_const _) hPd hTd hP1 hT hq Z a b

end Polymer

/-! ### Measurability in the resolvent parameter and locality -/

section Measurable

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  {N K : ℕ} [NeZero N] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
  {R : ℝ → (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
  {F' : ℝ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}

theorem continuous_perturbedLocalOperator (hR : ∀ k, Continuous fun y ↦ R y k)
    (hF' : Continuous F') (k : Fin (n + 1) → ZMod K) :
    Continuous fun y ↦ perturbedLocalOperator L ℓ₁ J sc (R y) (F' y) k := by
  unfold perturbedLocalOperator localOfRef
  simp only [rowRestrict_eq_diagonal_mul]
  exact (hR k).add (continuous_const.matrix_mul (((continuous_const.matrix_mul hF').matrix_mul
    continuous_const).sub (hR k)))

theorem measurable_perturbedParametrixPiece (hR : ∀ k, Continuous fun y ↦ R y k)
    (hF' : Continuous F') (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ perturbedParametrixPiece L ℓ₁ J sc (R y) (F' y) k := by
  unfold perturbedParametrixPiece chartInverse
  exact (measurable_const.matrix_mul ((measurable_const.matrix_mul
    (continuous_perturbedLocalOperator L ℓ₁ J sc hR hF'
      k).measurable.matrix_ringInverse).matrix_mul measurable_const)).matrix_mul measurable_const

theorem measurable_perturbedParametrixDefect (hR : ∀ k, Continuous fun y ↦ R y k)
    (hF' : Continuous F') (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ perturbedParametrixDefect L ℓ₁ J sc (R y) (F' y) k := by
  unfold perturbedParametrixDefect chartInverse
  have hlie : Continuous fun y ↦ ⁅cutoffMatrix (s := s) (N := N) sc k, F' y⁆ := by
    simp only [Ring.lie_def]
    exact (continuous_const.mul hF').sub (hF'.mul continuous_const)
  exact (hlie.measurable.matrix_mul ((measurable_const.matrix_mul
    (continuous_perturbedLocalOperator L ℓ₁ J sc hR hF'
      k).measurable.matrix_ringInverse).matrix_mul measurable_const)).matrix_mul measurable_const

/-- **The perturbed polymer propagators live on their rows**: a nonzero entry of `S'(Z)` lies in a
row of `blockedRowSupport sc X' Z`. -/
theorem mem_blockedRowSupport_of_perturbedPolymerKernel_apply_ne_zero [NeZero K]
    {κ' : Type*} [DecidableEq κ']
    (R' : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (A : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : perturbedPolymerKernel L ℓ₁ J sc R' A X' Z i j ≠ 0) :
    i ∈ blockedRowSupport (s := s) sc X' Z := by
  obtain ⟨k, hk, hc⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (sc := sc) (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
      (perturbedLocalOperator L ℓ₁ J sc R' A k)) (A := A) X' Z h).1
  classical
  simp only [blockedRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, hk, hc⟩

end Measurable

/-! ### Rows along a chart at complex data -/

section RowTransport

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  [Fintype X] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s] {e : Y → X} {W : Finset Y}
  {he : Set.InjOn e W}

/-- **The rows of the complex chamber Dirac matrix transport along a chart**: at a spinor `i` over
a site of the window whose neighbours lie in the window over the neighbours of its image, with the
same complex bond phases, the row of `𝒟_z'` on `Y` is the row of `𝒟_z` on `X` restricted along the
chart (the complex form of `chamberDirac_row_eq_mul_toMatrix_symm`). -/
theorem chamberDiracC_row_eq_mul_toMatrix_symm (p : (Fin (n + 1) → ℤ) →+ X)
    (q : (Fin (n + 1) → ℤ) →+ Y) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ)
    {i : (Y × SignedPerm (Fin (n + 1))) × s} (hi : i.1.1 ∈ W)
    (hnb : ∀ t, (chamberNeighbor q i.1 t).1 ∈ W ∧
      e (chamberNeighbor q i.1 t).1 = (chamberNeighbor p (e i.1.1, i.1.2) t).1)
    (hph : ∀ t, bondPhaseC q z' i.1 t = bondPhaseC p z (e i.1.1, i.1.2) t)
    (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    chamberDiracC q γ w ρ M z' i j = (chamberDiracC p γ w ρ M z *
      (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j := by
  rw [mul_toMatrix_symm_chartPEquiv_apply]
  by_cases hj : j.1.1 ∈ W
  · simp only [hj, ↓reduceIte]
    rw [chamberDiracC_apply, chamberDiracC_apply]
    have hdiag : i = j ↔ chartIndex e i = chartIndex e j :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ injOn_chartIndex he (by simp [hi]) (by simp [hj]) h⟩
    have hnbr : ∀ t, chamberNeighbor q i.1 t = j.1 ↔
        chamberNeighbor p (chartIndex e i).1 t = (chartIndex e j).1 := fun t ↦ by
      simp only [chartIndex, Prod.ext_iff, chamberNeighbor_snd]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hnb t).2.symm.trans (congrArg e h1), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨he (hnb t).1 hj ((hnb t).2.trans h1), h2⟩
    congr 1
    · exact if_congr hdiag rfl rfl
    · exact Finset.sum_congr rfl fun t _ ↦ if_congr (hnbr t) (by rw [hph t]; rfl) rfl
  · simp only [hj, ↓reduceIte]
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    have hnbr : ∀ t, chamberNeighbor q i.1 t ≠ j.1 := fun t h ↦ hj (h ▸ (hnb t).1)
    simp [chamberDiracC_apply, hij, hnbr]

/-- **The rows of the complex blocked chamber operator transport along a chart** if those of the
chamber Dirac matrix and of the two means do. -/
theorem blockedChamberDiracC_row_eq_mul_toMatrix_symm (p : (Fin (n + 1) → ℤ) →+ X)
    (q : (Fin (n + 1) → ℤ) →+ Y) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (z' : CubicalCell Y (Fin (n + 1)) 1 → ℂ)
    (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₁' P_L' : Matrix ((Y × SignedPerm (Fin (n + 1))) × s)
      ((Y × SignedPerm (Fin (n + 1))) × s) ℂ}
    (c : Bool × Bool → ℂ) {i : (Y × SignedPerm (Fin (n + 1))) × s} (hi : i.1.1 ∈ W)
    (hnb : ∀ t, (chamberNeighbor q i.1 t).1 ∈ W ∧
      e (chamberNeighbor q i.1 t).1 = (chamberNeighbor p (e i.1.1, i.1.2) t).1)
    (hph : ∀ t, bondPhaseC q z' i.1 t = bondPhaseC p z (e i.1.1, i.1.2) t)
    (h₁ : ∀ α j, P₁' (i.1, α) j = (P₁ * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ)
      ((e i.1.1, i.1.2), α) j)
    (hL : ∀ α j, P_L' (i.1, α) j = (P_L * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ)
      ((e i.1.1, i.1.2), α) j) (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    blockedChamberDiracC γ w ρ q M z' (1 ⊗ₖ Γ) P₁' P_L' c i j =
      (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) P₁ P_L c *
        (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j := by
  rw [blockedChamberDiracC, blockedChamberDiracC, Matrix.add_mul, Matrix.add_apply,
    Matrix.add_apply,
    chamberDiracC_row_eq_mul_toMatrix_symm (he := he) p q γ w ρ M z z' hi hnb hph j,
    Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
    penaltyPiece_row_eq_mul_toMatrix_symm (he := he) Γ i h₁ hL k j]

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] in
/-- **The rows of a block pullback transport along a chart**: if `P` joins no two blocks of `β`,
the site map `e'` is `e` on the window, the block of `i` lies in the window and corresponds there
to the block of its image, then the row of the block pullback of `P` at `i` is the row of `P`
restricted along the chart. -/
theorem blockPullback_row_eq_mul_toMatrix_symm {B B' : Type*} [DecidableEq B']
    {e' : Y → X} (he' : ∀ y ∈ W, e' y = e y) (β : X → B) (β' : Y → B')
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hP : ∀ a b, P a b ≠ 0 → β a.1.1 = β b.1.1) {i : (Y × SignedPerm (Fin (n + 1))) × s}
    (hi : i.1.1 ∈ W) (hβ : ∀ y ∈ W, β' i.1.1 = β' y ↔ β (e i.1.1) = β (e y))
    (hβW : ∀ y, β' i.1.1 = β' y → y ∈ W) (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    blockPullback e' β' P i j =
      (P * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j := by
  rw [blockPullback_apply, mul_toMatrix_symm_chartPEquiv_apply]
  have hci : chartIndex e' i = chartIndex e i := by simp [chartIndex, he' _ hi]
  by_cases hj : j.1.1 ∈ W
  · have hcj : chartIndex e' j = chartIndex e j := by simp [chartIndex, he' _ hj]
    simp only [hj, ↓reduceIte, hci, hcj]
    split_ifs with hb
    · rfl
    · by_contra h
      exact hb ((hβ _ hj).2 (hP _ _ (Ne.symm h)))
  · simp only [hj, ↓reduceIte]
    split_ifs with hb
    · exact absurd (hβW _ hb) hj
    · rfl

end RowTransport

/-! ### The local operators at complex data -/

section Chart

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- The fold of a `U(1)` link field, as complex numbers, is the fold of its complex values. -/
theorem coe_chartFoldLinkField {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    (a J sc : ℕ) (k : Fin (n + 1) → ZMod K) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    (fun b ↦ ((chartFoldLinkField q a J sc k u b : Circle) : ℂ)) =
      chartFoldLinkField q a J sc k fun b ↦ (u b : ℂ) := by
  funext b
  simp only [chartFoldLinkField]
  split_ifs <;> simp

/-- **The fold keeps complex link fields close along its images**: if `z` and its inverse are
within `ε` of `z'` and its inverse on the links based at the images of the fold, so are their
folds (closeness on every link: `chartFoldLinkField_near`). -/
theorem chartFoldLinkField_near_of_fold {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) (a J sc : ℕ) (k : Fin (n + 1) → ZMod K)
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ y μ, ‖z (linkEquiv (chartSite p a J sc k (chartFold a J y), μ)) -
          z' (linkEquiv (chartSite p a J sc k (chartFold a J y), μ))‖ ≤ ε ∧
        ‖(z (linkEquiv (chartSite p a J sc k (chartFold a J y), μ)))⁻¹ -
          (z' (linkEquiv (chartSite p a J sc k (chartFold a J y), μ)))⁻¹‖ ≤ ε)
    (l : CubicalCell (Fin (n + 1) → ZMod (chartSide a J)) (Fin (n + 1)) 1) :
    ‖chartFoldLinkField p a J sc k z l - chartFoldLinkField p a J sc k z' l‖ ≤ ε ∧
      ‖(chartFoldLinkField p a J sc k z l)⁻¹ - (chartFoldLinkField p a J sc k z' l)⁻¹‖ ≤ ε := by
  simp only [chartFoldLinkField]
  split_ifs
  · exact h _ _
  · rw [inv_inv, inv_inv]
    exact (h _ _).symm
  · simp [hε]

/-- **The fold keeps complex link fields close**: if `z` and its inverse are within `ε` of `z'`
and its inverse link by link, so are their folds (`chartFoldLinkField_near_of_fold` on every
link). -/
theorem chartFoldLinkField_near {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    (a J sc : ℕ) (k : Fin (n + 1) → ZMod K) {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ l, ‖z l - z' l‖ ≤ ε ∧ ‖(z l)⁻¹ - (z' l)⁻¹‖ ≤ ε)
    (l : CubicalCell (Fin (n + 1) → ZMod (chartSide a J)) (Fin (n + 1)) 1) :
    ‖chartFoldLinkField q a J sc k z l - chartFoldLinkField q a J sc k z' l‖ ≤ ε ∧
      ‖(chartFoldLinkField q a J sc k z l)⁻¹ - (chartFoldLinkField q a J sc k z' l)⁻¹‖ ≤ ε :=
  chartFoldLinkField_near_of_fold q a J sc k hε (fun _ _ ↦ h _) l

/-- **The fold of a holomorphic curve of nowhere vanishing complex link fields is
holomorphic.** -/
theorem differentiableOn_chartFoldLinkField_apply {X : Type*} [AddCommGroup X]
    (q : (Fin (n + 1) → ℤ) →+ X) (a J sc : ℕ) (k : Fin (n + 1) → ZMod K) {U : Set ℂ}
    {z : ℂ → CubicalCell X (Fin (n + 1)) 1 → ℂ} (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U)
    (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0)
    (l : CubicalCell (Fin (n + 1) → ZMod (chartSide a J)) (Fin (n + 1)) 1) :
    DifferentiableOn ℂ (fun t ↦ chartFoldLinkField q a J sc k (z t) l) U := by
  simp only [chartFoldLinkField]
  split_ifs
  · exact hz _
  · exact (hz _).inv fun t ht ↦ hz0 t ht _
  · exact differentiableOn_const _

/-- The fold of a nowhere vanishing complex link field vanishes nowhere. -/
theorem chartFoldLinkField_ne_zero {X : Type*} [AddCommGroup X] (q : (Fin (n + 1) → ℤ) →+ X)
    (a J sc : ℕ) (k : Fin (n + 1) → ZMod K) {z : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz0 : ∀ l, z l ≠ 0) (l : CubicalCell (Fin (n + 1) → ZMod (chartSide a J)) (Fin (n + 1)) 1) :
    chartFoldLinkField q a J sc k z l ≠ 0 := by
  simp only [chartFoldLinkField]
  split_ifs
  · exact hz0 _
  · exact inv_ne_zero (hz0 _)
  · exact one_ne_zero

/-- **Close link fields have close bond phases.** -/
theorem norm_bondPhaseC_sub_le {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ l, ‖z l - z' l‖ ≤ ε ∧ ‖(z l)⁻¹ - (z' l)⁻¹‖ ≤ ε) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : ‖bondPhaseC p z x i - bondPhaseC p z' x i‖ ≤ ε := by
  unfold bondPhaseC
  split_ifs
  · exact (h _).1
  · exact (h _).2
  · simp [hε]

/-- **The local operator of a corner at complex data** (FBM1 §3.3, `F_y(A^W)` at a complex
connection): the blocked chamber operator of the auxiliary torus at the complex link field
pulled back by the fold and the block pullbacks of the means `P₁`, `P_L` along
`chartSite ∘ chartFold`. At `U(1)` data it is `chartBlockedChamberDirac`
(`chartBlockedChamberDiracC_coe`); it is a function of the complex data alone. -/
def chartBlockedChamberDiracC (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (J sc : ℕ)
    (k : Fin (n + 1) → ZMod K) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (Γ : Matrix s s ℂ)
    (P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (c : Bool × Bool → ℂ) :
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  blockedChamberDiracC γ w ρ (ZMod.torusCast (chartSide (L * ℓ₁) J)) M
    (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k z) (1 ⊗ₖ Γ)
    (blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
      (fun y ν ↦ (y ν).val / (L * ℓ₁)) P₁)
    (blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
      (fun y ν ↦ (y ν).val / (L * ℓ₁)) P_L) c

variable {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁] {k : Fin (n + 1) → ZMod K}

/-- **At `U(1)` data the complex local operator is the real one.** -/
theorem chartBlockedChamberDiracC_coe {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ : IsTorusBlocks (L * ℓ₁) β) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (M : ℝ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (Γ : Matrix s s ℂ) (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (c : Bool × Bool → ℂ) :
    chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k (fun b ↦ (u b : ℂ)) Γ
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c =
      chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c := by
  rw [chartBlockedChamberDirac_eq_blockPullback γ w ρ hβ hβ₁ (by omega), chartBlockedChamberDiracC,
    ← coe_chartFoldLinkField, blockedChamberDiracC_coe]

/-- **The complex local operator is close to the real one**: if the complex link field and its
inverse are within `ε` of a `U(1)` link field link by link, the hops of the last bond have row
sums at most `h`, the penalty pieces of the means `P₁`, `P_L` are within `v₂` of the real ones in
the weighted row norm of the torus, and the penalty coefficients are at most `e`, the local
operators of a corner differ by at most `e^α ε h + 4 e v₂` in the weighted row norm of the
auxiliary torus. -/
theorem weightedRowNorm_chartBlockedChamberDiracC_sub_le {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ : IsTorusBlocks (L * ℓ₁) β) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (M : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle} {ε h : ℝ} (hε : 0 ≤ ε)
    (hh : 0 ≤ h) (hz : ∀ l, ‖z l - u l‖ ≤ ε ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
      ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    {c : Bool × Bool → ℂ} {v₂ e : ℝ}
    (hP : ∀ a, (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (penaltyPiece (1 ⊗ₖ Γ) P₁ P_L a - penaltyPiece (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂)
    (hc : ∀ a, ‖c a‖ ≤ e) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ×
          s ↦ torusDist x.1.1 x'.1.1))
        (chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c -
          chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c) : ℝ) ≤
      Real.exp α * (ε * h) + 4 * e * v₂ := by
  have hv₂ : 0 ≤ v₂ := (NNReal.coe_nonneg _).trans (hP (true, true))
  have he : 0 ≤ e := (norm_nonneg _).trans (hc (true, true))
  rcases isEmpty_or_nonempty s with hs | hs
  · exact coe_weightedRowNorm_le (by positivity) fun a ↦ (IsEmpty.false a.2).elim
  have hN : chartWidth (L * ℓ₁) J ≤ N := by
    have := chartWidth_add_eq (L * ℓ₁) J; omega
  rw [chartBlockedChamberDirac_eq_blockPullback γ w ρ hβ hβ₁ (by omega)]
  refine weightedRowNorm_blockedChamberDiracC_sub_le γ w ρ
    (ZMod.torusCast (chartSide (L * ℓ₁) J)) M
    (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k z)
    (chartFoldLinkField (ZMod.torusCast N) (L * ℓ₁) J sc k u) ?_ (fun a ↦ ?_) hc
  · rw [← chamberDiracC_coe, coe_chartFoldLinkField]
    exact coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ M (ZMod.torusCast_single _) hα hε
      (fun x ↦ norm_bondPhaseC_sub_le _ hε (chartFoldLinkField_near _ _ _ _ _ hε hz) x _) hhop
  · rw [penaltyPiece_blockPullback, penaltyPiece_blockPullback, ← blockPullback_sub]
    refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_blockPullback_le
      (fun y y' hyy' he' ↦ eq_of_chartFold_eq (fun ν ↦ congrFun hyy' ν)
        (injOn_chartSite (ZMod.torusCast_single N) (chartFold_mem_chartWindow hN y)
          (chartFold_mem_chartWindow hN y') he')) (fun i j hij ↦ ?_) _)) (hP a)
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left
      (torusDist_le_torusDist_chartSite_chartFold (by omega) fun ν ↦ congrFun hij ν) hα

omit [NeZero N] in
/-- **The complex local operator is holomorphic** along a holomorphic curve of nowhere vanishing
complex link fields and holomorphic means. -/
theorem differentiableOn_chartBlockedChamberDiracC_apply (M : ℝ) {U : Set ℂ}
    {z : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U) (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0)
    (Γ : Matrix s s ℂ)
    {P₁ P_L : ℂ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ i j, DifferentiableOn ℂ (fun t ↦ P₁ t i j) U)
    (hP_L : ∀ i j, DifferentiableOn ℂ (fun t ↦ P_L t i j) U) (c : Bool × Bool → ℂ)
    (a b : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k (z t) Γ (P₁ t) (P_L t) c a b) U := by
  have hbp : ∀ {P : ℂ → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ},
      (∀ i j, DifferentiableOn ℂ (fun t ↦ P t i j) U) → ∀ i j, DifferentiableOn ℂ (fun t ↦
        blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
          (fun y ν ↦ (y ν).val / (L * ℓ₁)) (P t) i j) U := fun hP i j ↦ by
    simp only [blockPullback_apply]
    split_ifs
    · exact hP _ _
    · exact differentiableOn_const _
  exact differentiableOn_blockedChamberDiracC_apply γ w ρ _ M
    (differentiableOn_chartFoldLinkField_apply _ _ _ _ _ hz hz0)
    (fun t ht ↦ chartFoldLinkField_ne_zero _ _ _ _ _ (hz0 t ht)) _ (hbp hP₁) (hbp hP_L) c a b

omit [NeZero N] in
/-- The complex local operator is continuous in its penalty coefficients. -/
theorem continuous_chartBlockedChamberDiracC_comp (M : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    (P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    {c : ℝ → Bool × Bool → ℂ} (hc : ∀ a, Continuous fun y ↦ c y a) :
    Continuous fun y ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L (c y) :=
  continuous_blockedChamberDiracC_comp γ w ρ _ M _ _ _ _ hc

omit [NeZero N] in
/-- **The complex bond phases of the folded link field at an interior site of the chamber** are
those of the link field at its image under the chart (the complex form of
`bondPhase_chartFoldLinkField_of_interior`). -/
theorem bondPhaseC_chartFoldLinkField_of_interior {a : ℕ} [NeZero a] (hN : chartWidth a J ≤ N)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    {y : Fin (n + 1) → ZMod (chartSide a J)}
    (hint : ∀ ν, 1 ≤ (y ν).val ∧ (y ν).val + 1 < chartWidth a J) (σ : SignedPerm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    bondPhaseC (ZMod.torusCast _) (chartFoldLinkField (ZMod.torusCast N) a J sc k z) (y, σ) t =
      bondPhaseC (ZMod.torusCast N) z (chartSite (ZMod.torusCast N) a J sc k y, σ) t := by
  have hsingle : ∀ (μ : Fin (n + 1)) (z : ℤ), |z| ≤ 1 → ∀ ν, |(z • Pi.single μ 1 :
      Fin (n + 1) → ℤ) ν| ≤ 1 := fun μ z hz ν ↦ by
    by_cases h : ν = μ
    · subst h; simpa using hz
    · simp [h]
  have hsub : ∀ μ, y - ZMod.torusCast _ (Pi.single μ 1) =
      y + ZMod.torusCast _ ((-1 : ℤ) • Pi.single μ 1) := fun μ ↦ by
    rw [map_zsmul, neg_one_zsmul, sub_eq_add_neg]
  have hsubN : ∀ μ, chartSite (ZMod.torusCast N) a J sc k y -
      ZMod.torusCast N (Pi.single μ 1) = chartSite (ZMod.torusCast N) a J sc k y +
        ZMod.torusCast N ((-1 : ℤ) • Pi.single μ 1) := fun μ ↦ by
    rw [map_zsmul, neg_one_zsmul, sub_eq_add_neg]
  have hm1 : |(-1 : ℤ)| ≤ 1 := by norm_num
  have hlt : ∀ ν, (y ν).val < chartWidth a J := fun ν ↦ by have := (hint ν).2; omega
  unfold bondPhaseC
  split_ifs
  · exact chartFoldLinkField_linkEquiv_of_lt _ _ hlt (hint _).2
  · set v : Fin (n + 1) → ℤ := (-1 : ℤ) • Pi.single (σ.right 0) 1 with hvdef
    have hv1 := hsingle (σ.right 0) _ hm1
    have hW' := add_torusCast_mem_chartWindow hN hint hv1
    rw [mem_chartWindow_iff hN] at hW'
    have hw : (chartWidth a J : ℤ) ≤ chartSide a J := by
      rw [chartSide_eq]; push_cast; linarith [Nat.cast_nonneg (α := ℤ) (chartWidth a J)]
    have e := val_add_torusCast (M := chartSide a J) (y := y) (v := v) (fun ν ↦
      ⟨(add_le_and_lt_of_interior hint hv1 ν).1,
        (add_le_and_lt_of_interior hint hv1 ν).2.trans_le hw⟩) (σ.right 0)
    have hval : ((y + ZMod.torusCast (chartSide a J) v) (σ.right 0)).val + 1 <
        chartWidth a J := by
      have h2 : ((y (σ.right 0)).val : ℤ) + 1 < chartWidth a J := by
        exact_mod_cast (hint (σ.right 0)).2
      have h3 : v (σ.right 0) = -1 := by simp [hvdef]
      have : (((y + ZMod.torusCast (chartSide a J) v) (σ.right 0)).val : ℤ) + 1 <
          chartWidth a J := by rw [e, h3]; linarith
      exact_mod_cast this
    rw [hsub, chartFoldLinkField_linkEquiv_of_lt _ _ hW' hval, chartSite_add_torusCast _ hint hv1,
      ← hsubN]
  · rfl

/-- **The rows at the interior of the chamber are rows of the operator along the chart, at
complex data** (FBM1 (local-right-identity) at a complex connection; the complex form of
`chartBlockedChamberDirac_row_eq`): if the means `P₁`, `P_L` join no two blocks of side `L ℓ₁`,
then at a spinor over a site of the chamber whose neighbours lie in the chamber the row of
`chartBlockedChamberDiracC` (`F_y(A^W)`) is the row of `blockedChamberDiracC` (`F_y(A)`)
restricted along the chart. -/
theorem chartBlockedChamberDiracC_row_eq {B : Type*}
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks (L * ℓ₁) β) (M : ℝ)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ a b, P₁ a b ≠ 0 → β a.1.1 = β b.1.1) (hP_L : ∀ a b, P_L a b ≠ 0 → β a.1.1 = β b.1.1)
    (c : Bool × Bool → ℂ)
    {x : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hint : ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) J)
    (j : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) :
    chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c x j =
      (blockedChamberDiracC γ w ρ (ZMod.torusCast N) M z (1 ⊗ₖ Γ) P₁ P_L c *
        (cornerChart (L * ℓ₁) J sc k).symm.toMatrix : Matrix _ _ ℂ)
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x) j := by
  obtain ⟨⟨y, σ⟩, α⟩ := x
  dsimp only at hint
  have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hN : chartWidth (L * ℓ₁) J ≤ N := by
    have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hyW : y ∈ chartWindow N (L * ℓ₁) J :=
    (mem_chartWindow_iff hN y).2 fun ν ↦ by have := (hint ν).2; omega
  have hpb : ∀ {P : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ},
      (∀ a b, P a b ≠ 0 → β a.1.1 = β b.1.1) → ∀ α' j',
      blockPullback (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)
        (fun y ν ↦ (y ν).val / (L * ℓ₁)) P ((y, σ), α') j' =
      (P * (cornerChart (L * ℓ₁) J sc k).symm.toMatrix : Matrix _ _ ℂ)
        ((chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k y, σ), α') j' := fun hP α' j' ↦
    blockPullback_row_eq_mul_toMatrix_symm
      (fun y' hy' ↦ by rw [Function.comp_apply, chartFold_of_mem hy']) β _ _ hP
      (i := ((y, σ), α')) hyW (fun _ hy' ↦ chart_block_iff hβ hLℓ dvd_rfl (by omega) hyW hy')
      (fun _ h ↦ mem_chartWindow_of_val_div_eq dvd_rfl hβ.1 hyW fun ν ↦ (congrFun h ν).symm) j'
  rw [chartBlockedChamberDiracC]
  exact blockedChamberDiracC_row_eq_mul_toMatrix_symm (ZMod.torusCast N) (ZMod.torusCast _) γ w ρ
    M z _ Γ c hyW (fun t ↦ chamberNeighbor_chartSite_of_interior hN hint σ t)
    (fun t ↦ bondPhaseC_chartFoldLinkField_of_interior hN z hint σ t) (hpb hP₁) (hpb hP_L) j

/-- **FBM1 §3.3 at complex data: the local operator of `F_y(A)` at a corner is `F_y(A^W)`**, so
the local inverse `res (perturbedLocalOperator)⁻¹ ext` is literally `S_□(A) = res F_y(A^W)⁻¹ ext`.
Every spinor over the cutoff `h_k` lies over a deep site of the chamber, where the rows of `F_y(A)`
along the chart are those of `F_y(A^W)` (`chartBlockedChamberDiracC_row_eq`), so the rows of
`F_y(A)` installed over the cutoff change nothing (`Matrix.localOfRef_eq_self`). The means are
any matrices joining no two blocks of side `L ℓ₁`. -/
theorem perturbedLocalOperator_chartBlockedChamberDiracC {B : Type*}
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks (L * ℓ₁) β) (M : ℝ) (hNK : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * J))
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ a b, P₁ a b ≠ 0 → β a.1.1 = β b.1.1) (hP_L : ∀ a b, P_L a b ≠ 0 → β a.1.1 = β b.1.1)
    (c : Bool × Bool → ℂ) :
    perturbedLocalOperator L ℓ₁ J sc
        (fun k' ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k' z Γ P₁ P_L c)
        (blockedChamberDiracC γ w ρ (ZMod.torusCast N) M z (1 ⊗ₖ Γ) P₁ P_L c) k =
      chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c := by
  refine localOfRef_eq_self fun x hx j ↦ ?_
  rw [mem_chartRows] at hx
  rw [PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some (cornerChart (L * ℓ₁) J sc k) _
    (chartPEquiv_apply_of_mem hx.1)]
  exact (chartBlockedChamberDiracC_row_eq γ w ρ hβ M hE z Γ hP₁ hP_L c
    (interior_of_deep (R := 0) (k := k) (by omega)
      (deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hx.1 hx.2))
            j).symm

/-- **The complex local operator of a corner has sup range `L ℓ₁`** on the auxiliary torus:
the block pullbacks of the means join only spinors over one block of side `L ℓ₁` of the auxiliary
torus (`penaltyPiece_blockPullback`); the complex form of
`torusSupDist_le_of_chartBlockedChamberDirac_ne_zero`. -/
theorem torusSupDist_le_of_chartBlockedChamberDiracC_ne_zero (M : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    (P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (c : Bool × Bool → ℂ)
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (h : chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c x y ≠ 0) :
    ZMod.torusSupDist x.1.1 y.1.1 ≤ L * ℓ₁ := by
  have hβa := isTorusBlocks_val_div (ι := Fin (n + 1))
    (dvd_chartSide J dvd_rfl : L * ℓ₁ ∣ chartSide (L * ℓ₁) J)
  have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  refine torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M (ZMod.torusCast_single _)
    hLℓ (fun a x' e hne ↦ ?_) h
  rw [penaltyPiece_blockPullback, blockPullback_apply] at hne
  have hb : (fun ν ↦ (x'.1.1 ν).val / (L * ℓ₁)) = fun ν ↦ (e.1.1 ν).val / (L * ℓ₁) := by
    by_contra hb
    exact hne (ite_eq_right_of_eq_false _ _ (eq_false hb))
  exact ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq (ZMod.torusCast_single _)
    (fun x ↦ hβa.exists_photonCube hLℓ (ZMod.torusCast_single _) x) hb ν).le

/-- **The columns under the cutoff are columns of the operator along the chart, at complex data**
(FBM1 (local-left-identity) at a complex connection; the complex form of
`exists_cornerChart_col_eq`): if the means `P₁`, `P_L` join no two blocks of side `L ℓ₁`, then
at a spinor `y` of the auxiliary torus over the support of the cutoff `h_k` the column of
`chartBlockedChamberDiracC` (`F_y(A^W)`) is the column of `blockedChamberDiracC` (`F_y(A)`)
transported along the chart. The nonzero entries of either column join sites within sup distance
`L ℓ₁` (`torusSupDist_le_of_chartBlockedChamberDiracC_ne_zero`,
`torusSupDist_le_torusSupDist_chartSite`), which lie in the interior of the chamber under the
window condition at that range (FBM1's `M > 4 L`), where the rows agree
(`chartBlockedChamberDiracC_row_eq`). -/
theorem chartBlockedChamberDiracC_col_eq {B : Type*}
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks (L * ℓ₁) β) (M : ℝ)
    (hNK : sc * K = N) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ a b, P₁ a b ≠ 0 → β a.1.1 = β b.1.1) (hP_L : ∀ a b, P_L a b ≠ 0 → β a.1.1 = β b.1.1)
    (c : Bool × Bool → ℂ)
    {y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hy : y ∈ chartRows s N (L * ℓ₁) J sc k)
    (x : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) :
    ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix *
        blockedChamberDiracC γ w ρ (ZMod.torusCast N) M z (1 ⊗ₖ Γ) P₁ P_L c *
        (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix : Matrix _ _ ℂ) x y =
      chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c x y := by
  classical
  rw [mem_chartRows] at hy
  have hN : chartWidth (L * ℓ₁) J ≤ N := by have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hJJ := Nat.mul_le_mul_left (L * ℓ₁) (Nat.le_add_right J 1)
  have hLℓ : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hdeep := deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hy.1 hy.2
  rw [PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some_right (cornerChart (L * ℓ₁) J sc k) _
    x (chartPEquiv_apply_of_mem hy.1), PEquiv.toMatrix_mul_apply]
  have hmargin : ∀ ν, |chartOffset (L * ℓ₁) J sc k y.1.1 ν| + ((L * ℓ₁ : ℕ) : ℤ) ≤
      ((L * ℓ₁ * J : ℕ) : ℤ) := fun ν ↦ by
    have := abs_chartOffset_add_le_of_deep hwin hdeep ν
    linarith
  -- the sites near `y` lie in the interior of the chamber
  have hnear : ZMod.torusSupDist x.1.1 y.1.1 ≤ L * ℓ₁ →
      ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth (L * ℓ₁) J := fun hd ↦ by
    have hoff := abs_chartOffset_sub_le_of_torusSupDist_le (s := sc) (k := k) hmargin hd
    refine interior_of_abs_chartOffset_add_le (s := sc) (k := k) fun ν ↦ ?_
    have h1 := hoff ν
    have h2 := abs_chartOffset_add_le_of_deep hwin hdeep ν
    have h3 := abs_sub_abs_le_abs_sub (chartOffset (L * ℓ₁) J sc k x.1.1 ν)
      (chartOffset (L * ℓ₁) J sc k y.1.1 ν)
    have hd' : (ZMod.torusSupDist x.1.1 y.1.1 : ℤ) ≤ ((L * ℓ₁ : ℕ) : ℤ) := by exact_mod_cast hd
    linarith
  have hA : chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c x y ≠ 0 →
      ZMod.torusSupDist x.1.1 y.1.1 ≤ L * ℓ₁ := fun h ↦
    torusSupDist_le_of_chartBlockedChamberDiracC_ne_zero γ w ρ M z Γ P₁ P_L c h
  by_cases hxW : x.1.1 ∈ chartWindow N (L * ℓ₁) J
  · rw [cornerChart, chartPEquiv_apply_of_mem hxW]
    dsimp only
    by_cases h0 : blockedChamberDiracC γ w ρ (ZMod.torusCast N) M z (1 ⊗ₖ Γ) P₁ P_L c
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) = 0 ∧
        chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z Γ P₁ P_L c x y = 0
    · rw [h0.1, h0.2]
    have hd : ZMod.torusSupDist x.1.1 y.1.1 ≤ L * ℓ₁ := by
      rcases not_and_or.1 h0 with h | h
      · have h1 := torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M
          (ZMod.torusCast_single N) hLℓ (fun a x' e hne ↦ ZMod.torusSupDist_le_iff.2 fun ν ↦
            (circleDist_lt_of_block_eq (ZMod.torusCast_single N)
              (fun x ↦ hβ.exists_photonCube hLℓ (ZMod.torusCast_single N) x)
              (eq_of_penaltyPiece_ne_zero (β := fun v : (Fin (n + 1) → ZMod N) ×
                SignedPerm (Fin (n + 1)) ↦ β v.1) Γ hP₁ hP_L a hne) ν).le) h
        simp only [chartIndex] at h1
        rw [ZMod.torusSupDist_comm]
        refine (torusSupDist_le_torusSupDist_chartSite (ZMod.torusCast_single N)
          (R := L * ℓ₁) (by omega) hN (by omega) hdeep hxW ?_).trans ?_
        · rw [ZMod.torusSupDist_comm]; exact h1
        · rw [ZMod.torusSupDist_comm]; exact h1
      · exact hA h
    rw [chartBlockedChamberDiracC_row_eq γ w ρ hβ M hE z Γ hP₁ hP_L c (hnear hd) y,
      cornerChart, mul_toMatrix_symm_chartPEquiv_apply,
      ite_eq_left_of_eq_true _ _ (eq_true hy.1)]
  · rw [show cornerChart (s := s) (N := N) (L * ℓ₁) J sc k x = none from
      Option.eq_none_iff_forall_ne_some.2 fun a h ↦ hxW (chartPEquiv_eq_some_iff.1 h).1]
    dsimp only
    by_contra h
    exact hxW ((mem_chartWindow_iff hN _).2 fun ν ↦ by
      have := (hnear (hA (Ne.symm h)) ν).2; omega)

end Chart

/-! ### Monotonicity of the penalty conditions in the coefficient `b` -/

/-- The disc condition `‖z‖² ≤ a b Re z` is monotone in `b ≥ 0`. -/
theorem sq_norm_le_mul_mul_re_of_le {a b b' : ℝ} {z : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbb : b ≤ b') (h : ‖z‖ ^ 2 ≤ a * b * z.re) : ‖z‖ ^ 2 ≤ a * b' * z.re := by
  have hre : 0 ≤ z.re := by
    by_contra hneg
    have h1 : ‖z‖ ^ 2 ≤ 0 :=
      h.trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hb) (not_le.1 hneg).le)
    have h2 : ‖z‖ = 0 := by nlinarith [norm_nonneg z]
    have h3 := Complex.abs_re_le_norm z
    rw [h2] at h3
    exact hneg (le_of_eq (abs_nonpos_iff.1 h3).symm)
  nlinarith [mul_nonneg (mul_nonneg ha (sub_nonneg.2 hbb)) hre]

/-- `b ↦ b c / (b + c)` is monotone on `b > 0` for `c > 0`. -/
theorem mul_div_add_le_mul_div_add {b b' c : ℝ} (hb : 0 < b) (hbb : b ≤ b') (hc : 0 < c) :
    b * c / (b + c) ≤ b' * c / (b' + c) := by
  have hb' : 0 < b' := hb.trans_le hbb
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right hbb (mul_pos hc hc).le]

/-! ### FBM1 Proposition 6.1 along a curve of complex connections -/

section Proposition

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1's polymer propagator `S_y(Z, A)` at a complex connection**: the polymer propagator of
the blocked operator at the complex link field `z`, fine means `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` and FBM1's
penalty coefficients at `y` (mesh `a`), with the local operators `F_y(A^W)` of the folded complex
data (`chartBlockedChamberDiracC`) on the auxiliary tori of FBM1's window `⌊3 (s / (L ℓ₁)) / 2⌋`
(`perturbedPolymerKernel`): a function of the complex data alone. -/
def blockedPropagatorC {N K : ℕ} [NeZero N] [NeZero K]
    (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ : Type*} [Fintype B₁]
    (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (a b bL : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (Q : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (Q' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ)
    (P : Matrix (B₁ × s) (B₁ × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
    (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M (3 * (sc / (L * ℓ₁)) / 2) sc k z Γ (Q' * Q)
      (Q' * P * Q) (blockPenaltyCoeffs a b bL y))
    (blockedChamberDiracC γ w ρ p M z (1 ⊗ₖ Γ) (Q' * Q) (Q' * P * Q) (blockPenaltyCoeffs a b bL y))
    X' Z

/-- **Input of `exists_analyticOnNhd_localDeterminantC`, hence of the corrected finals**: FBM1
Proposition 6.1 along a curve of complex connections, `k ≥ 1` (reduction of
FBM1 Prop 6.1 to the curve data below; NOT the source statement). In the setting of
`exists_perturbedPolymerKernel_spec` with FBM1's penalty coefficients (mesh `ℓ₁⁻¹`, `b = b_k`,
`b_L`), the constants uniform in the coefficient `b ∈ [b₀, b₁]` (quantified after them; FBM1's
running `b_k ∈ [1 - L⁻¹, 1]`), let `t ↦ z(t)` be a holomorphic curve of nowhere vanishing complex
link fields and `t ↦ 𝒬(t)`, `𝒬♯(t)` holomorphic block maps on an open set `U`, with `𝒬♯(t)`
intertwining `γ₅`, the compressed penalty pieces bounded by `q`, the link field `z(t)` and its
inverse within `ε₁` of the real link field `u` link by link (hops of the last bond of row sums
at most `h`, `v₁ ≥ e^{ϑ/ℓ₁} ε₁ h`) and the penalty pieces of `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` within `v₂` of
the real data, of sup range `L ℓ₁`. With
`v = v₁ + 4 ℓ₁⁻¹ b₁ v₂`, if `2 v C ℓ₁ ≤ 1/2` and `2^(n+3) r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`, then
for the polymer propagators `S_y(Z, t)` of the blocked operator at `z(t)` (`blockedPropagatorC`)
and their local determinant terms `Ẽ(Z, t)`:

* `F_∞(t)` is invertible,
  `δZ(t) = det (b + b_L P_L - ℓ₁⁻¹ b² 𝒬 F_∞(t)⁻¹ 𝒬♯) = det (b + b_L P_L) exp (∑_Z Ẽ(Z, t))`,
  and every integral `Ẽ(Z, t)` converges absolutely (`integrableOn_localDeterminant_integrand`);
* every `Ẽ(Z, ·)` is holomorphic on `U`;
* `|Ẽ(Z, t)| ≤ 2π ℓ₁⁻¹ b² q · #rows(Z) · 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b` on `U`.
* the polymer propagators themselves obey `N(S_y(Z, t)) ≤ 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z}` on `U`
  for every `y` (`exists_perturbedPolymerKernel_spec`; the weighted row norm `N` of weight
  `e^{(ϑ/ℓ₁) d}`), the input of FBM1's component bound with `C_w` (QED3.tex 31a47c5 l.8241–8253).

The constants are those of `exists_parametrix_blockedChamberDirac` at the disc bound `b₁` and the
coercivity `b₀ b_L / (b₀ + b_L)`. -/
theorem exists_localDeterminant_blockedPropagatorC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Su P : Matrix (B₁ × s) (B₁ × s) ℂ), Su * Su = 1 →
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
      ∀ ε₁ h v₁ v₂ : ℝ, 0 ≤ ε₁ → 0 ≤ h →
      (∀ t ∈ U, ∀ l, ‖z t l - u l‖ ≤ ε₁ ∧ ‖(z t l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ t ∈ U, ∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ t ∈ U, ∀ a x e, penaltyPiece (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t) a x e ≠ 0 →
        ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * v₂)) * (C * ℓ₁) ≤
        1 / 2 →
      (∀ t ∈ U, IsUnit (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) (z t) (1 ⊗ₖ Γ)
          (Q' t * Q t) (Q' t * P * Q t) (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))).det ∧
        ((b : ℂ) • 1 + (bL : ℂ) • P - Q t * (blockedChamberDiracC γ w ρ p
          (m + ρ / 2 * ∑ i, w i) (z t) (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t)
            (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ)))⁻¹ * ((((ℓ₁ : ℝ)⁻¹ * b ^ 2 : ℝ) : ℂ) • Q' t)).det =
        ((b : ℂ) • 1 + (bL : ℂ) • P).det * Complex.exp (∑ Z : Finset κ',
          localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) (Q t) (Q' t)
            (blockedPropagatorC γ w ρ p L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ
              (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z)) ∧
        ∀ Z : Finset κ', MeasureTheory.IntegrableOn (fun y : ℝ ↦ (Su *
          (coarsePenaltyInverse Su P b bL y * Q t *
            blockedPropagatorC γ w ρ p L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ (ℓ₁ : ℝ)⁻¹ b bL (z t)
              (Q t) (Q' t) P X' Z y * Q' t * coarsePenaltyInverse Su P b bL y)).trace)
          (Set.Ioi 0)) ∧
      (∀ Z : Finset κ', DifferentiableOn ℂ (fun t ↦
        localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) (Q t) (Q' t)
          (blockedPropagatorC γ w ρ p L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ
            (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z)) U) ∧
      (∀ Z : Finset κ', ∀ t ∈ U, ‖localDeterminant Su P b bL ((ℓ₁ : ℝ)⁻¹ * b ^ 2) (Q t) (Q' t)
          (blockedPropagatorC γ w ρ p L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ
            (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z)‖ ≤
        2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * q * (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
          (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b) ∧
      ∀ Z : Finset κ', ∀ t ∈ U, ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPropagatorC γ w ρ p L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ (ℓ₁ : ℝ)⁻¹ b bL (z t)
            (Q t) (Q' t) P X' Z y) : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z := by
  have hb₁ : 0 < b₁ := hb₀.trans_le hb₀₁
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_perturbedPolymerKernel_spec γ w ρ hn hγ
    hγγ hw hρ hw0 L hb₁.le (κ := b₀ * bL / (b₀ + bL)) (by positivity) (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁
    hβ₁t φ₁
    hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ hδ hu
      hφ₁ hφL
    hsmall Su P hSuSu hPP hSP U hU z hz hz0 Q Q' hQ hQ' hS q hq0 hq ε₁ h v₁ v₂ hε₁ hh hzu hhop
    hv₁ hV₂ hPs hvG hrq ↦ ?_⟩
  have hb : 0 < b := hb₀.trans_le hb₀b
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set v := v₁ + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * v₂ with hvdef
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
  have hv₁0 : 0 ≤ v₁ := le_trans (by positivity) hv₁
  -- the chamber matrices at `t` are within `v₁` of the real one
  have hV₁ : ∀ t ∈ U, (weightedRowNorm ω (chamberDiracC p γ w ρ Mm (z t) -
      chamberDirac p γ w ρ Mm u) : ℝ) ≤ v₁ := fun t ht ↦ by
    rcases isEmpty_or_nonempty s with hs | hs
    · exact coe_weightedRowNorm_le hv₁0 fun a ↦ (IsEmpty.false a.2).elim
    rw [← chamberDiracC_coe]
    exact (coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ Mm hp hϑℓ hε₁
      (fun x ↦ norm_bondPhaseC_sub_le p hε₁ (hzu t ht) x _) hhop).trans hv₁
  -- admissible coefficients are at most `ℓ₁⁻¹ b₁`
  have hce : ∀ c' : Bool × Bool → ℂ, (∀ a, ‖c' a‖ ^ 2 ≤ b₁ / ℓ₁ * (c' a).re) →
      ∀ a, ‖c' a‖ ≤ (ℓ₁ : ℝ)⁻¹ * b₁ := fun c' h1 a ↦ by
    have hre := Complex.re_le_norm (c' a)
    have h0 := norm_nonneg (c' a)
    have h1a := h1 a
    rw [div_eq_inv_mul] at h1a
    nlinarith [mul_nonneg hℓ hb₁.le]
  -- the local operators of the folded data at `t` with penalty coefficients `c'`
  let Rf : ℂ → (Bool × Bool → ℂ) → (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
          SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
          SignedPerm (Fin (n + 1))) × s) ℂ :=
    fun t c' k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ Mm (3 * (sc / (L * ℓ₁)) / 2) sc k (z t) Γ
      (Q' t * Q t) (Q' t * P * Q t) c'
  -- the fine operator at `t` with penalty coefficients `c'`
  set F' : ℂ → (Bool × Bool → ℂ) → Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := fun t c' ↦
    blockedChamberDiracC γ w ρ p Mm (z t) (1 ⊗ₖ Γ) (Q' t * Q t) (Q' t * P * Q t) c' with hF'def
  -- the spec at every point of `U` and admissible coefficients
  have hgo := fun (t : ℂ) (ht : t ∈ U) (c' : Bool × Bool → ℂ)
      (h1 : ∀ a, ‖c' a‖ ^ 2 ≤ b₁ / ℓ₁ * (c' a).re) (h2 : ∀ σ, 0 ≤ (c' (σ, false)).re)
      (h3 : ∀ σ, b₀ * bL / (b₀ + bL) / ℓ₁ ≤ (c' (σ, true)).re) ↦
    hspec N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c' h1 h2 h3 m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      κ' X'
      Kc hX' r hr u φ₁' φL g δ hδ hu hφ₁ hφL hsmall (F' t c') v
      (weightedRowNorm_blockedChamberDiracC_sub_le γ w ρ p Mm (z t) u (hV₁ t ht) (hV₂ t ht)
        (hce c' h1)) (Rf t c')
      (fun k ↦ (weightedRowNorm_chartBlockedChamberDiracC_sub_le γ w ρ hβt hβ₁t
        ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3) Mm hϑℓ hε₁ hh (hzu t ht)
          hhop Γ φ₁' φL (hV₂ t ht)
        (hce c' h1)).trans (by rw [hvdef]; linarith))
      (fun x e hxe ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ Mm hp
        (Nat.pos_of_ne_zero (NeZero.ne _)) (hPs t ht) hxe)
      hvG hrq
  have hbounds := blockPenaltyCoeffs_bounds hℓ hb hbL
  have hy := fun (t : ℂ) (ht : t ∈ U) (y : ℝ) ↦ hgo t ht (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)
    (fun x ↦ by
      rw [div_eq_inv_mul]
      exact sq_norm_le_mul_mul_re_of_le hℓ hb.le hbb₁ ((hbounds y).1 x)) (hbounds y).2.1
    (fun σ ↦ by
      rw [div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_left (mul_div_add_le_mul_div_add hb₀ hb₀b hbL) hℓ).trans
        ((hbounds y).2.2 σ))
  have hinf := fun (t : ℂ) (ht : t ∈ U) ↦ hgo t ht (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))
    (fun _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.ofReal_re]
      rw [div_eq_inv_mul]
      nlinarith [mul_nonneg hℓ hb.le, mul_nonneg (mul_nonneg hℓ hℓ) (mul_nonneg hb.le
        (sub_nonneg.2 hbb₁))])
    (fun _ ↦ by rw [Complex.ofReal_re]; positivity)
    (fun _ ↦ by
      rw [Complex.ofReal_re, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ hℓ
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hb₀ hbL, mul_le_mul_of_nonneg_right hb₀b hbL.le, mul_pos hb hb₀])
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
    blockedPropagatorC γ w ρ p L ℓ₁ Mm sc Γ (ℓ₁ : ℝ)⁻¹ b bL (z t) (Q t) (Q' t) P X' Z
    with hGdef
  have hPm : ∀ t ∈ U, ∀ y : ℝ, weightedRowNorm ω (∑ k,
      (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (Rf t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))
        (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)) k).map (‖·‖)) ≤ Cp.toNNReal :=
    fun t ht y ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hy t ht y).2.2.1
  have hv0 : ∀ t ∈ U, 0 ≤ v := fun t ht ↦ by
    have h2 := (NNReal.coe_nonneg _).trans (hV₂ t ht (true, true))
    have h1 := hv₁0
    rw [hvdef]
    positivity
  have hTm : ∀ t ∈ U, ∀ y : ℝ, weightedRowNorm ω (∑ k,
      (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
        (Rf t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))
        (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)) k).map (‖·‖)) ≤ qp.toNNReal :=
    fun t ht y ↦ (Real.le_toNNReal_iff_coe_le (by have := hv0 t ht; rw [hqpdef]; positivity)).2
      (hy t ht y).2.2.2.1
  have hsumm : ∀ t ∈ U, ∀ (y : ℝ) (Z : Finset κ'),
      Summable fun ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        if X' (ω'.2 0) ∪ walkSupport X' ω'.2 = Z then
          (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
            (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
            walkProd (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
                (Rf t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))
              (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)))
            (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc
                (Rf t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))
              (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)))
            ω'.2 else 0 := fun t ht y Z ↦
    summable_polymerKernel hω0 hωm _ 1 _ _ (by simpa only [Matrix.one_mul] using hPm t ht y)
      (hTm t ht y) hqp1 Z
  have hFc : ∀ t, Continuous fun y ↦ F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) := fun t ↦
    continuous_blockedChamberDiracC_comp γ w ρ p Mm (z t) _ _ _ hcont
  have hRc : ∀ t k, Continuous fun y ↦ Rf t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y) k :=
    fun t k ↦ continuous_chartBlockedChamberDiracC_comp γ w ρ Mm (z t) Γ _ _ hcont
  have hGm : ∀ Z, ∀ t ∈ U, Measurable (G Z t) := fun Z t ht ↦
    measurable_polymerKernel _ 1
      (measurable_perturbedParametrixPiece L ℓ₁ _ sc (hRc t) (hFc t))
      (measurable_perturbedParametrixDefect L ℓ₁ _ sc (hRc t) (hFc t)) Z
      fun y ↦ hsumm t ht y Z
  set T : Finset κ' → ℝ := fun Z ↦ #(blockedRowSupport (s := s) (N := N) sc X' Z) *
    (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z) with hTdef
  have hT : ∀ Z, ∀ t ∈ U, ∀ y : ℝ, 0 < y → ∑ i, ∑ j, ‖G Z t y i j‖ ≤ T Z := fun Z t ht y _ ↦
    (sum_sum_norm_le_card_mul_weightedRowNorm hw1 _ fun i j h ↦
      mem_blockedRowSupport_of_perturbedPolymerKernel_apply_ne_zero L ℓ₁ _ sc _ _ X' Z h).trans
      (mul_le_mul_of_nonneg_left ((hy t ht y).2.2.2.2.1 Z) (Nat.cast_nonneg _))
  refine ⟨fun t ht ↦ ?_, fun Z ↦ ?_, fun Z t ht ↦ ?_, fun Z t ht y ↦ (hy t ht y).2.2.2.2.1 Z⟩
  · have hFinf : IsUnit (F' t (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))).det :=
      (isUnit_iff_isUnit_det _).1 (hinf t ht).1
    have hFy : ∀ y : ℝ, 0 ≤ y → IsUnit (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y)).det :=
      fun y _ ↦ (isUnit_iff_isUnit_det _).1 (hy t ht y).1
    have hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ (Finset.univ : Finset (Finset κ')), G Z t y =
        (F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))⁻¹ := fun y _ ↦ by
      rw [nonsing_inv_eq_ringInverse]
      exact (hy t ht y).2.2.2.2.2
    refine ⟨hFinf, ?_, fun Z ↦ integrableOn_localDeterminant_integrand hSuSu hPP hSP hb hbL.le hq0
      (hq t ht) (hGm Z t ht) (hT Z t ht)⟩
    exact det_coarse_eq_mul_exp_sum_localDeterminantC γ w ρ p Mm (z t) hb hbL.le (ℓ₁ : ℝ)⁻¹
      (hS t ht) hSuSu hPP hSP hFinf hFy hq0 (hq t ht) Finset.univ hsum
      (fun Z _ ↦ hGm Z t ht) T (fun Z _ ↦ hT Z t ht)
  · refine differentiableOn_localDeterminant hU hSuSu hPP hSP hb hbL.le _ hQ hQ'
      (fun y _ i j ↦ ?_) (hGm Z) hq0 hq (hT Z)
    have hPd : ∀ i j, DifferentiableOn ℂ (fun t ↦ (Q' t * Q t) i j) U :=
      differentiableOn_mul_apply hQ' hQ
    have hPLd : ∀ i j, DifferentiableOn ℂ (fun t ↦ (Q' t * P * Q t) i j) U :=
      differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (B := fun _ ↦ P) hQ'
        (fun _ _ ↦ differentiableOn_const _) i j) hQ
    exact differentiableOn_perturbedPolymerKernel_apply L ℓ₁ _ sc hU
      (F' := fun t ↦ F' t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))
      (differentiableOn_blockedChamberDiracC_apply γ w ρ p Mm hz hz0 _ hPd hPLd _)
      (R := fun t ↦ Rf t (blockPenaltyCoeffs (ℓ₁ : ℝ)⁻¹ b bL y))
      (fun k ↦ differentiableOn_chartBlockedChamberDiracC_apply γ w ρ Mm hz hz0 Γ hPd hPLd _)
      (fun t ht ↦ (hy t ht y).2.1) hω0 hωm (fun t ht ↦ hPm t ht y) (fun t ht ↦ hTm t ht y)
      hqp1 X' Z i j
  · exact norm_localDeterminant_le hSuSu hPP hSP hb hbL.le hab2 hq0 (hq t ht) (G Z t)
      fun y hy0 ↦ hT Z t ht y hy0

end Proposition

end AffineSignedPerm
