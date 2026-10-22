/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeKernelDecay
public import GibbsMeasure.Model.ChamberGraph.Diameter

/-!
# The Hölder bound of the free chamber kernel in three dimensions

Two chamber sites `x = (c, g)`, `x̃ = (c̃, g̃)` of `ℤ³` are joined by a walk in the chamber graph
whose photon sites stay in the box spanned by `c` and `c̃`, with at most `10 |c̃ - c|₁ + 9` bonds:
before each unit step of a monotone photon path move, in at most nine internal bonds, to a label
with the required external direction (the Coxeter length `9` of `B₃`,
`SignedPerm.exists_length_le_nine_prod_eq`), and after the last step move to `g̃`. Summing a bond
bound along the walk (`norm_sub_le_of_mem_box`) and interpolating with the size bound gives FBM1
(free-holder-kernel) (`exists_norm_freeKernelBlock_sub_le_holder`): for `0 ≤ α ≤ 1`,

  `|G_m(x, x') - G_m(x̃, x')| ≤ 3120 C_G d_X^α ((1 + |c - c'|)^{-2-α} + (1 + |c̃ - c'|)^{-2-α})`,

`d_X = max(|c - c̃|_∞, 1)`, in lattice units (FBM1 states `6240 C_G` from its bond constant
`20 C_G`; here the bond constant is `10 C_G`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix SemidirectProduct CubicalCell
open scoped Matrix.Norms.L2Operator

namespace AffineSignedPerm

/-- Internal bonds keep the photon site. -/
theorem foldl_chamberNeighbor_fst_of_internal {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) :
    ∀ (l : List (Fin (n + 2))) (x : X × SignedPerm (Fin (n + 1))),
      (∀ i ∈ l, i ≠ Fin.last (n + 1)) → (l.foldl (chamberNeighbor p) x).1 = x.1
  | [], _, _ => rfl
  | i :: l, x, h => by
    rw [List.foldl_cons, foldl_chamberNeighbor_fst_of_internal p l _
      fun j hj ↦ h j (List.mem_cons_of_mem i hj), chamberNeighbor_fst_of_ne p x
        (h i List.mem_cons_self)]

theorem foldl_chamberNeighbor {n : ℕ} {X : Type*} [AddCommGroup X]
    (p : (Fin (n + 1) → ℤ) →+ X) :
    ∀ (l : List (Fin (n + 2))) (x : X × SignedPerm (Fin (n + 1))),
      l.foldl (chamberNeighbor p) x = chamberAct p x (l.map wallReflection).prod
  | [], x => by simp
  | i :: l, x => by
    rw [List.foldl_cons, foldl_chamberNeighbor p l, chamberNeighbor, chamberAct_chamberAct,
      List.map_cons, List.prod_cons]

/-- **Labels over one photon site are joined by at most nine internal bonds** (three dimensions):
from `x = (c, r)` to `(c, r')`. -/
theorem exists_internal_word {X : Type*} [AddCommGroup X] (p : (Fin 3 → ℤ) →+ X)
    (x : X × SignedPerm (Fin 3)) (r' : SignedPerm (Fin 3)) :
    ∃ l : List (Fin 4), l.length ≤ 9 ∧ (∀ i ∈ l, i ≠ Fin.last 3) ∧
      l.foldl (chamberNeighbor p) x = (x.1, r') := by
  obtain ⟨l0, hl0, hprod⟩ := SignedPerm.exists_length_le_nine_prod_eq (x.2⁻¹ * r')
  refine ⟨l0.map Fin.castSucc, by rwa [List.length_map], fun i hi ↦ ?_, ?_⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
    exact (Fin.castSucc_lt_last j).ne
  · rw [foldl_chamberNeighbor]
    have h : ((l0.map Fin.castSucc).map wallReflection).prod = inr (x.2⁻¹ * r') := by
      rw [← hprod, map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun i _ ↦ wallReflection_castSucc_two i
    rw [h, chamberAct, translationPart_inr, smul_zero, map_zero, add_zero, right_inr,
      mul_inv_cancel_left]

/-- A signed permutation with `r e₀ = σ e_μ`. -/
theorem exists_signedPerm_right_left (μ : Fin 3) (σ : ℤˣ) :
    ∃ r : SignedPerm (Fin 3), r.right 0 = μ ∧ r.left μ = σ :=
  ⟨⟨fun _ ↦ σ, Equiv.swap 0 μ⟩, by simp, rfl⟩

/-- **Summing a bond bound along a walk in the box** (three dimensions): if every bond at a site
whose photon site lies between `c` and `c̃` (coordinatewise) changes `F` by at most `B`, then for
every such site `y`, `‖F(c̃, r̃) - F(y)‖ ≤ (10 |c̃ - y|₁ + 9) B`. -/
theorem norm_sub_le_of_mem_box {E : Type*} [SeminormedAddCommGroup E]
    (F : (Fin 3 → ℤ) × SignedPerm (Fin 3) → E) {B : ℝ} (c c' : Fin 3 → ℤ)
    (hF : ∀ y : (Fin 3 → ℤ) × SignedPerm (Fin 3),
      (∀ μ, (c μ ≤ y.1 μ ∧ y.1 μ ≤ c' μ) ∨ (c' μ ≤ y.1 μ ∧ y.1 μ ≤ c μ)) → ∀ i,
        ‖F (chamberNeighbor (AddMonoidHom.id _) y i) - F y‖ ≤ B) :
    ∀ (N : ℕ) (y : (Fin 3 → ℤ) × SignedPerm (Fin 3)),
      (∀ μ, (c μ ≤ y.1 μ ∧ y.1 μ ≤ c' μ) ∨ (c' μ ≤ y.1 μ ∧ y.1 μ ≤ c μ)) →
      ∑ μ, (c' μ - y.1 μ).natAbs = N → ∀ r' : SignedPerm (Fin 3),
        ‖F (c', r') - F y‖ ≤ (10 * N + 9) * B := by
  set p := AddMonoidHom.id (Fin 3 → ℤ)
  -- internal moves at a site of the box
  have hint : ∀ (y : (Fin 3 → ℤ) × SignedPerm (Fin 3)),
      (∀ μ, (c μ ≤ y.1 μ ∧ y.1 μ ≤ c' μ) ∨ (c' μ ≤ y.1 μ ∧ y.1 μ ≤ c μ)) →
        ∀ r' : SignedPerm (Fin 3), ‖F (y.1, r') - F y‖ ≤ 9 * B := by
    intro y hy r'
    obtain ⟨l, hl, hli, hend⟩ := exists_internal_word p y r'
    have key : ∀ (l : List (Fin 4)) (z : (Fin 3 → ℤ) × SignedPerm (Fin 3)), z.1 = y.1 →
        (∀ i ∈ l, i ≠ Fin.last 3) → ‖F (l.foldl (chamberNeighbor p) z) - F z‖ ≤ l.length * B := by
      intro l
      induction l with
      | nil => intro z _ _; simp
      | cons i l ih =>
        intro z hz hl'
        have hi : i ≠ Fin.last 3 := hl' i List.mem_cons_self
        have hz' : (chamberNeighbor p z i).1 = y.1 := by
          rw [chamberNeighbor_fst_of_ne p z hi, hz]
        have h1 := ih (chamberNeighbor p z i) hz' fun j hj ↦ hl' j (List.mem_cons_of_mem i hj)
        have h2 := hF z (fun μ ↦ by rw [hz]; exact hy μ) i
        rw [List.foldl_cons, List.length_cons]
        calc ‖F (l.foldl (chamberNeighbor p) (chamberNeighbor p z i)) - F z‖
            ≤ ‖F (l.foldl (chamberNeighbor p) (chamberNeighbor p z i)) -
                F (chamberNeighbor p z i)‖ + ‖F (chamberNeighbor p z i) - F z‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ l.length * B + B := add_le_add h1 h2
          _ = ((l.length + 1 : ℕ) : ℝ) * B := by push_cast; ring
    have hB : 0 ≤ B := (norm_nonneg _).trans (hF y hy 0)
    have := key l y rfl hli
    rw [hend] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hB)
  intro N
  induction N with
  | zero =>
    intro y hy hN r'
    have hc : y.1 = c' := funext fun μ ↦ by
      have := (Finset.sum_eq_zero_iff.1 hN) μ (Finset.mem_univ μ)
      omega
    have := hint y hy r'
    rw [hc] at this
    simpa using this
  | succ N ih =>
    intro y hy hN r'
    obtain ⟨μ, hμ⟩ : ∃ μ, c' μ ≠ y.1 μ := by
      by_contra h
      simp only [not_exists, not_not] at h
      simp [h] at hN
    set σ : ℤˣ := if y.1 μ < c' μ then 1 else -1
    obtain ⟨r, hr0, hrμ⟩ := exists_signedPerm_right_left μ σ
    set z := chamberNeighbor p (y.1, r) (Fin.last 3)
    have hz : z.1 = y.1 + Pi.single μ (σ : ℤ) := by
      have := chamberNeighbor_last_fst p (y.1, r)
      simp only [hr0, hrμ] at this
      rw [this]
      congr 1
      ext ν
      rcases eq_or_ne ν μ with rfl | hν <;> simp [p, *]
    have hzμ : z.1 μ = y.1 μ + σ := by rw [hz]; simp
    have hzν : ∀ ν, ν ≠ μ → z.1 ν = y.1 ν := fun ν hν ↦ by rw [hz]; simp [hν]
    have hσ : y.1 μ < c' μ → (σ : ℤ) = 1 := fun h ↦ by simp [σ, h]
    have hσ' : ¬ y.1 μ < c' μ → (σ : ℤ) = -1 := fun h ↦ by simp [σ, h]
    have hzbox : ∀ ν, (c ν ≤ z.1 ν ∧ z.1 ν ≤ c' ν) ∨ (c' ν ≤ z.1 ν ∧ z.1 ν ≤ c ν) := by
      intro ν
      rcases eq_or_ne ν μ with rfl | hν
      · have h := hy ν
        rw [hzμ]
        by_cases hlt : y.1 ν < c' ν
        · rw [hσ hlt]
          omega
        · rw [hσ' hlt]
          have : y.1 ν ≠ c' ν := fun h' ↦ hμ h'.symm
          omega
      · rw [hzν ν hν]
        exact hy ν
    have hzN : ∑ ν, (c' ν - z.1 ν).natAbs = N := by
      have hsplit : ∀ w : Fin 3 → ℤ, ∑ ν, (c' ν - w ν).natAbs =
          (c' μ - w μ).natAbs + ∑ ν ∈ Finset.univ.erase μ, (c' ν - w ν).natAbs := fun w ↦
        (Finset.add_sum_erase _ _ (Finset.mem_univ μ)).symm
      have hrest : ∑ ν ∈ Finset.univ.erase μ, (c' ν - z.1 ν).natAbs =
          ∑ ν ∈ Finset.univ.erase μ, (c' ν - y.1 ν).natAbs :=
        Finset.sum_congr rfl fun ν hν ↦ by rw [hzν ν (Finset.ne_of_mem_erase hν)]
      have hμ' : (c' μ - z.1 μ).natAbs + 1 = (c' μ - y.1 μ).natAbs := by
        rw [hzμ]
        by_cases hlt : y.1 μ < c' μ
        · rw [hσ hlt]
          omega
        · rw [hσ' hlt]
          omega
      rw [hsplit] at hN ⊢
      rw [hrest]
      omega
    have hyr : ∀ μ, (c μ ≤ (y.1, r).1 μ ∧ (y.1, r).1 μ ≤ c' μ) ∨
        (c' μ ≤ (y.1, r).1 μ ∧ (y.1, r).1 μ ≤ c μ) := hy
    calc ‖F (c', r') - F y‖
        ≤ ‖F (c', r') - F z‖ + (‖F z - F (y.1, r)‖ + ‖F (y.1, r) - F y‖) :=
          (norm_sub_le_norm_sub_add_norm_sub _ (F z) _).trans
            (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _))
      _ ≤ (10 * N + 9) * B + (B + 9 * B) :=
          add_le_add (ih z hzbox hzN r') (add_le_add (hF _ hyr _) (hint y hy r))
      _ = (10 * ((N + 1 : ℕ) : ℝ) + 9) * B := by push_cast; ring

/-- `d R^{-3} ≤ d^α R^{-2-α}` for `1 ≤ d ≤ R`, `α ≤ 1`. -/
theorem mul_rpow_neg_three_le {d R α : ℝ} (hd : 1 ≤ d) (hdR : d ≤ R) (hα1 : α ≤ 1) :
    d * R ^ (-3 : ℝ) ≤ d ^ α * R ^ (-(2 + α)) := by
  have hd0 : 0 < d := by linarith
  have hR0 : 0 < R := by linarith
  have h1 : d = d ^ α * d ^ (1 - α) := by
    rw [← Real.rpow_add hd0, add_sub_cancel, Real.rpow_one]
  have h2 : d ^ (1 - α) ≤ R ^ (1 - α) := Real.rpow_le_rpow hd0.le hdR (by linarith)
  have h3 : R ^ (1 - α) * R ^ (-3 : ℝ) = R ^ (-(2 + α)) := by
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  calc d * R ^ (-3 : ℝ) = d ^ α * (d ^ (1 - α) * R ^ (-3 : ℝ)) := by
        conv_lhs => rw [h1]
        ring
    _ ≤ d ^ α * (R ^ (1 - α) * R ^ (-3 : ℝ)) := by gcongr
    _ = d ^ α * R ^ (-(2 + α)) := by rw [h3]

/-- `R^{-2} ≤ k d^α R^{-2-α}` for `1 ≤ R ≤ k d`, `1 ≤ k`, `0 ≤ α ≤ 1`. -/
theorem rpow_neg_two_le {d R α k : ℝ} (hR : 1 ≤ R) (hk : 1 ≤ k) (hRd : R ≤ k * d) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) : R ^ (-2 : ℝ) ≤ k * (d ^ α * R ^ (-(2 + α))) := by
  have hR0 : 0 < R := by linarith
  have hd0 : 0 < d := by
    rcases le_or_gt d 0 with h | h
    · nlinarith
    · exact h
  have h1 : R ^ (-2 : ℝ) = R ^ α * R ^ (-(2 + α)) := by
    rw [← Real.rpow_add hR0]
    congr 1
    ring
  have h2 : R ^ α ≤ (k * d) ^ α := Real.rpow_le_rpow hR0.le hRd hα0
  have h3 : (k * d) ^ α ≤ k * d ^ α := by
    rw [Real.mul_rpow (by linarith) hd0.le]
    gcongr
    calc k ^ α ≤ k ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hk hα1
      _ = k := Real.rpow_one k
  rw [h1]
  calc R ^ α * R ^ (-(2 + α)) ≤ k * d ^ α * R ^ (-(2 + α)) := by gcongr; exact h2.trans h3
    _ = k * (d ^ α * R ^ (-(2 + α))) := by ring

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **FBM1 (free-holder-kernel)** in three dimensions, lattice units: for `0 ≤ α ≤ 1` and chamber
sites `x = (c, g)`, `x̃ = (c̃, g̃)`, `x'`,
`|G_m(x, x') - G_m(x̃, x')| ≤ 3120 C d_X^α ((1 + |c - c'|)^{-2-α} + (1 + |c̃ - c'|)^{-2-α})`,
`d_X = max(|c - c̃|, 1)`. If `2 d_X ≤ 1 + |c - c'|`, sum the bond bound `10 C (1 + |·|)^{-3}`
along a walk of at most `39 d_X` bonds in the box of `c, c̃`; otherwise use the size bound
`2 C (1 + |·|)^{-2}` at both sites. -/
theorem exists_norm_freeKernelBlock_sub_le_holder (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i) :
    ∃ C, ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      ∀ x z x' : (Fin 3 → ℤ) × SignedPerm (Fin 3),
        ‖freeKernelBlock γ w ρ m x x' - freeKernelBlock γ w ρ m z x'‖ ≤
          3120 * C * max ‖x.1 - z.1‖ 1 ^ α *
            ((1 + ‖x.1 - x'.1‖) ^ (-(2 + α)) + (1 + ‖z.1 - x'.1‖) ^ (-(2 + α))) := by
  obtain ⟨κ1, hκ1, C1, hC1'⟩ := exists_norm_freeKernelBlock_chamberNeighbor_sub_le γ w ρ
    (by norm_num) hγ hγγ hw hρ hw0
  have hC1 : ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ (x x' : (Fin 3 → ℤ) × SignedPerm (Fin 3)) (i : Fin 4),
      ‖freeKernelBlock γ w ρ m (chamberNeighbor (AddMonoidHom.id _) x i) x' -
          freeKernelBlock γ w ρ m x x'‖ ≤
        (2 + 2 ^ (2 + 1)) * C1 * (1 + ‖x.1 - x'.1‖) ^ (-((2 : ℕ) + 1 : ℝ)) :=
    fun m hm0 hm1 x x' i ↦ le_mul_of_le_mul_exp_neg (hC1' m hm0 hm1 x x' i) (norm_nonneg _)
      hκ1.le hm0 (norm_nonneg _) (by positivity)
  obtain ⟨κ2, hκ2, C2, hC2'⟩ := exists_norm_freeChamberKernel_le γ w ρ (by norm_num) hγ hγγ hw hρ
    hw0
  have hC2 : ∀ m : ℝ, 0 ≤ m → m ≤ 1 → ∀ c : Fin 3 → ℤ,
      ‖freeChamberKernel γ w ρ m c‖ ≤ 2 * C2 * (1 + ‖c‖) ^ (-((2 : ℕ) : ℝ)) :=
    fun m hm0 hm1 c ↦ le_mul_of_le_mul_exp_neg (hC2' m hm0 hm1 c) (norm_nonneg _) hκ2.le hm0
      (norm_nonneg _) (by positivity)
  refine ⟨max (max C1 C2) 0, fun m hm0 hm1 α hα0 hα1 x z x' ↦ ?_⟩
  set K := max (max C1 C2) 0
  have hK0 : 0 ≤ K := le_max_right _ _
  set F := fun y ↦ freeKernelBlock γ w ρ m y x'
  set r := ‖x.1 - x'.1‖
  set r' := ‖z.1 - x'.1‖
  set D := ‖x.1 - z.1‖
  set dX := max D 1
  have hdX : 1 ≤ dX := le_max_right _ _
  have hDdX : D ≤ dX := le_max_left _ _
  have hT1 : 0 ≤ (1 + r) ^ (-(2 + α)) := by positivity
  have hT2 : 0 ≤ (1 + r') ^ (-(2 + α)) := by positivity
  have hdα : 0 ≤ dX ^ α := by positivity
  have hblock : ∀ y, ‖F y‖ ≤ ‖freeChamberKernel γ w ρ m (y.1 - x'.1)‖ := fun y ↦
    l2_opNorm_submatrix_le _ (fun a b h ↦ by simpa using h) (fun a b h ↦ by simpa using h)
  rcases le_or_gt (2 * dX) (1 + r) with hA | hB
  · -- near: sum along the walk
    set B := 10 * K * (8 * (1 + r) ^ (-3 : ℝ))
    have hbond : ∀ y : (Fin 3 → ℤ) × SignedPerm (Fin 3),
        (∀ μ, (x.1 μ ≤ y.1 μ ∧ y.1 μ ≤ z.1 μ) ∨ (z.1 μ ≤ y.1 μ ∧ y.1 μ ≤ x.1 μ)) → ∀ i,
          ‖F (chamberNeighbor (AddMonoidHom.id _) y i) - F y‖ ≤ B := by
      intro y hy i
      have hyc : ‖y.1 - x.1‖ ≤ D := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ ↦ ?_
        have h1 := norm_le_pi_norm (x.1 - z.1) μ
        have hz : |y.1 μ - x.1 μ| ≤ |x.1 μ - z.1 μ| := by
          rw [abs_le]
          rcases hy μ with h | h <;> constructor <;>
            linarith [abs_nonneg (x.1 μ - z.1 μ), le_abs_self (x.1 μ - z.1 μ),
              neg_abs_le (x.1 μ - z.1 μ)]
        simp only [Pi.sub_apply, Int.norm_eq_abs] at h1 ⊢
        have hz' : |((y.1 μ - x.1 μ : ℤ) : ℝ)| ≤ |((x.1 μ - z.1 μ : ℤ) : ℝ)| := by
          exact_mod_cast hz
        exact hz'.trans h1
      have hfar : (1 + r) / 2 ≤ 1 + ‖y.1 - x'.1‖ := by
        have := norm_sub_norm_le (x.1 - x'.1) (x.1 - y.1)
        rw [show x.1 - x'.1 - (x.1 - y.1) = y.1 - x'.1 by abel, norm_sub_rev x.1 y.1] at this
        linarith
      have h := hC1 m hm0 hm1 y x' i
      simp only [Nat.cast_ofNat] at h
      rw [show ((2 : ℝ) + 2 ^ (2 + 1)) = 10 by norm_num,
        show (-((2 : ℝ) + 1)) = (-3 : ℝ) by norm_num] at h
      refine h.trans ?_
      have hp : (1 + ‖y.1 - x'.1‖) ^ (-3 : ℝ) ≤ ((1 + r) / 2) ^ (-3 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hfar (by norm_num)
      have h8 : ((1 + r) / 2) ^ (-3 : ℝ) = 8 * (1 + r) ^ (-3 : ℝ) := by
        rw [Real.div_rpow (by positivity) zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two]
        norm_num
        ring
      have hC1K : C1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
      change 10 * C1 * (1 + ‖y.1 - x'.1‖) ^ (-3 : ℝ) ≤ 10 * K * (8 * (1 + r) ^ (-3 : ℝ))
      rw [← h8]
      gcongr
    have hxbox : ∀ μ, (x.1 μ ≤ x.1 μ ∧ x.1 μ ≤ z.1 μ) ∨ (z.1 μ ≤ x.1 μ ∧ x.1 μ ≤ x.1 μ) :=
      fun μ ↦ by
        rcases le_total (x.1 μ) (z.1 μ) with h | h
        · exact Or.inl ⟨le_rfl, h⟩
        · exact Or.inr ⟨h, le_rfl⟩
    have hwalk := norm_sub_le_of_mem_box F x.1 z.1 hbond _ x hxbox rfl z.2
    have hN : (∑ μ, (z.1 μ - x.1 μ).natAbs : ℝ) ≤ 3 * D := by
      have h1 : ∀ μ, ((z.1 μ - x.1 μ).natAbs : ℝ) ≤ D := fun μ ↦ by
        have := norm_le_pi_norm (x.1 - z.1) μ
        rw [Pi.sub_apply, Int.norm_eq_abs] at this
        rw [Nat.cast_natAbs, Int.cast_abs]
        push_cast at this ⊢
        rw [abs_sub_comm]
        exact this
      calc (∑ μ, (z.1 μ - x.1 μ).natAbs : ℝ) ≤ ∑ _μ : Fin 3, D :=
            Finset.sum_le_sum fun μ _ ↦ h1 μ
        _ = 3 * D := by simp
    have hB0 : 0 ≤ B := by positivity
    have hwalk' : ‖F z - F x‖ ≤ (10 * ((∑ μ, (z.1 μ - x.1 μ).natAbs : ℕ) : ℝ) + 9) * B :=
      hwalk
    have hsteps : (10 * ((∑ μ, (z.1 μ - x.1 μ).natAbs : ℕ) : ℝ) + 9) ≤ 39 * dX := by
      push_cast
      nlinarith
    rw [norm_sub_rev]
    calc ‖F z - F x‖ ≤ 39 * dX * B :=
          hwalk'.trans (mul_le_mul_of_nonneg_right hsteps hB0)
      _ = 3120 * K * (dX * (1 + r) ^ (-3 : ℝ)) := by ring
      _ ≤ 3120 * K * (dX ^ α * (1 + r) ^ (-(2 + α))) :=
          mul_le_mul_of_nonneg_left (mul_rpow_neg_three_le hdX (by linarith) hα1)
            (by positivity)
      _ ≤ 3120 * K * dX ^ α * ((1 + r) ^ (-(2 + α)) + (1 + r') ^ (-(2 + α))) := by
          nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3120) hK0) hdα]
  · -- far: the size bounds
    have hC2K : C2 ≤ K := (le_max_right _ _).trans (le_max_left _ _)
    have hs1 : ‖F x‖ ≤ 2 * K * (1 + r) ^ (-(2 : ℝ)) := by
      refine (hblock x).trans ((hC2 m hm0 hm1 _).trans ?_)
      norm_num
      gcongr
    have hs2 : ‖F z‖ ≤ 2 * K * (1 + r') ^ (-(2 : ℝ)) := by
      refine (hblock z).trans ((hC2 m hm0 hm1 _).trans ?_)
      norm_num
      gcongr
    have hr1 : 1 ≤ 1 + r := le_add_of_nonneg_right (norm_nonneg _)
    have hr2 : 1 ≤ 1 + r' := le_add_of_nonneg_right (norm_nonneg _)
    have hr'le : r' ≤ D + r := by
      have := norm_sub_le (z.1 - x.1) (x'.1 - x.1)
      rw [show z.1 - x.1 - (x'.1 - x.1) = z.1 - x'.1 by abel, norm_sub_rev z.1 x.1,
        norm_sub_rev x'.1 x.1] at this
      exact this
    have hr'D : 1 + r' ≤ 3 * dX := by linarith
    have ht1 := rpow_neg_two_le hr1 (by norm_num : (1 : ℝ) ≤ 2) hB.le hα0 hα1 (d := dX)
    have ht2 := rpow_neg_two_le hr2 (by norm_num : (1 : ℝ) ≤ 3) hr'D hα0 hα1 (d := dX)
    calc ‖F x - F z‖ ≤ ‖F x‖ + ‖F z‖ := norm_sub_le _ _
      _ ≤ 2 * K * (1 + r) ^ (-(2 : ℝ)) + 2 * K * (1 + r') ^ (-(2 : ℝ)) := add_le_add hs1 hs2
      _ ≤ 2 * K * (2 * (dX ^ α * (1 + r) ^ (-(2 + α)))) +
            2 * K * (3 * (dX ^ α * (1 + r') ^ (-(2 + α)))) := by gcongr
      _ ≤ 3120 * K * dX ^ α * ((1 + r) ^ (-(2 + α)) + (1 + r') ^ (-(2 + α))) := by
          have h := mul_nonneg (mul_nonneg hK0 hdα) hT1
          have h' := mul_nonneg (mul_nonneg hK0 hdα) hT2
          nlinarith

end AffineSignedPerm
