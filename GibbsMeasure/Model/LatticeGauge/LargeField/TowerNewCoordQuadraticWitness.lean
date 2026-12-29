/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordQuadratic
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone

/-!
# A joint witness of the hypotheses of the `l²` bound of the nonlinear part of a row

* `towerNewCoordC_sub_sub_fderiv_rect_plaquette_witness`: a curved background of `2 × 2` unitaries
  with the rectangle plaquette bound, and a field on the two blocks of the coarse link, below the
  radius, with non-commuting values on two distinct links of the blocks.
-/

@[expose] public section

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Matrix.Norms.L2Operator in
/-- **Joint witness of the hypotheses of
`exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette`** at `2 × 2`
matrices: for every `a₀ > 0`, `ρ₂ > 0`, torus base `N`, depth `K`, level `i < K` and coarse link
`c` of level `i`, a field `U` satisfies the rectangle plaquette bound with `a = a₀` and has no flat
plaquette in the directions `μ₀ < ν₀`, and a field `Z` below `ρ₂ / s` on the two blocks of `c`
takes non-commuting values on two distinct links `l₁`, `l₂` of the two blocks.
Exercises: (i) premise satisfiability; (iii) a curved background and a non-commutative field on
the two blocks. Not the non-vanishing of the nonlinear part `Q_c(Z) - Q_c(0) - Q_c′(0) Z`. -/
theorem towerNewCoordC_sub_sub_fderiv_rect_plaquette_witness {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (N K i : ℕ) [NeZero N] (hiK : i < K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {a₀ ρ₂ : ℝ} (ha₀ : 0 < a₀) (hρ₂ : 0 < ρ₂) :
    ∃ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
        (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
            unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ a₀ * (((L : ℝ) ^ (K - i))⁻¹) ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) U ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∃ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix (Fin 2) (Fin 2) ℂ)
        (l₁ l₂ : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Z l else 0‖ <
          ρ₂ * ((L : ℝ) ^ (K - i))⁻¹ ∧ l₁ ≠ l₂ ∧
        (towerIndex L N K i l₁.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (l₁.site + Pi.single l₁.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)) ∧
        (towerIndex L N K i l₂.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (l₂.site + Pi.single l₂.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)) ∧
        Z l₁ * Z l₂ ≠ Z l₂ * Z l₁ := by
  obtain ⟨U, hU1, hU2⟩ := towerNewCoordC_rect_plaquette_witness hμν (L := L) N K i c ha₀
  refine ⟨U, hU1, hU2, ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hKi : i ≤ K := hiK.le
  have hs2 : 2 ≤ L ^ (K - i) :=
    hL.trans ((pow_one L).symm.le.trans (Nat.pow_le_pow_right hL0 (by omega)))
  have hn : 1 < towerSize L N K := by
    rw [towerSize_eq]
    have h1 : 2 ≤ L ^ K :=
      hL.trans ((pow_one L).symm.le.trans (Nat.pow_le_pow_right hL0 (by omega)))
    exact lt_of_lt_of_le (by norm_num) (h1.trans (Nat.le_mul_of_pos_right _ (NeZero.pos N)))
  have : Fact (1 < towerSize L N K) := ⟨hn⟩
  -- two links of the two blocks
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ι → ZMod (towerSize L N K), x₀ = towerCorner L N K i c.site :=
    ⟨_, rfl⟩
  have h0 : towerIndex L N K i x₀ = c.site := by rw [hx₀]; exact towerIndex_towerCorner hKi c.site
  have hmem : ∀ x : ι → ZMod (towerSize L N K), (towerIndex L N K i x = c.site ∨
      towerIndex L N K i x = c.site + Pi.single c.dir 1) →
      towerIndex L N K i x ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
    rintro x (h | h) <;> rw [h] <;> simp
  have h1 := towerIndex_add_single_eq_or hKi x₀ c.dir
  rw [h0] at h1
  have h2 := towerIndex_add_nsmul_single_eq_or hKi x₀ c.dir hs2
  rw [h0] at h2
  have e2 : x₀ + Pi.single c.dir 1 + Pi.single c.dir 1 = x₀ + 2 • Pi.single c.dir 1 := by
    rw [add_assoc, two_nsmul]
  obtain ⟨l₁, hl₁⟩ : ∃ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l = ⟨x₀, c.dir⟩ :=
    ⟨_, rfl⟩
  obtain ⟨l₂, hl₂⟩ : ∃ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l = ⟨x₀ + Pi.single c.dir 1, c.dir⟩ := ⟨_, rfl⟩
  have hne : l₁ ≠ l₂ := by
    intro h
    simp only [hl₁, hl₂, LatticeLink.mk.injEq, and_true] at h
    have h' := congrFun h c.dir
    rw [Pi.add_apply, Pi.single_eq_same] at h'
    have h10 : (1 : ZMod (towerSize L N K)) = 0 := by linear_combination -h'
    exact one_ne_zero h10
  have hc₁ : towerIndex L N K i l₁.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      towerIndex L N K i (l₁.site + Pi.single l₁.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
    rw [hl₁]
    exact ⟨hmem _ (Or.inl h0), hmem _ h1⟩
  have hc₂ : towerIndex L N K i l₂.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      towerIndex L N K i (l₂.site + Pi.single l₂.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) := by
    rw [hl₂]
    have h2' : towerIndex L N K i (x₀ + Pi.single c.dir 1 + Pi.single c.dir 1) = c.site ∨
        towerIndex L N K i (x₀ + Pi.single c.dir 1 + Pi.single c.dir 1) =
          c.site + Pi.single c.dir 1 := by
      rw [e2]
      exact h2
    exact ⟨hmem _ h1, hmem _ h2'⟩
  -- the values: two matrix units scaled below the radius
  obtain ⟨S₁, hS₁⟩ : ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S = Matrix.single 0 1 1 := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : Matrix (Fin 2) (Fin 2) ℂ, S = Matrix.single 1 0 1 := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ρ₂ * ((L : ℝ) ^ (K - i))⁻¹ := ⟨_, rfl⟩
  have hε0 : 0 < ε := by
    rw [hε]
    exact mul_pos hρ₂ (inv_pos.2 (pow_pos (Nat.cast_pos.2 hL0) _))
  have hX : 0 < ‖S₁‖ + ‖S₂‖ + 1 := by positivity
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (2 * (‖S₁‖ + ‖S₂‖ + 1)) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact div_pos hε0 (by positivity)
  have htX : t * (‖S₁‖ + ‖S₂‖ + 1) = ε / 2 := by
    rw [ht, div_mul_eq_mul_div, mul_div_mul_right _ _ hX.ne']
  have hA : ‖(t : ℂ) • S₁‖ + ‖(t : ℂ) • S₂‖ < ε := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
    nlinarith [norm_nonneg S₁, norm_nonneg S₂]
  obtain ⟨Z, hZ⟩ : ∃ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix (Fin 2) (Fin 2) ℂ,
      Z = fun l ↦ if l = l₁ then (t : ℂ) • S₁ else if l = l₂ then (t : ℂ) • S₂ else 0 :=
    ⟨_, rfl⟩
  have hZ₁ : Z l₁ = (t : ℂ) • S₁ := by simp [hZ]
  have hZ₂ : Z l₂ = (t : ℂ) • S₂ := by simp [hZ, hne.symm]
  have hZl : ∀ l, ‖Z l‖ ≤ ‖(t : ℂ) • S₁‖ + ‖(t : ℂ) • S₂‖ := fun l ↦ by
    simp only [hZ]
    split_ifs
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [norm_zero]
      positivity
  have hcomm : Z l₁ * Z l₂ ≠ Z l₂ * Z l₁ := by
    rw [hZ₁, hZ₂, hS₁, hS₂]
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [ht0.ne'] at h00
  refine ⟨Z, l₁, l₂, ?_, hne, hc₁, hc₂, hcomm⟩
  rw [← hε]
  refine (pi_norm_lt_iff hε0).2 fun l ↦ lt_of_le_of_lt ?_ ((hZl l).trans_lt hA)
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.towerNewCoordC_sub_sub_fderiv_rect_plaquette_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms towerNewCoordC_sub_sub_fderiv_rect_plaquette_witness

end LatticeGauge
