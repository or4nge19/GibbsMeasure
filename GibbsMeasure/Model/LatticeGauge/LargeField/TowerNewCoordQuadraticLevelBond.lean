/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordQuadratic
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordSecondJetLayer
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBond

/-!
# The nonlinear part of a row at a bond of the levels

The `l²` bound of the nonlinear part of a row of the continued chart
(`exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette`) at a bond
`(j, y, μ)` of the levels of a separated multiscale geometry, under the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, with `s = L^j`.

* `exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond`.
-/

@[expose] public section

namespace LatticeGauge

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The nonlinear part of a row at a bond of the levels**: under the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `0 ≤ α ≤ α₀`, at a bond `(j, y, μ)` of the levels (`IsLevelBond`), every
field `Z` below `ρ₂ / s` on the two blocks of the bond, `s = L^j`, satisfies
`‖Q_c(Z) - Q_c(0) - Q_c′(0) Z‖ ≤ C s^{2-d} ∑_b ‖Z b‖²`, the sum over the fine links of the two
blocks; `α₀`, `C`, `ρ₂`, `ν₁` depend on `d`, `L` and the algebra. Proof: the rectangle of the two
blocks lies within `(d + 1) s` of `y`, where the plaquettes are within `L² α s⁻²` of `1`. -/
theorem exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ρ₂ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → (Fintype.card ι + 2) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
        {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K (K - j) l.site ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) ∧
            towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
              ({towerIndex L N K (K - j) y, towerIndex L N K (K - j) y + Pi.single μ 1} :
                Finset _) then Z l else 0‖ < ρ₂ * ((L : ℝ) ^ j)⁻¹ →
      ‖towerNewCoordC contourFamily W (K - j) Z ⟨towerIndex L N K (K - j) y, μ⟩ -
          towerNewCoordC contourFamily W (K - j) 0 ⟨towerIndex L N K (K - j) y, μ⟩ -
          fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W (K - j) x
            ⟨towerIndex L N K (K - j) y, μ⟩) 0 Z‖ ≤
        C * ((((L : ℝ) ^ Fintype.card ι) ^ j)⁻¹ * ((L : ℝ) ^ j) ^ 2) *
          blockPairSum (towerIndex L N K (K - j)) (fun b ↦ ‖Z b‖ ^ 2)
            ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨a₀, ha₀, C, hC, ρ₂, hρ₂, ν₁, H2⟩ :=
    exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_rect_plaquette
      (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  refine ⟨a₀ / (L : ℝ) ^ 2, div_pos ha₀ (by positivity), C, hC, ρ₂, hρ₂, ν₁,
    fun N K _ hN k Ω ϱ hΩ hϱ hsep W α hα hαα hU j hjK S y μ hb Z hZ ↦ ?_⟩
  have hLα : (L : ℝ) ^ 2 * α ≤ a₀ := by
    rw [le_div_iff₀ (by positivity)] at hαα
    linarith
  have hKj : K - (K - j) = j := Nat.sub_sub_self hjK
  have hcs : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j) (by rw [hKj]; exact hb.1)
  have hrect : ∀ (jv : ι → ℕ) (μ' ν' : ι) (h : μ' < ν'),
      (∀ κ, jv κ ≤ if κ = μ then 2 * L ^ (K - (K - j)) - 1 else L ^ (K - (K - j)) - 1) →
      jv μ' < (if μ' = μ then 2 * L ^ (K - (K - j)) - 1 else L ^ (K - (K - j)) - 1) →
      jv ν' < (if ν' = μ then 2 * L ^ (K - (K - j)) - 1 else L ^ (K - (K - j)) - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) W
        ⟨towerCorner L N K (K - j) (towerIndex L N K (K - j) y) +
          fun κ ↦ (jv κ : ZMod (towerSize L N K)), μ', ν', h⟩ : unitary A) : A) - 1‖ ≤
        (L : ℝ) ^ 2 * α * (((L : ℝ) ^ (K - (K - j)))⁻¹) ^ 2 := by
    intro jv μ' ν' h hjv _ _
    have hd := torusDist_towerCorner_add_le (Nat.sub_le K j)
      (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
      (Or.inl rfl) jv hjv
    rw [hKj] at hd
    have hd' : torusDist (towerCorner L N K (K - j) (towerIndex L N K (K - j) y) +
        fun κ ↦ (jv κ : ZMod (towerSize L N K))) y ≤ ((Fintype.card ι : ℝ) + 1) *
          layerScale L j (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) y := by
      rw [torusDist_comm, layerScale, layer_const_univ]
      exact ((congrArg (fun x ↦ torusDist x (towerCorner L N K (K - j)
        (towerIndex L N K (K - j) y) + fun κ ↦ (jv κ : ZMod (towerSize L N K)))) hcs).symm).trans_le
          hd
    have hp := norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ hΩ hsep
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne L)) (R := (Fintype.card ι : ℝ) + 1) (by positivity)
      ((le_of_eq (by ring)).trans hϱ) hα le_rfl hU hb
      ⟨towerCorner L N K (K - j) (towerIndex L N K (K - j) y) +
        fun κ ↦ (jv κ : ZMod (towerSize L N K)), μ', ν', h⟩ hd'
    refine hp.trans (le_of_eq ?_)
    rw [layerScale, layer_const_univ, hKj, inv_pow, div_eq_mul_inv]
  have key := H2 N K hN W ((L : ℝ) ^ 2 * α) (mul_nonneg (by positivity) hα) hLα (K - j)
    (Nat.sub_le K j) ⟨towerIndex L N K (K - j) y, μ⟩ hrect Z (by rw [hKj]; exact hZ)
  rw [hKj] at key
  exact key

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_towerNewCoordC_sub_sub_fderiv_le_blockPairSum_sq_of_isLevelBond

end LatticeGauge
