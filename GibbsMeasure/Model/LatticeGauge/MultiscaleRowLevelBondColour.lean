/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowLevelBond

/-!
# The unitary of a row of the block-sum averages is a colour

The rows of the block-sum averages of a small field are compared in `MultiscaleRowLevelBond` with
one unitary of the colour space times the covariant line sums. That unitary is the adjoint colour
of an element of the gauge group of `A`, the product `u(z)⁻¹ u(y)` of two values of the frame of
`exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff`. A subspace of colours
which is stable under the conjugations is therefore stable under it.

* `exists_norm_sq_towerBlockSumAverage_sub_adjointColour_levelLineSum_le`: the comparison at every
  bond of the levels, every `L ≥ 2`, with the element of `unitary A`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **One row against the colour of one unitary times the covariant row**: as
`exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_isLevelBond_coeff`, with the same
constants, the unitary of the row being the adjoint colour of an element `u` of `unitary A`. At
the constant geometry of depth `j` every scale ratio of the frame estimate is `1`. -/
theorem exists_norm_sq_towerBlockSumAverage_sub_adjointColour_levelLineSum_le
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ϱ : ℝ},
    (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
    (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₁ : ℝ}, 0 ≤ ε₁ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2) →
    ∀ {ε₀ : ℝ}, (L : ℝ) ^ 2 * ε₁ ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N →
    (((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) + 1) * L ≤ ϱ → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {j : ℕ}, j ≤ K → ∀ {S : Finset (ι → ZMod (towerSize L N K))}
    {y : ι → ZMod (towerSize L N K)} {μ : ι}, IsLevelBond S L k Ω j y μ →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ u : unitary A,
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * j)) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U (K - j) Y ⟨towerIndex L N K (K - j) y, μ⟩) a :
              ℂ)) -
          (selfAdjoint.adjointColour b τ hτ hb u : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L j
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) y μ)‖ ^ 2 ≤
          (2 * (Fintype.card κ *
              (χ * (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
                Real.exp (blockSumCompareConst ι A L ε₀
                  ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                    ε₀))) * ∑ a', ‖b a'‖) *
              (2 * χ * (1 + ρ * E) * ∑ a', ‖b a'‖)) +
            2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) ^ 2) * (L : ℝ) ^ ((Fintype.card ι + 2) * j) *
            blockPairSum (towerIndex L N K (K - j))
              (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)
              ⟨towerIndex L N K (K - j) y, μ⟩ := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff (ι := ι) (A := A) hL b
  refine ⟨χ, hχ, r, hr, fun N K _ hN k Ω ϱ hΩ hsep U ε₁ hε₁ hU ε₀ hε hC hρ hεr s hs hsN hϱ E hE
    ρ hρ0 hcoef j hjK S y μ hbd o ho ho' ↦ ?_⟩
  have hε₀ : 0 ≤ ε₀ := (mul_nonneg (by positivity) hε₁).trans hε
  have hR : (0 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) * (3 * s + 5 * L + 2) := by positivity
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLj : (L : ℝ) ^ j ≠ 0 := (pow_pos hL0 j).ne'
  have hi : K - j ≤ K := Nat.sub_le K j
  have hij : K - (K - j) = j := Nat.sub_sub_self hjK
  set c : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι := ⟨towerIndex L N K (K - j) y, μ⟩
    with hcdef
  have hcs : towerCorner L N K (K - j) c.site = y :=
    towerCorner_towerIndex_of_blockCorner hi (by rw [hij]; exact hbd.1)
  have hcd : c.dir = μ := rfl
  have hc : IsLevelBond S L k Ω j (towerCorner L N K (K - j) c.site) c.dir := by
    rw [hcs, hcd]
    exact hbd
  have hlay : ∀ z, layerScale L j (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) z =
      (L : ℝ) ^ j := fun z ↦ by rw [layerScale, layer_const_univ]
  obtain ⟨u, hlink, ha⟩ := H N K hN hjK (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K)))) U
    hε₀ hC hρ hεr hs hsN hE hρ0 hcoef hi c (by simp only [layer_const_univ, le_refl])
    (fun p hp ↦ norm_plaquetteHolonomy_sub_one_le_of_isLevelBond_const_univ hΩ hsep
      (by omega) hR hϱ hε₁ hε hU hc p hp)
  refine ⟨(u (levelEmbedN L N K (K - j) c.site))⁻¹ * u (towerCorner L N K (K - j) c.site),
    fun Y ↦ ?_⟩
  -- the frame term, at the constant geometry
  have h₁ := ha Y
  have hpair : ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      towerIndex L N K (K - j) l.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N (K - j)))) ∧
      towerIndex L N K (K - j) (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N (K - j))))),
      ∑ a, b.repr (Y l) a ^ 2 = blockPairSum (towerIndex L N K (K - j))
      (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c := by
    rw [blockPairSum_apply]
    exact sum_congr rfl fun l _ ↦ (norm_toLp_ofReal_sq _).symm
  rw [hpair, layer_const_univ, hlay, hij, mul_inv_cancel₀ (pow_pos hL0 _).ne', div_self hLj,
    mul_one, mul_one] at h₁
  -- the line term, in the frame near `1`
  have hη : 0 ≤ (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
      layerScale L j (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N K))))
        (towerCorner L N K (K - j) c.site) :=
    div_nonneg (mul_nonneg (by positivity) hε₀) (by rw [hlay]; positivity)
  have h₂ := norm_blockLineSum_gaugeField_sub_levelLineSum_le_of_frame b hτ hb ho hi c
    (by simp only [layer_const_univ, le_refl]) hs hsN U u hη hlink Y
  -- the lines of the block lie in its two blocks
  have h₃ : (∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - (K - j)) x =
      towerCorner L N K (K - j) c.site), ∑ t ∈ range (L ^ (K - (K - j))),
      ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y ⟨x + t • (Pi.single c.dir 1 :
        ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) : 𝔼)‖) ^ 2 ≤
      ((L : ℝ) ^ (K - (K - j))) ^ (Fintype.card ι + 1) * ((L : ℝ) ^ (K - (K - j)) *
        blockPairSum (towerIndex L N K (K - j))
          (fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2) c) := by
    have h := sq_sum_sum_le_card_mul_sum_sum_sq
      (univ.filter (fun x ↦ blockCorner L (K - (K - j)) x = towerCorner L N K (K - j) c.site))
      (range (L ^ (K - (K - j)))) (fun x t ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr
        (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) : 𝔼)‖)
    rw [card_filter_blockCorner_towerCorner_mul_card_range hi] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hm := towerLineMajorant_le_towerPairMajorant (L := L) (N := N) (K := K) hi
      (f := fun l ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr (Y l) a : ℂ)) : 𝔼)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) c
    rw [add_mul, one_mul, pow_add, mul_inv, mul_assoc,
      mul_le_mul_iff_of_pos_left (inv_pos.2 (pow_pos hL0 _)),
      inv_mul_le_iff₀ (pow_pos hL0 _)] at hm
    exact hm
  have key := norm_add_unitary_apply_sq_le
    ((selfAdjoint.adjointColour b τ hτ hb (u (levelEmbedN L N K (K - j) c.site)))⁻¹) _ _ h₁ h₂ h₃
  have hid := toLp_smul_towerBlockSumAverage_sub_adjointColour_levelLineSum_eq b hτ hb ho ho' hi U
    u Y c
  rw [hij] at hid
  rw [hij, ← hid, hlay] at key
  rw [hcs] at key ⊢
  refine key.trans (le_of_eq ?_)
  have e₁ : (Fintype.card ι + 1) * (L : ℝ) ^ j *
      ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
        (L : ℝ) ^ j) = (Fintype.card ι + 1) *
      ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) := by
    field_simp
  rw [e₁, show (L : ℝ) ^ ((Fintype.card ι + 2) * j) = ((L : ℝ) ^ j) ^ (Fintype.card ι + 2) by
    rw [← pow_mul, Nat.mul_comm]]
  ring

end LatticeGauge.Multiscale
