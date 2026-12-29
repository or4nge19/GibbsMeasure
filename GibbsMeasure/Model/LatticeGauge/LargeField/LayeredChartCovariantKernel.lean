/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateSourceScaled
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGreenPointwise

/-!
# The pseudolocality of the linearising map on the covariant layered space

T. Bałaban, CMP 102 (1985), 277, (63)–(73) (PDF pp. 287–289): the functional derivative of the
linearising map `D` at the chart of the retained rows at a background with the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on the space of every scaling `S` of the fields whose link weights are at
least the layer scale (the configuration norm of the print, `covariantGradScaling` at the weights
`L^{j(l)}`, `L^{2 j(l)}`, is one: `layerScale_le_pow_linkLayer`).

* `fderiv_structureNewCoordC_single_apply_eq_zero_scaledSup`: a row of the chart does not read the
  links off its two blocks, on every scaled space.
* `exists_norm_fderiv_structureNewCoordC_sub_single_le_of_layer`: the link form of (72) at the
  chart, `‖(Φ′(z) - Φ′(0)) (δ_l u) (j, c)‖ ≤ C ‖z‖ s^{1-d} ‖u‖` (`s = L^{K-j}`) on a ball.
* `exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer`: REDUCTION of (73) at
  the chart to (45), (46) of `H` and the value bound of the kernel of `H` used inside (69).
* `exists_fderiv_fderiv_linearizingMap_structureNewCoordC_zero_of_layer`: REDUCTION of the
  recursion after (56) at the chart to (45), (46): `D″(0) = Φ″(0)` and the third derivative.
* `norm_toFun_towerFlatVariationalH_single_le`: the flat `H` has the value bound of its kernel in
  the entry form, from the bound (161) of its matrix entries.
* `norm_sum_clm_fderiv_single_le_of_rate`: the transposed derivative `𝔇*(A′) φ` of every map with
  the bound (73) at `A′`, on a family `φ` of continuous linear maps on the rows of size `M s^r`,
  tested on `δ_l u`: the form in which (85), (88), (89), (90) read `𝔇*` and `𝔇₂*`.
-/

@[expose] public section

open Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **A row of the chart does not read the links off its two blocks, on every scaled space** (the
read region of T. Bałaban, CMP 98 (1985), 17, Proposition 4, PDF p. 38: the average at a coarse
bond `c` is an analytic function of the variables on the bonds of the blocks of `c₋` and `c₊`,
read along the composite). For a contour choice `F`, every unitary background `U`, bonds `R`,
every scaling `S` of the fields and every field `z` of `ScaledSup S`, the derivative at `z` of the
rows `structureNewCoordC F U R` in the direction of a fine link `l` that does not have both end
points in the blocks of level `j` of `c₋`, `c₊` vanishes at the row `(j, c)`. The statement of
`fderiv_structureNewCoordC_single_apply_eq_zero_at` (the case `S = layerCurlScaling`) for every
scaling, by the same proof (`towerNewCoordC_apply_congr_of_towerIndex`). -/
theorem fderiv_structureNewCoordC_single_apply_eq_zero_scaledSup
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {L N K : ℕ} [NeZero L]
    [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    {κ : Type*} [Fintype κ]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A)
    (z : ScaledSup S) (j : Fin (K + 1)) (c : R j)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A)
    (hl : ¬ ((towerIndex L N K j l.site = c.1.site ∨
        towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
      (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1))) :
    fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC F U R (ScaledSup.toFun Z)) z
        (ScaledSup.ofFun S (Pi.single l u)) j c = 0 := by
  refine fderiv_apply_apply_eq_zero_of_forall_add_smul_eq fun t ↦ ?_
  change towerNewCoordC F U j
      (ScaledSup.toFun (z + t • ScaledSup.ofFun S (Pi.single l u))) c.1 =
    towerNewCoordC F U j (ScaledSup.toFun z) c.1
  refine towerNewCoordC_apply_congr_of_towerIndex F hF (Nat.le_of_lt_succ j.2) c.1
    fun l' h1 h2 ↦ ⟨rfl, ?_⟩
  have hne : l' ≠ l := fun h ↦ hl (by subst h; exact ⟨h1, h2⟩)
  simp only [ScaledSup.toFun_add, ScaledSup.toFun_smul, ScaledSup.toFun_ofFun, Pi.add_apply,
    Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero, add_zero]

/-- Said first: the link form of T. Bałaban, CMP 102 (1985), 277, (72) (PDF p. 289: the
derivative of `C_j` at a point of the ball, from the bound (157) of CMP 98 on the derivative
defect), with `‖z‖` in the place of `2 ε₃`, on the space of every scaling `S` of the fields whose
link weights are at least the layer scale, at a background with the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`; on the scope `N ≥ ν₁`, separation `ϱ ≥ 2 (d + 1) L`, with
`F = contourFamily`. The constant is `L` times the constant of the rows of
`exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer`: the two blocks of a retained row of
level `j` read links of layer at least `K - j - 1`, so `s ‖Z_c‖ ≤ L ‖Z‖`.

**The derivative defect of the chart in the direction of one link, on every scaled space.** For
`2 ≤ L` there are `α₀ > 0`, `C ≥ 0`, `ρ > 0` and `ν₁`, depending on `d`, `L` and the algebra,
such that for every torus base `N ≥ ν₁`, depth `K`, domain sequence `Ω` with separation
`ϱ ≥ 2 (d + 1) L`, background `W` with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `0 ≤ α ≤ α₀`, scaling `S`
with `ℓ(l₋) ≤ S.weight l` on every link, `z` in the ball of radius `ρ` of `ScaledSup S`, row
`(j, c)`, fine link `l` and `u ∈ A`: `‖(Φ′(z) - Φ′(0)) (δ_l u) (j, c)‖ ≤ C ‖z‖ s^{1-d} ‖u‖`,
`s = L^{K-j}`, `Φ = structureNewCoordC contourFamily W (retainedBonds …)` on `ScaledSup S`; this
is the premise `hT` of `norm_fderiv_linearizingMap_single_le_of_rate_of_source_scaledSup`. Proof:
on the ball every row is differentiable at `z` and `Φ′(z) v (j, c)` is the derivative of the row
applied to `v` (`hasFDerivAt_pi`); the defect of the row is at most `C₃ (s ‖Z_c‖) s^{1-d}` times
the sum of `‖δ_l u‖` over the links of its two blocks, which is at most `‖u‖`. -/
theorem exists_norm_fderiv_structureNewCoordC_sub_single_le_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ρ > 0, ∃ ν₁ : ℕ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι + 1) * L ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ z ∈ ball (0 : ScaledSup S) ρ, ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC contourFamily W
              (retainedBonds L N K Ω) (ScaledSup.toFun Z)) z
              (ScaledSup.ofFun S (Pi.single l u)) j c -
            fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC contourFamily W
              (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
              (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) *
            ‖u‖ := by
  obtain ⟨α₀, hα₀, C₁, -, C₃, hC₃, e₀, he₀, ν₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  refine ⟨α₀, hα₀, C₃ * L, by positivity, e₀ / L, div_pos he₀ hLr, ν₁,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS z hz j c l u ↦ ?_⟩
  have hϱL : (L : ℝ) ≤ ϱ := by
    have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have h2 : (L : ℝ) ≤ 2 * (Fintype.card ι + 1) * L :=
      le_mul_of_one_le_left hLr.le (by linarith)
    exact h2.trans hϱ
  -- the cylinder of a retained row is controlled by the scaled norm
  have hcmp : ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ω i) (Z : ScaledSup S),
      (L : ℝ) ^ (K - (i : ℕ)) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
          then ScaledSup.toFun Z l else 0‖ ≤ L * ‖Z‖ := by
    intro i b Z
    have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - (i : ℕ)) := pow_pos hLr _
    refine (mul_le_mul_of_nonneg_left ?_ hs0.le).trans
      (mul_div_cancel₀ ((L : ℝ) * ‖Z‖) hs0.ne').le
    refine (pi_norm_le_iff_of_nonneg
      (div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le)).2 fun l ↦ ?_
    split_ifs with hl
    · have hsite : towerIndex L N K i l.site = b.1.site ∨
          towerIndex L N K i l.site = b.1.site + Pi.single b.1.dir 1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hl.1
      have hlay := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱL b.2 hsite
      have hsl : (L : ℝ) ^ (K - (i : ℕ)) ≤ L * S.weight l := by
        calc (L : ℝ) ^ (K - (i : ℕ)) ≤ (L : ℝ) ^ (Multiscale.layer K Ω l.site + 1) :=
              pow_le_pow_right₀ hL1 hlay
          _ = L * Multiscale.layerScale L K Ω l.site := by
              rw [Multiscale.layerScale, pow_succ, mul_comm]
          _ ≤ L * S.weight l := mul_le_mul_of_nonneg_left (hS l) hLr.le
      rw [le_div_iff₀ hs0]
      calc ‖ScaledSup.toFun Z l‖ * (L : ℝ) ^ (K - (i : ℕ)) ≤
            ‖ScaledSup.toFun Z l‖ * (L * S.weight l) :=
            mul_le_mul_of_nonneg_left hsl (norm_nonneg _)
        _ = L * (S.weight l * ‖ScaledSup.toFun Z l‖) := by ring
        _ ≤ L * ‖Z‖ := mul_le_mul_of_nonneg_left (ScaledSup.weight_mul_norm_le Z l) hLr.le
    · rw [norm_zero]
      exact div_nonneg (mul_nonneg hLr.le (norm_nonneg _)) hs0.le
  have hcyl : ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ω i) (Z : ScaledSup S),
      ‖Z‖ < e₀ / L →
      (L : ℝ) ^ (K - (i : ℕ)) * ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i l.site ∈ ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
            towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
              ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
          then ScaledSup.toFun Z l else 0‖ < e₀ := fun i b Z hZ ↦ by
    refine (hcmp i b Z).trans_lt ?_
    rw [lt_div_iff₀ hLr] at hZ
    linarith
  -- every retained row: differentiable on the ball, with the bound of its derivative defect
  have hrow : ∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ω i) (Z : ScaledSup S),
      ‖Z‖ < e₀ / L →
      DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) (ScaledSup.toFun Z) ∧
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        ‖(fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) (ScaledSup.toFun Z) -
            fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) 0) δ‖ ≤
          C₃ * ((L : ℝ) ^ (K - (i : ℕ)) *
            ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              if towerIndex L N K i l.site ∈
                  ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
              then ScaledSup.toFun Z l else 0‖) *
            ((((L : ℝ) ^ Fintype.card ι) ^ (K - (i : ℕ)))⁻¹ * (L : ℝ) ^ (K - (i : ℕ))) *
            blockPairSum (towerIndex L N K i) (fun b' ↦ ‖δ b'‖) b.1 := by
    intro i b Z hZ
    obtain ⟨x₀, hx, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ b.2
    have h := (H N K hN K Ω (fun j _ hj ↦ hΩ.antitone j hj) ϱ hϱ hΩ.separated_of_one_le W α hα
      hαα i i.is_le b.1 x₀ hx hlay (fun p _ ↦ hW p)).2 (ScaledSup.toFun Z) (hcyl i b Z hZ)
    exact ⟨h.1, fun δ ↦ (h.2 δ).2⟩
  -- the derivative of the chart, row by row
  have hj : ∀ (Z : ScaledSup S), ‖Z‖ < e₀ / L → ∀ (i : Fin (K + 1))
      (b : retainedBonds L N K Ω i),
      HasFDerivAt (fun Z' : ScaledSup S ↦
          towerNewCoordC contourFamily W i (ScaledSup.toFun Z') b.1)
        ((fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) (ScaledSup.toFun Z)).comp
          (ScaledSup.equiv S : ScaledSup S →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
        Z := by
    intro Z hZ i b
    have h1 : HasFDerivAt (fun x ↦ towerNewCoordC contourFamily W i x b.1)
        (fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) (ScaledSup.toFun Z))
        ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A) Z) := by
      rw [ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
      exact (hrow i b Z hZ).1.hasFDerivAt
    exact h1.comp Z (ScaledSup.equiv S : ScaledSup S →L[ℂ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A).hasFDerivAt
  have hΦ : ∀ (Z : ScaledSup S), ‖Z‖ < e₀ / L → ∀ v : ScaledSup S,
      fderiv ℂ (fun Z' : ScaledSup S ↦ structureNewCoordC contourFamily W
        (retainedBonds L N K Ω) (ScaledSup.toFun Z')) Z v j c =
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) (ScaledSup.toFun Z)
          (ScaledSup.toFun v) := by
    intro Z hZ v
    have hd := hasFDerivAt_pi.2 fun i ↦ hasFDerivAt_pi.2 fun b ↦ hj Z hZ i b
    unfold structureNewCoordC
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
  have hz' : ‖z‖ < e₀ / L := mem_ball_zero_iff.1 hz
  have h0' : ‖(0 : ScaledSup S)‖ < e₀ / L := by
    rw [norm_zero]
    exact div_pos he₀ hLr
  rw [hΦ z hz', hΦ 0 h0', ScaledSup.toFun_zero, ScaledSup.toFun_ofFun]
  have hb : blockPairSum (towerIndex L N K j)
      (fun b' ↦ ‖(Pi.single l u : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) b'‖) c.1 ≤
        ‖u‖ := by
    rw [blockPairSum_apply]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _).trans (le_of_eq ?_)
    rw [Fintype.sum_eq_single l fun b' hb' ↦ by simp [Pi.single_eq_of_ne hb'],
      Pi.single_eq_same]
  have hb0 : 0 ≤ blockPairSum (towerIndex L N K j)
      (fun b' ↦ ‖(Pi.single l u : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) b'‖) c.1 :=
    blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) _
  have hX : (((L : ℝ) ^ Fintype.card ι) ^ (K - (j : ℕ)))⁻¹ * (L : ℝ) ^ (K - (j : ℕ)) =
      (L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι) := by
    rw [← pow_mul, mul_comm (Fintype.card ι), inv_mul_eq_div]
  have hX0 : 0 ≤ (L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι) := by
    positivity
  have key := (hrow j c z hz').2 (Pi.single l u)
  rw [hX] at key
  have hc := hcmp j c z
  calc ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) (ScaledSup.toFun z)
          (Pi.single l u) -
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) 0 (Pi.single l u)‖ =
      ‖(fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) (ScaledSup.toFun z) -
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) 0) (Pi.single l u)‖ := rfl
    _ ≤ _ := key
    _ ≤ C₃ * (L * ‖z‖) * ((L : ℝ) ^ (K - (j : ℕ)) /
          (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) * ‖u‖ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hC₃) hX0) hb hb0
          (by positivity)
    _ = C₃ * L * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) /
          (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) * ‖u‖ := by ring

/-- Said first: a REDUCTION of T. Bałaban, CMP 102 (1985), 277, (73) (PDF p. 289), at the chart of
the retained rows at a background with the layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on the space of
every scaling `S` of the fields whose link weights are at least the layer scale, to three
properties of `H` named first: (45) in the carrier's block-sum form, (46) (`‖H‖ ≤ η`), and the
value bound of its kernel used inside (69) (PDF p. 288) in the entry form: the value at a fine
link `l` of `H` applied to the datum `w` on one retained row `p` is at most
`B₀ e^{-δ₀ D(l̄, p₋)} (L^{K-j(p)})⁻¹ ‖w‖` (`l̄` the layer corner of `l`, `p₋` the anchor of `p`,
`D` the layered distance; the print's `|Lʲη H(b, c′)| ≤ B₀ (L^{j′}η)^{-d} e^{-δ₀ d(c₋, c′₋)}` has
the scale of the link in the place of the scale of the row). The operator `H` of the print at `W`
(the constrained minimiser, PDF p. 285) is owed by its construction. On the scope `N ≥ ν₁`,
separation `ϱ ≥ ϱ₀`, with `F = contourFamily`. WEAKER THAN THE PRINT, as
`norm_fderiv_linearizingMap_single_le_of_rate_of_source_scaledSup`: the rate `δ` and the gap `g`
(`log L / (ϱ - 1) ≤ g / 2`, `log L / (ϱ - 1) ≤ δ₀ - (δ + g)`) in the place of `½ δ₀`; the scale
`ℓ(l)` of the link in the place of `Lʲη`; the conditions on the radius `a` in the place of
`9 C₂ B₀ ε₃ d c₁(½) ≤ ½`. The chart constants `C`, `ρT`, `ρc`, `M` are chosen before the volume,
the depth, the domains and the background.

**CMP 102b (73) at the chart of a background with the layer bound.** For `2 ≤ L` there are
`α₀ > 0`, `C ≥ 0`, `ρT > 0`, `ρc > 0`, `M ≥ 0`, `ν₁` and `ϱ₀`, depending on `d`, `L` and the
algebra, such that for every tower, domain sequence, background and scaled space as above, every
`H` with (45), `‖H‖ ≤ η` and the kernel bound at the rate `δ₀`, every `δ ≥ 0`, `g > 0` as above
and every radius `a` with the conditions below, `D = linearizingMap (Φ - Φ′(0)) H` satisfies, for
`‖A′‖ < a`, every fine link `l`, `u ∈ A` and row `(j, c)`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. Proof: on the scaling `S′` with the link weights of `S` and no derivative
part (`‖Z‖_{S′} ≤ ‖Z‖_S`) the chart premises of
`norm_fderiv_linearizingMap_single_le_of_rate_of_source_scaledSup` are theorems
(`exists_norm_fderiv_structureNewCoordC_sub_single_le_of_layer`,
`exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer`,
`exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer` with (45),
`fderiv_structureNewCoordC_single_apply_eq_zero_scaledSup`), and the kernel bound in layered
units is `norm_layerScale_smul_toFun_le_of_rate_of_entry`; the linearising map on `S` is the one
on `S′` composed with the identity of the fields (it reads its domain only through the values),
and so is its derivative. -/
theorem exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ρT > 0, ∃ ρc > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ,
      ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (η : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ η →
      ∀ B₀ δ₀ δ g : ℝ, 0 ≤ B₀ → 0 ≤ δ → 0 < g →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ a : ℝ, a ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)) →
      2 * (24 * M / ρc ^ 2) * η * a ≤ 1 → 2 * a ≤ ρT → 2 * a ≤ ρc →
      2 * Fintype.card ι * L * C * (2 * a) *
          Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
          (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
            Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ A' : ScaledSup S, ‖A'‖ < a →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        ‖fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
          4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
            ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
              Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
              (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
                towerCorner L N K j c.1.site
              else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
                (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
              (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨αT, hαT, C, hC, ρT, hρT, νT, HT⟩ :=
    exists_norm_fderiv_structureNewCoordC_sub_single_le_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₄, hα₄, ρc, hρc, M, hM, ν₄, H4⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₆, hα₆, ν₆, ϱ₆, H6⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine ⟨min αT (min α₄ α₆), lt_min hαT (lt_min hα₄ hα₆), C, hC, ρT, hρT, ρc, hρc, M, hM,
    max νT (max ν₄ ν₆), max ϱ₆ (max (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L)
      (max (2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L) 2)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H η hH hη B₀ δ₀ δ g hB₀ hδ hg hker hθ hθg
      hcond a ha1 ha2 ha3 ha4 ha5 ↦ ?_⟩
  intro Φ D A' hA' l u j c
  -- the scope
  have hϱ6 : ϱ₆ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ
  have hϱ1 : 1 < ϱ := one_lt_two.trans_le
    ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hϱ)
  have hϱ2 : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hL0.le) hϱR
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  have hNT : νT ≤ N := (le_max_left _ _).trans hN
  have hN4 : ν₄ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN6 : ν₆ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hαT' : α ≤ αT := hαα.trans (min_le_left _ _)
  have hα4' : α ≤ α₄ := hαα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα6' : α ≤ α₆ := hαα.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the scaling with the link weights of `S` and no derivative part
  obtain ⟨S', hS'w, hS'n⟩ : ∃ S' : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A,
      (∀ l, S'.weight l = S.weight l) ∧
      ∀ Z : ScaledSup S, ‖ScaledSup.ofFun S' (ScaledSup.toFun Z)‖ ≤ ‖Z‖ := by
    refine ⟨⟨S.weight, S.weight_pos, fun _ ↦ 0, fun _ ↦ le_rfl, 0⟩, fun _ ↦ rfl, fun Z ↦ ?_⟩
    refine (ScaledSup.norm_le_iff (norm_nonneg Z)).2 ⟨fun i ↦ ?_, fun k ↦ ?_⟩
    · exact ScaledSup.weight_mul_norm_le Z i
    · simp
  have hS' : ∀ l, Multiscale.layerScale L K Ω l.site ≤ S'.weight l := fun l ↦
    (hS l).trans_eq (hS'w l).symm
  obtain ⟨e, he⟩ : ∃ e : ScaledSup S ≃L[ℂ] ScaledSup S',
      ∀ Z, e Z = ScaledSup.ofFun S' (ScaledSup.toFun Z) :=
    ⟨(ScaledSup.equiv S).trans (ScaledSup.equiv S').symm, fun _ ↦ by
      simp only [ContinuousLinearEquiv.trans_apply, ScaledSup.equiv_symm_apply,
        ScaledSup.equiv_apply]⟩
  have hen : ∀ Z, ‖e Z‖ ≤ ‖Z‖ := fun Z ↦ by
    rw [he]
    exact hS'n Z
  obtain ⟨H', hH'⟩ : ∃ H' : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup S', ∀ w, H' w = e (H w) :=
    ⟨(e : ScaledSup S →L[ℂ] ScaledSup S').comp H, fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]⟩
  have hHH : ∀ w, ScaledSup.toFun (H' w) = ScaledSup.toFun (H w) := fun w ↦ by
    rw [hH', he, ScaledSup.toFun_ofFun]
  obtain ⟨H'', hH''⟩ : ∃ H'' : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup (layerCurlScaling A L K N Ω),
      ∀ w, ScaledSup.toFun (H'' w) = ScaledSup.toFun (H w) :=
    ⟨((ScaledSup.equiv (layerCurlScaling A L K N Ω)).symm :
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          ScaledSup (layerCurlScaling A L K N Ω)).comp
      ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
        LatticeLink (ι → ZMod (towerSize L N K)) ι → A).comp H), fun _ ↦ by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ScaledSup.equiv_symm_apply, ScaledSup.toFun_ofFun, ScaledSup.equiv_apply]⟩
  have hη0 : 0 ≤ η := (norm_nonneg _).trans hη
  have hH'η : ‖H'‖ ≤ η := ContinuousLinearMap.opNorm_le_bound _ hη0 fun w ↦ by
    rw [hH']
    exact (hen _).trans ((H.le_opNorm w).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _)))
  -- the premises of the chart on `S′`
  obtain ⟨han, h0, hbd⟩ := H4 N K Mc hN4 ϱ Ω hΩ hϱ2 W α hα hα4' hW _ S' hS'
  have hT := HT N K Mc hNT ϱ Ω hΩ hϱ2 W α hα hαT' hW _ S' hS'
  have hHΦ : ∀ w, fderiv ℂ (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
      (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 (H' w) = w := fun w ↦ by
    rw [H6 N K Mc hN6 ϱ Ω hΩ hϱ6 W α hα hα6' hW _ S' (H' w)]
    funext j' b
    rw [hHH w]
    exact hH w j' b
  have hHk : ∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
          ScaledSup.toFun (H' fun j b ↦ X ⟨j, b⟩) l‖ ≤
        B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          Real.exp (-((δ + g) * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖ := by
    intro X l'
    have h := norm_layerScale_smul_toFun_le_of_rate_of_entry hΩ hϱ1 H'' hB₀ hθ
      (fun p w l'' ↦ by rw [hH'']; exact hker p w l'') X l'
    rw [hH''] at h
    rw [hHH]
    exact h
  have key := norm_fderiv_linearizingMap_single_le_of_rate_of_source_scaledSup hL hΩ hT hC hρc
    han hbd h0 hHΦ hH'η
    (fun z j' c' l' u' hl' ↦ fderiv_structureNewCoordC_single_apply_eq_zero_scaledSup
      isContourChoice_contourFamily W (retainedBonds L N K Ω) S' z j' c' l' u' hl')
    hB₀ hδ hg hHk hϱ1 hϱ' hϱR hθg hcond ha1 ha2 ha3 ha4 ha5 ((hen A').trans_lt hA') l u j c
  -- the linearising map on `S` through the one on `S′`
  have hΦe : Φ = (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
      (retainedBonds L N K Ω) (ScaledSup.toFun Z)) ∘ e := by
    funext Z
    change structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z) =
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun (e Z))
    rw [he, ScaledSup.toFun_ofFun]
  have hF2 : fderiv ℂ Φ 0 = (fderiv ℂ (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
      (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0).comp
        (e : ScaledSup S →L[ℂ] ScaledSup S') := by
    rw [hΦe, e.comp_right_fderiv, map_zero]
  have hCz : ∀ z : ScaledSup S, Φ z - fderiv ℂ Φ 0 z =
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun (e z)) -
        fderiv ℂ (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 (e z) := by
    intro z
    change structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun z) -
      fderiv ℂ Φ 0 z = _
    rw [hF2, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, he z,
      ScaledSup.toFun_ofFun]
  have htr : ∀ (C' : ScaledSup S' → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
      (B : ScaledSup S), linearizingMap (fun z ↦ C' (e z)) H B = linearizingMap C' H' (e B) := by
    intro C' B
    have hf : (fun X ↦ C' (e (B - H X))) = fun X ↦ C' (e B - H' X) :=
      funext fun X ↦ by rw [map_sub, hH']
    change Filter.limUnder Filter.atTop (fun n : ℕ ↦ (fun X ↦ C' (e (B - H X)))^[n] 0) =
      Filter.limUnder Filter.atTop (fun n : ℕ ↦ (fun X ↦ C' (e B - H' X))^[n] 0)
    rw [hf]
  have hD : ∀ B : ScaledSup S, D B = linearizingMap (fun z : ScaledSup S' ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun z) -
        fderiv ℂ (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 z) H' (e B) := fun B ↦
    (congrArg (fun F ↦ linearizingMap F H B) (funext hCz)).trans (htr (fun z : ScaledSup S' ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun z) -
        fderiv ℂ (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 z) B)
  have hfd : fderiv ℂ D A' = (fderiv ℂ (linearizingMap (fun z : ScaledSup S' ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun z) -
        fderiv ℂ (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 z) H') (e A')).comp
      (e : ScaledSup S →L[ℂ] ScaledSup S') := by
    rw [show D = (linearizingMap (fun z : ScaledSup S' ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun z) -
        fderiv ℂ (fun Z : ScaledSup S' ↦ structureNewCoordC contourFamily W
          (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 z) H') ∘ e from funext hD]
    exact e.comp_right_fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    he (ScaledSup.ofFun S (Pi.single l u)), ScaledSup.toFun_ofFun]
  refine key.trans ?_
  have hℓ : 0 < Multiscale.layerScale L K Ω l.site :=
    Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  have hE1 : 0 ≤ 4 * (L : ℝ) * C *
      Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) := by positivity
  have hX : 0 ≤ Multiscale.layerScale L K Ω l.site /
      Multiscale.layerScale L K Ω l.site ^ Fintype.card ι :=
    div_nonneg hℓ.le (pow_pos hℓ _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hen A') hE1) hX) (Real.exp_pos _).le) (norm_nonneg u)

/-- Said first: a REDUCTION of T. Bałaban, CMP 102 (1985), 277, the recursion after (56) (PDF
p. 286: `D^{(2)}(A′) = C^{(2)}(A′)`, `D^{(3)}(A′) = C^{(3)}(A′) - 2 C^{(2)}(A′, H C^{(2)}(A′))`,
the bilinear form the polarisation of `C^{(2)}`), at the chart of
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer` and under its hypotheses, to the
properties (45), (46) of `H` named first. The homogeneous parts are read through the derivatives
at `0` (`D^{(2)}(A′) = ½ D″(0) A′ A′`, `D^{(3)}(A′) = ⅙ D‴(0) A′ A′ A′`), and `C = Φ - Φ′(0)` has
the derivatives of order two and three of `Φ` at `0`. The constant `c₄` is at most the one of
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer` and the radius on which the chart
is holomorphic.

**The second and third derivatives at `0` of the linearising map at the chart.** For `2 ≤ L`
there are `α₀ > 0`, `C₂ ≥ 0`, `c₄ > 0`, `ν₁` and `ϱ₀`, depending on `d`, `L` and the algebra, such
that for every tower, domain sequence, background, scaled space and `H` as in
`exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer`, `‖H‖ ≤ B₀`, `B₀ > 0`, and every
`ε₃ > 0` with `2 ε₃ ≤ c₄` and `18 C₂ B₀ ε₃ ≤ 1`, `D = linearizingMap (Φ - Φ′(0)) H` has
`D″(0) = Φ″(0)`;
`D‴(0) Z X V = Φ‴(0) Z X V - Φ″(0) (H (Φ″(0) Z X)) V - Φ″(0) X (H (Φ″(0) Z V))
- Φ″(0) Z (H (Φ″(0) X V))`; and on the diagonal
`D‴(0) A′ A′ A′ = Φ‴(0) A′ A′ A′ - 3 Φ″(0) A′ (H (Φ″(0) A′ A′))`, which is six times the print's
`D^{(3)}(A′) = C^{(3)}(A′) - 2 C^{(2)}(A′, H C^{(2)}(A′))` (`Φ″(0)` is symmetric: `Φ` is
holomorphic at `0`). Proof: `fderiv_fderiv_linearizingChange_zero` and
`fderiv_fderiv_fderiv_linearizingChange_apply` at `B = 0` (`D(0) = 0`, `D′(0) = 0`, `C′(0) = 0`)
on the ball of radius `ε₃`, where `D` is holomorphic and `B - H D(B)` lies in the ball on which
`Φ` is holomorphic. -/
theorem exists_fderiv_fderiv_linearizingMap_structureNewCoordC_zero_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₂ ≥ 0, ∃ c₄ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) (B₀ : ℝ),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → 0 < B₀ → ∀ ε₃ : ℝ, 0 < ε₃ → 2 * ε₃ ≤ c₄ → 18 * C₂ * B₀ * ε₃ ≤ 1 →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      fderiv ℂ (fderiv ℂ D) 0 = fderiv ℂ (fderiv ℂ Φ) 0 ∧
      (∀ Z X V : ScaledSup S, fderiv ℂ (fderiv ℂ (fderiv ℂ D)) 0 Z X V =
        fderiv ℂ (fderiv ℂ (fderiv ℂ Φ)) 0 Z X V -
          fderiv ℂ (fderiv ℂ Φ) 0 (H (fderiv ℂ (fderiv ℂ Φ) 0 Z X)) V -
          fderiv ℂ (fderiv ℂ Φ) 0 X (H (fderiv ℂ (fderiv ℂ Φ) 0 Z V)) -
          fderiv ℂ (fderiv ℂ Φ) 0 Z (H (fderiv ℂ (fderiv ℂ Φ) 0 X V))) ∧
      ∀ A' : ScaledSup S, fderiv ℂ (fderiv ℂ (fderiv ℂ D)) 0 A' A' A' =
        fderiv ℂ (fderiv ℂ (fderiv ℂ Φ)) 0 A' A' A' -
          3 • fderiv ℂ (fderiv ℂ Φ) 0 A' (H (fderiv ℂ (fderiv ℂ Φ) 0 A' A')) := by
  obtain ⟨α₁, hα₁, C₂, hC₂, c₄, hc₄, ν₁, ϱ₁, H1⟩ :=
    exists_norm_linearizingMap_structureNewCoordC_le_sq_of_layer (ι := ι) (A := A) hL
  obtain ⟨αR, hαR, C₂', -, ρ, hρ, νR, ϱR, HR⟩ :=
    exists_norm_structureNewCoordC_sub_fderiv_le_of_layer (ι := ι) (A := A) hL
  refine ⟨min α₁ αR, lt_min hα₁ hαR, C₂, hC₂, min c₄ ρ, lt_min hc₄ hρ, max ν₁ νR, max ϱ₁ ϱR,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW κ _ S hS H B₀ hH hHB hB₀ ε₃ hε₃ hc₄' hεC ↦ ?_⟩
  intro Φ D
  have h1 := H1 N K Mc (le_of_max_le_left hN) ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα
    (hαα.trans (min_le_left _ _)) hW κ S hS H B₀ hH hHB hB₀ ε₃ hε₃
    (hc₄'.trans (min_le_left _ _)) hεC
  have hDan : AnalyticOnNhd ℂ D (ball 0 ε₃) := h1.1
  have hDp : ∀ A' ∈ ball (0 : ScaledSup S) ε₃,
      D A' = Φ (A' - H (D A')) - fderiv ℂ Φ 0 (A' - H (D A')) ∧ ‖D A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 ∧
        ‖D A'‖ ≤ ε₃ / B₀ := fun A' hA' ↦
    ⟨(h1.2 A' hA').2.1, (h1.2 A' hA').2.2.1, (h1.2 A' hA').2.2.2.1⟩
  have hΦan : AnalyticOnNhd ℂ Φ (ball 0 ρ) := (HR N K Mc (le_of_max_le_right hN) ϱ Ω hΩ
    ((le_max_right _ _).trans hϱ) W α hα (hαα.trans (min_le_right _ _)) hW κ S hS).1
  clear_value Φ D
  have hρ2 : 2 * ε₃ ≤ ρ := hc₄'.trans (min_le_right _ _)
  have h0 : (0 : ScaledSup S) ∈ ball (0 : ScaledSup S) ε₃ := mem_ball_self hε₃
  have h0ρ : (0 : ScaledSup S) ∈ ball (0 : ScaledSup S) ρ := mem_ball_self hρ
  have hD0 : D 0 = 0 := by
    have h : ‖D 0‖ ≤ 4 * C₂ * ‖(0 : ScaledSup S)‖ ^ 2 := (hDp 0 h0).2.1
    rw [norm_zero, zero_pow two_ne_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  have hB0 : (0 : ScaledSup S) - H (D 0) = 0 := by rw [hD0, map_zero, sub_zero]
  have hCan : AnalyticOnNhd ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (ball 0 ρ) := fun z hz ↦
    (hΦan z hz).sub ((fderiv ℂ Φ 0).analyticAt z)
  have hpt : ∀ B ∈ ball (0 : ScaledSup S) ε₃, B - H (D B) ∈ ball (0 : ScaledSup S) ρ := by
    intro B hB
    have hDB : ‖D B‖ ≤ ε₃ / B₀ := (hDp B hB).2.2
    have hHD : ‖H (D B)‖ ≤ ε₃ := by
      refine (H.le_opNorm _).trans ((mul_le_mul hHB hDB (norm_nonneg _) hB₀.le).trans_eq ?_)
      field_simp
    rw [mem_ball_zero_iff] at hB ⊢
    calc ‖B - H (D B)‖ ≤ ‖B‖ + ‖H (D B)‖ := norm_sub_le _ _
      _ < ε₃ + ε₃ := by linarith
      _ ≤ ρ := by linarith
  have hfix : ∀ B ∈ ball (0 : ScaledSup S) ε₃,
      D B = (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (B - H (D B)) := fun B hB ↦ (hDp B hB).1
  have hC : ∀ B ∈ ball (0 : ScaledSup S) ε₃,
      DifferentiableAt ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z) (B - H (D B)) := fun B hB ↦
    (hCan _ (hpt B hB)).differentiableAt
  have hC0 : fderiv ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z) 0 = 0 := by
    rw [fderiv_fun_sub (hΦan 0 h0ρ).differentiableAt (fderiv ℂ Φ 0).differentiableAt,
      ContinuousLinearMap.fderiv, sub_self]
  -- the second and third derivatives of `C` are those of `Φ` near `0`
  have hCe2 : fderiv ℂ (fderiv ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z)) =ᶠ[nhds 0]
      fderiv ℂ (fderiv ℂ Φ) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0ρ) fun z hz ↦ by
      have hz' : fderiv ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z) =ᶠ[nhds z]
          fun y ↦ fderiv ℂ Φ y - fderiv ℂ Φ 0 :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun y hy ↦ by
          rw [fderiv_fun_sub (hΦan y hy).differentiableAt (fderiv ℂ Φ 0).differentiableAt,
            ContinuousLinearMap.fderiv]
      rw [hz'.fderiv_eq, fderiv_sub_const]
  have hC2 : fderiv ℂ (fderiv ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z)) 0 = fderiv ℂ (fderiv ℂ Φ) 0 :=
    hCe2.eq_of_nhds
  have hC3 : fderiv ℂ (fderiv ℂ (fderiv ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z))) 0 =
      fderiv ℂ (fderiv ℂ (fderiv ℂ Φ)) 0 :=
    hCe2.fderiv_eq
  have hD2 : fderiv ℂ (fderiv ℂ D) 0 = fderiv ℂ (fderiv ℂ Φ) 0 :=
    (fderiv_fderiv_linearizingChange_zero (C := fun z ↦ Φ z - fderiv ℂ Φ 0 z) (D := D) H
      isOpen_ball hDan.differentiableOn hfix hC h0 (hDan 0 h0).fderiv.differentiableAt
      (hCan 0 h0ρ).fderiv.differentiableAt hD0 hC0).trans hC2
  have hD'0 : fderiv ℂ D 0 = 0 := by
    rw [fderiv_linearizingChange H isOpen_ball hDan.differentiableOn hfix h0 (hC 0 h0)]
    simp only [hB0, hC0, ContinuousLinearMap.zero_comp]
  have hC₃ : DifferentiableAt ℂ (fderiv ℂ (fderiv ℂ (fun z ↦ Φ z - fderiv ℂ Φ 0 z)))
      ((0 : ScaledSup S) - H (D 0)) := by
    simpa only [hB0] using (hCan 0 h0ρ).fderiv.fderiv.differentiableAt
  have e3 : ∀ Z X V : ScaledSup S, fderiv ℂ (fderiv ℂ (fderiv ℂ D)) 0 Z X V =
      fderiv ℂ (fderiv ℂ (fderiv ℂ Φ)) 0 Z X V -
        fderiv ℂ (fderiv ℂ Φ) 0 (H (fderiv ℂ (fderiv ℂ Φ) 0 Z X)) V -
        fderiv ℂ (fderiv ℂ Φ) 0 X (H (fderiv ℂ (fderiv ℂ Φ) 0 Z V)) -
        fderiv ℂ (fderiv ℂ Φ) 0 Z (H (fderiv ℂ (fderiv ℂ Φ) 0 X V)) := by
    intro Z X V
    have e := fderiv_fderiv_fderiv_linearizingChange_apply
      (C := fun z ↦ Φ z - fderiv ℂ Φ 0 z) (D := D) H isOpen_ball hDan.differentiableOn hfix hC
      (fun B hB ↦ (hDan B hB).fderiv.differentiableAt)
      (fun B hB ↦ (hCan _ (hpt B hB)).fderiv.differentiableAt) h0
      (hDan 0 h0).fderiv.fderiv.differentiableAt hC₃ Z X V
    simp only [hB0, hC0, hD'0, hD2, hC2, hC3] at e
    simpa using e
  have hsym : IsSymmSndFDerivAt ℂ Φ 0 :=
    ((hΦan 0 h0ρ).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  refine ⟨hD2, e3, fun A' ↦ ?_⟩
  simp only [e3, hsym (H (fderiv ℂ (fderiv ℂ Φ) 0 A' A')) A']
  abel

/-- **The value bound of the kernel of the flat `H` in the entry form** (T. Bałaban, CMP 102
(1985), 277, (161), PDF p. 300, at the background `1`; the premise `hker` is the conclusion of
`Multiscale.exists_norm_flatVariationalH_le`): on a domain sequence, if every matrix entry of the
flat variational operator at a fine link `(x, ν)` and a bond `c` of the levels is at most
`B₀ m_c^{-d} e^{-δ₀ D(x̄, c₋)} m_c⁻¹` (`m_c = L^{j(c)}`), then the value at a fine link `l` of
`towerFlatVariationalH` applied to the datum `w` on one retained row `p` is at most
`B₀ e^{-δ₀ D(l̄, p₋)} (L^{K-j(p)})⁻¹ ‖w‖`: the entry form of the premise of
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer` (`H w (l)` is the sum
over the rows of `m_c^d H(l, c) w(c)`, `towerFlatVariationalH_apply`). -/
theorem norm_toFun_towerFlatVariationalH_single_le [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (o : List ι) {B₀ δ₀ : ℝ}
    (hker : ∀ (x : ι → ZMod (towerSize L N K)) (ν : ι)
      (c : Multiscale.LevelBond (Finset.univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((x, ν), ()), Or.inl (Finset.mem_univ _)⟩
          (c, ())‖ ≤
        B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω x)
            (if Multiscale.layer K Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) •
                (Pi.single c.1.2 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ‖ScaledSup.toFun (towerFlatVariationalH A L K N Ω o fun j b ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
      B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
        (Multiscale.layerCorner L K Ω l.site)
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨g, hg⟩ : ∃ g : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℂ, ∀ q, g q =
      ((L : ℂ) ^ (K - (q.1 : ℕ))) ^ Fintype.card ι * Multiscale.flatVariationalH Unit o L K Ω
        ⟨((l.site, l.dir), ()), Or.inl (Finset.mem_univ _)⟩ (retainedLevelBond hΩ q.1 q.2, ()) :=
    ⟨_, fun _ ↦ rfl⟩
  have hsum : ScaledSup.toFun (towerFlatVariationalH A L K N Ω o fun j b ↦
      (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l =
      ∑ q, g q • (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) q := by
    rw [towerFlatVariationalH_apply hΩ o, Fintype.sum_sigma]
    simp only [hg]
  rw [hsum, Fintype.sum_eq_single p fun q hq ↦ by rw [Pi.single_eq_of_ne hq, smul_zero],
    Pi.single_eq_same, norm_smul]
  have hk := hker l.site l.dir (retainedLevelBond hΩ p.1 p.2)
  change ‖Multiscale.flatVariationalH Unit o L K Ω
      ⟨((l.site, l.dir), ()), Or.inl (Finset.mem_univ _)⟩ (retainedLevelBond hΩ p.1 p.2, ())‖ ≤
    B₀ * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ *
      Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
        (Multiscale.layerCorner L K Ω l.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ at hk
  have hm : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
  have hmd : (0 : ℝ) < ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι := pow_pos hm _
  have hgn : ‖g p‖ = ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
      ‖Multiscale.flatVariationalH Unit o L K Ω ⟨((l.site, l.dir), ()), Or.inl (Finset.mem_univ _)⟩
        (retainedLevelBond hΩ p.1 p.2, ())‖ := by
    rw [hg, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
  rw [hgn]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hk hmd.le).trans_eq ?_)
    (norm_nonneg w)
  field_simp

/-- **The transposed derivative of a map with the bound (73), on a covector field of the rows,
tested on `δ_l u`** (T. Bałaban, CMP 102 (1985), 277, (85), (88), (89), (90), PDF p. 291: each
transpose `𝔇*(A′) g` there is bounded by summing the bound (73) of the kernel `𝔇(A′; c, b)` over
the coarse bonds `c`). Let `D` be a map of `ScaledSup S` into the retained rows whose derivative
at `A′` has the bound (73) at the rate `δ`,
`‖D′(A′) (δ_l u) (p)‖ ≤ K₄ t ℓ(l)^{1-d} e^{-δ D(p₋, l̄)} ‖u‖` (`t = ‖A′‖` for the linearising map,
`exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer`; `t = ‖A′‖² / ε₃` for
the derivative of its cubic part), and let `φ_p : A →L[ℂ] E` (any normed complex space `E`) be a
family on the rows of size `‖φ_p‖ ≤ M s_p^r`, `s_p = L^{K-j(p)}` the scale of the row and `r` any
integer (the coarse measure and the size of the coarse field paired with `𝔇(A′)`). For a domain
sequence with `ϱ > 1` and `b > 0` with `log L / (ϱ - 1) ≤ b / 2`, the counting condition at `b`
and `b + |r| log L / (ϱ - 1) ≤ δ`:
`‖Σ_p φ_p (D′(A′) (δ_l u) (p))‖ ≤ L^{|r|} S(b) K₄ t M ℓ(l)^r ℓ(l)^{1-d} ‖u‖`,
`S(b) = L (2 d (L (1 + 2 / (b / 2)) S_L(b / 8)))`, `S_L = Multiscale.layerSumConst d L`, uniformly
in the volume, the depth and the domains. The left side is the transposed action `𝔇*(A′) φ`
tested on `δ_l u`; no coordinates of `A` and no two-sided norm enter. Proof: the scale of a row is
the scale of its anchor, so `s_p^r ≤ L^{|r|} ℓ(l)^r e^{|r| θ D(l̄, p₋)}`, `θ = log L / (ϱ - 1)`
(`Multiscale.layerScale_zpow_le_mul_exp_layerDist`); the rate left is `b`, and the sum over the
rows of `e^{-b D(l̄, p₋)}` is at most `S(b)` (`sum_exp_neg_layerDist_retainedAnchor_le`). -/
theorem norm_sum_clm_fderiv_single_le_of_rate [Nonempty ι] {L N K Mc : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ1 : 1 < ϱ) {κ : Type*} [Fintype κ]
    {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A}
    (D : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (A' : ScaledSup S)
    {K₄ t δ b : ℝ} (hK₄ : 0 ≤ K₄) (ht : 0 ≤ t) (hb : 0 < b)
    (hθ : Real.log L / (ϱ - 1) ≤ b / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ b / 2 / 4 / 2 * (ϱ - 1)) (r : ℤ)
    (hδ : b + r.natAbs * (Real.log L / (ϱ - 1)) ≤ δ)
    (hw : ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j),
      ‖fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
        K₄ * t * (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(δ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] E) {M : ℝ} (hM : 0 ≤ M)
    (hφ : ∀ p, ‖φ p‖ ≤ M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) :
    ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ ≤
      (L : ℝ) ^ r.natAbs * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) * K₄ * t * M *
        Multiscale.layerScale L K Ω l.site ^ r *
        (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hsep := hΩ.separated_of_one_le
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hℓ : 0 < Multiscale.layerScale L K Ω l.site :=
    Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
  -- the anchors of the rows and their layered distances to the corner of `l`
  obtain ⟨y, hy⟩ : ∃ y : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      ι → ZMod (towerSize L N K), ∀ p, y p =
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
          towerCorner L N K p.1 p.2.1.site
        else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
          (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨Dl, hDl⟩ : ∃ Dl : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → ℝ, ∀ p, Dl p =
      Multiscale.layerDist (SimpleGraph.addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
        (Multiscale.layerCorner L K Ω l.site) (y p) := ⟨_, fun _ ↦ rfl⟩
  have hDl0 : ∀ p, 0 ≤ Dl p := fun p ↦ by
    rw [hDl]
    exact Multiscale.layerDist_nonneg hL0.le _ _
  obtain ⟨Cst, hCst⟩ : ∃ Cst : ℝ, Cst = (L : ℝ) ^ r.natAbs * K₄ * t * M *
      Multiscale.layerScale L K Ω l.site ^ r *
      (Multiscale.layerScale L K Ω l.site /
        Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ := ⟨_, rfl⟩
  have hC0 : 0 ≤ Cst := by rw [hCst]; positivity
  -- one row
  have hterm : ∀ p, ‖φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ ≤
      Cst * Real.exp (-(b * Dl p)) := by
    intro p
    -- the scale of the row is the scale of its anchor
    have hb' := isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2
    have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1) hb'
    have hsa : Multiscale.layerScale L K Ω (y p) = (L : ℝ) ^ (K - (p.1 : ℕ)) := by
      rw [hy, Multiscale.layerScale, hla.1]
    have hz := Multiscale.layerScale_zpow_le_mul_exp_layerDist hgeom hϱ1 hsep r
      (Multiscale.layerCorner L K Ω l.site) (y p)
    rw [Multiscale.layerScale_layerCorner hgeom, hsa, ← hDl p] at hz
    -- the bound (73) at the row, with the distance in the order of `Dl`
    have hw' := hw l u p.1 p.2
    rw [← hy p, Multiscale.layerDist_comm hL0.le, ← hDl p] at hw'
    have hexp : Real.exp (r.natAbs * (Real.log L / (ϱ - 1)) * Dl p) *
        Real.exp (-(δ * Dl p)) ≤ Real.exp (-(b * Dl p)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hm := mul_le_mul_of_nonneg_right hδ (hDl0 p)
      linarith only [hm]
    have hX0 := norm_nonneg (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)
    calc ‖φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖
        ≤ ‖φ p‖ * ‖fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2‖ :=
          (φ p).le_opNorm _
      _ ≤ (M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ r) *
          (K₄ * t * (Multiscale.layerScale L K Ω l.site /
            Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Dl p)) * ‖u‖) :=
          mul_le_mul (hφ p) hw' hX0 (by positivity)
      _ ≤ (M * ((L : ℝ) ^ r.natAbs * Multiscale.layerScale L K Ω l.site ^ r *
            Real.exp (r.natAbs * (Real.log L / (ϱ - 1)) * Dl p))) *
          (K₄ * t * (Multiscale.layerScale L K Ω l.site /
            Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
            Real.exp (-(δ * Dl p)) * ‖u‖) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hM) (by positivity)
      _ = Cst * (Real.exp (r.natAbs * (Real.log L / (ϱ - 1)) * Dl p) *
          Real.exp (-(δ * Dl p))) := by
          rw [hCst]
          ring
      _ ≤ Cst * Real.exp (-(b * Dl p)) := mul_le_mul_of_nonneg_left hexp hC0
  -- the sum over the rows
  have hsum : ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), Real.exp (-(b * Dl p)) ≤
      L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4))) := by
    simp only [hDl, hy]
    exact sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hb hθ hcond l.site
  calc ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖
      ≤ ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          ‖φ p (fderiv ℂ D A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), Cst * Real.exp (-(b * Dl p)) :=
        Finset.sum_le_sum fun p _ ↦ hterm p
    _ = Cst * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), Real.exp (-(b * Dl p)) := by
        rw [Finset.mul_sum]
    _ ≤ Cst * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) :=
        mul_le_mul_of_nonneg_left hsum hC0
    _ = (L : ℝ) ^ r.natAbs * (L * (2 * Fintype.card ι * (L * (1 + 2 / (b / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (b / 2 / 4)))) * K₄ * t * M *
          Multiscale.layerScale L K Ω l.site ^ r *
          (Multiscale.layerScale L K Ω l.site /
            Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) * ‖u‖ := by
        rw [hCst]
        ring

/-- info:
'LatticeGauge.fderiv_structureNewCoordC_single_apply_eq_zero_scaledSup' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_structureNewCoordC_single_apply_eq_zero_scaledSup

/-- info:
'LatticeGauge.exists_norm_fderiv_structureNewCoordC_sub_single_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_structureNewCoordC_sub_single_le_of_layer

/-- info:
'LatticeGauge.exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_linearizingMap_structureNewCoordC_single_le_of_layer

/-- info:
'LatticeGauge.exists_fderiv_fderiv_linearizingMap_structureNewCoordC_zero_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fderiv_fderiv_linearizingMap_structureNewCoordC_zero_of_layer

/-- info:
'LatticeGauge.norm_toFun_towerFlatVariationalH_single_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_toFun_towerFlatVariationalH_single_le

/-- info:
'LatticeGauge.norm_sum_clm_fderiv_single_le_of_rate' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_sum_clm_fderiv_single_le_of_rate

end LatticeGauge
