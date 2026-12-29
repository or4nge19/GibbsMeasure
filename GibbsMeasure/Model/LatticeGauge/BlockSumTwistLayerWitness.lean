/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPlaquette
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwistWitness
public import GibbsMeasure.Model.LatticeGauge.NoncommutingBackgroundWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowGauge
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeFixing
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage

/-!
# Witnesses for CMP 99b (3.81) with no plaquette premise: two layers, a non-zero left side

Said first: at the complex `2 × 2` matrices, `d = 2`, `L = 2`, the coarsest torus `(ℤ/15)²`, `K =
2`, `η = 1/4`, `Z₀ = 0`. The two witnesses bind `r`, `C`, `C_B` EXISTENTIALLY: they are the
constants of the theorem in the proof only. `exists_twistField_sub_le_of_layers_curlBall_two_layers`
shows that the hypotheses of the layered statement are jointly satisfiable, for some `r`, with `Y′ ≠
0` and a fine layer function with the values `1` and `2`; its bound holds for some `C`, `C_B`; its
fine domains (`Ω_f 2` one site) are nested sets, not a domain sequence of the print.
`exists_twistField_sub_ne_zero_of_curlBall_rows_depth_two` shows a twist in the curl-aware ball of
some radius with a NON-ZERO left side at depth two; the twist is a pure gauge. Neither shows
curvature, a background other than `1`, that the left side is of the size of the right side, or the
statement at its own constants. `coe_towerBlockSumAverage_gaugeTransform_one_ne` is a theorem for
every depth at least one: at a pure gauge of the trivial field the tower average moves a constant
field that the gauge does not fix.

Said first: the objects are the carrier's block-sum averages along the tower over the block
average (0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of the print's
`Q_j(U)` of CMP 98 (1985), 17, over (42)), on HERMITIAN fields, at the colour algebra of the
complex `2 × 2` matrices (the `L²` operator norm), `d = 2`, `L = 2`, the coarsest torus `(ℤ/15)²`,
depth `K = 2`, spacing `η = 1/4` (so `L^K η = 1`), the level `i = 0`, the background `Z₀ = 0`.

* `exists_twistField_sub_le_of_layers_curlBall_two_layers`: the hypotheses of the local (3.81)
  without plaquette premise met at a fine layer function with the two values `1` and `2`;
* `coe_towerBlockSumAverage_gaugeTransform_one_ne`: the tower average of every depth `K - i ≥ 1`
  at a pure gauge of the trivial field moves a constant field (gauge covariance (3.32) of CMP 99b
  on the cone, and the line sums of the tower at the trivial field, CMP 99 (3.15) at `U = 1`);
* `exists_twistField_sub_ne_zero_of_curlBall_rows_depth_two`: (3.81) on the curl-aware ball at
  depth two with a NON-ZERO left side, the twist a pure gauge field of the curl-aware ball.
-/

@[expose] public section

open Finset Complex Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

section Tower

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: at the complex `2 × 2` matrices, `d = 2`, `L = 2`, the coarsest torus `(ℤ/15)²`, `K
= 2`, `η = 1/4`, `Z₀ = 0`. The two witnesses bind `r`, `C`, `C_B` EXISTENTIALLY: they are the
constants of the theorem in the proof only. `exists_twistField_sub_le_of_layers_curlBall_two_layers`
shows that the hypotheses of the layered statement are jointly satisfiable, for some `r`, with `Y′ ≠
0` and a fine layer function with the values `1` and `2`; its bound holds for some `C`, `C_B`; its
fine domains (`Ω_f 2` one site) are nested sets, not a domain sequence of the print.
`exists_twistField_sub_ne_zero_of_curlBall_rows_depth_two` shows a twist in the curl-aware ball of
some radius with a NON-ZERO left side at depth two; the twist is a pure gauge. Neither shows
curvature, a background other than `1`, that the left side is of the size of the right side, or the
statement at its own constants. `coe_towerBlockSumAverage_gaugeTransform_one_ne` is a theorem for
every depth at least one: at a pure gauge of the trivial field the tower average moves a constant
field that the gauge does not fix.

Said first: about the carrier's block-sum averages along the tower (a READING of the print's
`Q_j(U)` over the block average (0.4) of CMP 109), on HERMITIAN fields; no printed counterpart as
stated (the gauge covariance (3.32) of CMP 99b, extract A.md:261, at a pure gauge, with the value
of the tower at the trivial field, the line sums of CMP 99 (3.15) at `U = 1`).

**The tower average at a pure gauge of the trivial field moves a constant field**: for `L ≥ 2`,
`i < K`, `1 ≠ 0` in the finest torus, a gauge transformation `u` equal to `1` at the embedded
site `x₀` of the site of `c` and to `g` at every other site, and a self-adjoint `X` with
`g⁻¹ X g ≠ X`, `Q^B_i(u · 1) X (c) ≠ Q^B_i(1) X (c)` for the constant field `X`. The difference is
`Q^B_i(1) ((Ad u⁻¹ - 1) X) (c)`, `L^{-d (K-i)}` times the line sums of the block of `c`, and a
real functional `φ` with `φ (g⁻¹ X g - X) = ‖g⁻¹ X g - X‖` takes on them a sum of terms `≥ 0` of
which one, at a site of the line from the corner other than `x₀`, is positive. -/
theorem coe_towerBlockSumAverage_gaugeTransform_one_ne {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    {N K : ℕ} [NeZero N] {i : ℕ} (hiK : i < K) (h1 : (1 : ZMod (towerSize L N K)) ≠ 0)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (u : (ι → ZMod (towerSize L N K)) → unitary A) (g : unitary A)
    (hu : u (levelEmbedN L N K i c.site) = 1)
    (hg : ∀ x, x ≠ levelEmbedN L N K i c.site → u x = g) (X : selfAdjoint A)
    (hX : ((g⁻¹ : unitary A) : A) * (X : A) * star ((g⁻¹ : unitary A) : A) ≠ X) :
    (towerBlockSumAverage contourFamily
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) i
        (fun _ ↦ X) c : A) ≠
      towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i (fun _ ↦ X) c := by
  intro heq
  have hW : ((g⁻¹ : unitary A) : A) * (X : A) * star ((g⁻¹ : unitary A) : A) - X ≠ 0 :=
    sub_ne_zero.2 hX
  obtain ⟨φ, -, hφW⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hW)
  obtain ⟨r, hr, Hc⟩ := exists_coe_towerBlockSumAverage_gaugeTransform_apply_of_cone (ι := ι)
    (A := A) (L := L)
  have hcov := Hc N K 1 u isContourChoice_contourFamily hiK.le c (fun t _ _ c' _ _ τ _ ↦ by
    have e : pathHolonomy (Pi.single · 1) (levelFieldN A L N K
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (t + 1))
        (torusBlockCenter L (towerSize L N t) c'.site) (blockLoopWord L c'.dir τ.2.1 τ.2.2) =
          1 := by
      rw [levelFieldN_one]
      exact pathHolonomy_one (e := (Pi.single · 1)) _ _
    rw [e]
    simp [hr]) (fun _ ↦ X)
  rw [levelGaugeN_eq u hiK.le, hu, unitaryConj_apply] at hcov
  simp only [OneMemClass.coe_one, one_mul, star_one, mul_one] at hcov
  have e2 : (towerBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
      (frameConjInv u (fun _ ↦ X) - fun _ ↦ X) c : A) = 0 := by
    rw [map_sub, Pi.sub_apply, AddSubgroupClass.coe_sub, ← hcov, heq, sub_self]
  set Z : FineField ι A L N K := frameConjInv u (fun _ ↦ X) - fun _ ↦ X with hZdef
  rw [towerBlockSumAverage_one_coe hiK.le] at e2
  have hZ : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      φ ((Z l : selfAdjoint A) : A) =
        if l.site = levelEmbedN L N K i c.site then 0
        else ‖((g⁻¹ : unitary A) : A) * (X : A) * star ((g⁻¹ : unitary A) : A) - X‖ := by
    intro l
    rw [hZdef, Pi.sub_apply, AddSubgroupClass.coe_sub, coe_frameConjInv_apply]
    by_cases h : l.site = levelEmbedN L N K i c.site
    · rw [h, hu]
      simp
    · rw [hg _ h]
      simp only [h, ↓reduceIte]
      exact hφW
  have hnn : ∀ l, 0 ≤ φ ((Z l : selfAdjoint A) : A) :=
    fun l ↦ by
      rw [hZ l]
      split_ifs <;> positivity
  have hpos : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.site ≠ levelEmbedN L N K i c.site →
      0 < φ ((Z l : selfAdjoint A) : A) := fun l hl ↦ by
    rw [hZ l, ite_eq_right hl]
    exact norm_pos_iff.2 hW
  have hLp : 1 < L ^ (K - i) := Nat.one_lt_pow (by omega) (by omega)
  have hinner : 0 < ∑ t ∈ Finset.range (L ^ (K - i)),
      φ ((Z ⟨towerCorner L N K i c.site + t • Pi.single c.dir 1, c.dir⟩ : selfAdjoint A) : A) := by
    by_cases hx : towerCorner L N K i c.site = levelEmbedN L N K i c.site
    · refine Finset.sum_pos' (fun t _ ↦ hnn _) ⟨1, Finset.mem_range.2 hLp, hpos _ ?_⟩
      change towerCorner L N K i c.site + (1 : ℕ) • Pi.single c.dir (1 : ZMod (towerSize L N K)) ≠
        levelEmbedN L N K i c.site
      rw [one_nsmul, ← hx]
      intro h
      apply h1
      have h' := congrFun h c.dir
      simpa using h'
    · refine Finset.sum_pos' (fun t _ ↦ hnn _)
        ⟨0, Finset.mem_range.2 (lt_trans Nat.zero_lt_one hLp), hpos _ ?_⟩
      change towerCorner L N K i c.site + (0 : ℕ) • Pi.single c.dir (1 : ZMod (towerSize L N K)) ≠
        levelEmbedN L N K i c.site
      rw [zero_nsmul, add_zero]
      exact hx
  have hsum : 0 < ∑ x ∈ Finset.univ.filter (fun x ↦ Multiscale.blockCorner L (K - i) x =
        towerCorner L N K i c.site), ∑ t ∈ Finset.range (L ^ (K - i)),
      φ ((Z ⟨x + t • Pi.single c.dir 1, c.dir⟩ : selfAdjoint A) : A) :=
    Finset.sum_pos' (fun x _ ↦ Finset.sum_nonneg fun t _ ↦ hnn _)
      ⟨towerCorner L N K i c.site, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        blockCorner_towerCorner hiK.le c.site⟩, hinner⟩
  have hφ := congrArg φ e2
  rw [map_smul, map_sum, map_zero, smul_eq_mul] at hφ
  simp only [map_sum] at hφ
  have hLpos : (0 : ℝ) < ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ :=
    inv_pos.2 (pow_pos (by exact_mod_cast (NeZero.pos L)) _)
  have := mul_pos hLpos hsum
  linarith

end Tower

section Concrete

/-- Said first: at the complex `2 × 2` matrices, `d = 2`, `L = 2`, the coarsest torus `(ℤ/15)²`, `K
= 2`, `η = 1/4`, `Z₀ = 0`. The two witnesses bind `r`, `C`, `C_B` EXISTENTIALLY: they are the
constants of the theorem in the proof only. `exists_twistField_sub_le_of_layers_curlBall_two_layers`
shows that the hypotheses of the layered statement are jointly satisfiable, for some `r`, with `Y′ ≠
0` and a fine layer function with the values `1` and `2`; its bound holds for some `C`, `C_B`; its
fine domains (`Ω_f 2` one site) are nested sets, not a domain sequence of the print.
`exists_twistField_sub_ne_zero_of_curlBall_rows_depth_two` shows a twist in the curl-aware ball of
some radius with a NON-ZERO left side at depth two; the twist is a pure gauge. Neither shows
curvature, a background other than `1`, that the left side is of the size of the right side, or the
statement at its own constants. `coe_towerBlockSumAverage_gaugeTransform_one_ne` is a theorem for
every depth at least one: at a pure gauge of the trivial field the tower average moves a constant
field that the gauge does not fix.

Said first: a WITNESS for
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers_curlBall` (CMP 99b (3.81),
extract B.md:339, PDF p. 406, with no plaquette premise), applied there at the colour algebra of
the complex `2 × 2` matrices (the `L²` operator norm), `d = 2`, `L = 2`, `(ℤ/15)²`, `K = 2`,
`η = 1/4`, `i = 0`, `Z₀ = 0`, the twist the constant field `Y' = (s / 4) 1`, the layers of the
levels `n` the whole torus (layer index `n`), and at the finest level TWO layers: the domains
`Ω_f 1` the whole torus and `Ω_f 2 = {0}`, so that the fine layer index is `2` at `0` and `1` at
the site with every coordinate `1`. It does NOT show: a non-zero left side; curvature (every
plaquette of every averaged background and of `exp (i Y')` is `1`); a non-central twist; a
second layer at the coarse levels; sharpness.

**The hypotheses of the local (3.81) hold with a fine layer function of two values**: for some `r`,
`C`, `C_B` there are `ε₀ > 0`, `E`, `s = r ε₀` and `Ω_f` such that at `Z₀ = 0` and every coarse link
`c` the twist lies in the curl-aware ball, the smallness conditions hold, the layer hypotheses hold
at the corner of `c` and on its cone, and so does the conclusion for every `Y`. -/
theorem exists_twistField_sub_le_of_layers_curlBall_two_layers :
    ∃ (r C CB s ε₀ E : ℝ) (Y' : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2)
      (Ωf : ℕ → Finset (Fin 2 → ZMod (towerSize 2 15 2))),
      0 < r ∧ 0 ≤ C ∧ 0 ≤ CB ∧ 0 < ε₀ ∧ 0 < s ∧ s ≤ r * ε₀ ∧ Y' ≠ 0 ∧
      Multiscale.layer 2 Ωf 0 = 2 ∧ Multiscale.layer 2 Ωf (fun _ ↦ 1) = 1 ∧
      (∀ l, ‖(Y' l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s) ∧
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
        (1 / 4) ^ 2 * s) ∧
      432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2 * ε₀ ≤ 1 / 3 ∧
      2 * ε₀ < stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 ∧
      2 * stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 * ε₀ ≤ E ∧
      8 * Fintype.card (Fin 2) * E ≤ ((2 : ℕ) : ℝ) ^ 4 ∧
      ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2),
      (∀ n ∈ Finset.Ico 0 2, n ≤ n ∧
        n - Multiscale.layer n (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
          (towerCorner 2 15 n 0 c.site) ≤ 0) ∧
      (∀ n ∈ Finset.Ico 0 2, ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 15 (n + 1))) (Fin 2),
        2 - Multiscale.layer 2 Ωf (towerCorner 2 15 2 (n + 1) l.site) ≤ n + 1) ∧
      ∀ Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2,
        ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
              (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) Y') 0 Y c : Matrix (Fin 2) (Fin 2) ℂ) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
                (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) 0 Y c‖ ≤
          (2 * Fintype.card (Fin 2)) ^ 2 * (1 + E) ^ 2 * C *
            (((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) * ((2 : ℕ) : ℝ)⁻¹) *
            (CB * s * (1 / 4 * ((2 : ℕ) : ℝ) ^ (2 - 0))) *
            ((((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (2 - 0)))⁻¹ *
              blockPairSum (towerIndex 2 15 2 0) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨r, hr, C, hC, CB, hCB, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers_curlBall
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2 le_rfl
  set M := stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hM
  set ρ := stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hρdef
  set κ : ℝ := 432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2
    with hκ
  have hM0 : 0 ≤ M := stepMajorantConst_nonneg (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  have hρ0 : 0 < ρ := stepCompareRadius_pos (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  set ε₀ : ℝ := min (ρ / 4) (min (1 / (3 * κ + 3)) (1 / (2 * M + 1))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by linarith) (lt_min (one_div_pos.2 (by linarith))
    (one_div_pos.2 (by linarith)))
  have hε₀ρ : ε₀ ≤ ρ / 4 := min_le_left _ _
  have hε₀κ : ε₀ ≤ 1 / (3 * κ + 3) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀M : ε₀ ≤ 1 / (2 * M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hκε : κ * ε₀ ≤ 1 / 3 := by
    have h1 : κ * ε₀ ≤ κ * (1 / (3 * κ + 3)) := mul_le_mul_of_nonneg_left hε₀κ hκ0
    have h2 : κ * (1 / (3 * κ + 3)) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans h2
  have hME : 2 * M * ε₀ ≤ 1 := by
    have h1 : 2 * M * ε₀ ≤ 2 * M * (1 / (2 * M + 1)) :=
      mul_le_mul_of_nonneg_left hε₀M (by linarith)
    have h2 : 2 * M * (1 / (2 * M + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    exact h1.trans h2
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hρ' : 2 * ε₀ < ρ := by linarith
  have hE : 2 * M * ε₀ ≤ 2 * M * ε₀ := le_rfl
  have hdE : 8 * (Fintype.card (Fin 2) : ℝ) * (2 * M * ε₀) ≤ ((2 : ℕ) : ℝ) ^ 4 := by
    rw [hcard]
    norm_num
    linarith [hME]
  set s : ℝ := r * ε₀ with hs
  have hs0 : 0 < s := mul_pos hr hε₀0
  set t : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) := (s / 4) • (1 : selfAdjoint _) with ht
  have htn : ‖(t : Matrix (Fin 2) (Fin 2) ℂ)‖ = s / 4 := by
    rw [ht, selfAdjoint.val_smul, selfAdjoint.val_one, norm_smul, CStarRing.norm_one, mul_one,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
  have ht0 : t ≠ 0 := by
    intro h
    have := htn
    rw [h, ZeroMemClass.coe_zero, norm_zero] at this
    linarith
  set Y' : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2 := fun _ ↦ t with hY'
  have hY'0 : Y' ≠ 0 := fun h ↦ ht0 (congrFun h ⟨0, 0⟩)
  have hYl : ∀ l, ‖(Y' l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s := fun _ ↦ by
    change ‖(t : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s
    rw [htn]
    linarith
  have hYc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
      (1 / 4) ^ 2 * s := fun p ↦ by
    have e : curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p = 0 := by
      simp [curlC_eq_sub, hY']
    rw [e, norm_zero]
    exact mul_nonneg (by norm_num) hs0.le
  -- the fine domains: the whole torus, then the single site `0`
  set Ωf : ℕ → Finset (Fin 2 → ZMod (towerSize 2 15 2)) :=
    fun j ↦ if j ≤ 1 then univ else {0} with hΩf
  have h1 : (1 : ZMod (towerSize 2 15 2)) ≠ 0 := by decide
  have hlay0 : Multiscale.layer 2 Ωf 0 = 2 :=
    Nat.findGreatest_eq (by simp [hΩf])
  have hlay1 : Multiscale.layer 2 Ωf (fun _ ↦ 1) = 1 := by
    have hn : (fun _ ↦ (1 : ZMod (towerSize 2 15 2))) ∉ Ωf 2 := by
      simp only [hΩf, show ¬(2 ≤ 1) by norm_num, ↓reduceIte, Finset.mem_singleton]
      intro h
      exact h1 (congrFun h 0)
    unfold Multiscale.layer
    rw [Nat.findGreatest_of_not hn]
    exact Nat.findGreatest_eq (by simp [hΩf])
  have hlayge : ∀ x, 1 ≤ Multiscale.layer 2 Ωf x := fun x ↦
    Nat.le_findGreatest (by norm_num) (by simp [hΩf])
  have hlay : ∀ (m k : ℕ) [NeZero m] (x : Fin 2 → ZMod m),
      Multiscale.layer k (fun _ ↦ (univ : Finset (Fin 2 → ZMod m))) x = k := by
    intro m k _ x
    exact Nat.findGreatest_eq (mem_univ x)
  have hb : ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2),
      ∀ n ∈ Finset.Ico 0 2, n ≤ n ∧
        n - Multiscale.layer n (fun _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n))))
          (towerCorner 2 15 n 0 c.site) ≤ 0 := fun c n _ ↦
    ⟨le_rfl, by rw [hlay (towerSize 2 15 n) n (towerCorner 2 15 n 0 c.site)]; omega⟩
  have hc : ∀ n ∈ Finset.Ico 0 2, ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 15 (n + 1))) (Fin 2),
      2 - Multiscale.layer 2 Ωf (towerCorner 2 15 2 (n + 1) l.site) ≤ n + 1 := fun n _ l ↦ by
    have := hlayge (towerCorner 2 15 2 (n + 1) l.site)
    omega
  have hσ : ((2 : ℕ) : ℝ) ^ 2 * (1 / 4) ≤ 1 := by norm_num
  have hZl : ∀ l, ‖(((0 : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l :
      selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * (r * ε₀) := fun l ↦ by
    rw [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero]
    positivity
  have hZc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (((0 : FineField (Fin 2)
      (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l : selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
        (1 / 4) ^ 2 * (r * ε₀) := fun p ↦ by
    have e : curlC (Pi.single · 1) (fun l ↦ (((0 : FineField (Fin 2)
        (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l : selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)) p =
          0 := by
      simp [curlC_eq_sub]
    rw [e, norm_zero]
    positivity
  refine ⟨r, C, CB, s, ε₀, 2 * M * ε₀, Y', Ωf, hr, hC, hCB, hε₀0, hs0, le_rfl, hY'0, hlay0,
    hlay1, hYl, hYc, hκε, hρ', hE, hdE, fun c ↦ ⟨hb c, hc, fun Y ↦ ?_⟩⟩
  exact H ε₀ (2 * M * ε₀) hε₀0 hκε hρ' hE hdE 15 (by norm_num [coarsePlaquetteRadius])
    (by norm_num) 2 (1 / 4) (by norm_num) hσ 0 Y' s hs0 le_rfl hZl hZc hYl hYc
    (Nat.zero_le 2) c (fun n ↦ n)
    (fun n _ ↦ (univ : Finset (Fin 2 → ZMod (towerSize 2 15 n)))) 2 Ωf (hb c) le_rfl
    (fun n hn _ _ _ l _ _ ↦ hc n hn l) Y

/-- Said first: at the complex `2 × 2` matrices, `d = 2`, `L = 2`, the coarsest torus `(ℤ/15)²`, `K
= 2`, `η = 1/4`, `Z₀ = 0`. The two witnesses bind `r`, `C`, `C_B` EXISTENTIALLY: they are the
constants of the theorem in the proof only. `exists_twistField_sub_le_of_layers_curlBall_two_layers`
shows that the hypotheses of the layered statement are jointly satisfiable, for some `r`, with `Y′ ≠
0` and a fine layer function with the values `1` and `2`; its bound holds for some `C`, `C_B`; its
fine domains (`Ω_f 2` one site) are nested sets, not a domain sequence of the print.
`exists_twistField_sub_ne_zero_of_curlBall_rows_depth_two` shows a twist in the curl-aware ball of
some radius with a NON-ZERO left side at depth two; the twist is a pure gauge. Neither shows
curvature, a background other than `1`, that the left side is of the size of the right side, or the
statement at its own constants. `coe_towerBlockSumAverage_gaugeTransform_one_ne` is a theorem for
every depth at least one: at a pure gauge of the trivial field the tower average moves a constant
field that the gauge does not fix.

Said first: a WITNESS for
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_curlBall_rows` (CMP 99b (3.81),
extract B.md:339, PDF p. 406, on the curl-aware ball, no premise), applied there at the colour
algebra of the complex `2 × 2` matrices (the `L²` operator norm), `d = 2`, `L = 2`, `(ℤ/15)²`,
DEPTH `K - i = 2` (`K = 2`, `i = 0`), `η = 1/4`, `Z₀ = 0`. The twist `Y'` is the lattice gradient
`Y'(x, μ) = φ(x) - φ(x + e_μ)` of a field `φ` equal to `0` at one site `x₀` and to a fixed small
`a` elsewhere, so its curl is `0`, its links are at most `‖a‖`, and `exp (i Y')` is the gauge
transform of `1` by `u = exp (i φ)`; `X` is a constant field that `exp (i a)` does not fix. It does
NOT show: curvature (`exp (i Y')` is a pure gauge, every plaquette and every loop is `1`); a
background other than `1`; that the left side is of the size of the right side; layers.

**(3.81) on the curl-aware ball with a non-zero left side at depth two**: for some `r`, `C`, `C_B`
there are `ε₀ > 0`, `E`, `s = r ε₀`, a twist `Y'` in the curl-aware ball of radius `s`, a coarse
link `c` and a Hermitian `X` such that the smallness conditions hold, `‖P_0(exp (i Y')) X (c) -
P_0(1) X (c)‖ > 0` for the constant field `X`, and the conclusion of the statement holds. -/
theorem exists_twistField_sub_ne_zero_of_curlBall_rows_depth_two :
    ∃ (r C CB s ε₀ E : ℝ) (Y' : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2)
      (c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2))
      (X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      0 < r ∧ 0 ≤ C ∧ 0 ≤ CB ∧ 0 < ε₀ ∧ 0 < s ∧ s ≤ r * ε₀ ∧
      (∀ l, ‖(Y' l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s) ∧
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
        (1 / 4) ^ 2 * s) ∧
      432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2 * ε₀ ≤ 1 / 3 ∧
      2 * ε₀ < stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 ∧
      2 * stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 * ε₀ ≤ E ∧
      8 * Fintype.card (Fin 2) * E ≤ ((2 : ℕ) : ℝ) ^ 4 ∧
      0 < ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
              (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) Y') 0 (fun _ ↦ X) c :
                Matrix (Fin 2) (Fin 2) ℂ) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
                (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) 0 (fun _ ↦ X) c‖ ∧
      ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
              (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) Y') 0 (fun _ ↦ X) c :
                Matrix (Fin 2) (Fin 2) ℂ) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2)
                (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l)) 0 (fun _ ↦ X) c‖ ≤
          (2 * Fintype.card (Fin 2)) ^ 2 * (1 + E) ^ 2 * C *
            (((2 : ℕ) : ℝ) ^ Fintype.card (Fin 2) * ((2 : ℕ) : ℝ)⁻¹) *
            (CB * s * (1 / 4 * ((2 : ℕ) : ℝ) ^ (2 - 0))) *
            ((((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (2 - 0)))⁻¹ *
              blockPairSum (towerIndex 2 15 2 0) (fun _ ↦ ‖X‖) c) := by
  obtain ⟨r, hr, C, hC, CB, hCB, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_curlBall_rows
      (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2 le_rfl
  set M := stepMajorantConst (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hM
  set ρ := stepCompareRadius (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 with hρdef
  set κ : ℝ := 432 * (π * (Fintype.card (Fin 2) + 1) * (2 * Fintype.card (Fin 2) + 3)) ^ 2
    with hκ
  have hM0 : 0 ≤ M := stepMajorantConst_nonneg (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  have hρ0 : 0 < ρ := stepCompareRadius_pos (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  set ε₀ : ℝ := min (ρ / 4) (min (1 / (3 * κ + 3)) (1 / (2 * M + 1))) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by linarith) (lt_min (one_div_pos.2 (by linarith))
    (one_div_pos.2 (by linarith)))
  have hε₀ρ : ε₀ ≤ ρ / 4 := min_le_left _ _
  have hε₀κ : ε₀ ≤ 1 / (3 * κ + 3) := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀M : ε₀ ≤ 1 / (2 * M + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hκε : κ * ε₀ ≤ 1 / 3 := by
    have h1 : κ * ε₀ ≤ κ * (1 / (3 * κ + 3)) := mul_le_mul_of_nonneg_left hε₀κ hκ0
    have h2 : κ * (1 / (3 * κ + 3)) ≤ 1 / 3 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    exact h1.trans h2
  have hME : 2 * M * ε₀ ≤ 1 := by
    have h1 : 2 * M * ε₀ ≤ 2 * M * (1 / (2 * M + 1)) :=
      mul_le_mul_of_nonneg_left hε₀M (by linarith)
    have h2 : 2 * M * (1 / (2 * M + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith)]
      linarith
    exact h1.trans h2
  have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
  have hρ' : 2 * ε₀ < ρ := by linarith
  have hE : 2 * M * ε₀ ≤ 2 * M * ε₀ := le_rfl
  have hdE : 8 * (Fintype.card (Fin 2) : ℝ) * (2 * M * ε₀) ≤ ((2 : ℕ) : ℝ) ^ 4 := by
    rw [hcard]
    norm_num
    linarith [hME]
  set s : ℝ := r * ε₀ with hs
  have hs0 : 0 < s := mul_pos hr hε₀0
  -- a unitary `g = exp (i a)` near `1` that does not fix some Hermitian `X`
  have hπ : (0 : ℝ) < π := Real.pi_pos
  obtain ⟨δ, hδ0, hδ1, hδs⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ π / 2 * δ ≤ s / 4 := by
    refine ⟨min (1 / 2) (s / (2 * π)), lt_min (by norm_num) (by positivity), min_le_left _ _, ?_⟩
    calc π / 2 * min (1 / 2) (s / (2 * π)) ≤ π / 2 * (s / (2 * π)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = s / 4 * (π / π) := by ring
      _ = s / 4 := by rw [div_self hπ.ne', mul_one]
  obtain ⟨g, h, hg, -, hgh⟩ := exists_unitary_fin_two_mul_ne hδ0
  have hgh' : g⁻¹ * h ≠ h * g⁻¹ := fun hc ↦
    hgh (by simpa [mul_assoc] using (congrArg (fun x ↦ g * x * g) hc).symm)
  obtain ⟨X, hX⟩ := exists_selfAdjoint_conj_ne_of_mul_ne hgh'
  have ha : ‖((Unitary.argSelfAdjoint g : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
      Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ s / 4 :=
    (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one g).trans
      ((mul_le_mul_of_nonneg_left hg (by positivity)).trans hδs)
  have hga : selfAdjoint.expUnitary (Unitary.argSelfAdjoint g) = g :=
    expUnitary_argSelfAdjoint (by linarith)
  -- the coarse link, the site `x₀`, the field `φ` and the gauge `u = exp (i φ)`
  set c : LatticeLink (Fin 2 → ZMod (towerSize 2 15 0)) (Fin 2) := ⟨0, 0⟩ with hcdef
  obtain ⟨φ, hφ0, hφa⟩ : ∃ φ : (Fin 2 → ZMod (towerSize 2 15 2)) →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      φ (levelEmbedN 2 15 2 0 c.site) = 0 ∧
        ∀ x, x ≠ levelEmbedN 2 15 2 0 c.site → φ x = Unitary.argSelfAdjoint g :=
    ⟨fun x ↦ if x = levelEmbedN 2 15 2 0 c.site then 0 else Unitary.argSelfAdjoint g,
      by simp, fun x hx ↦ by simp [hx]⟩
  have hφ' : ∀ x, φ x = 0 ∨ φ x = Unitary.argSelfAdjoint g := fun x ↦ by
    by_cases hx : x = levelEmbedN 2 15 2 0 c.site
    · left
      rw [hx, hφ0]
    · right
      exact hφa x hx
  have hcomm : ∀ x y, Commute (φ x : Matrix (Fin 2) (Fin 2) ℂ) (φ y) := fun x y ↦ by
    rcases hφ' x with h₁ | h₁ <;> rcases hφ' y with h₂ | h₂ <;> rw [h₁, h₂] <;>
      first | exact Commute.refl _ | simp
  have hφn : ∀ x y, ‖(φ x : Matrix (Fin 2) (Fin 2) ℂ) - φ y‖ ≤ s / 4 := fun x y ↦ by
    rcases hφ' x with h₁ | h₁ <;> rcases hφ' y with h₂ | h₂ <;> rw [h₁, h₂] <;>
      simp only [ZeroMemClass.coe_zero, sub_self, sub_zero, zero_sub, norm_neg, norm_zero] <;>
      linarith [ha, norm_nonneg ((Unitary.argSelfAdjoint g : selfAdjoint
        (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)]
  set u : (Fin 2 → ZMod (towerSize 2 15 2)) → unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun x ↦ selfAdjoint.expUnitary (φ x) with hudef
  have hu : u (levelEmbedN 2 15 2 0 c.site) = 1 := by
    change selfAdjoint.expUnitary (φ (levelEmbedN 2 15 2 0 c.site)) = 1
    rw [hφ0, selfAdjoint.expUnitary_zero]
  have hug : ∀ x, x ≠ levelEmbedN 2 15 2 0 c.site → u x = g := fun x hx ↦ by
    change selfAdjoint.expUnitary (φ x) = g
    rw [hφa x hx, hga]
  -- the twist: the lattice gradient of `φ`
  obtain ⟨Y', hY'⟩ : ∃ Y' : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2,
      ∀ l, Y' l = φ l.site - φ (l.site + Pi.single l.dir 1) := ⟨_, fun _ ↦ rfl⟩
  have hYl : ∀ l, ‖(Y' l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * s := fun l ↦ by
    rw [hY', AddSubgroupClass.coe_sub]
    linarith [hφn l.site (l.site + Pi.single l.dir 1)]
  have hYc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
      (1 / 4) ^ 2 * s := fun p ↦ by
    have e : curlC (Pi.single · 1) (fun l ↦ (Y' l : Matrix (Fin 2) (Fin 2) ℂ)) p = 0 := by
      rw [curlC_eq_sub]
      simp only [hY', AddSubgroupClass.coe_sub]
      rw [add_right_comm p.site (Pi.single p.dir2 1) (Pi.single p.dir1 1)]
      abel
    rw [e, norm_zero]
    positivity
  have hTV : twistField (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 15 2)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) Y' =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 := by
    funext l
    rw [gaugeTransform_apply]
    simp only [twistField, Pi.one_apply, mul_one]
    change selfAdjoint.expUnitary (Y' l) = selfAdjoint.expUnitary (φ l.site) *
      (selfAdjoint.expUnitary (φ (l.site + Pi.single l.dir 1)))⁻¹
    have hc : Commute ((φ l.site - φ (l.site + Pi.single l.dir 1) :
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
        (φ (l.site + Pi.single l.dir 1)) := by
      rw [AddSubgroupClass.coe_sub]
      exact (hcomm l.site (l.site + Pi.single l.dir 1)).sub_left (Commute.refl _)
    rw [hY', eq_mul_inv_iff_mul_eq, ← Commute.expUnitary_add hc, sub_add_cancel]
  have hZ0 : (fun l ↦ selfAdjoint.expUnitary ((0 : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ)
      2 15 2) l)) = 1 := by
    funext l
    rw [Pi.zero_apply, selfAdjoint.expUnitary_zero, Pi.one_apply]
  have h1 : (1 : ZMod (towerSize 2 15 2)) ≠ 0 := by decide
  have hcore := coe_towerBlockSumAverage_gaugeTransform_one_ne (ι := Fin 2)
    (A := Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl (N := 15) (K := 2) (i := 0) (by norm_num) h1
    c u g hu hug X hX
  have hσ : ((2 : ℕ) : ℝ) ^ 2 * (1 / 4) ≤ 1 := by norm_num
  have hZl : ∀ l, ‖(((0 : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l :
      selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 / 4 * (r * ε₀) := fun l ↦ by
    rw [Pi.zero_apply, ZeroMemClass.coe_zero, norm_zero]
    positivity
  have hZc : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (((0 : FineField (Fin 2)
      (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l : selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)) p‖ ≤
        (1 / 4) ^ 2 * (r * ε₀) := fun p ↦ by
    have e : curlC (Pi.single · 1) (fun l ↦ (((0 : FineField (Fin 2)
        (Matrix (Fin 2) (Fin 2) ℂ) 2 15 2) l : selfAdjoint _) : Matrix (Fin 2) (Fin 2) ℂ)) p =
          0 := by
      simp [curlC_eq_sub]
    rw [e, norm_zero]
    positivity
  refine ⟨r, C, CB, s, ε₀, 2 * M * ε₀, Y', c, X, hr, hC, hCB, hε₀0, hs0, le_rfl, hYl, hYc, hκε,
    hρ', hE, hdE, ?_, H ε₀ (2 * M * ε₀) hε₀0 hκε hρ' hE hdE 15
      (by norm_num [coarsePlaquetteRadius]) (by norm_num) 2 (1 / 4) (by norm_num) hσ 0 Y' s hs0
      le_rfl hZl hZc hYl hYc (Nat.zero_le 2) c (fun _ ↦ X)⟩
  rw [hZ0, hTV, coe_towerBlockSumAverageNormalized_apply, coe_towerBlockSumAverageNormalized_apply,
    ← smul_sub, norm_smul]
  exact mul_pos (norm_pos_iff.2 (by positivity)) (norm_pos_iff.2 (sub_ne_zero.2 hcore))

end Concrete

end LatticeGauge
