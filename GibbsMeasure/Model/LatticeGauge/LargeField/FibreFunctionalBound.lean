/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CurrentBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariantProposition
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerChart

/-!
# A functional which vanishes on the tangent space of a fibre, at one link

T. Bałaban, CMP 102 (1985), 277, (127)–(133), pp. 297–298. Let `H` be a lift of the data on the
retained rows, `Φ` the logarithmic averages and `χ = 1 - H D` their linearising change (47). A
linear functional `f` which vanishes on `χ′(x) z` for `Φ′(0) z = 0` is determined by its values on
the lifts of the data on single rows: for a field `v`,
`f(v) = f(H Φ′(0) v) + f(H D′(x) v) - f(H D′(x) H Φ′(0) v)`. If these values have the size of a
functional of order `ℓ⁻³`, then `f` is of order `ℓ⁻³` at every link: the sums across the layers are
those of (85)–(98). The print uses the operator `P₀⋆` of (131) for this purpose.

* `exists_norm_sum_clm_fderiv_structureNewCoordC_zero_single_le`: a family on the rows against the
  averages of a field on one link;
* `exists_norm_sum_clm_fderiv_linearizingMap_single_le`: the same against `D′(x)`, with the factor
  `‖x‖`;
* `exists_norm_apply_single_le_of_apply_sub_linearizingMap_eq_zero`: the bound of `f`.
-/

@[expose] public section

open Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The averages of a field on one link against a family on the rows of the size `s_p^{d-4}`**:
for `2 ≤ L` there are `α₀ > 0`, `C ≥ 0`, `ν₁`, `ϱ₀`, bound before the volume, the depth, the domain
sequence and the background, such that at a background with `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, `α ≤ α₀`, for
continuous linear maps `φ_p` with `‖φ_p‖ ≤ M s_p^{d-4}`, `s_p` the scale of the row `p`,
`‖∑_p φ_p((Φ′(0) (u δ_l))_p)‖ ≤ C M ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_sum_clm_fderiv_structureNewCoordC_zero_single_le [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      ∀ (φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ) {M : ℝ}, 0 ≤ M →
      (∀ p, ‖φ p‖ ≤ M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4)) →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
            φ p (fderiv ℂ (fun Z : ScaledSup S ↦ structureNewCoordC contourFamily W
              (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
              (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ ≤
          C * M * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₁, hC₁, _, -, e₀, he₀, ν₁, H⟩ :=
    exists_norm_fderiv_towerNewCoordC_apply_sub_le_of_layer (ι := ι) (A := A) hL
  obtain ⟨ϱ₁, H1⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L) (δ := 2)
    two_pos ((Fintype.card ι : ℤ) - 4)
  have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι :=
    ⟨_, rfl⟩
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (2 / 2 / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (2 / 2 / 2 / 4)))) := ⟨_, rfl⟩
  have hS₀0 : 0 ≤ S₀ := by
    have := Multiscale.layerSumConst_nonneg (Fintype.card ι) L (2 / 2 / 2 / 4)
    rw [hS₀]
    positivity
  refine ⟨α₀, hα₀, S₀ * (C₁ * Real.exp (2 * r₀)), by positivity, ν₁,
    max ϱ₁ (2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S φ M hM hφ l u ↦ ?_⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ1, hϱR⟩ := hϱ
  obtain ⟨h1ϱ, hθ, hcond, hr, -⟩ := H1 ϱ hϱ1
  have hϱ2 : 2 * ((Fintype.card ι : ℝ) + 1) * L ≤ ϱ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hLr.le) hϱR
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  have hℓ : 0 < Multiscale.layerScale L K Ω l.site := Multiscale.layerScale_pos (NeZero.pos L) _
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A, Φ =
    fun Z ↦ structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z) :=
    ⟨_, rfl⟩
  rw [← hΦ]
  -- the derivative of the chart at `0`, row by row
  have hrow (i : Fin (K + 1)) (b : retainedBonds L N K Ω i) :
      DifferentiableAt ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) 0 ∧
      ∀ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
        ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) 0 δ‖ ≤
          C₁ * ((((L : ℝ) ^ Fintype.card ι) ^ (K - (i : ℕ)))⁻¹ * (L : ℝ) ^ (K - (i : ℕ))) *
            blockPairSum (towerIndex L N K i) (fun b' ↦ ‖δ b'‖) b.1 := by
    obtain ⟨x₀, hx, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ b.2
    have h := (H N K hN K Ω (fun j _ hj ↦ hΩ.antitone j hj) ϱ hϱ2 hΩ.separated_of_one_le W α hα
      hαα i i.is_le b.1 x₀ hx hlay (fun p _ ↦ hW p)).2 0 (by
        have h0 : (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
            if towerIndex L N K i l.site ∈
                ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _) ∧
              towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                ({b.1.site, b.1.site + Pi.single b.1.dir 1} : Finset _)
            then (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l else 0) = 0 :=
          funext fun l ↦ by simp
        rw [h0, norm_zero, mul_zero]
        exact he₀)
    exact ⟨h.1, fun δ ↦ (h.2 δ).1⟩
  have hd (v : ScaledSup S) (j : Fin (K + 1)) (c : retainedBonds L N K Ω j) :
      fderiv ℂ Φ 0 v j c =
        fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) 0 (ScaledSup.toFun v) := by
    have h1 (i : Fin (K + 1)) (b : retainedBonds L N K Ω i) :
        HasFDerivAt (fun Z' : ScaledSup S ↦
          towerNewCoordC contourFamily W i (ScaledSup.toFun Z') b.1)
        ((fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) 0).comp
          (ScaledSup.equiv S : ScaledSup S →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
        0 := by
      have h2 : HasFDerivAt (fun x ↦ towerNewCoordC contourFamily W i x b.1)
          (fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W i x b.1) 0)
          ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
            LatticeLink (ι → ZMod (towerSize L N K)) ι → A) 0) := by
        rw [map_zero]
        exact (hrow i b).1.hasFDerivAt
      exact h2.comp 0 (ScaledSup.equiv S : ScaledSup S →L[ℂ]
        LatticeLink (ι → ZMod (towerSize L N K)) ι → A).hasFDerivAt
    have h3 := hasFDerivAt_pi.2 fun i ↦ hasFDerivAt_pi.2 fun b ↦ h1 i b
    rw [hΦ]
    unfold structureNewCoordC
    rw [h3.fderiv]
    simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
  -- the bound (73) of the averages at the rate `2`
  have hw (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) :
      ‖fderiv ℂ Φ 0 (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
        C₁ * Real.exp (2 * r₀) * 1 * (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(2 * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
    have hℓ : 0 < Multiscale.layerScale L K Ω l.site := Multiscale.layerScale_pos (NeZero.pos L) _
    by_cases hl : (towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)
    swap
    · rw [hΦ, fderiv_structureNewCoordC_single_apply_eq_zero_scaledSup
        isContourChoice_contourFamily W _ S 0 j c l u hl, norm_zero]
      positivity
    have h1 := (hrow j c).2 (Pi.single l u)
    have hb : blockPairSum (towerIndex L N K j)
        (fun b' ↦ ‖(Pi.single l u : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) b'‖) c.1 ≤
          ‖u‖ := by
      rw [blockPairSum_apply]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ norm_nonneg _).trans (le_of_eq ?_)
      rw [Fintype.sum_eq_single l fun b' hb' ↦ by simp [Pi.single_eq_of_ne hb'],
        Pi.single_eq_same]
    have hs := layerScale_le_of_mem_retainedBonds_cone hΩ j c hl.1
    have hD := layerDist_anchor_layerCorner_le_of_mem_cone hΩ hϱR j c hl.1
    rw [← hr₀] at hD
    -- the scale of the row is at least the scale of the link
    have hX : (((L : ℝ) ^ Fintype.card ι) ^ (K - (j : ℕ)))⁻¹ * (L : ℝ) ^ (K - (j : ℕ)) ≤
        Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
          Fintype.card ι := by
      obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
        Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
      have h2 (x : ℝ) (hx : 0 < x) : x / x ^ (m + 1) = (x ^ m)⁻¹ := by
        rw [pow_succ]
        field_simp
      rw [← pow_mul, mul_comm (Fintype.card ι), pow_mul, inv_mul_eq_div, hm,
        h2 _ (pow_pos hLr _), h2 _ hℓ]
      exact inv_anti₀ (pow_pos hℓ m) (pow_le_pow_left₀ hℓ.le hs m)
    rw [hd, ScaledSup.toFun_ofFun]
    have hE : 1 ≤ Real.exp (2 * r₀) * Real.exp (-(2 * Multiscale.layerDist
        (SimpleGraph.addCayley (Set.range
          fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
          towerCorner L N K j c.1.site
        else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
          (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have hX0 : 0 ≤ Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
        Fintype.card ι := by positivity
    have h3 : ‖fderiv ℂ (fun x ↦ towerNewCoordC contourFamily W j x c.1) 0 (Pi.single l u)‖ ≤
        C₁ * (Multiscale.layerScale L K Ω l.site / Multiscale.layerScale L K Ω l.site ^
          Fintype.card ι) * ‖u‖ :=
      h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hX hC₁) hb
        (blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) _) (mul_nonneg hC₁ hX0))
    refine h3.trans ((le_mul_of_one_le_right (by positivity) hE).trans_eq ?_)
    ring
  have h := norm_sum_clm_fderiv_single_le_of_rate hΩ h1ϱ Φ 0
    (K₄ := C₁ * Real.exp (2 * r₀)) (t := 1) (δ := 2) (b := 2 / 2) (by positivity) zero_le_one
    (by norm_num) hθ hcond ((Fintype.card ι : ℤ) - 4) hr hw φ hM hφ l u
  refine h.trans_eq ?_
  have hp := zpow_sub_four_mul_div_pow_eq_inv_pow_three hℓ.ne' (Fintype.card ι)
  rw [hS₀, ← hp]
  ring

/-- **The transposed derivative of the linearising map** (T. Bałaban, CMP 102 (1985), 277,
(85)–(98), pp. 291–293): for `2 ≤ L` and `B, δ₀ > 0` there are `r > 0`, `C ≥ 0`, `α₀ > 0`, `ν₁`,
`ϱ₀`, bound before the volume, the depth, the domain sequence, the background and the lift, such
that for a lift
`H` with the kernel bound `B e^{-δ₀ D} s_p⁻¹`, `D` its map (49), `‖x‖ < r` and continuous linear
maps `φ_p` with `‖φ_p‖ ≤ M s_p^{d-4}`,
`‖∑_p φ_p((D′(x) (u δ_l))_p)‖ ≤ C M ‖x‖ ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_sum_clm_fderiv_linearizingMap_single_le [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {B δ₀ : ℝ} (hB : 0 < B)
    (hδ₀ : 0 < δ₀) :
    ∃ r > 0, ∃ C ≥ 0, ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ x : ScaledSup S, ‖x‖ < r →
      ∀ (φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ) {M : ℝ}, 0 ≤ M →
      (∀ p, ‖φ p‖ ≤ M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4)) →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          φ p (fderiv ℂ D x (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ ≤
          C * M * ‖x‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨α₂, hα₂, C₂, hC₂, c₄, hc₄, Cc, hCc, ρT, hρT, ρc, hρc, Mc₀, hMc, ν₂, ϱ₂, H2⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer (ι := ι) (A := A) hL
  obtain ⟨r, hr, hc1, hc2, ha1, ha2, ha3, ha4, ha5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (δ := δ₀ / 2) hC₂
      hc₄ hCc hρT hρc hMc hB (g := δ₀ / 4) (by positivity)
  obtain ⟨ϱ₃, H3⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L)
    (δ := δ₀ / 2) (by positivity) ((Fintype.card ι : ℤ) - 4)
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
        Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4)))) *
      (4 * L * Cc * Real.exp (δ₀ / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
        Fintype.card ι))) := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₃ := by
    have := Multiscale.layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4)
    rw [hC₃]
    positivity
  refine ⟨r, hr, C₃, hC₃0, α₂, hα₂, ν₂,
    max ϱ₂ (max ϱ₃ (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S hS H hH hHB hker ↦ ?_⟩
  intro Φ D x hx φ M hM hφ l u
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ2, hϱ3, hϱ4⟩ := hϱ
  have hrate := Multiscale.div_sub_one_le_rates_of_two_add_le hd hlog hδ₀ hϱ4
  obtain ⟨-, hθ, hcond, hbr, -⟩ := H3 ϱ hϱ3
  have hspec := H2 N K Mc hN ϱ Ω hΩ hϱ2 W α hα hαα hW P S hS H B hH hHB hB r hr hc1 hc2
  have hT := (hspec.2.2.2.2 δ₀ (δ₀ / 2) (δ₀ / 4) (by positivity) (by positivity) hker hrate.1
    hrate.2.1 hrate.2.2 ha1 ha2 ha3 ha4 ha5).2 (δ₀ / 2 / 2) (by positivity) hθ hcond
    ((Fintype.card ι : ℤ) - 4) hbr x hx
  refine ((hT ℂ φ M hM hφ l u).1).trans (le_of_eq ?_)
  have hp := zpow_sub_four_mul_div_pow_eq_inv_pow_three
    (Multiscale.layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site).ne' (Fintype.card ι)
  rw [hC₃, ← hp]
  ring

/-- **A functional on the lifts, as a family on the rows**: if `‖f(H(w δ_p))‖ ≤ M s_p^{d-4} ‖w‖` for
`w` in a subspace `𝔫` with a bounded projection `π`, then `f(H X) = ∑_p Λ_p(X_p)` on the `𝔫`-valued
data `X`, with `‖Λ_p‖ ≤ ‖π‖ M s_p^{d-4}`. -/
theorem exists_clm_family_apply_toFun_eq_sum [FiniteDimensional ℂ A] {L N K : ℕ} [NeZero L]
    [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {P : Type*} [Fintype P]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    {𝔫 : Submodule ℂ A} {π : A →L[ℂ] A} (hπm : ∀ z, π z ∈ 𝔫) (hπi : ∀ z ∈ 𝔫, π z = z)
    (f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j), ∀ w ∈ 𝔫,
      ‖f (ScaledSup.toFun (H fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
        M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖) :
    ∃ Λ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ,
      (∀ p, ‖Λ p‖ ≤ ‖π‖ * M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4)) ∧
      ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A, (∀ j c, X j c ∈ 𝔫) →
        f (ScaledSup.toFun (H X)) = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          Λ p (X p.1 p.2) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ, ∀ p w,
      Λ p w = f (ScaledSup.toFun (H fun j c ↦
        (Pi.single p (π w) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩)) :=
    ⟨fun p ↦ (f.comp
      ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
        (H.comp (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c ↦
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) ⟨j, c⟩).comp
            (ContinuousLinearMap.single ℂ
              (fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) p))))).comp π,
      fun _ _ ↦ rfl⟩
  have hsz (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) :
      0 ≤ ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) :=
    zpow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _
  have hMπ : 0 ≤ ‖π‖ * M := mul_nonneg (norm_nonneg _) hM
  refine ⟨Λ, fun p ↦ ?_, fun X hX ↦ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hMπ (hsz p)) fun w ↦ ?_
    rw [hΛ]
    refine (hf p _ (hπm w)).trans ?_
    refine (mul_le_mul_of_nonneg_left (π.le_opNorm w) (mul_nonneg hM (hsz p))).trans_eq ?_
    ring
  · rw [apply_toFun_eq_sum_apply_toFun_single S H f X]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [hΛ, hπi _ (hX p.1 p.2)]

/-- **A functional which vanishes on the tangent space of a fibre is of order `ℓ⁻³` at every link if
it is so on the lifts of single rows** (T. Bałaban, CMP 102 (1985), 277, (127)–(133), pp. 297–298):
for `2 ≤ L` and `B, δ₀ > 0` there are `r > 0`, `C ≥ 0`, `α₀ > 0`, `ν₁`, `ϱ₀`, bound before the
volume, the depth, the domain sequence, the background and the lift, with the following property.
Let `H` be a lift with averages `w` for every datum `w`, `‖H‖ ≤ B` and the kernel bound
`B e^{-δ₀ D} s_p⁻¹`, `D` its map (49), `‖x‖ < r`; let `𝔫` be a subspace of the colours with a
bounded projection `π` such that `Φ′(0)`, `D′(x)` and `H` keep the `𝔫`-valued fields and data. Let
`f` be a functional with `‖f(H(w δ_p))‖ ≤ M s_p^{d-4} ‖w‖` for `w ∈ 𝔫`. If `f` vanishes on
`z - H D′(x) z`, `z = v - H Φ′(0) v`, `v = u δ_l` with `u ∈ 𝔫`, then
`‖f(u δ_l)‖ ≤ C ‖π‖ M ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_apply_single_le_of_apply_sub_linearizingMap_eq_zero [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {B δ₀ : ℝ} (hB : 0 < B)
    (hδ₀ : 0 < δ₀) :
    ∃ r > 0, ∃ C ≥ 0, ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / Multiscale.layerScale L K Ω p.site ^ 2) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ x : ScaledSup S, ‖x‖ < r →
      ∀ (𝔫 : Submodule ℂ A) (π : A →L[ℂ] A), (∀ z, π z ∈ 𝔫) → (∀ z ∈ 𝔫, π z = z) →
      (∀ X, (∀ j c, X j c ∈ 𝔫) → ∀ l, ScaledSup.toFun (H X) l ∈ 𝔫) →
      (∀ v : ScaledSup S, (∀ l, ScaledSup.toFun v l ∈ 𝔫) → ∀ j c, fderiv ℂ Φ 0 v j c ∈ 𝔫) →
      (∀ v : ScaledSup S, (∀ l, ScaledSup.toFun v l ∈ 𝔫) → ∀ j c, fderiv ℂ D x v j c ∈ 𝔫) →
      ∀ (f : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) {M : ℝ}, 0 ≤ M →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j), ∀ w ∈ 𝔫,
        ‖f (ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
          M * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖) →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), ∀ u ∈ 𝔫,
        (let v := ScaledSup.ofFun S (Pi.single l u)
          let z := v - H (fderiv ℂ Φ 0 v)
          f (ScaledSup.toFun (z - H (fderiv ℂ D x z))) = 0) →
        ‖f (Pi.single l u)‖ ≤
          C * ‖π‖ * M * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨α₁, hα₁, C₁, hC₁, ν₁, ϱ₁, H1⟩ :=
    exists_norm_sum_clm_fderiv_structureNewCoordC_zero_single_le (ι := ι) (A := A) hL
  obtain ⟨r, hr, C₂, hC₂, α₂, hα₂, ν₂, ϱ₂, H2⟩ :=
    exists_norm_sum_clm_fderiv_linearizingMap_single_le (ι := ι) (A := A) hL hB hδ₀
  -- the constant of the pairing with the lift
  obtain ⟨C₄, hC₄⟩ : ∃ C₄ : ℝ, C₄ = B * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
      Multiscale.layerSumConst (Fintype.card ι) L (δ₀ / 2) := ⟨_, rfl⟩
  have hC₃0 : 0 ≤ C₂ * r := mul_nonneg hC₂ hr.le
  have hC₄0 : 0 ≤ C₄ := by
    have := Multiscale.layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2)
    rw [hC₄]
    positivity
  refine ⟨r, hr, C₁ + C₂ * r + C₁ * (C₂ * r * C₄), by positivity, min α₁ α₂, lt_min hα₁ hα₂,
    max ν₁ ν₂, max (max ϱ₁ ϱ₂) (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S hS H hH hHB hker ↦ ?_⟩
  intro Φ D x hx 𝔫 π hπm hπi hH𝔫 hQ𝔫 hD𝔫 f M hM hf l u hu hz
  simp only [max_le_iff] at hN hϱ
  obtain ⟨⟨hϱ1, hϱ2⟩, hϱ4⟩ := hϱ
  have hα1 : α ≤ α₁ := hαα.trans (min_le_left _ _)
  have hα2 : α ≤ α₂ := hαα.trans (min_le_right _ _)
  have hkey0 : 0 ≤ 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀ := by positivity
  have h1ϱ : 1 < ϱ := by linarith
  have hu1 : 0 < ϱ - 1 := by linarith
  have hkey : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L ≤ (ϱ - 1) * δ₀ := by
    have h1 : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀ ≤ ϱ - 1 := by linarith
    exact (div_le_iff₀ hδ₀).1 h1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  have hν1 : δ₀ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * Real.log L ≤ δ₀ / 2 * (ϱ - 1) := by linarith
    have h3 := (div_le_iff₀ hu1).2 h1
    rw [mul_div_assoc] at h3
    linarith
  have hν2 : 2 * Fintype.card ι * Real.log L ≤ δ₀ / 2 / 2 * (ϱ - 1) := by linarith
  have hℓ (y : ι → ZMod (towerSize L N K)) : 0 < Multiscale.layerScale L K Ω y :=
    Multiscale.layerScale_pos (NeZero.pos L) y
  have hsz (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) :
      0 ≤ ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) :=
    zpow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _
  have hMπ : 0 ≤ ‖π‖ * M := mul_nonneg (norm_nonneg _) hM
  obtain ⟨Λ, hΛb, hfH⟩ := exists_clm_family_apply_toFun_eq_sum S H hπm hπi f hM hf
  -- the transposed derivative of `D` at `x`
  have hT' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) :
      ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Λ p (fderiv ℂ D x (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ ≤
        C₂ * r * (‖π‖ * M) * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    refine (H2 N K Mc hN.2 ϱ Ω hΩ hϱ2 W α hα hα2 hW S hS H hH hHB hker x hx Λ hMπ hΛb l u).trans ?_
    have hz : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ :=
      inv_nonneg.2 (pow_nonneg (hℓ _).le 3)
    have h1 := mul_le_mul_of_nonneg_left hx.le (mul_nonneg hC₂ hMπ)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hz)
      (norm_nonneg u)).trans_eq ?_
    ring
  -- the functional `h ↦ f (H D′(x) h)` on the `𝔫`-valued fields
  obtain ⟨J, hJ⟩ : ∃ J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ, ∀ h,
      J h = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Λ p (fderiv ℂ D x (ScaledSup.ofFun S h) p.1 p.2) :=
    ⟨∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), (Λ p).comp
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedBonds L N K Ω p.1 ↦ A) p.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun j ↦ retainedBonds L N K Ω j → A) p.1)).comp
        ((fderiv ℂ D x).comp ((ScaledSup.equiv S).symm :
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ScaledSup S))), fun h ↦ by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply]
      rfl⟩
  have hJb (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
      ‖J h‖ ≤ C₂ * r * (‖π‖ * M) * ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
    have h1 : J h = ∑ l, J (Pi.single l (h l)) := by
      conv_lhs => rw [← Finset.univ_sum_single h]
      exact map_sum J _ _
    rw [h1, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
    rw [hJ]
    exact (hT' l (h l)).trans_eq (by ring)
  -- the three terms
  obtain ⟨v, hv⟩ : ∃ v : ScaledSup S, v = ScaledSup.ofFun S (Pi.single l u) := ⟨_, rfl⟩
  have hvt : ScaledSup.toFun v = Pi.single l u := by rw [hv, ScaledSup.toFun_ofFun]
  have hv𝔫 : ∀ l', ScaledSup.toFun v l' ∈ 𝔫 := fun l' ↦ by
    rw [hvt]
    by_cases h : l' = l
    · rw [h, Pi.single_eq_same]
      exact hu
    · rw [Pi.single_eq_of_ne h]
      exact 𝔫.zero_mem
  have hX₁ := hQ𝔫 v hv𝔫
  obtain ⟨X₁, hX₁d⟩ : ∃ X₁, X₁ = fderiv ℂ Φ 0 v := ⟨_, rfl⟩
  rw [← hX₁d] at hX₁
  have hz' : f (ScaledSup.toFun (v - H X₁ - H (fderiv ℂ D x (v - H X₁)))) = 0 := by
    rw [hX₁d, hv]
    exact hz
  have hf0 : f (Pi.single l u) = f (ScaledSup.toFun (H X₁)) +
      f (ScaledSup.toFun (H (fderiv ℂ D x v))) -
      f (ScaledSup.toFun (H (fderiv ℂ D x (H X₁)))) := by
    simp only [map_sub, ScaledSup.toFun_sub, hvt] at hz'
    linear_combination hz'
  have h1 : ‖f (ScaledSup.toFun (H X₁))‖ ≤ C₁ * (‖π‖ * M) *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    rw [hfH X₁ hX₁, hX₁d, hv]
    exact H1 N K Mc hN.1 ϱ Ω hΩ hϱ1 W α hα hα1 hW S Λ hMπ hΛb l u
  have h2 : ‖f (ScaledSup.toFun (H (fderiv ℂ D x v)))‖ ≤ C₂ * r * (‖π‖ * M) *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    rw [hfH _ (hD𝔫 v hv𝔫), hv]
    exact hT' l u
  have h3 : ‖f (ScaledSup.toFun (H (fderiv ℂ D x (H X₁))))‖ ≤ C₁ * (C₂ * r * (‖π‖ * M) * C₄) *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    have h4 : f (ScaledSup.toFun (H (fderiv ℂ D x (H X₁)))) = J (ScaledSup.toFun (H X₁)) := by
      rw [hfH _ (hD𝔫 _ (hH𝔫 X₁ hX₁)), hJ]
      rfl
    obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ, ∀ p w,
        Λ' p w = J (ScaledSup.toFun (H fun j c ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩)) :=
      ⟨fun p ↦ J.comp
        ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
          (H.comp (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c ↦
            (ContinuousLinearMap.proj (R := ℂ)
              (φ := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) ⟨j, c⟩).comp
              (ContinuousLinearMap.single ℂ
                (fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) p)))),
        fun _ _ ↦ rfl⟩
    have hε : 0 ≤ C₂ * r * (‖π‖ * M) := mul_nonneg hC₃0 hMπ
    have hΛ'b (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) : ‖Λ' p‖ ≤
        C₂ * r * (‖π‖ * M) * C₄ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg hε hC₄0) (hsz p)) fun w ↦ ?_
      rw [hΛ']
      refine (norm_apply_toFun_single_le_of_current hΩ h1ϱ S H hB.le hker J hε hJb
        (by positivity) hν1 hν2 p w).trans_eq ?_
      rw [hC₄]
      ring
    have h5 : J (ScaledSup.toFun (H X₁)) = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Λ' p (X₁ p.1 p.2) := by
      rw [apply_toFun_eq_sum_apply_toFun_single S H J X₁]
      exact Finset.sum_congr rfl fun p _ ↦ (hΛ' _ _).symm
    rw [h4, h5, hX₁d, hv]
    exact H1 N K Mc hN.1 ϱ Ω hΩ hϱ1 W α hα hα1 hW S Λ' (mul_nonneg hε hC₄0) hΛ'b l u
  rw [hf0]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2))
    h3).trans_eq ?_)
  ring

end LatticeGauge
