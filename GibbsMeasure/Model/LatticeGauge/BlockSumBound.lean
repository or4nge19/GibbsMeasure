/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower
public import GibbsMeasure.Model.LatticeGauge.BlockSumStep
public import GibbsMeasure.Mathlib.Analysis.Matrix.Majorant

/-!
# The block-sum averages acting on `|A|` (CMP 98 (143)–(147))

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, (143)–(147): if
the plaquettes of the fine field `U₀` are within `α₀ η²` of `1` (52), `η = L^{-k}`, and
`16 d C₁' L⁻⁴ α₀ ≤ 1`, the linear parts `Q_j(U₀)` of the composed averages satisfy

  `|Q_j(U₀) A| ≤ Q_j |A| + 2 C₁' α₀ (L^j η)² Q_j'' |A|`, `j ≤ k` (143),

pointwise on the links of the level, with Bałaban's flat average `Q_j` and support majorant
`Q_j''` (141) (`BlockSumMajorantTower`); at `j = k`, `|Q_k(U₀) A| ≤ (1 + 2 C₁' α₀) Q_k'' |A|`
(146). The carrier's `Q_j(U)` is `towerBlockSumAverageNormalized contourFamily U i`,
`j = K - i`, the linear part of Bałaban's new average (`exists_hasFDerivAt_towerNewCoord_smul`).

* `norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`: Proposition 2 globally, the plaquettes
  of level `i` are within `2 α₀ (L^{K-i} η)²` of `1` (the iteration of (51),
  `norm_plaquetteHolonomy_levelFieldN_sub_one_le`, `iterate_sq_add_le_two_mul`).
* `norm_towerBlockSumAverageNormalized_le_of_step`: the induction (143)–(145) from the one-step
  bound (139) at every level, with the inequalities (142) and the coefficient step of (145)
  (`Matrix.two_mul_add_add_mul_mul_le_of_sixteen_mul_le`, shared with the entrywise
  `Matrix.norm_towerProd_apply_le_add_sq`).
* `norm_towerBlockSumAverageNormalized_le`: (143) with `C₁' = stepMajorantConst` of (139)
  (`norm_inv_smul_stepBlockSumAverage_le`), which depends on `d`, `L` and `A` only;
* `exists_sum_norm_sq_towerBlockSumAverageNormalized_le`: **the actual averages in `L²`**,
  `∑_{c ∈ R} ‖P_i(U) Y (c)‖² ≤ (1 + 2 C₁' α₀)² 4 d² L^{-d (K - i)} ∑_{b ∈ S} ‖Y b‖²` for every set
  `S` of fine links containing the two blocks of the links of `R` (rs21 (3.6)–(3.7)).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### Proposition 2 globally -/

/-- **Proposition 2 of CMP 98 along the tower, globally** (T. Bałaban, CMP 98 (1985), 17, (51)
iterated, under (52)): on the tower of tori, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, if every
plaquette of the fine field `U` is within `α₀ η²` of `1`, `η = L^{-K}`, and
`432 κ² α₀ ≤ 1/3` (`κ = π (d + 1) (2 d + 3)`), then every plaquette of level `i ≤ K` is within
`2 α₀ (L^{K-i} η)²` of `1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    {i : ℕ} (hiK : i ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U i) p : unitary A) : A) - 1‖ ≤
      2 * α₀ * ((L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹) ^ 2 := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set κ : ℝ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκdef
  have hκ1 : 1 ≤ κ := by
    have h1 : (1 : ℝ) ≤ Real.pi * (Fintype.card ι + 1) := by
      have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
      nlinarith [Real.two_le_pi]
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤
      Fintype.card ι)])
  set a : ℝ := α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have hLa : ∀ m ≤ K, (L : ℝ) ^ (2 * m) * a ≤ α₀ := fun m hm ↦ by
    have hpow : (L : ℝ) ^ (2 * m) ≤ ((L : ℝ) ^ K) ^ 2 := by
      rw [← pow_mul, mul_comm K 2]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hK : 0 < ((L : ℝ) ^ K) ^ 2 := by positivity
    calc (L : ℝ) ^ (2 * m) * a = α₀ * ((L : ℝ) ^ (2 * m) / ((L : ℝ) ^ K) ^ 2) := by
          rw [ha, inv_pow]
          ring
      _ ≤ α₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hK).2 hpow) hα₀
      _ = α₀ := mul_one α₀
  set c₀ : ℝ := (3 * Fintype.card ι + 3) * L + 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  have key := norm_plaquetteHolonomy_levelFieldN_sub_one_le hN U (towerCorner L N K i p.site)
    (a := a) (r := fun j ↦ c₀ * ((L : ℝ) + 1) ^ j) (i₀ := 0) (fun p' _ ↦ hU p')
    (fun j _ _ ↦ by
      have h1 : (1 : ℝ) ≤ ((L : ℝ) + 1) ^ j := one_le_pow₀ (by linarith)
      have e : c₀ * ((L : ℝ) + 1) ^ (j + 1) = L * (c₀ * ((L : ℝ) + 1) ^ j) +
          c₀ * ((L : ℝ) + 1) ^ j := by ring
      rw [e]
      nlinarith)
    (fun j _ hj ↦ mul_iterate_sq_add_le_one hLR hκ1 hκ ha0 (hLa _ (by omega)))
    (Nat.zero_le i) hiK p (by
      rw [towerIndex_towerCorner hiK, torusDist_self]
      positivity)
  refine key.trans ((iterate_sq_add_le_two_mul hLR (by positivity) hκ ha0
    (hLa (K - i) (by omega))).trans (le_of_eq ?_))
  rw [ha]
  ring

/-! ### Bałaban's induction (143)–(145) -/

/-- **Bałaban's induction (143)–(145)** (T. Bałaban, CMP 98 (1985), 17): let the one-step operators
`Q(Ū^{j}) = L⁻¹ Q^B(levelFieldN (i + 1))` of the levels satisfy (139),
`|Q(Ū^j) B| ≤ Q |B| + 2 C α₀ (L^j η)² Q'' |B|`, `j = K - (i + 1)`, and let `L ≥ 2`,
`L^K η ≤ 1`, `16 d C α₀ ≤ L⁴`. Then for every level `i ≤ K`, field `Y` and link `c`,
`|Q_j(U) Y (c)| ≤ Q_j |Y| (c) + 2 C α₀ (L^j η)² Q_j'' |Y| (c)`, `j = K - i` (143), with the flat
average `Q_j` and the support majorant `Q_j''` (141): the step (144) uses the monotonicity of
`Q` and `Q''`, the inequalities (142) (`BlockSumMajorantTower`) and the coefficient step (145). -/
theorem norm_towerBlockSumAverageNormalized_le_of_step (hL : 2 ≤ L)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {C α₀ η : ℝ} (hC : 0 ≤ C)
    (hα₀ : 0 ≤ α₀) (hη : 0 ≤ η) (hK : (L : ℝ) ^ K * η ≤ 1)
    (hsmall : 16 * Fintype.card ι * C * α₀ ≤ (L : ℝ) ^ 4)
    (hstep : ∀ i < K, ∀ (B : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → selfAdjoint A)
      (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
      ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
          (levelFieldN A L N K U (i + 1)) B c : A)‖ ≤
        (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N i) (fun l ↦ ‖B l‖) c +
          2 * C * α₀ * ((L : ℝ) ^ (K - (i + 1)) * η) ^ 2 * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            blockPairSum (torusBlockIndex L (towerSize L N i)) (fun l ↦ ‖B l‖) c))
    {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
          Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
            (towerCorner L N K i c.site) +
        2 * C * α₀ * ((L : ℝ) ^ (K - i) * η) ^ 2 * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
          blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hYn : ∀ l, 0 ≤ ‖Y l‖ := fun l ↦ norm_nonneg _
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [towerLineMajorant_self (fun l ↦ ‖Y l‖) c, towerBlockSumAverageNormalized_eq_smul,
      towerBlockSumAverage_self, Nat.sub_self, pow_zero, inv_one, one_smul, LinearMap.id_apply]
    refine le_add_of_nonneg_right (mul_nonneg (by positivity) (mul_nonneg (by positivity)
      (blockPairSum_nonneg _ hYn c)))
  | of_succ i hi ih =>
    set d := Fintype.card ι
    set B := towerBlockSumAverageNormalized contourFamily U (i + 1) Y with hBdef
    set t : ℝ := ((L : ℝ) ^ (K - (i + 1)) * η) ^ 2 with ht
    have hK1 : K - i = K - (i + 1) + 1 := by omega
    -- one step of the composite
    set Z := towerBlockSumAverage contourFamily U (i + 1) Y with hZ
    have hBZ : stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
        (levelFieldN A L N K U (i + 1)) B = ((L : ℝ) ^ (K - (i + 1)))⁻¹ •
          stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
            (levelFieldN A L N K U (i + 1)) Z := by
      rw [hBdef, towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply]
      exact map_smul _ _ _
    have hQ : (towerBlockSumAverageNormalized contourFamily U i Y c : A) =
        (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
          (levelFieldN A L N K U (i + 1)) B c : A) := by
      rw [hBZ, towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply,
        towerBlockSumAverage_apply_of_lt _ _ hi, Pi.smul_apply, Pi.smul_apply,
        selfAdjoint.val_smul, selfAdjoint.val_smul, smul_smul, hK1, pow_succ, mul_inv, mul_comm]
    -- the induction hypothesis, link by link
    have hB : ∀ l, ‖B l‖ ≤ ((L : ℝ) ^ ((d + 1) * (K - (i + 1))))⁻¹ *
        Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) l.dir
          (towerCorner L N K (i + 1) l.site) +
        2 * C * α₀ * t * (((L : ℝ) ^ (d * (K - (i + 1))))⁻¹ *
          blockPairSum (towerIndex L N K (i + 1)) (fun l ↦ ‖Y l‖) l) := fun l ↦ ih l
    set Fl : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → ℝ := fun l ↦
      ((L : ℝ) ^ ((d + 1) * (K - (i + 1))))⁻¹ *
        Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) l.dir
          (towerCorner L N K (i + 1) l.site) with hFl
    set Pl : LatticeLink (ι → ZMod (L * towerSize L N i)) ι → ℝ := fun l ↦
      ((L : ℝ) ^ (d * (K - (i + 1))))⁻¹ *
        blockPairSum (towerIndex L N K (i + 1)) (fun l ↦ ‖Y l‖) l with hPl
    have hFP : (fun l ↦ ‖B l‖) ≤ Fl + (2 * C * α₀ * t) • Pl := fun l ↦ hB l
    -- the monotone majorants of one step
    have hT : Abelian.torusLineAverage L (towerSize L N i) (fun l ↦ ‖B l‖) c ≤
        Abelian.torusLineAverage L (towerSize L N i) Fl c +
          2 * C * α₀ * t * Abelian.torusLineAverage L (towerSize L N i) Pl c := by
      refine (Abelian.torusLineAverage_mono hFP c).trans (le_of_eq ?_)
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hD : blockPairSum (torusBlockIndex L (towerSize L N i)) (fun l ↦ ‖B l‖) c ≤
        blockPairSum (torusBlockIndex L (towerSize L N i)) Fl c +
          2 * C * α₀ * t * blockPairSum (torusBlockIndex L (towerSize L N i)) Pl c := by
      have e : blockPairSum (torusBlockIndex L (towerSize L N i)) Fl c +
          2 * C * α₀ * t * blockPairSum (torusBlockIndex L (towerSize L N i)) Pl c =
          blockPairSum (torusBlockIndex L (towerSize L N i)) (fun l ↦ Fl l + 2 * C * α₀ * t * Pl l)
            c := by
        rw [blockPairSum_apply, blockPairSum_apply, blockPairSum_apply, mul_sum,
          ← sum_add_distrib]
      rw [e]
      exact blockPairSum_mono _ (fun l ↦ hB l) c
    -- Bałaban's inequalities (142) and the flat composition
    have hd := torusLineAverage_towerLineMajorant hi (fun l ↦ ‖Y l‖) c
    have hb := torusLineAverage_towerPairMajorant_le hi hYn c
    have hc := blockPairSum_towerLineMajorant_le hi hYn c
    have ha := blockPairSum_towerPairMajorant_le hi hYn c
    set F := ((L : ℝ) ^ ((d + 1) * (K - i)))⁻¹ *
      Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir (towerCorner L N K i c.site)
    set P := ((L : ℝ) ^ (d * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c
    have hP0 : 0 ≤ P := mul_nonneg (by positivity) (blockPairSum_nonneg _ hYn c)
    -- the coefficient step (145)
    have ht0 : 0 ≤ t := by positivity
    have hLt : (L : ℝ) ^ 2 * t ≤ 1 := by
      have h1 : (L : ℝ) ^ 2 * t = ((L : ℝ) ^ (K - i) * η) ^ 2 := by
        rw [ht, hK1, pow_succ]
        ring
      have h2 : (L : ℝ) ^ (K - i) * η ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) hη) hK
      rw [h1]
      nlinarith [mul_nonneg (pow_nonneg hL0.le (K - i)) hη]
    have hcoef := Matrix.two_mul_add_add_mul_mul_le_of_sixteen_mul_le hLR hC hα₀
      (Nat.cast_nonneg d) ht0 hLt hsmall
    have hsq : ((L : ℝ) ^ (K - i) * η) ^ 2 = (L : ℝ) ^ 2 * t := by
      rw [ht, hK1, pow_succ]
      ring
    rw [hQ, hsq]
    refine (hstep i hi B c).trans ?_
    have hA : 0 ≤ 2 * C * α₀ * t := by positivity
    have hLd : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
    have e1 := mul_le_mul_of_nonneg_left hT (inv_nonneg.2 hL0.le)
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hLd) hA
    nlinarith [mul_le_mul_of_nonneg_left hb hA, mul_le_mul_of_nonneg_left hc hA,
      mul_le_mul_of_nonneg_left ha (mul_nonneg hA hA), mul_le_mul_of_nonneg_right hcoef hP0]

/-! ### Bałaban's bounds (143), (146), (147) -/

/-- **Bałaban's bound (143)** (T. Bałaban, CMP 98 (1985), 17, (143), under (52)): on the tower of
tori, `L ≥ 2`, `2 ((2 d + 3) L + 1) ≤ L N`, if the plaquettes of the fine field `U` are within
`α₀ η²` of `1`, `η = L^{-K}`, with `2 α₀ < stepCompareRadius`, `432 κ² α₀ ≤ 1/3`
(`κ = π (d + 1) (2 d + 3)`, Proposition 2) and `16 d C₁' α₀ ≤ L⁴` (his `16 d C₁' L⁻⁴ α₀ ≤ 1`),
`C₁' = stepMajorantConst`, then for every level `i ≤ K` (`j = K - i` blockings), field `Y` and
link `c`, `|Q_j(U) Y (c)| ≤ Q_j |Y| (c) + 2 C₁' α₀ (L^j η)² Q_j'' |Y| (c)`. All constants depend
on `d`, `L` and `A` only. -/
theorem norm_towerBlockSumAverageNormalized_le (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hρ : 2 * α₀ < stepCompareRadius ι A L)
    (hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hsmall : 16 * Fintype.card ι * stepMajorantConst ι A L * α₀ ≤ (L : ℝ) ^ 4)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
          Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
            (towerCorner L N K i c.site) +
        2 * stepMajorantConst ι A L * α₀ * ((L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹) ^ 2 *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
            blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine norm_towerBlockSumAverageNormalized_le_of_step hL (stepMajorantConst_nonneg L) hα₀
    (by positivity) (by rw [mul_inv_cancel₀ (by positivity)]) hsmall
    (fun i' hi' B c' ↦ ?_) hi Y c
  have hlev := norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ hU
    (Nat.succ_le_of_lt hi')
  have ht1 : ((L : ℝ) ^ (K - (i' + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by exact_mod_cast NeZero.one_le) (by omega)
  have hδ0 : 0 ≤ 2 * α₀ * ((L : ℝ) ^ (K - (i' + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 := by positivity
  have hδρ : 2 * α₀ * ((L : ℝ) ^ (K - (i' + 1)) * ((L : ℝ) ^ K)⁻¹) ^ 2 <
      stepCompareRadius ι A L :=
    lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) ht1) hρ
  have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N i' :=
    le_trans (by nlinarith) (hN.trans (Nat.mul_le_mul_left L (le_towerSize i')))
  refine (norm_inv_smul_stepBlockSumAverage_le (M := towerSize L N i')
    (V := levelFieldN A L N K U (i' + 1)) hRM hδ0 hδρ hlev B c').trans (le_of_eq ?_)
  ring

/-- **Bałaban's bound (146)**: at the coarsest level (`j = K`, `L^K η = 1`), under the hypotheses of
`norm_towerBlockSumAverageNormalized_le`, `|Q_K(U) Y (c)| ≤ (1 + 2 C₁' α₀) Q_K'' |Y| (c)`, since
`Q_K ≤ Q_K''` (`towerLineMajorant_le_towerPairMajorant`). -/
theorem norm_towerBlockSumAverageNormalized_zero_le (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hρ : 2 * α₀ < stepCompareRadius ι A L)
    (hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hsmall : 16 * Fintype.card ι * stepMajorantConst ι A L * α₀ ≤ (L : ℝ) ^ 4)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    (Y : FineField ι A L N K) (c : LatticeLink (ι → ZMod (towerSize L N 0)) ι) :
    ‖(towerBlockSumAverageNormalized contourFamily U 0 Y c : A)‖ ≤
      (1 + 2 * stepMajorantConst ι A L * α₀) * (((L : ℝ) ^ (Fintype.card ι * K))⁻¹ *
        blockPairSum (towerIndex L N K 0) (fun l ↦ ‖Y l‖) c) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have h := norm_towerBlockSumAverageNormalized_le hL hN hα₀ hρ hκ hsmall hU (Nat.zero_le K) Y c
  have hle := towerLineMajorant_le_towerPairMajorant (Nat.zero_le K) (fun l ↦ norm_nonneg (Y l)) c
  rw [Nat.sub_zero] at h hle
  rw [mul_inv_cancel₀ (by positivity), one_pow, mul_one] at h
  linarith

/-- **Bałaban's bound (147)** on the kernel of `Q_K(U)`: with his normalisation of functional
derivatives by `η^{-d} = L^{d K}`, every entry satisfies `|Q_K(U; c, b)| ≤ 1 + 2 C₁' α₀`, i.e.
`L^{d K} |Q_K(U) (δ_b y) (c)| ≤ (1 + 2 C₁' α₀) |y|` for the field `δ_b y` carried by one fine
link `b`. -/
theorem norm_towerBlockSumAverageNormalized_single_le (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hρ : 2 * α₀ < stepCompareRadius ι A L)
    (hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hsmall : 16 * Fintype.card ι * stepMajorantConst ι A L * α₀ ≤ (L : ℝ) ^ 4)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (y : selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N 0)) ι) :
    (L : ℝ) ^ (Fintype.card ι * K) *
        ‖(towerBlockSumAverageNormalized contourFamily U 0 (Pi.single b y) c : A)‖ ≤
      (1 + 2 * stepMajorantConst ι A L * α₀) * ‖y‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hC := stepMajorantConst_nonneg (ι := ι) (A := A) L
  have h := norm_towerBlockSumAverageNormalized_zero_le hL hN hα₀ hρ hκ hsmall hU
    (Pi.single b y) c
  have hS : blockPairSum (towerIndex L N K 0)
      (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c ≤ ‖y‖ := by
    rw [blockPairSum_apply]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun l _ _ ↦ norm_nonneg _).trans (le_of_eq ?_)
    rw [sum_eq_single b (fun l _ hl ↦ by rw [Pi.single_eq_of_ne hl, norm_zero])
      (fun h ↦ absurd (mem_univ b) h), Pi.single_eq_same]
  have hpos : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * K) := by positivity
  calc (L : ℝ) ^ (Fintype.card ι * K) *
        ‖(towerBlockSumAverageNormalized contourFamily U 0 (Pi.single b y) c : A)‖
      ≤ (L : ℝ) ^ (Fintype.card ι * K) * ((1 + 2 * stepMajorantConst ι A L * α₀) *
          (((L : ℝ) ^ (Fintype.card ι * K))⁻¹ * blockPairSum (towerIndex L N K 0)
            (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c)) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = (1 + 2 * stepMajorantConst ι A L * α₀) * blockPairSum (towerIndex L N K 0)
          (fun l ↦ ‖(Pi.single b y : FineField ι A L N K) l‖) c := by
        field_simp
    _ ≤ (1 + 2 * stepMajorantConst ι A L * α₀) * ‖y‖ :=
        mul_le_mul_of_nonneg_left hS (by positivity)

end Tower

/-! ### Volume-uniform constants -/

section Uniform

variable {L : ℕ} [NeZero L]

/-- **(143) with volume-uniform constants** (the witness of the hypotheses of
`norm_towerBlockSumAverageNormalized_le`): there are `C₁' ≥ 0` and `ρ > 0`, depending on `d`, `L`
and `A` only, such that on every tower of tori `(ℤ/L^K N)^ι` with `2 ((2 d + 3) L + 1) ≤ L N`,
every fine field `U` whose plaquettes are within `α₀ η²` of `1` (`η = L^{-K}`, (52)) with
`0 ≤ α₀ ≤ ρ` satisfies (143) at every level, `ρ = min (ρ_step / 4, 1 / (1296 κ²),
L⁴ / (16 d C₁' + 1))`. -/
theorem exists_norm_towerBlockSumAverageNormalized_le (hL : 2 ≤ L) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i ≤ K, ∀ (Y : FineField ι A L N K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι),
        ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
          ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
              Multiscale.blockLineSum L (K - i) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
                (towerCorner L N K i c.site) +
            2 * C * α₀ * ((L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹) ^ 2 *
              (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
                blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  set C := stepMajorantConst ι A L with hCdef
  set κ : ℝ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκdef
  have hC : 0 ≤ C := stepMajorantConst_nonneg L
  have hκ0 : 0 < κ := by positivity
  have hρs := stepCompareRadius_pos (ι := ι) (A := A) L
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine ⟨C, min (stepCompareRadius ι A L / 4) (min (1 / (1296 * κ ^ 2))
    ((L : ℝ) ^ 4 / (16 * Fintype.card ι * C + 1))), hC, lt_min (by positivity)
      (lt_min (by positivity) (by positivity)),
    fun N K _ hN U α₀ hα₀ hρ hU i hi Y c ↦ ?_⟩
  have h1 : α₀ ≤ stepCompareRadius ι A L / 4 := hρ.trans (min_le_left _ _)
  have h2 : α₀ ≤ 1 / (1296 * κ ^ 2) := (hρ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h3 : α₀ ≤ (L : ℝ) ^ 4 / (16 * Fintype.card ι * C + 1) :=
    (hρ.trans (min_le_right _ _)).trans (min_le_right _ _)
  refine norm_towerBlockSumAverageNormalized_le hL hN hα₀ (by linarith) ?_ ?_ hU hi Y c
  · have : 432 * κ ^ 2 * α₀ ≤ 432 * κ ^ 2 * (1 / (1296 * κ ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  · have hpos : (0 : ℝ) < 16 * Fintype.card ι * C + 1 := by positivity
    rw [le_div_iff₀ hpos] at h3
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 16) hd) hC]

/-- **The block-sum averages in `L²`, volume-uniformly** ((143) with the support majorant in `L²`,
`sum_sq_towerPairMajorant_le`; rs21 (3.6)–(3.7) for the actual `Q`): with the constants `C₁'` and
`ρ` of `exists_norm_towerBlockSumAverageNormalized_le`, for every set `R` of links of level `i`
and every set `S` of fine links containing the two blocks of each link of `R`,
`∑_{c ∈ R} ‖P_i(U) Y (c)‖² ≤ (1 + 2 C₁' α₀)² 4 d² L^{-d (K - i)} ∑_{b ∈ S} ‖Y b‖²`,
`P_i = towerBlockSumAverageNormalized contourFamily U i`. Pointwise `Q_j ≤ Q_j''`
(`towerLineMajorant_le_towerPairMajorant`), and `Q_j''` reads only the two blocks. -/
theorem exists_sum_norm_sq_towerBlockSumAverageNormalized_le (hL : 2 ≤ L) :
    ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i ≤ K, ∀ (Y : FineField ι A L N K) (R : Finset (LatticeLink (ι → ZMod (towerSize L N i)) ι))
        (S : Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι)),
        (∀ c ∈ R, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
          towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) → b ∈ S) →
        ∑ c ∈ R, ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ^ 2 ≤
          (1 + 2 * C * α₀) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2 *
            ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * ∑ b ∈ S, ‖Y b‖ ^ 2) := by
  classical
  obtain ⟨C, ρ, hC, hρ, H⟩ := exists_norm_towerBlockSumAverageNormalized_le (ι := ι) (A := A) hL
  refine ⟨C, ρ, hC, hρ, fun N K _ hN U α₀ hα₀ hαρ hU i hi Y R S hRS ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  set f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ := fun b ↦ if b ∈ S then ‖Y b‖ else 0
    with hf
  have hf0 (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) : 0 ≤ f b := by
    simp only [hf]
    split_ifs <;> simp
  have hCα : 0 ≤ 2 * C * α₀ := by positivity
  have ht : ((L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹) ^ 2 ≤ 1 := by
    refine pow_le_one₀ (by positivity) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by exact_mod_cast NeZero.pos L) (Nat.sub_le K i)
  have hpt (c) (hc : c ∈ R) : ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ≤
      (1 + 2 * C * α₀) * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        blockPairSum (towerIndex L N K i) f c) := by
    have hBP : blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c =
        blockPairSum (towerIndex L N K i) f c := by
      rw [blockPairSum_apply, blockPairSum_apply]
      refine sum_congr rfl fun b hb ↦ ?_
      rw [mem_filter] at hb
      simp only [hf, ite_eq_left (hRS c hc b hb.2.1 hb.2.2)]
    have hline := towerLineMajorant_le_towerPairMajorant hi (f := fun l ↦ ‖Y l‖)
      (fun _ ↦ norm_nonneg _) c
    have hQ0 : 0 ≤ ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c :=
      mul_nonneg (by positivity) (blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) c)
    refine (H N K hN U hα₀ hαρ hU i hi Y c).trans ?_
    rw [← hBP]
    have h2 := mul_le_mul_of_nonneg_left ht hCα
    nlinarith
  calc ∑ c ∈ R, ‖(towerBlockSumAverageNormalized contourFamily U i Y c : A)‖ ^ 2
      ≤ ∑ c ∈ R, ((1 + 2 * C * α₀) * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
          blockPairSum (towerIndex L N K i) f c)) ^ 2 :=
        sum_le_sum fun c hc ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt c hc) 2
    _ ≤ ∑ c, ((1 + 2 * C * α₀) * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
          blockPairSum (towerIndex L N K i) f c)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ R) fun _ _ _ ↦ sq_nonneg _
    _ = (1 + 2 * C * α₀) ^ 2 * ∑ c, (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
          blockPairSum (towerIndex L N K i) f c) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ mul_pow _ _ _
    _ ≤ (1 + 2 * C * α₀) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2 *
          ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * ∑ b, f b ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_sq_towerPairMajorant_le hi f) (sq_nonneg _)
    _ = _ := by
        have e (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
            f b ^ 2 = if b ∈ S then ‖Y b‖ ^ 2 else 0 := by
          simp only [hf]
          split_ifs <;> simp
        simp only [e, sum_ite_mem, univ_inter]

end Uniform

end LatticeGauge
