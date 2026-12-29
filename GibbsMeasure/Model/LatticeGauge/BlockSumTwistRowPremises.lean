/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTowerTwistLocal
public import GibbsMeasure.Model.LatticeGauge.BlockSumLevelLogTwist
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowFrame

/-!
# The bounds (143) of the LOCAL (3.81) reduction from Bałaban's row bounds

Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of T. Bałaban, CMP 109 (1987), with the contour family (a READING of `Q_j(U)` of CMP 98
(1985), 17, over (42)), on HERMITIAN fields (no complex form). THE LAYER HYPOTHESIS ON THE CORNERS:
the row bound (146) of CMP 98 (extract D.md:311; on the carrier
`Multiscale.norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer_frame`) gives the
bounds (143) in majorant form that the reduction asks (CMP 99b extract B.md:335, "The inequality
(143) [5] implies") only at a link whose CORNER lies in a layer of at least as many scales as the
blockings of the tower it is applied to (`n - j(z₀) ≤ i` for the outer tower at `Ū₀ⁿ` and the link
`c`, `K - j(z₀) ≤ n + 1` for the inner tower at `U₁` and the links of level `n + 1` of the cone of
`c`), and under the plaquette bound `ε₀ ℓ(z₀)⁻²` of the field it is applied to on a ball around
that corner. These hypotheses are asked at `c` and on its cone only (the LOCAL form), for any
nested layers; the whole torus need not be one layer. With them `K₀ = 1 + E`. NOT GIVEN by the row
bound: the plaquette bound at the AVERAGED backgrounds `Ū₀ⁿ` (CMP 98 (53) with Proposition 1 along
the tower, extract B.md:101), which stays a premise; complex fields.

* `norm_towerBlockSumAverageNormalized_le_one_add_of_layer`: (143) in majorant form at one link of
  a tower of any depth, `K₀ = 1 + E`, under the layer hypothesis on its corner;
* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers`: REDUCTION, CMP 99b
  (3.81) at `exp (i Y') exp (i Z₀)` on the curl-aware ball with LOCAL premises, (b), (c) discharged
  from the row bound, the remaining premises the layer hypotheses and plaquette bounds on the
  corners of `c` and of its cone.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section Row

variable {L : ℕ} [NeZero L]

/-- Said first: about the carrier's normalised block-sum averages over the block average (0.4) (a
READING of `Q_j(V)` of CMP 98 over (42)), on Hermitian fields; WEAKER than (143) (CMP 98 extract
D.md:287) as the row bound it comes from: the constant `E ≥ 2 C ε₀` with `C = stepMajorantConst`
of the colour algebra (the print's `2 C₁' α₀`), the volume hypothesis on `N`; THE LAYER HYPOTHESIS
ON THE CORNER `z₀` of `c`: `n - j(z₀) ≤ i` for nested layers `Ω` of the torus of level `n`, and
the plaquettes of `V` within `ε₀ ℓ(z₀)⁻²` of `1` on the ball of radius
`(d + 1 + (5 d + 5) L + 2) ℓ(z₀)` around `z₀` (in the place of CMP 98 (52)).

**Bałaban's (143) in majorant form at one link, `K₀ = 1 + E`** (CMP 98 (146), extract D.md:311):
for `i ≤ n` and every `Z`, `|Q_{n-i}(V) Z (c)| ≤ (1 + E) Q''_{n-i} |Z| (c)`; the coefficient
`1 + E (L^{n-i} / ℓ(z₀))²` of the row bound is at most `1 + E` because `ℓ(z₀) ≥ L^{n-i}`. -/
theorem norm_towerBlockSumAverageNormalized_le_one_add_of_layer (hL : 2 ≤ L) {N n : ℕ}
    [NeZero N] (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {k : ℕ} (hkn : k ≤ n)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N n)))
    (V : LatticeLink (ι → ZMod (towerSize L N n)) ι → unitary A) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hC : 432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3)
    (hρ : 2 * ε₀ < stepCompareRadius ι A L) {E : ℝ}
    (hE : 2 * stepMajorantConst ι A L * ε₀ ≤ E) (hdE : 8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4)
    {i : ℕ} (hin : i ≤ n) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : n - Multiscale.layer k Ω (towerCorner L N n i c.site) ≤ i)
    (hV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι,
      torusDist p.site (towerCorner L N n i c.site) ≤
        (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
          Multiscale.layerScale L k Ω (towerCorner L N n i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤
        ε₀ / Multiscale.layerScale L k Ω (towerCorner L N n i c.site) ^ 2)
    (Z : LatticeLink (ι → ZMod (towerSize L N n)) ι → selfAdjoint A) :
    ‖(towerBlockSumAverageNormalized contourFamily V i Z c : A)‖ ≤
      (1 + E) * (((L : ℝ) ^ (Fintype.card ι * (n - i)))⁻¹ *
        blockPairSum (towerIndex L N n i) (fun l ↦ ‖Z l‖) c) := by
  have h := (Multiscale.norm_towerBlockSumAverageNormalized_le_pair_and_single_le_of_layer_frame
    hL hN hkn Ω V hε₀ hC hρ (s := Fintype.card ι + 1) le_rfl hE hdE hin c hji hV).1 Z
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity)
    (blockPairSum_nonneg _ (fun l ↦ norm_nonneg _) c)))
  have hE0 : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (by norm_num)
    (stepMajorantConst_nonneg (ι := ι) (A := A) L)) hε₀) hE
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hℓ : (L : ℝ) ^ (n - i) ≤ Multiscale.layerScale L k Ω (towerCorner L N n i c.site) := by
    unfold Multiscale.layerScale
    exact pow_le_pow_right₀ hL1 (by omega)
  have hpos : (0 : ℝ) < (L : ℝ) ^ (n - i) := pow_pos (by linarith) _
  have hq : ((L : ℝ) ^ (n - i) / Multiscale.layerScale L k Ω (towerCorner L N n i c.site)) ^ 2 ≤
      1 := by
    have h1 : (L : ℝ) ^ (n - i) / Multiscale.layerScale L k Ω (towerCorner L N n i c.site) ≤ 1 :=
      (div_le_one (hpos.trans_le hℓ)).2 hℓ
    have h0 : 0 ≤ (L : ℝ) ^ (n - i) / Multiscale.layerScale L k Ω (towerCorner L N n i c.site) :=
      div_nonneg hpos.le (hpos.trans_le hℓ).le
    exact pow_le_one₀ h0 h1
  have := mul_le_mul_of_nonneg_left hq hE0
  linarith

variable (L) in
/-- Said first: the objects are the carrier's normalised block-sum averages over the block average
(0.4) of CMP 109 (a READING of the print's `Q_j(U)`), on HERMITIAN fields. THE LAYER HYPOTHESIS ON
THE CORNERS, said first: the corner of `c` lies, for every `i ≤ n < K`, in a layer of nested
domains of the torus of level `n` of at least `n - i` scales, and the corner of every link `l` of
level `n + 1` of the cone of `c` in a layer of nested domains of the finest torus of at least
`K - n - 1` scales; the averaged backgrounds `Ū₀ⁿ` and the twisted field `exp (i Y') exp (i Z₀)`
have plaquettes within `ε₀ ℓ(z₀)⁻²` of `1` on the balls of those corners. WEAKER than CMP 99b
(3.81) (extract B.md:339, PDF p. 406) also in: BOTH inequalities of (3.37) for `Y'` (extract
A.md:303, PDF p. 396; the second in the form of the plain lattice curl; the print's bound on `B_n`
asks the first only, B.md:317), the background `Z₀` in the curl-aware ball of the whole torus (the
print's (3.35), A.md:289, PDF p. 396, per cube), the constant of the colour algebra and of `E`.

REDUCTION. Its premises, named first: the plaquette bounds of the averaged backgrounds `Ū₀ⁿ` on the
balls of the corner of `c` (CMP 98 (53) with Proposition 1 along the tower, extract B.md:101, at the
averaged backgrounds), and of `exp (i Y') exp (i Z₀)` on the balls of the corners of the cone of
`c` (CMP 98 (52) at the twisted field). DISCHARGED: (b) at `c` and (c) on the cone of `c` from the
row bound (146) (CMP 98 extract D.md:311) with `K₀ = 1 + E`; the loops, the ratio and the bound on
`B_n` (B.md:317) from the curl-aware ball.

**CMP 99b (3.81) at `exp (i Y') exp (i Z₀)` with local premises**: for `L ≥ 2` there are `r > 0`,
`C ≥ 0` and `C_B ≥ 0`, chosen before the volume, the depth, the spacing, the fields, `s`, `i`,
`ε₀`, `E`, `c`, the layers and `Y`, such that `‖P_i(exp (i Y') U) Y (c) - P_i(U) Y (c)‖` is at most
`(2 d)² (1 + E)² C L^{d-1} α Q_{K-i}''‖Y‖(c)`, `α = C_B s η L^{K-i}`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_layers (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ CB ≥ 0, ∀ (N : ℕ) [NeZero N],
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ Y' : FineField ι A L N K) (s : ℝ), 0 < s → s ≤ r →
      (∀ l, ‖(Z₀ l : A)‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Z₀ l : A)) p‖ ≤ η ^ 2 * r) →
      (∀ l, ‖(Y' l : A)‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * s) →
      ∀ {i : ℕ}, i ≤ K → ∀ {ε₀ E : ℝ}, 0 ≤ ε₀ →
      432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
      2 * ε₀ < stepCompareRadius ι A L → 2 * stepMajorantConst ι A L * ε₀ ≤ E →
      8 * Fintype.card ι * E ≤ (L : ℝ) ^ 4 →
      ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (k : ℕ → ℕ)
        (Ω : (n : ℕ) → ℕ → Finset (ι → ZMod (towerSize L N n))) (kf : ℕ)
        (Ωf : ℕ → Finset (ι → ZMod (towerSize L N K))),
      (∀ n ∈ Finset.Ico i K, k n ≤ n ∧
        n - Multiscale.layer (k n) (Ω n) (towerCorner L N n i c.site) ≤ i ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N n)) ι,
          torusDist p.site (towerCorner L N n i c.site) ≤
            (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
              Multiscale.layerScale L (k n) (Ω n) (towerCorner L N n i c.site) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) n) p : unitary A) :
              A) - 1‖ ≤
            ε₀ / Multiscale.layerScale L (k n) (Ω n) (towerCorner L N n i c.site) ^ 2) →
      kf ≤ K →
      (∀ n ∈ Finset.Ico i K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N n)) ι,
        towerIndex L N n i c'.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        towerIndex L N n i (c'.site + Pi.single c'.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
        torusBlockIndex L (towerSize L N n) l.site ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N n) (l.site + Pi.single l.dir 1) ∈
          ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
        K - Multiscale.layer kf Ωf (towerCorner L N K (n + 1) l.site) ≤ n + 1 ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          torusDist p.site (towerCorner L N K (n + 1) l.site) ≤
            (((Fintype.card ι + 1 : ℕ) : ℝ) + (5 * Fintype.card ι + 5) * L + 2) *
              Multiscale.layerScale L kf Ωf (towerCorner L N K (n + 1) l.site) →
          ‖((plaquetteHolonomy (Pi.single · 1)
            (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') p : unitary A) : A) - 1‖ ≤
            ε₀ / Multiscale.layerScale L kf Ωf (towerCorner L N K (n + 1) l.site) ^ 2) →
      ∀ Y : FineField ι A L N K,
        ‖(towerBlockSumAverageNormalized contourFamily
            (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') i Y c : A) -
            towerBlockSumAverageNormalized contourFamily
              (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) i Y c‖ ≤
          (2 * Fintype.card ι) ^ 2 * (1 + E) ^ 2 * C *
            ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * (CB * s * (η * (L : ℝ) ^ (K - i))) *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c) := by
  obtain ⟨rt, Ct, hrt, hCt, T⟩ :=
    exists_norm_towerBlockSumAverageNormalized_sub_le_of_loops_local (ι := ι) (A := A) L hL
  obtain ⟨rb, hrb, CB, hCB, HB⟩ := exists_levelCoord_eq_relativeLevelLogC_and_norm_le
    (ι := ι) (A := A) L hL
  obtain ⟨τ, hτ, hτρ⟩ := exists_pos_lt_of_continuous
    (f := fun τ : ℝ ↦ Real.exp ((2 * Fintype.card ι * L + 2 * L) * τ) - 1) (by fun_prop)
    (by simp) hrt
  obtain ⟨ra, hra, Ha⟩ := exists_levelFieldN_twistField_eq_unitaryField_levelLogC (ι := ι)
    (A := A) L hL hτ
  have hrt' : 0 < rt / (CB + 1) := div_pos hrt (by positivity)
  refine ⟨min (min rb ra) (rt / (CB + 1)), lt_min (lt_min hrb hra) hrt', Ct, hCt, CB, hCB,
    fun N _ hN hN' K η hη hσ Z₀ Y' s hs hsr hZl hZc hYl hYc i hiK ε₀ E hε₀ hC' hρ hE hdE c k Ω
      kf Ωf hb hkf hc Y ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hrb' : min (min rb ra) (rt / (CB + 1)) ≤ rb := (min_le_left _ _).trans (min_le_left _ _)
  have hra' : min (min rb ra) (rt / (CB + 1)) ≤ ra := (min_le_left _ _).trans (min_le_right _ _)
  have hrt'' : min (min rb ra) (rt / (CB + 1)) ≤ rt / (CB + 1) := min_le_right _ _
  have hηi : η * (L : ℝ) ^ (K - i) ≤ 1 :=
    calc η * (L : ℝ) ^ (K - i) ≤ η * (L : ℝ) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (Nat.sub_le K i)) hη.le
      _ = (L : ℝ) ^ K * η := mul_comm _ _
      _ ≤ 1 := hσ
  have hCs : CB * s ≤ rt :=
    calc CB * s ≤ CB * (rt / (CB + 1)) := mul_le_mul_of_nonneg_left (hsr.trans hrt'') hCB
      _ ≤ (CB + 1) * (rt / (CB + 1)) := mul_le_mul_of_nonneg_right (by linarith) hrt'.le
      _ = rt := by field_simp
  have hα0 : 0 ≤ CB * s * (η * (L : ℝ) ^ (K - i)) := by positivity
  have hαr : CB * s * (η * (L : ℝ) ^ (K - i)) ≤ rt :=
    calc CB * s * (η * (L : ℝ) ^ (K - i)) ≤ CB * s * 1 :=
          mul_le_mul_of_nonneg_left hηi (mul_nonneg hCB hs.le)
      _ = CB * s := mul_one _
      _ ≤ rt := hCs
  have hHa := Ha N hN K η hη hσ Z₀ Y'
    (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hra' hη.le))
    (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hra' (sq_nonneg η)))
    (fun l ↦ (hYl l).trans (mul_le_mul_of_nonneg_left (hsr.trans hra') hη.le))
    (fun p ↦ (hYc p).trans (mul_le_mul_of_nonneg_left (hsr.trans hra') (sq_nonneg η)))
  have hHB := HB N hN K η hη hσ Z₀ Y' s hs (hsr.trans hrb')
    (fun l ↦ (hZl l).trans (mul_le_mul_of_nonneg_left hrb' hη.le))
    (fun p ↦ (hZc p).trans (mul_le_mul_of_nonneg_left hrb' (sq_nonneg η))) hYl hYc
  have hW : ∀ j, i ≤ j → j ≤ K → Unitary.toUnits ∘
      levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) j =
        expField (levelLogCN A L N K (fun l ↦ (Z₀ l : A)) j) := by
    intro j _ hj
    obtain ⟨-, -, ⟨h₀, e₀⟩, -⟩ := hHa j hj
    rw [e₀, toUnits_comp_unitaryField, levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj)]
  have hbd : ∀ j, i ≤ j → j ≤ K → ∀ l, ‖levelLogCN A L N K (fun l ↦ (Z₀ l : A)) j l‖ ≤ τ := by
    intro j _ hj l
    rw [levelLogCN, dite_eq_left (Nat.lt_succ_of_le hj)]
    refine ((hHa j hj).1 l).trans ?_
    have hσj : (L : ℝ) ^ (K - j) * η ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) hη.le).trans hσ
    have := mul_le_mul_of_nonneg_right hσj hτ.le
    linarith
  have hp : (L : ℝ) ^ (K - i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hmove : ∀ n ∈ Finset.Ico i K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (n + 1))) ι,
      ‖((levelFieldN A L N K (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') (n + 1) l :
          unitary A) : A) - levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) (n + 1) l‖ ≤
        CB * s * (η * (L : ℝ) ^ (K - i)) * (L : ℝ) ^ (K - (n + 1)) * ((L : ℝ) ^ (K - i))⁻¹ := by
    intro n hn l
    have hB := hHB (n + 1) (Finset.mem_Ico.1 hn).2 l
    refine ((levelFieldN_twistField_apply_eq_and_norm_sub_le _ (n + 1) Y' l hB.2.2).2.trans
      hB.2.1).trans (le_of_eq ?_)
    rw [eq_mul_inv_iff_mul_eq₀ hp]
    ring
  exact T N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l))
    (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') hiK Y
    (show (0 : ℝ) ≤ 1 + E by
      linarith [le_trans (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
        (stepMajorantConst_nonneg (ι := ι) (A := A) L)) hε₀) hE]) hα0 hαr c
    (fun n hn c' _ _ t ht ↦ (norm_loop_sub_one_lt_of_toUnits_levelFieldN_eq
      (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) (levelLogCN A L N K (fun l ↦ (Z₀ l : A))) hτ.le
        hW hbd hτρ n (Finset.mem_Ico.1 hn).1 (Finset.mem_Ico.1 hn).2 c' t ht).le)
    (fun n hn _ _ _ l _ _ ↦ hmove n hn l)
    (fun n hn Z ↦ norm_towerBlockSumAverageNormalized_le_one_add_of_layer hL hN' (hb n hn).1
      (Ω n) (levelFieldN A L N K (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) n) hε₀ hC' hρ hE hdE
      (Finset.mem_Ico.1 hn).1 c (hb n hn).2.1 (hb n hn).2.2 Z)
    (fun n hn c' h₁ h₂ l h₃ h₄ ↦ norm_towerBlockSumAverageNormalized_le_one_add_of_layer hL hN'
      hkf Ωf (twistField (fun l ↦ selfAdjoint.expUnitary (Z₀ l)) Y') hε₀ hC' hρ hE hdE
      (Finset.mem_Ico.1 hn).2 l (hc n hn c' h₁ h₂ l h₃ h₄).1 (hc n hn c' h₁ h₂ l h₃ h₄).2 Y)

end Row

end LatticeGauge
