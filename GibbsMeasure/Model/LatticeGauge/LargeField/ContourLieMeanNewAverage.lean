/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialNewAverageDetermination
public import GibbsMeasure.Model.LatticeGauge.LargeField.ContourLieMeanLogBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataTransfer
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataUnitary

/-!
# CMP 99a (1.71) at the averaged contour variable of the new averages, (1.69) given

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), PDF p. 88, "Using (130) and (1.69) we obtain" (1.71), read at the
averaged contour variable of CMP 109 (0.11), PDF p. 253 (the mean in `sl(n, ℂ)` of the transports
along the contours of an offset), on the new averages of CMP 98 (89)–(91), PDF p. 31, over the
same contours, whose link bound is CMP 98 (130)–(131), PDF p. 38.

* `exists_norm_localLog_specialUnitaryContourLieMean_towerNewAverage_le_of_curlBall`: for a
  traceless Hermitian field with links at most `η s` and curls at most `η² s`, `L^K η ≤ 1` and
  `s` small, the new average of every level `m + 1 ≤ K` is an `SU(n)`-valued field `V`, and at
  every block centre `y` and offset `q` the averaged contour variable `T` of `V` is the mean in
  `sl(n, ℂ)`, `exp (log T) = T`, `log T` is the average of the contour logarithms up to
  `C (d L ε)²` and `‖log T‖ ≤ 2 d L ε`, `ε = C₁ L^{K-m-1} η s`: the premise of
  `exists_norm_localLog_specialUnitaryContourLieMean_le` discharged.

The field is `SU(n)`-valued because the new average is the root average transformed by the
normaliser (`towerNewAverage_eq_gaugeTransform`), the root averages of an `SU(n)` field are in
`SU(n)` (`toUnitaryLevelField_finestAverage_eq_levelFieldN`) and so are the normalisers
(`towerNewNormalizer_mem_range_toUnitary`).

**Weaker than the print, said first.** The field condition on ALL fine links and plaquettes (the
print's (1.69): on `Ω_j`); the contours of the contour family of CMP 109 (0.4) and its root
average, not CMP 98 (42) at one axial word per offset; the linear term is the average of the
contour logarithms, not the averaged path sums `Q_n`; existential constants (`C₁`, `C`) in place of
the print's `2B₁(α₀+α₁)` and `4d B₁(α₀+α₁)`.
-/

@[expose] public section

open Complex NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : Type*} [Fintype n] [DecidableEq n]
  [Nonempty n] {L : ℕ} [NeZero L]

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the field condition (links at most `η s`, curls at most `η² s`)
on ALL fine links and plaquettes (the print's (1.69): on `Ω_j`); the contour family of CMP 109
(0.4) and its root average (the print: CMP 98 (42)); the linear term is the average of the contour
logarithms, not `Q_n`; existential constants. **CMP 99a (1.71) at the averaged contour variable
(0.11) of the new averages, with (1.69) given** (CMP 99a PDF p. 88; CMP 109 (0.11), PDF p. 253;
CMP 98 (89)–(91), PDF p. 31, (130)–(131), PDF p. 38): for `L ≥ 2` there are `r > 0`, `C₁ ≥ 0` and
`C ≥ 0`, depending on `n`, `d` and `L` only, such that for every volume with `2 (R + 1) ≤ L N`,
every depth `K` and spacing `η` with `L^K η ≤ 1`, every traceless Hermitian field `Z` with links at
most `η s` and curls at most `η² s`, `0 < s ≤ r`, and every level `m < K`: there is an
`SU(n)`-valued field `V` of level `m + 1` whose matrices are the new averages of level `m + 1` of
`exp (i Z)` over the contour family at the unit background, and at every block centre `y` and
offset `q` the transports of `V` along the contours of `q` lie in the domain of the mean in
`sl(n, ℂ)`, the averaged contour variable `T` has `exp (log T) = T`, `log T` is the average of the
contour logarithms up to `C (d L ε)²`, and `‖log T‖ ≤ 2 d L ε`, `ε = C₁ L^{K-m-1} η s` (the
print's `|log| ≤ |Q_n| + O(|Q_n|²) ≤ 4dB₁(α₀+α₁)L^{n+1−j}` with `ε` the link bound of the level).
BINDERS: `r`, `C₁`, `C` before `N`, `K`, `η`, `Z`, `s`, `m`, `y`, `q`. -/
theorem exists_norm_localLog_specialUnitaryContourLieMean_towerNewAverage_le_of_curlBall
    (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C₁ ≥ 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N],
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → ∀ (K : ℕ) (η : ℝ), 0 < η →
      (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ), fieldStar Z = Z →
      Z ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι) →
      ∀ s : ℝ, 0 < s → s ≤ r → (∀ l, ‖Z l‖ ≤ η * s) →
      (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ η ^ 2 * s) → ∀ m < K,
      ∃ V : LatticeLink (ι → ZMod (L * towerSize L N m)) ι → Matrix.specialUnitaryGroup n ℂ,
        (∀ l, ((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
          (towerNewAverageUnits contourFamily
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
            (expField Z) (m + 1) l : Matrix n n ℂ)) ∧
        ∀ (y : ι → ZMod (L * towerSize L N m)), ∀ q ∈ blockOffsets (ι := ι) L,
          (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField V) y Γ :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
            lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule ∧
          NormedSpace.exp (localLog ℂ (Matrix n n ℂ)
              (specialUnitaryContourLieMean V y q : Matrix n n ℂ)) =
            (specialUnitaryContourLieMean V y q : Matrix n n ℂ) ∧
          ‖localLog ℂ (Matrix n n ℂ) (specialUnitaryContourLieMean V y q : Matrix n n ℂ) -
              (Fintype.card (contourFamily q) : ℂ)⁻¹ • ∑ Γ : contourFamily q,
                localLog ℂ (Matrix n n ℂ) ((pathHolonomy (Pi.single · 1) (toUnitaryField V) y Γ :
                  unitary (Matrix n n ℂ)) : Matrix n n ℂ)‖ ≤
            C * ((Fintype.card ι * L : ℝ) * (C₁ * ((L : ℝ) ^ (K - (m + 1)) * η) * s)) ^ 2 ∧
          ‖localLog ℂ (Matrix n n ℂ) (specialUnitaryContourLieMean V y q : Matrix n n ℂ)‖ ≤
            2 * ((Fintype.card ι * L : ℝ) * (C₁ * ((L : ℝ) ^ (K - (m + 1)) * η) * s)) := by
  obtain ⟨r₁, hr₁, C₁, hC₁, H1⟩ :=
    exists_norm_towerNewAverageUnits_expField_sub_one_le_of_curlBall (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨CB, ρB, hCB, hρB, HB⟩ :=
    exists_norm_localLog_specialUnitaryContourLieMean_le (ι := ι) (n := n) (L := L)
  obtain ⟨rS, hrS, CS, hCS, hS⟩ := exists_norm_levelLogCN_le_level (ι := ι) (Matrix n n ℂ) L hL
  obtain ⟨τ, hτ, Hτ⟩ := exists_toUnits_levelFieldN_eq (ι := ι) (Matrix n n ℂ) L
  obtain ⟨ρa, hρa, -, harg⟩ := exists_ball_localLog_unitary (Matrix n n ℂ)
  have hn0 : (0 : ℝ) < 2 / Fintype.card n := by
    have : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    positivity
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min ρa (2 / Fintype.card n) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; exact lt_min hρa hn0
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = 2 * ((Fintype.card ι : ℝ) + 1) * L + (Fintype.card ι : ℝ) * L := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min (min r₁ rS) (min (τ / (CS + 1)) (min (1 / (CS + 1))
      (min (δ / (D * (C₁ + 2 * CS) + 1)) (ρB / ((Fintype.card ι : ℝ) * L * C₁ + 1))))) :=
    ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min (lt_min hr₁ hrS) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (by positivity))))
  refine ⟨r, hr0, C₁, hC₁, CB, hCB, ?_⟩
  intro N _ hN K η hη hσ Z hZ htr s hs hsr hZl hZc m hm
  -- the smallness of `s`
  have hs₁ : s ≤ r₁ :=
    hsr.trans (by rw [hrdef]; exact (min_le_left _ _).trans (min_le_left _ _))
  have hsS : s ≤ rS :=
    hsr.trans (by rw [hrdef]; exact (min_le_left _ _).trans (min_le_right _ _))
  have hsτ : CS * s ≤ τ := by
    have h : s ≤ τ / (CS + 1) := hsr.trans (by
      rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hs1 : CS * s ≤ 1 := by
    have h : s ≤ 1 / (CS + 1) := hsr.trans (by
      rw [hrdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hP : D * (C₁ + 2 * CS) * s < δ := by
    have h : s ≤ δ / (D * (C₁ + 2 * CS) + 1) := hsr.trans (by
      rw [hrdef]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))))
    rw [le_div_iff₀ (by positivity)] at h
    have h0 : 0 ≤ D * (C₁ + 2 * CS) * s := by positivity
    nlinarith
  have hsB : (Fintype.card ι : ℝ) * L * C₁ * s < ρB := by
    have h : s ≤ ρB / ((Fintype.card ι : ℝ) * L * C₁ + 1) := hsr.trans (by
      rw [hrdef]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))))
    rw [le_div_iff₀ (by positivity)] at h
    have h0 : 0 ≤ (Fintype.card ι : ℝ) * L * C₁ * s := by positivity
    nlinarith
  have hPexp : D * (C₁ + 2 * CS) * s =
      2 * ((Fintype.card ι : ℝ) + 1) * L * (C₁ * s) +
        2 * ((Fintype.card ι : ℝ) + 1) * L * (2 * (CS * s)) +
        (Fintype.card ι : ℝ) * L * (C₁ * s) + (Fintype.card ι : ℝ) * L * (2 * (CS * s)) := by
    rw [hD]; ring
  have hT1 : 0 ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * (C₁ * s) := by positivity
  have hT2 : 0 ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L * (2 * (CS * s)) := by positivity
  have hT3 : 0 ≤ (Fintype.card ι : ℝ) * L * (C₁ * s) := by positivity
  have hT4 : 0 ≤ (Fintype.card ι : ℝ) * L * (2 * (CS * s)) := by positivity
  have hδρ : δ ≤ ρa := by rw [hδ]; exact min_le_left _ _
  have hδn : δ ≤ 2 / Fintype.card n := by rw [hδ]; exact min_le_right _ _
  -- the levels
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hσ0 : (L : ℝ) ^ (K - 0) * η ≤ 1 := by rw [Nat.sub_zero]; exact hσ
  have hσj : ∀ j, (L : ℝ) ^ (K - j) * η ≤ 1 := fun j ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega : K - j ≤ K - 0))
      hη.le).trans hσ0
  have hCSs : 0 ≤ CS * s := by positivity
  have hlev : ∀ j ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ‖levelLogCN (Matrix n n ℂ) L N K Z j l‖ ≤ CS * s := fun j hj l ↦
    (hS N hN K η hη Z s hs hsS hZl hZc j hj (hσj j) l).trans
      (mul_le_of_le_one_left hCSs (hσj j))
  -- the root averages of `exp (i Z)` are `exp (i levelLogCN)` and near `1`
  have hroot : ∀ j ≤ K,
      Unitary.toUnits ∘ levelFieldN (Matrix n n ℂ) L N K (unitaryField Z hZ) j =
        expField (levelLogCN (Matrix n n ℂ) L N K Z j) := fun j hj ↦
    Hτ N K (unitaryField Z hZ) (levelLogCN (Matrix n n ℂ) L N K Z)
      (by rw [levelLogCN_self]; exact toUnits_comp_unitaryField Z hZ) 0
      (fun j' _ hj' ↦ levelLogCN_of_lt Z hj') (fun j' _ hj' l ↦ (hlev j' hj' l).trans hsτ)
      j (Nat.zero_le j) hj
  have hrootlink : ∀ j ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ‖((levelFieldN (Matrix n n ℂ) L N K (unitaryField Z hZ) j l : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ 2 * (CS * s) := by
    intro j hj l
    have e : ((levelFieldN (Matrix n n ℂ) L N K (unitaryField Z hZ) j l :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
        NormedSpace.exp (I • levelLogCN (Matrix n n ℂ) L N K Z j l) := by
      have h := congrArg (fun u : (Matrix n n ℂ)ˣ ↦ (u : Matrix n n ℂ)) (congrFun (hroot j hj) l)
      simpa only [Function.comp_apply, Unitary.val_toUnits_apply, coe_expField] using h
    rw [e]
    refine (NormedSpace.norm_exp_sub_one_le _).trans ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    have hW := hlev j hj l
    calc Real.exp ‖levelLogCN (Matrix n n ℂ) L N K Z j l‖ - 1 ≤
          2 * ‖levelLogCN (Matrix n n ℂ) L N K Z j l‖ :=
          Real.exp_sub_one_le_two_mul (norm_nonneg _) (hW.trans hs1)
      _ ≤ 2 * (CS * s) := by linarith
  have hloopsU : ∀ j, j < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (unitaryField Z hZ) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n := by
    intro j hjK c t ht
    calc ‖((pathHolonomy (Pi.single · 1)
          (levelFieldN (Matrix n n ℂ) L N K (unitaryField Z hZ) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖
        ≤ (blockLoopWord L c.dir t.2.1 t.2.2).length * (2 * (CS * s)) :=
          norm_pathHolonomy_sub_one_le fun l _ ↦ hrootlink (j + 1) hjK l
      _ ≤ (2 * ((Fintype.card ι : ℝ) + 1) * L) * (2 * (CS * s)) :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast length_blockLoopWord_le_of_mem ht c.dir) (by positivity)
      _ < 2 / Fintype.card n := by linarith
  -- the root averages and the background are special unitary
  have hTL : toUnitaryLevelField (specialUnitaryField Z hZ htr) = unitaryField Z hZ := rfl
  have hWsu : ∀ j ≤ K, ∀ l, levelFieldN (Matrix n n ℂ) L N K (unitaryField Z hZ) j l ∈
      (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
    intro j hj l
    have h := LargeField.toUnitaryLevelField_finestAverage_eq_levelFieldN
      (specialUnitaryField Z hZ htr) hj
      (fun j' _ hj' c t ht ↦ by rw [hTL]; exact hloopsU j' hj' c t ht)
    rw [hTL] at h
    rw [← h]
    exact MonoidHom.mem_range.2 ⟨_, rfl⟩
  have hU1 : ∀ j ≤ K, ∀ l, levelFieldN (Matrix n n ℂ) L N K
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) j l ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
    intro j _ l
    rw [levelFieldN_one]
    exact Subgroup.one_mem _
  -- the link bound of the new averages over the contour family, in the units and unitary
  have hlink1 : ∀ j, j ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ‖(towerNewAverageUnits contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (expField Z) j c : Matrix n n ℂ) - 1‖ ≤ C₁ * ((L : ℝ) ^ (K - j) * η) * s :=
    fun j hj c ↦ H1 contourFamily isContourChoice_contourFamily N hN K 0 η hη hσ0 Z s hs hs₁
      hZl hZc j (Nat.zero_le j) hj c
  have hβm : ∀ j, C₁ * ((L : ℝ) ^ (K - j) * η) * s ≤ C₁ * s := fun j ↦ by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hσj j) hC₁) hs.le
    rw [mul_one] at h
    exact h
  have hTU : Unitary.toUnits ∘ unitaryField Z hZ = expField Z := toUnits_comp_unitaryField Z hZ
  have hℓcf : ∀ q ∈ blockOffsets (ι := ι) L, ∀ Γ ∈ contourFamily q,
      Γ.length ≤ Fintype.card ι * L := fun q hq Γ hΓ ↦ length_le_of_mem_contourFamily hq hΓ
  have hbr := towerNewAverageUnits_one_toUnits_eq_of_norm_sub_one_le contourFamily hℓcf
    (unitaryField Z hZ) harg (i := 0) (fun j ↦ C₁ * ((L : ℝ) ^ (K - j) * η) * s)
    (fun j _ hj l ↦ by rw [hTU]; exact hlink1 j hj l)
    (fun j _ _ ↦ by
      have h1 := mul_le_mul_of_nonneg_left (hβm j)
        (by positivity : (0 : ℝ) ≤ 2 * ((Fintype.card ι : ℝ) + 1) * L)
      have h2 := mul_le_mul_of_nonneg_left (hβm j)
        (by positivity : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * L)
      push_cast
      constructor <;> linarith)
  have hbr' : ∀ j ≤ K, towerNewAverageUnits contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) (expField Z) j =
      Unitary.toUnits ∘ towerNewAverage contourFamily 1 (unitaryField Z hZ) j := fun j hj ↦ by
    have h := hbr j (Nat.zero_le j) hj
    rwa [hTU] at h
  have hnewlink : ∀ j ≤ K, ∀ l : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ‖((towerNewAverage contourFamily 1 (unitaryField Z hZ) j l : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ) - 1‖ ≤ C₁ * s := by
    intro j hj l
    have e : ((towerNewAverage contourFamily 1 (unitaryField Z hZ) j l :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) = (towerNewAverageUnits contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (expField Z) j l : Matrix n n ℂ) := by
      rw [hbr' j hj, Function.comp_apply, Unitary.val_toUnits_apply]
    rw [e]
    exact (hlink1 j hj l).trans (hβm j)
  -- the normalisers are special unitary
  have hr : ∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ q ∈ blockOffsets (ι := ι) L,
      ∀ Γ ∈ contourFamily q,
      ‖((pathHolonomy (Pi.single · 1) (towerNewAverage contourFamily 1 (unitaryField Z hZ) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ *
        (pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1‖ < min ρa (2 / Fintype.card n) := by
    intro j hjK z q hq Γ hΓ
    have hQ : pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) (j + 1))
        (torusBlockCenter L (towerSize L N j) z) Γ = 1 := by
      rw [levelFieldN_one]
      exact pathHolonomy_one _ _ _
    rw [hQ, inv_one, mul_one, ← hδ]
    calc ‖((pathHolonomy (Pi.single · 1)
          (towerNewAverage contourFamily 1 (unitaryField Z hZ) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ) - 1‖
        ≤ Γ.length * (C₁ * s) := norm_pathHolonomy_sub_one_le fun l _ ↦ hnewlink (j + 1) hjK l
      _ ≤ (Fintype.card ι * L : ℝ) * (C₁ * s) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast length_le_of_mem_contourFamily hq hΓ)
            (by positivity)
      _ < δ := by linarith
  have hnorm : ∀ j (z : ι → ZMod (towerSize L N j)),
      towerNewNormalizer contourFamily 1 (unitaryField Z hZ) j z ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := fun j z ↦
    towerNewNormalizer_mem_range_toUnitary contourFamily 1 (unitaryField Z hZ) harg hU1 hWsu hr
      j z
  -- the new average of level `m + 1` is special unitary
  have hm1 : m + 1 ≤ K := hm
  have hmem : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
      towerNewAverage contourFamily 1 (unitaryField Z hZ) (m + 1) l ∈
        (Matrix.specialUnitaryGroup.toUnitary (n := n)).range := by
    intro l
    rw [towerNewAverage_eq_gaugeTransform contourFamily 1 (unitaryField Z hZ) (m + 1),
      gaugeTransform_apply]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ (hnorm (m + 1) l.site))
      (hWsu (m + 1) hm1 l))
      (Subgroup.inv_mem _ (Subgroup.inv_mem _ (hnorm (m + 1) (l.target (Pi.single · 1)))))
  choose V hV using fun l ↦ MonoidHom.mem_range.1 (hmem l)
  have hVcoe : ∀ l : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι,
      ((V l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        (towerNewAverageUnits contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
          (expField Z) (m + 1) l : Matrix n n ℂ) := by
    intro l
    change ((Matrix.specialUnitaryGroup.toUnitary (V l) : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) = _
    rw [hV l, hbr' (m + 1) hm1, Function.comp_apply, Unitary.val_toUnits_apply]
  refine ⟨V, fun l ↦ hVcoe l, fun y q hq ↦ ?_⟩
  have hε0 : 0 ≤ C₁ * ((L : ℝ) ^ (K - (m + 1)) * η) * s := by positivity
  have hερ : (Fintype.card ι * L : ℝ) * (C₁ * ((L : ℝ) ^ (K - (m + 1)) * η) * s) < ρB := by
    have h := mul_le_mul_of_nonneg_left (hβm (m + 1))
      (by positivity : (0 : ℝ) ≤ Fintype.card ι * L)
    have e : (Fintype.card ι * L : ℝ) * (C₁ * s) = (Fintype.card ι : ℝ) * L * C₁ * s := by ring
    linarith
  exact HB V y q hq _ hε0 hερ fun Γ _ l _ ↦ by
    rw [hVcoe l]
    exact hlink1 (m + 1) hm1 l

end LatticeGauge
