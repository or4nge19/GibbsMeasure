/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordSecondJet
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMajorant
public import GibbsMeasure.Model.LatticeGauge.BlockSumBound
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.RestrictScalarsComp

/-!
# The second jet of a real row of the new averages at a row of a layer

T. Bałaban, CMP 98 (1985), 17, (149) (PDF p. 40), read at the carrier's real coordinate
`towerNewCoord` (CMP 99 (1985), 389, (3.13)) at a row of a layer of a multiscale geometry: the
second derivative at `0` of the row is `O(s^{2-d})` times the restriction of the first argument to
the two blocks of the row and the sum of the second over them, under the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` on the plaquettes within `(d + 1) s` of a fine corner of the row of layer
at least `K - i` (`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer`).

* `exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette`: under the plaquette bound on
  the rectangle of the two blocks only, the continued row is the real row on Hermitian fields
  near `0` (the local form of `exists_towerNewCoordC`).
* `torusDist_towerCorner_add_le`: the rectangle lies within `(d + 1) s` of either fine corner of the
  row.
* `exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer`: the theorem, from the complex form
  `exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette`, the layer comparison
  `div_layerScale_sq_le_of_torusDist_le` and `ContDiffAt.fderiv_fderiv_clm_comp_comp_apply`.
* `towerNewCoord_layer_witness`: joint witness of its hypotheses.

The scope is `N ≥ ν₁`, as for the complex form.
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The real row is the continued row on Hermitian fields, under a plaquette bound on the two
blocks only** (the local form of `exists_towerNewCoordC`, which reads the loops of every level of
the whole tower): for `2 ≤ L` there are `a₁ > 0` and `ν₁`, depending on `d`, `L` and the algebra,
such that for every torus base `N ≥ ν₁`, depth `K`, level `i ≤ K`, coarse link `c` of level `i`
and field `U` whose plaquettes internal to the rectangle of the two blocks of `c` (as in
`exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette`) are within `a s⁻²` of `1`,
`0 ≤ a ≤ a₁`, `s = L^{K-i}`: near `0`, on Hermitian fields `Y`, the continued row
`towerNewCoordC … U i Y c` is the real row `towerNewCoord … U i Y c` (CMP 99 (1985), 389, (3.13)).
Proof: fold `U` onto the rectangle (`exists_periodicExtension_norm_plaquette_le`); both rows of `U`
are the rows of the folded field `V` (`towerNewCoordC_apply_congr_of_towerIndex`,
`towerNewCoord_apply_congr_of_towerIndex`), which are the rows of level `0` of the tower of depth
`K - i` over `(ℤ/n_i)^ι` (`towerNewCoordC_towerSize_castLink`, `towerNewCoord_towerSize_castLink`);
there every plaquette of `V` is within `a s⁻²` of `1`, so the loops of every level are near `1`
(`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`, `towerLoopsNear_of_plaquettes`) and
`exists_towerNewCoordC` identifies the two rows near `0`; the identity is pulled back along the
restriction of the fields to the rebased torus. -/
theorem exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ a₁ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (a : ℝ), 0 ≤ a → a ≤ a₁ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      (∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
        (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
        ‖((plaquetteHolonomy (Pi.single · 1) U
          ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
            unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ (K - i))⁻¹) ^ 2) →
      ∀ᶠ Y in 𝓝 (0 : FineField ι A L N K),
        towerNewCoordC contourFamily U i (fun l ↦ (Y l : A)) c =
          (towerNewCoord contourFamily U i Y c : A) := by
  obtain ⟨r, hr, H⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  have hL0 : 0 < L := NeZero.pos L
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨min (1 / (3 * (432 * κ ^ 2 + 1))) (r / (4 * (q + 1))), lt_min (by positivity)
    (by positivity), 4 + 2 * ((2 * Fintype.card ι + 3) * L + 1),
    fun N K _ hN U a ha haa₁ i hi c hloc ↦ ?_⟩
  have ha₁ : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) := haa₁.trans (min_le_left _ _)
  have ha₂ : a ≤ r / (4 * (q + 1)) := haa₁.trans (min_le_right _ _)
  have hκa : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    rw [le_div_iff₀ (by positivity)] at ha₁
    nlinarith
  have har : 2 * a < r / ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1) := by
    rw [← hq, lt_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at ha₂
    nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_sub_cancel_left] at hloc
  obtain ⟨c', hc'⟩ : ∃ c' : LatticeLink (ι → ZMod (towerSize L (towerSize L N i) 0)) ι, c' = c :=
    ⟨c, rfl⟩
  have hNM : N ≤ towerSize L N i := by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left N (pow_pos hL0 i)
  have hM4 : 4 ≤ towerSize L N i := by omega
  have hn : towerSize L N (i + k) = L ^ k * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, pow_add]
    ring
  have hqk : ∀ ν, 2 * (fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) ν <
      towerSize L N (i + k) := by
    intro ν
    have hs : 0 < L ^ k := pow_pos hL0 k
    have h4 : 4 * L ^ k ≤ towerSize L N (i + k) :=
      hn ▸ (by rw [mul_comm 4]; exact Nat.mul_le_mul_left _ hM4)
    dsimp only
    split_ifs <;> omega
  obtain ⟨V, hV, hVU⟩ := exists_periodicExtension_norm_plaquette_le
    (a := towerCorner L N (i + k) i c.site)
    (q := fun κ ↦ if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1) hqk
    (δ := a * (((L : ℝ) ^ k)⁻¹) ^ 2) (mul_nonneg ha (sq_nonneg _)) U hloc
  -- `U` and `V` agree on the links of the two blocks
  have hUV : ∀ l : LatticeLink (ι → ZMod (towerSize L N (i + k))) ι,
      (towerIndex L N (i + k) i l.site = c.site ∨
        towerIndex L N (i + k) i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N (i + k) i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = V l := by
    intro l h1 h2
    have hj : ∀ κ, (l.site κ - towerCorner L N (i + k) i c.site κ).val ≤
        if κ = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := fun κ ↦ by
      have := val_sub_towerCorner_le_of_towerIndex (Nat.le_add_right i k) (by omega) c h1 κ
      simpa only [Nat.add_sub_cancel_left] using this
    have hjl : (l.site l.dir - towerCorner L N (i + k) i c.site l.dir).val <
        if l.dir = c.dir then 2 * L ^ k - 1 else L ^ k - 1 := by
      have := val_sub_towerCorner_lt_of_towerIndex (Nat.le_add_right i k) (by omega) c l h1 h2
      simpa only [Nat.add_sub_cancel_left] using this
    have hl : l = ⟨towerCorner L N (i + k) i c.site + fun κ ↦
        (((l.site κ - towerCorner L N (i + k) i c.site κ).val : ℕ) :
          ZMod (towerSize L N (i + k))), l.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    rw [hl]
    exact (hVU _ l.dir hj hjl).symm
  -- the rows of `U` are the rows of `V`
  have hrowC : ∀ Z, towerNewCoordC contourFamily U i Z c =
      towerNewCoordC contourFamily V i Z c := fun Z ↦
    towerNewCoordC_apply_congr_of_towerIndex contourFamily isContourChoice_contourFamily
      (Nat.le_add_right i k) c fun l h1 h2 ↦ ⟨hUV l h1 h2, rfl⟩
  have hrowR : ∀ Y : FineField ι A L N (i + k), towerNewCoord contourFamily U i Y c =
      towerNewCoord contourFamily V i Y c := fun Y ↦
    towerNewCoord_apply_congr_of_towerIndex isContourChoice_contourFamily
      (Nat.le_add_right i k) c fun l h1 h2 ↦ ⟨hUV l h1 h2, rfl⟩
  -- the rows of `V` at the level `i` are the rows of level `0` of the tower over `n_i`
  have hreb : ∀ Z, towerNewCoordC contourFamily V i Z c =
      towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        (fun l' ↦ Z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) c' :=
    fun Z ↦ ((towerNewCoordC_towerSize_castLink contourFamily V Z 0 c').trans
      (congrArg (towerNewCoordC contourFamily V (i + 0) Z) ((castLink_self _ c').trans hc'))).symm
  have hrebR : ∀ Y : FineField ι A L N (i + k), towerNewCoord contourFamily V i Y c =
      towerNewCoord contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        (fun l' ↦ Y (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) c' :=
    fun Y ↦ ((towerNewCoord_towerSize_castLink contourFamily V Y 0 c').trans
      (congrArg (towerNewCoord contourFamily V (i + 0) Y) ((castLink_self _ c').trans hc'))).symm
  have hV' : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1)
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) p :
        unitary A) : A) - 1‖ ≤ a * (((L : ℝ) ^ k)⁻¹) ^ 2 := fun p ↦ by
    rw [plaquetteHolonomy_castLink (towerSize_add L N i k) V p]
    exact hV _
  -- the loops of every level of the rebased tower
  have hLM : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * towerSize L N i := by
    have : towerSize L N i ≤ L * towerSize L N i := Nat.le_mul_of_pos_left _ hL0
    omega
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  have hloops : TowerLoopsNear A L (towerSize L N i) k r
      (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) := by
    refine towerLoopsNear_of_plaquettes _ (a := 2 * a) (by positivity) har fun j hj p ↦ ?_
    refine (norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hLM ha hκa hV' hj p).trans ?_
    have h1 : (L : ℝ) ^ (k - j) ≤ (L : ℝ) ^ k := pow_le_pow_right₀ hL1 (Nat.sub_le k j)
    have h2 : 0 ≤ (L : ℝ) ^ (k - j) * ((L : ℝ) ^ k)⁻¹ := by positivity
    have h3 : (L : ℝ) ^ (k - j) * ((L : ℝ) ^ k)⁻¹ ≤ 1 := mul_inv_le_one_of_le₀ h1 (by positivity)
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ h2 h3)
  obtain ⟨-, -, hev⟩ := H (towerSize L N i) k
    (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) hloops
    contourFamily (Nat.zero_le k)
  -- pull back along the cast of the fields
  have hcont : Continuous (fun Y : FineField ι A L N (i + k) ↦
      (fun l' ↦ Y (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') :
        FineField ι A L (towerSize L N i) k)) :=
    continuous_pi fun l' ↦ continuous_apply _
  filter_upwards [(hcont.tendsto' 0 0 rfl).eventually hev] with Y hY
  exact (hrowC _).trans ((hreb _).trans ((congrFun hY c').trans
    (congrArg (fun x : selfAdjoint A ↦ (x : A)) ((hrebR Y).symm.trans (hrowR Y).symm))))

/-- **The rectangle of the two blocks of a coarse link lies within `(d + 1) s` of either fine
corner**: for a link `c` of level `i ≤ K`, `s = L^{K-i}`, every site `a + j` of the rectangle at the
fine corner `a = towerCorner … c.site` (`j κ ≤ 2 s - 1` along `c`, `j κ ≤ s - 1` across) is within
`(d + 1) s` (the `ℓ¹` distance `torusDist`) of `a` and of the fine corner `a + s e_c` of the block
of `c.site + e_c` (`towerCorner_add_nsmul_single`). -/
theorem torusDist_towerCorner_add_le {L N K : ℕ} [NeZero L] [NeZero N] {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {x₀ : ι → ZMod (towerSize L N K)}
    (hx₀ : x₀ = towerCorner L N K i c.site ∨
      x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1))
    (j : ι → ℕ) (hj : ∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) :
    torusDist x₀ (towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K))) ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) := by
  obtain ⟨m, hm, rfl⟩ : ∃ m : ι → ℕ, (∀ κ, m κ ≤ if κ = c.dir then L ^ (K - i) else 0) ∧
      x₀ = towerCorner L N K i c.site + fun κ ↦ (m κ : ZMod (towerSize L N K)) := by
    rcases hx₀ with rfl | rfl
    · exact ⟨0, fun κ ↦ Nat.zero_le _, by funext κ; simp⟩
    · refine ⟨fun κ ↦ if κ = c.dir then L ^ (K - i) else 0, fun κ ↦ le_rfl, ?_⟩
      have e := towerCorner_add_nsmul_single hi c.site c.dir 1
      rw [one_nsmul, one_mul] at e
      rw [e]
      funext κ
      by_cases h : κ = c.dir
      · subst h
        simp
      · simp [h]
  have hterm : ∀ κ, ((((towerCorner L N K i c.site + fun κ ↦ (m κ : ZMod (towerSize L N K))) κ -
      (towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K))) κ).valMinAbs.natAbs :
        ℕ) : ℝ) ≤ (L : ℝ) ^ (K - i) + if κ = c.dir then (L : ℝ) ^ (K - i) else 0 := by
    intro κ
    have e : (((m κ : ℤ) - (j κ : ℤ) : ℤ) : ZMod (towerSize L N K)) =
        (towerCorner L N K i c.site + fun κ ↦ (m κ : ZMod (towerSize L N K))) κ -
          (towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K))) κ := by
      simp only [Pi.add_apply]
      push_cast
      ring
    have h1 := natAbs_valMinAbs_le_of_intCast_eq e
    have h4 := hm κ
    have h5 := hj κ
    by_cases h : κ = c.dir
    · rw [ite_eq_left h] at h4 h5
      rw [ite_eq_left h]
      have h2 : ((m κ : ℤ) - (j κ : ℤ)).natAbs ≤ L ^ (K - i) + L ^ (K - i) := by omega
      exact_mod_cast h1.trans h2
    · rw [ite_eq_right h] at h4 h5
      rw [ite_eq_right h, add_zero]
      have h2 : ((m κ : ℤ) - (j κ : ℤ)).natAbs ≤ L ^ (K - i) := by omega
      exact_mod_cast h1.trans h2
  unfold torusDist
  calc _ ≤ ∑ κ : ι, ((L : ℝ) ^ (K - i) + if κ = c.dir then (L : ℝ) ^ (K - i) else 0) :=
        Finset.sum_le_sum fun κ _ ↦ hterm κ
    _ = (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Finset.sum_ite_eq' Finset.univ c.dir, ite_eq_left (Finset.mem_univ _)]
        ring

/-- Said first: a READING of CMP 98 (1985), 17, (149) (PDF p. 40: the derivative of the remainder
`C_j(U₀, A)` of `Q_j(U₀, A)` is bounded by `C₃ |A| Q″_j`), differentiated once more at `A = 0`, at
the carrier's REAL new-average coordinate `towerNewCoord` (Bałaban's `Q_j(U, ·)`, CMP 99 (1985),
389, (3.13), over the root average CMP 109 (0.4) with the mean over its contour family), at a row
of a layer of a multiscale geometry; the plaquette hypothesis is the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` (`ℓ(p)` the scale of the layer of the base site) on the ball of radius
`(d + 1) s` about a fine corner of the row of layer at least `K - i`; on the scope `N ≥ ν₁`, with
`F = contourFamily`.

**The second jet of a real row at a row of a layer.** For `2 ≤ L` there are `α₀ > 0`, `C ≥ 0` and
`ν₁`, depending on `d`, `L` and the algebra, such that for every torus base `N ≥ ν₁`, depth `K`,
nested domains `Ω` of depth `k` separated by `ϱ L^j`, `ϱ ≥ 2 (d + 1) L`, field `W`,
`0 ≤ α ≤ α₀`, level `i ≤ K` and coarse link `c` of level `i` (`s = L^{K-i}`) with a fine corner
`x₀` (of the block of `c.site` or of `c.site + e_c`) of layer at least `K - i`: if the plaquettes of
`W` based within `(d + 1) s` of `x₀` are within `α ℓ(p)⁻²` of `1`, then the real row
`Y ↦ Q_c(Y)` is analytic at `0` and `‖Q_c″(0)(u, δ)‖ ≤ C s^{2-d} ‖u_c‖ ∑_b ‖δ b‖`, with `u_c` the
restriction of `u` to the fine links with both end points in the two blocks and the sum over the
same links (`blockPairSum`). Nothing is assumed on the plaquettes farther from `x₀`. Proof: the
plaquettes of the rectangle of the two blocks are within `(d + 1) s` of `x₀`
(`torusDist_towerCorner_add_le`), so their layers are at least `K - i - 1`
(`div_layerScale_sq_le_of_torusDist_le`) and they are within `L² α s⁻²` of `1`;
`exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette` bounds the second jet of
the continued row; near `0` the real row is the self-adjoint part of the continued row on
Hermitian fields (`exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette`), so it is
analytic and its second derivative is the self-adjoint part of the complex one in Hermitian
directions (`ContDiffAt.fderiv_fderiv_clm_comp_comp_apply`), of norm at most the norm of the
complex one. `α₀ = min (a₀, a₁) / L²` and `C` is the constant of the complex form. -/
theorem exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) → ∀ ϱ : ℝ, 2 * (Fintype.card ι + 1) * L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      ∀ (i : ℕ), i ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
      ∀ x₀ : ι → ZMod (towerSize L N K), (x₀ = towerCorner L N K i c.site ∨
        x₀ = towerCorner L N K i (c.site + Pi.single c.dir 1)) → K - i ≤ layer k Ω x₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist x₀ p.site ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (K - i) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L k Ω p.site ^ 2) →
      AnalyticAt ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W i Y c) 0 ∧
      ∀ u δ : FineField ι A L N K,
        ‖fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W i Y c))
            0 u δ‖ ≤
          C * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * ((L : ℝ) ^ (K - i)) ^ 2) *
            ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
              if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset _) then u l else 0‖ *
            blockPairSum (towerIndex L N K i) (fun b ↦ ‖δ b‖) c := by
  obtain ⟨a₀, ha₀, C, hC, ν₀, H5⟩ :=
    exists_norm_fderiv_fderiv_towerNewCoordC_apply_le_of_rect_plaquette (ι := ι) (A := A) hL
  obtain ⟨a₁, ha₁, ν₂, HR⟩ :=
    exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  refine ⟨min a₀ a₁ / (L : ℝ) ^ 2, div_pos (lt_min ha₀ ha₁) (by positivity), C, hC, max ν₀ ν₂,
    fun N K _ hN k Ω hΩ ϱ hϱ hsep W α hα hαα i hi c x₀ hx₀ hlay hU ↦ ?_⟩
  have hLα : (L : ℝ) ^ 2 * α ≤ min a₀ a₁ := by
    rw [le_div_iff₀ (by positivity)] at hαα
    linarith
  -- the plaquettes of the rectangle of the two blocks are within `L² α s⁻²` of `1`
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have hsx : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω x₀ := pow_le_pow_right₀ hL1 hlay
  have hrect : ∀ (j : ι → ℕ) (μ ν : ι) (h : μ < ν),
      (∀ κ, j κ ≤ if κ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j μ < (if μ = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      j ν < (if ν = c.dir then 2 * L ^ (K - i) - 1 else L ^ (K - i) - 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) W
        ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩ :
          unitary A) : A) - 1‖ ≤ (L : ℝ) ^ 2 * α * (((L : ℝ) ^ (K - i))⁻¹) ^ 2 := by
    intro j μ ν h hj _ _
    have hd := torusDist_towerCorner_add_le hi c hx₀ j hj
    have hd' : torusDist x₀ (towerCorner L N K i c.site +
        fun κ ↦ (j κ : ZMod (towerSize L N K))) ≤
        ((Fintype.card ι : ℝ) + 1) * layerScale L k Ω x₀ :=
      hd.trans (mul_le_mul_of_nonneg_left hsx (by positivity))
    refine (hU ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩
      hd).trans ?_
    have hg := div_layerScale_sq_le_of_torusDist_le (by omega) hΩ hsep
      (r := (Fintype.card ι : ℝ) + 1) (by positivity) (by linarith) hd' hα
    refine hg.trans ?_
    have h1 : (layerScale L k Ω x₀)⁻¹ ≤ ((L : ℝ) ^ (K - i))⁻¹ := inv_anti₀ hs0 hsx
    have h2 : ((layerScale L k Ω x₀)⁻¹) ^ 2 ≤ (((L : ℝ) ^ (K - i))⁻¹) ^ 2 :=
      pow_le_pow_left₀ (inv_nonneg.2 (hs0.le.trans hsx)) h1 2
    calc (L : ℝ) ^ 2 * α / layerScale L k Ω x₀ ^ 2 =
          (L : ℝ) ^ 2 * α * ((layerScale L k Ω x₀)⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- the complex row and the real germ
  obtain ⟨hanC, hbound⟩ := H5 N K (le_of_max_le_left hN) W ((L : ℝ) ^ 2 * α) (by positivity)
    (hLα.trans (min_le_left _ _)) i hi c hrect
  have hev := HR N K (le_of_max_le_right hN) W ((L : ℝ) ^ 2 * α) (by positivity)
    (hLα.trans (min_le_right _ _)) i hi c hrect
  obtain ⟨ιF, hιF⟩ : ∃ ιF : FineField ι A L N K →L[ℝ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → A, ∀ Y l, ιF Y l = (Y l : A) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ((selfAdjoint.submodule ℝ A).subtypeL :
      selfAdjoint A →L[ℝ] A).comp (ContinuousLinearMap.proj l), fun _ _ ↦ rfl⟩
  have hιF0 : ιF 0 = 0 := map_zero ιF
  have hPf : (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W i Y c) =ᶠ[𝓝 0]
      fun Y ↦ selfAdjointPartL ℝ A (towerNewCoordC contourFamily W i (ιF Y) c) := by
    filter_upwards [hev] with Y hY
    have e : ιF Y = fun l ↦ (Y l : A) := funext (hιF Y)
    rw [e, hY, selfAdjointPartL_coe]
  have hf2 : ContDiffAt ℂ 2 (fun Z ↦ towerNewCoordC contourFamily W i Z c) (ιF 0) := by
    rw [hιF0]
    exact hanC.contDiffAt
  have hanR : AnalyticAt ℝ
      (fun Y ↦ selfAdjointPartL ℝ A (towerNewCoordC contourFamily W i (ιF Y) c)) 0 := by
    have h1 : AnalyticAt ℝ (fun Z ↦ towerNewCoordC contourFamily W i Z c) (ιF 0) := by
      rw [hιF0]
      exact hanC.restrictScalars
    exact (ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := A) (F := selfAdjoint A)
      (selfAdjointPartL ℝ A) _).comp (h1.comp (ContinuousLinearMap.analyticAt (𝕜 := ℝ)
        (E := FineField ι A L N K) (F := LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ιF 0))
  refine ⟨hanR.congr hPf.symm, fun u δ ↦ ?_⟩
  have hD : fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
      towerNewCoord contourFamily W i Y c)) 0 =
      fderiv ℝ (fderiv ℝ (fun Y ↦
        selfAdjointPartL ℝ A (towerNewCoordC contourFamily W i (ιF Y) c))) 0 :=
    (hPf.fderiv (𝕜 := ℝ)).fderiv_eq
  have hH := ContDiffAt.fderiv_fderiv_clm_comp_comp_apply ℝ ιF (selfAdjointPartL ℝ A) hf2 u δ
  rw [hιF0] at hH
  rw [hD, hH]
  have hP : ∀ x : A, ‖selfAdjointPartL ℝ A x‖ ≤ ‖x‖ := fun x ↦ realPart.norm_le x
  refine (hP _).trans ((hbound (ιF u) (ιF δ)).trans ?_)
  have hn : ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
      if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) then ιF u l else 0‖ ≤
      ‖fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then u l else 0‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l ↦ ?_
    by_cases h : towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _)
    · rw [ite_eq_left h, hιF]
      refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun l : LatticeLink
        (ι → ZMod (towerSize L N K)) ι ↦
        if towerIndex L N K i l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then u l else 0) l)
      rw [ite_eq_left h]
      rfl
    · rw [ite_eq_right h, norm_zero]
      exact norm_nonneg _
  have hb : blockPairSum (towerIndex L N K i) (fun b ↦ ‖ιF δ b‖) c =
      blockPairSum (towerIndex L N K i) (fun b ↦ ‖δ b‖) c := by
    have e : (fun b ↦ ‖ιF δ b‖) = fun b ↦ ‖δ b‖ := funext fun b ↦ by rw [hιF]; rfl
    rw [e]
  rw [hb]
  have hX : 0 ≤ C * ((((L : ℝ) ^ Fintype.card ι) ^ (K - i))⁻¹ * ((L : ℝ) ^ (K - i)) ^ 2) := by
    positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hX)
    (blockPairSum_nonneg _ (fun b ↦ norm_nonneg _) c)

open scoped Matrix.Norms.L2Operator in
/-- **Joint witness of the hypotheses of
`exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer`**: for every `α₀ > 0` (in particular
the theorem's), every torus base `N` (in particular `N ≥ ν₁`), depth `K`, level `i` and coarse link
`c`: the geometry of depth `K - i` with every domain the whole torus (nested; separated for every
`ϱ`; every site, the corner of `c` in particular, of layer `K - i`) and a field `W` of `2 × 2`
unitaries with every plaquette within `α₀ ℓ(p)⁻² = α₀ s⁻²` of `1` (so the ball hypothesis holds at
`α = α₀` about every corner), which is not flat: its plaquettes in the directions `μ₀ < ν₀` are all
`≠ 1` (`exists_const_plaquetteHolonomy_le_and_ne`).

Exercises: (i) premise satisfiability (all hypotheses jointly, at `α = α₀`, every `N`, the row at
layer `K - i`); (iii) the field is curved (the non-flatness conjunct). Not (ii). The separation
hypothesis holds vacuously here (one layer). -/
theorem towerNewCoord_layer_witness {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {L : ℕ} [NeZero L]
    (N K i : ℕ) [NeZero N] (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {α₀ : ℝ}
    (hα₀ : 0 < α₀) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ)),
      (∀ j, 1 ≤ j → j < K - i → Ω (j + 1) ⊆ Ω j) ∧
      (∀ ϱ : ℝ, ∀ j, 1 ≤ j → j < K - i → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) ∧
      K - i ≤ layer (K - i) Ω (towerCorner L N K i c.site) ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          α₀ / layerScale L (K - i) Ω p.site ^ 2) ∧
      ∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
  have hlay : ∀ x : ι → ZMod (towerSize L N K),
      layer (K - i) (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) x = K - i :=
    fun x ↦ Nat.findGreatest_eq (Finset.mem_univ x)
  obtain ⟨W, h1, -, h3⟩ := exists_const_plaquetteHolonomy_le_and_ne
    (X := ι → ZMod (towerSize L N K)) (Pi.single · 1) hμν
    (η := α₀ / ((L : ℝ) ^ (K - i)) ^ 2)
    (div_pos hα₀ (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2))
  refine ⟨fun _ ↦ Finset.univ, W, fun _ _ _ ↦ subset_rfl,
    fun _ _ _ _ x hx ↦ absurd (Finset.mem_univ x) hx, (hlay _).ge, fun p ↦ ?_, h3⟩
  have hls : ∀ x, layerScale L (K - i)
      (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N K)))) x = (L : ℝ) ^ (K - i) :=
    fun x ↦ by
      unfold layerScale
      rw [hlay]
  rw [hls]
  exact h1 p

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette

/-- info:
'LatticeGauge.torusDist_towerCorner_add_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusDist_towerCorner_add_le

/-- info:
'LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer

/-- info:
'LatticeGauge.towerNewCoord_layer_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewCoord_layer_witness

end LatticeGauge
