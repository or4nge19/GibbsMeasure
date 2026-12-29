/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant
public import GibbsMeasure.Model.LatticeGauge.NewAverageIdeal

/-!
# The chart of the retained rows in a closed ideal of the colour algebra

T. Bałaban, CMP 102 (1985), 277, (44), p. 285, reads the averages on configurations with values in
the complexified Lie algebra `𝔤^c`. Here `𝔫` is a closed complex subspace of the colour algebra
which is invariant under the conjugations by the units and an ideal for the commutator. At a
background with the layer bound `‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²` a variation with values in `𝔫` changes
the retained rows of the averages by elements of `𝔫`, on the whole ball on which they are
holomorphic.

* `exists_eventually_fderiv_towerNewCoordC_mem_of_rect_plaquette`,
  `exists_eventually_fderiv_towerNewCoordC_mem_of_layer`: one row near `0`, the local forms of
  `exists_eventually_fderiv_towerNewCoordC_mem`;
* `exists_fderiv_structureNewCoordC_mem_of_layer`: the derivatives of the chart on the ball;
* `exists_structureNewCoordC_mem_of_layer`: the values, the derivative and the second derivative at
  `0` on fields with values in `𝔫`.
-/

@[expose] public section

open Complex Filter Topology Metric

namespace LatticeGauge

open LargeField Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **One row of the averages in an ideal, under a plaquette bound on its two blocks** (the local
form of `exists_eventually_fderiv_towerNewCoordC_mem`): in the situation of
`exists_eventually_towerNewCoordC_apply_eq_coe_of_rect_plaquette`, near `0` the derivative of the
row in a direction with values in the closed ideal `𝔫` lies in `𝔫`. Proof: the reduction to the
tower of depth `K - i` of that theorem. -/
theorem exists_eventually_fderiv_towerNewCoordC_mem_of_rect_plaquette [Nontrivial A]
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
      ∀ 𝔫 : Submodule ℂ A, IsClosed (𝔫 : Set A) → (∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫) →
        (∀ g : Aˣ, ∀ n ∈ 𝔫, (g : A) * n * (g⁻¹ : Aˣ) ∈ 𝔫) →
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
        ∀ v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, (∀ l, v l ∈ 𝔫) →
          fderiv ℂ (fun Z ↦ towerNewCoordC contourFamily U i Z c) Z v ∈ 𝔫 := by
  obtain ⟨r', hr', H'⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  obtain ⟨r'', hr'', H''⟩ := exists_eventually_fderiv_towerNewCoordC_mem (ι := ι) (A := A) (L := L)
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = min r' r'' := ⟨_, rfl⟩
  have hr : 0 < r := hrd ▸ lt_min hr' hr''
  have hL0 : 0 < L := NeZero.pos L
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨min (1 / (3 * (432 * κ ^ 2 + 1))) (r / (4 * (q + 1))), lt_min (by positivity)
    (by positivity), 4 + 2 * ((2 * Fintype.card ι + 3) * L + 1),
    fun N K _ hN U a ha haa₁ i hi c hloc 𝔫 hc hl hu ↦ ?_⟩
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
  -- the row of `U` is the row of level `0` of the tower over `n_i` at `V`
  have hrow : (fun Z ↦ towerNewCoordC contourFamily U i Z c) = fun Z ↦
      towerNewCoordC contourFamily
        (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0
        (fun l' ↦ Z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) c' :=
    funext fun Z ↦ (towerNewCoordC_apply_congr_of_towerIndex contourFamily
      isContourChoice_contourFamily (Nat.le_add_right i k) c fun l h1 h2 ↦
        ⟨hUV l h1 h2, rfl⟩).trans ((towerNewCoordC_towerSize_castLink contourFamily V Z 0 c').trans
          (congrArg (towerNewCoordC contourFamily V (i + 0) Z) ((castLink_self _ c').trans
            hc'))).symm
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
  obtain ⟨-, han, -⟩ := H' (towerSize L N i) k
    (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l'))
    (fun j hj c t ht ↦ (hloops j hj c t ht).trans_le (hrd ▸ min_le_left _ _))
    contourFamily (Nat.zero_le k)
  have hev := H'' (towerSize L N i) k
    (fun l' ↦ V (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l'))
    (fun j hj c t ht ↦ (hloops j hj c t ht).trans_le (hrd ▸ min_le_right _ _))
    contourFamily (Nat.zero_le k) 𝔫 hc hl hu
  -- pull back along the cast of the fields
  obtain ⟨T, hT⟩ : ∃ T : (LatticeLink (ι → ZMod (towerSize L N (i + k))) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L (towerSize L N i) k)) ι → A), ∀ Z l', T Z l' =
        Z (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l') :=
    ⟨ContinuousLinearMap.pi fun l' ↦ ContinuousLinearMap.proj
      (castLink (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l'), fun _ _ ↦ rfl⟩
  have hT0 : Tendsto T (𝓝 0) (𝓝 0) := T.continuous.tendsto' 0 0 (map_zero T)
  filter_upwards [hT0.eventually hev, hT0.eventually han.eventually_analyticAt] with Z hZ hZa v hv
  obtain ⟨g, hg⟩ : ∃ g, g = fun x ↦ towerNewCoordC contourFamily (fun l' ↦ V (castLink
      (towerSize L (towerSize L N i) k) (towerSize L N (i + k)) l')) 0 x c' := ⟨_, rfl⟩
  have hd : DifferentiableAt ℂ g (T Z) := by
    rw [hg]
    exact differentiableAt_pi.1 hZa.differentiableAt c'
  have hrow' : (fun Z ↦ towerNewCoordC contourFamily U i Z c) = g ∘ T := by
    rw [hrow, hg]
    exact funext fun Z ↦ congrArg (fun x ↦ towerNewCoordC contourFamily _ 0 x c')
      (funext fun l' ↦ (hT Z l').symm)
  rw [hrow', (hd.hasFDerivAt.comp Z T.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hg]
  exact hZ c' (T v) fun l' ↦ by rw [hT]; exact hv _

/-- **One row of the averages in an ideal, under the layer bound** (the layer form of
`exists_eventually_fderiv_towerNewCoordC_mem_of_rect_plaquette`): in the situation of
`exists_eventually_towerNewCoordC_apply_eq_coe_of_layer`, near `0` the derivative of the row in a
direction with values in the closed ideal `𝔫` lies in `𝔫`. -/
theorem exists_eventually_fderiv_towerNewCoordC_mem_of_layer [Nontrivial A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∀ (N K : ℕ) [NeZero N], ν₁ ≤ N →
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
      ∀ 𝔫 : Submodule ℂ A, IsClosed (𝔫 : Set A) → (∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫) →
        (∀ g : Aˣ, ∀ n ∈ 𝔫, (g : A) * n * (g⁻¹ : Aˣ) ∈ 𝔫) →
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
        ∀ v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, (∀ l, v l ∈ 𝔫) →
          fderiv ℂ (fun Z ↦ towerNewCoordC contourFamily W i Z c) Z v ∈ 𝔫 := by
  obtain ⟨a₁, ha₁, ν₂, HR⟩ :=
    exists_eventually_fderiv_towerNewCoordC_mem_of_rect_plaquette (ι := ι) (A := A) hL
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL0
  refine ⟨a₁ / (L : ℝ) ^ 2, div_pos ha₁ (by positivity), ν₂,
    fun N K _ hN k Ω hΩ ϱ hϱ hsep W α hα hαα i hi c x₀ hx₀ hlay hU ↦ ?_⟩
  have hLα : (L : ℝ) ^ 2 * α ≤ a₁ := by
    rw [le_div_iff₀ (by positivity)] at hαα
    linarith
  have hs0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := by positivity
  have hsx : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω x₀ := pow_le_pow_right₀ hL1 hlay
  refine HR N K hN W ((L : ℝ) ^ 2 * α) (by positivity) hLα i hi c fun j μ ν h hj _ _ ↦ ?_
  have hd := torusDist_towerCorner_add_le hi c hx₀ j hj
  refine (hU ⟨towerCorner L N K i c.site + fun κ ↦ (j κ : ZMod (towerSize L N K)), μ, ν, h⟩
    hd).trans ?_
  have hg := div_layerScale_sq_le_of_torusDist_le (by omega) hΩ hsep
    (r := (Fintype.card ι : ℝ) + 1) (by positivity) (by linarith)
    (hd.trans (mul_le_mul_of_nonneg_left hsx (by positivity))) hα
  refine hg.trans ?_
  have h2 : ((layerScale L k Ω x₀)⁻¹) ^ 2 ≤ (((L : ℝ) ^ (K - i))⁻¹) ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.2 (hs0.le.trans hsx)) (inv_anti₀ hs0 hsx) 2
  calc (L : ℝ) ^ 2 * α / layerScale L k Ω x₀ ^ 2 =
        (L : ℝ) ^ 2 * α * ((layerScale L k Ω x₀)⁻¹) ^ 2 := by rw [inv_pow, div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The derivatives of the chart of the retained rows in an ideal, on the ball**: in the regime of
`exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer`, at every `Z` of the ball on which
the chart `Φ` is holomorphic, `Φ′(Z) v` has values in the closed ideal `𝔫` for every field `v`
with values in `𝔫`. Proof: it does near `0`, and `Z ↦ Φ′(Z) v mod 𝔫` is holomorphic on the
ball. -/
theorem exists_fderiv_structureNewCoordC_mem_of_layer [Nontrivial A] [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ρ > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι + 1) * L ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (P : Type*) [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      AnalyticOnNhd ℂ Φ (ball 0 ρ) ∧ Φ 0 = 0 ∧ (∀ Z ∈ ball (0 : ScaledSup S) ρ, ‖Φ Z‖ ≤ M) ∧
      ∀ 𝔫 : Submodule ℂ A, (∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫) →
        (∀ g : Aˣ, ∀ n ∈ 𝔫, (g : A) * n * (g⁻¹ : Aˣ) ∈ 𝔫) →
      ∀ Z ∈ ball (0 : ScaledSup S) ρ, ∀ v : ScaledSup S, (∀ l, ScaledSup.toFun v l ∈ 𝔫) →
        ∀ j b, fderiv ℂ Φ Z v j b ∈ 𝔫 := by
  obtain ⟨α₁, hα₁, ρ, hρ, M, hM, ν₁, H1⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₃, hα₃, ν₃, H3⟩ :=
    exists_eventually_fderiv_towerNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  refine ⟨min α₁ α₃, lt_min hα₁ hα₃, ρ, hρ, M, hM, max ν₁ ν₃,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S hS ↦ ?_⟩
  intro Φ
  obtain ⟨han, hzero, hbd⟩ := H1 N K Mc ((le_max_left _ _).trans hN) ϱ Ω hΩ hϱ W α hα
    (hαα.trans (min_le_left _ _)) hW P S hS
  refine ⟨han, hzero, hbd, fun 𝔫 hl hu Z hZ v hv j b ↦ ?_⟩
  have hcl : IsClosed (𝔫 : Set A) := 𝔫.isClosed_of_finiteDimensional
  obtain ⟨x₀, hx, hlay⟩ := exists_towerCorner_le_layer_of_mem_retainedBonds hΩ b.2
  have hrow := H3 N K ((le_max_right _ _).trans hN) K Ω (fun j _ hj ↦ hΩ.antitone j hj) ϱ hϱ
    hΩ.separated_of_one_le W α hα (hαα.trans (min_le_right _ _)) j j.is_le b.1 x₀ hx hlay
    (fun p _ ↦ hW p) 𝔫 hcl hl hu
  -- the row of the chart
  have hT0 : Tendsto (ScaledSup.equiv S) (𝓝 0) (𝓝 0) :=
    (ScaledSup.equiv S).continuous.tendsto' 0 0 (map_zero _)
  obtain ⟨ev, hev⟩ : ∃ ev : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] A,
      ∀ w, ev w = w j b :=
    ⟨(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedBonds L N K Ω j ↦ A) b).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun j ↦ retainedBonds L N K Ω j → A) j),
      fun _ ↦ rfl⟩
  have hnear : ∀ᶠ Z in 𝓝 (0 : ScaledSup S), fderiv ℂ Φ Z v j b ∈ 𝔫 := by
    filter_upwards [hT0.eventually hrow, (han 0 (mem_ball_self hρ)).eventually_analyticAt]
      with Z hZ hZa
    have h1 : HasFDerivAt (fun Z ↦ ev (Φ Z)) (ev.comp (fderiv ℂ Φ Z)) Z :=
      ev.hasFDerivAt.comp Z hZa.differentiableAt.hasFDerivAt
    have h2 : (fun x ↦ towerNewCoordC contourFamily W j x b.1) =
        fun x ↦ ev (Φ ((ScaledSup.equiv S).symm x)) := funext fun x ↦ by
      rw [hev]
      rfl
    have h3 : HasFDerivAt (𝕜 := ℂ) (fun x ↦ towerNewCoordC contourFamily W j x b.1)
        ((ev.comp (fderiv ℂ Φ Z)).comp
          ((ScaledSup.equiv S).symm : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
            ScaledSup S)) (ScaledSup.equiv S Z) := by
      rw [h2]
      refine HasFDerivAt.comp (ScaledSup.equiv S Z) (g := fun Z ↦ ev (Φ Z)) ?_
        ((ScaledSup.equiv S).symm : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          ScaledSup S).hasFDerivAt
      change HasFDerivAt (fun Z ↦ ev (Φ Z)) _ ((ScaledSup.equiv S).symm (ScaledSup.equiv S Z))
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact h1
    have h4 := hZ (ScaledSup.equiv S v) hv
    rw [h3.fderiv] at h4
    have h5 : fderiv ℂ Φ Z v j b = ((ev.comp (fderiv ℂ Φ Z)).comp
        ((ScaledSup.equiv S).symm : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          ScaledSup S)) (ScaledSup.equiv S v) := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hev]
      exact congrArg (fun z ↦ fderiv ℂ Φ Z z j b)
        ((ScaledSup.equiv S).symm_apply_apply v).symm
    rw [h5]
    exact h4
  -- the identity principle modulo `𝔫`
  obtain ⟨f, hf⟩ : ∃ f : ScaledSup S → A ⧸ 𝔫, ∀ Z, f Z = 𝔫.mkQL (ev (fderiv ℂ Φ Z v)) :=
    ⟨_, fun _ ↦ rfl⟩
  have hfan : AnalyticOnNhd ℂ f (ball 0 ρ) := fun Z hZ ↦ by
    have h1 : AnalyticAt ℂ (fun Z ↦ (𝔫.mkQL.comp ev) (fderiv ℂ Φ Z v)) Z :=
      ((𝔫.mkQL.comp ev).analyticAt _).comp
        (((ContinuousLinearMap.apply ℂ ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
          v).analyticAt (fderiv ℂ Φ Z)).comp (han.fderiv Z hZ))
    exact h1.congr (Eventually.of_forall fun Z ↦ (hf Z).symm)
  have hz : ∀ w : A, 𝔫.mkQL w = 0 ↔ w ∈ 𝔫 := fun w ↦ by
    simp [Submodule.mkQL_apply, Submodule.Quotient.mk_eq_zero]
  have h0 : f =ᶠ[𝓝 0] 0 := hnear.mono fun Z hZ ↦ by
    rw [hf, hev]
    exact (hz _).2 hZ
  have h1 := hfan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ScaledSup S) ρ).isPreconnected (mem_ball_self hρ) h0 hZ
  rw [hf, hev] at h1
  exact (hz _).1 h1

/-- **The chart of the retained rows on fields with values in an ideal** (T. Bałaban, CMP 102
(1985), 277, (44), p. 285: the averages on `𝔤^c`): in the regime of
`exists_fderiv_structureNewCoordC_mem_of_layer`, for fields in the ball,
`Φ(Z + v) - Φ(Z)` has values in the ideal `𝔫` when `v` does, so `Φ(Z)` does when `Z` does; and so
do `Φ′(0) v` and `Φ″(0)(x, v)`, `Φ″(0)(v, x)` for every `x`. -/
theorem exists_structureNewCoordC_mem_of_layer [Nontrivial A] [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ρ > 0, ∃ M ≥ 0, ∃ ν₁ : ℕ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      2 * (Fintype.card ι + 1) * L ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ (P : Type*) [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      AnalyticOnNhd ℂ Φ (ball 0 ρ) ∧ Φ 0 = 0 ∧ (∀ Z ∈ ball (0 : ScaledSup S) ρ, ‖Φ Z‖ ≤ M) ∧
      ∀ 𝔫 : Submodule ℂ A, (∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫) →
        (∀ g : Aˣ, ∀ n ∈ 𝔫, (g : A) * n * (g⁻¹ : Aˣ) ∈ 𝔫) →
      ∀ v : ScaledSup S, (∀ l, ScaledSup.toFun v l ∈ 𝔫) →
        (v ∈ ball (0 : ScaledSup S) ρ → ∀ j b, Φ v j b ∈ 𝔫) ∧ (∀ j b, fderiv ℂ Φ 0 v j b ∈ 𝔫) ∧
        ∀ x j b, fderiv ℂ (fderiv ℂ Φ) 0 x v j b ∈ 𝔫 ∧ fderiv ℂ (fderiv ℂ Φ) 0 v x j b ∈ 𝔫 := by
  obtain ⟨α₀, hα₀, ρ, hρ, M, hM, ν₁, H⟩ :=
    exists_fderiv_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, ρ, hρ, M, hM, ν₁, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S hS ↦ ?_⟩
  intro Φ
  obtain ⟨han, hzero, hbd, hmem⟩ := H N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW P S hS
  refine ⟨han, hzero, hbd, fun 𝔫 hl hu v hv ↦ ?_⟩
  have hcl : IsClosed (𝔫 : Set A) := 𝔫.isClosed_of_finiteDimensional
  have hz : ∀ w : A, 𝔫.mkQL w = 0 ↔ w ∈ 𝔫 := fun w ↦ by
    simp [Submodule.mkQL_apply, Submodule.Quotient.mk_eq_zero]
  have hev : ∀ (j : Fin (K + 1)) (b : retainedBonds L N K Ω j),
      ∃ ev : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] A ⧸ 𝔫,
        ∀ w, ev w = 𝔫.mkQL (w j b) := fun j b ↦
    ⟨𝔫.mkQL.comp ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : retainedBonds L N K Ω j ↦ A) b).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun j ↦ retainedBonds L N K Ω j → A) j)),
      fun _ ↦ rfl⟩
  have h0 : (0 : ScaledSup S) ∈ ball (0 : ScaledSup S) ρ := mem_ball_self hρ
  have hsnd : ∀ x j b, fderiv ℂ (fderiv ℂ Φ) 0 x v j b ∈ 𝔫 := fun x j b ↦ by
    obtain ⟨ev, hev⟩ := hev j b
    have h1 : HasFDerivAt (fun Z ↦ ev (fderiv ℂ Φ Z v))
        (ev.comp ((ContinuousLinearMap.apply ℂ _ v).comp (fderiv ℂ (fderiv ℂ Φ) 0))) 0 :=
      (ev.comp (ContinuousLinearMap.apply ℂ _ v)).hasFDerivAt.comp 0
        (han.fderiv 0 h0).differentiableAt.hasFDerivAt
    have h2 : (fun Z ↦ ev (fderiv ℂ Φ Z v)) =ᶠ[𝓝 0] fun _ ↦ 0 :=
      (isOpen_ball.eventually_mem h0).mono fun Z hZ ↦ by
        change ev (fderiv ℂ Φ Z v) = 0
        rw [hev]
        exact (hz _).2 (hmem 𝔫 hl hu Z hZ v hv j b)
    have h3 := (h1.congr_of_eventuallyEq h2.symm).unique (hasFDerivAt_const (0 : A ⧸ 𝔫) 0)
    have h4 := DFunLike.congr_fun h3 x
    rw [ContinuousLinearMap.comp_apply, hev] at h4
    exact (hz _).1 h4
  have hsym : IsSymmSndFDerivAt ℂ Φ 0 :=
    ((han 0 h0).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  refine ⟨fun hvb j b ↦ ?_, hmem 𝔫 hl hu 0 h0 v hv, fun x j b ↦ ⟨hsnd x j b, ?_⟩⟩
  · obtain ⟨ev, hev⟩ := hev j b
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, t • v ∈ ball (0 : ScaledSup S) ρ := fun t ht ↦ by
      rw [mem_ball_zero_iff] at hvb ⊢
      rw [norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hvb
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ ev (Φ (t • v))) 0 t :=
      fun t ht ↦ by
        have h1 := (han _ (hseg t ht)).differentiableAt.hasFDerivAt.restrictScalars ℝ
        have h2 : HasDerivAt (fun t : ℝ ↦ t • v) ((1 : ℝ) • v) t := (hasDerivAt_id' t).smul_const v
        have h3 := (ev.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t (h1.comp_hasDerivAt t h2)
        refine h3.congr_deriv ?_
        rw [one_smul]
        exact (hev _).trans ((hz _).2 (hmem 𝔫 hl hu _ (hseg t ht) v hv j b))
    have h1 := constant_of_has_deriv_right_zero (f := fun t : ℝ ↦ ev (Φ (t • v)))
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) 1
      (Set.right_mem_Icc.2 zero_le_one)
    have h2 : Φ 0 = 0 := hzero
    rw [one_smul, zero_smul, h2, map_zero, hev] at h1
    exact (hz _).1 h1
  · rw [hsym v x]
    exact hsnd x j b

end LatticeGauge
