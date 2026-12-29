/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeUnitary
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConeSpacing
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# Relative contours and transported means above retained sites

On the entire backward cone of a retained site both estimates decay by the
ratio of the current fine spacing to the spacing at the site. The common
constant allows the incoming link field and gauge direction to have different sizes.
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- Joint bounds on the two inputs to the pair recursion from fine plaquettes
and site-weighted link bounds. The constants precede the volume and depth. -/
theorem exists_towerNewAverage_and_gaugeAverage_bounds_of_levelSites
    (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A] [Nontrivial A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0, ∃ C ≥ 1,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Y : FineField ι A L N K) (t : ℝ),
    0 ≤ t → t ≤ τ →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ t) →
    ∀ j ≤ K, ∀ y ∈ levelSites L N K Ω j, ∀ i, j ≤ i → i < K →
    ∀ z, towerIndex L N i j z = y →
    let c := torusBlockCenter L (towerSize L N i) z
    let g := pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) c
    let v := (L : ℝ) ^ (K - (i + 1)) / (L : ℝ) ^ (K - j)
    ∀ n ∈ blockOffsets L, ∀ γ ∈ contourFamily n,
      (∃ u : A, ((pathHolonomy (Pi.single · 1)
        (towerNewAverage contourFamily U (twistField U Y) (i + 1)) c γ *
        (g γ)⁻¹ : unitary A) : A) = exp u ∧ ‖u‖ ≤ C * t * v) ∧
      ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (s : ℝ), 0 ≤ s →
        (∀ l, layerScale L K Ω l.site * ‖(gaugeDirection (Pi.single · 1) U ω l : A)‖ ≤ s) →
        let Q := towerGaugeAverage contourFamily U (i + 1) ω
        ‖unitaryConj (g γ) (Q (pathEnd (Pi.single · 1) c γ)) - (Q c : A)‖ ≤ C * s * v := by
  obtain ⟨q, hq, a₁, ha₁, δ, hδ, htower⟩ :=
    exists_towerNewAverage_twistField_relative_eq_exp_of_cone_of_ball (ι := ι) A hL
  obtain ⟨α, _, C₁, _, a₂, ha₂, hlinear⟩ :=
    exists_norm_towerGaugeAverage_sub_unitaryConj_le_of_cone_of_ball (ι := ι) A hL
  let R : ℝ := 6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L
  let ν := 4 + 2 * (coarsePlaquetteRadius ι L + 1)
  have hν : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * ν :=
    le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left ν (NeZero.pos L))
  have hl : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have h1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.pos L)
  let a := min a₁ a₂
  have ha : 0 < a := lt_min ha₁ ha₂
  let Γ := Real.exp (2 * Fintype.card ι * C₁ * α / (L * ((L : ℝ) ^ 2 - 1)))
  let C := max 1 (max (q * L) (((Fintype.card ι * L : ℕ) : ℝ) * (2 * Γ) * L))
  refine ⟨ν, max (2 * R * L) (2 * ((Fintype.card ι : ℝ) + 1) * L),
    a / (L : ℝ) ^ 2, by positivity, δ / L, by positivity, C, le_max_left _ _, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hΩ U Y t ht htδ hU hY j hj y hy i hji hi z hz c g v n hn γ hγ
  let b : LatticeLink (ι → ZMod (towerSize L N j)) ι := ⟨y, Classical.ofNonempty⟩
  have hc : layer K Ω (towerCorner L N K j b.site) = K - j :=
    ((mem_levelSites_towerIndex_iff hΩ hj _).mp (by
      rw [towerIndex_towerCorner hj]
      exact hy)).2
  have hs : layerScale L K Ω (towerCorner L N K j b.site) = (L : ℝ) ^ (K - j) := by
    rw [layerScale, hc]
  have hpl (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hp : torusDist p.site (towerCorner L N K j b.site) ≤ R * (L : ℝ) ^ (K - j)) :
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        a * ((L : ℝ) ^ j * ((L : ℝ) ^ K)⁻¹) ^ 2 := by
    rw [torusDist_comm, ← hs] at hp
    refine (hU p).trans ((div_layerScale_sq_le_of_torusDist_le (show 1 ≤ L from NeZero.one_le)
      hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le (by unfold R; positivity)
        ((le_max_left _ _).trans hϱ) hp (by positivity)).trans_eq ?_)
    rw [hs, mul_div_cancel₀ _ (by positivity),
      show (L : ℝ) ^ K = (L : ℝ) ^ j * (L : ℝ) ^ (K - j) by
        rw [← pow_add, Nat.add_sub_cancel' hj]]
    field_simp
  have bound (x) (hx : towerIndex L N K j x = b.site ∨
      towerIndex L N K j x = b.site + Pi.single b.dir 1) (w : A) (d : ℝ)
      (hw : layerScale L K Ω x * ‖w‖ ≤ d) :
      ‖w‖ ≤ L * d / (L : ℝ) ^ (K - j) := by
    have hh := layer_towerCorner_sub_one_le_layer_of_towerIndex_mem hΩ
      ((le_max_right _ _).trans hϱ) hj b (by rw [hc]; omega) hx
    rw [hc] at hh
    have hpow : (L : ℝ) ^ (K - j) ≤ L * layerScale L K Ω x :=
      (pow_le_mul_pow_sub_one h1 _).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hh) hl.le)
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hw hl.le))
  have hv : 0 ≤ v := by unfold v; positivity
  constructor
  · have hh : (L : ℝ) ^ (K - j) * (L * t / (L : ℝ) ^ (K - j)) ≤ δ := by
      rw [mul_div_cancel₀ _ (by positivity), mul_comm]
      exact (le_div_iff₀ hl).mp htδ
    obtain ⟨u, hu, hu'⟩ := htower ν hν (by unfold ν; omega) N K hN U j b a ((L : ℝ) ^ j)
      ha.le (min_le_left _ _) (by positivity) le_rfl hpl Y (L * t / (L : ℝ) ^ (K - j))
      (by positivity) (fun l h _ ↦ bound _ h _ _ (hY l)) hh i hji hi z
      (by rw [hz]; exact mem_insert_self _ _) n hn γ hγ
    refine ⟨u, hu, hu'.trans ?_⟩
    have hqC : q * L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    calc
      _ = q * L * t * v := by unfold v; ring
      _ ≤ C * t * v := by gcongr
  · intro ω s hs₀ hω Q
    have hlen := length_le_of_mem_contourFamily hn hγ
    have hw := hlinear ν hν (by unfold ν; omega) N K hN U j b a ((L : ℝ) ^ j)
      ha.le (min_le_right _ _) (by positivity) le_rfl hpl ω (L * s / (L : ℝ) ^ (K - j))
      (by positivity) (fun l h _ ↦ bound _ h _ _ (hω l)) (i + 1) (by omega) hi c γ
    have hpath (l) (hl' : l ∈ pathLinks (Pi.single · 1) c γ) :
        towerIndex L N (i + 1) j l.site = b.site ∧
        towerIndex L N (i + 1) j (l.site + Pi.single l.dir 1) = b.site := by
      obtain ⟨o, ho, _, rfl⟩ := mem_contourFamily.1 hγ
      have hh := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl'
      exact ⟨(towerIndex_succ_eq_towerIndex_torusBlockIndex hji _).trans
        ((congrArg (towerIndex L N i j) hh.1).trans hz),
        (towerIndex_succ_eq_towerIndex_torusBlockIndex hji _).trans
        ((congrArg (towerIndex L N i j) hh.2).trans hz)⟩
    rw [norm_sub_rev]
    refine (hw fun l h ↦ ⟨Or.inl (hpath l h).1, Or.inl (hpath l h).2⟩).trans ?_
    have hC : ((Fintype.card ι * L : ℕ) : ℝ) * (2 * Γ) * L ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hΓ : 0 ≤ Γ := (Real.exp_pos _).le
    calc
      _ = (γ.length : ℝ) * (2 * Γ) * L * s * v := by unfold Γ v; ring
      _ ≤ C * s * v := by
        have hlen' : (γ.length : ℝ) ≤ ((Fintype.card ι * L : ℕ) : ℝ) := by exact_mod_cast hlen
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlen'
            (by positivity : 0 ≤ 2 * Γ)) hl.le).trans hC) hs₀) hv

end LatticeGauge
