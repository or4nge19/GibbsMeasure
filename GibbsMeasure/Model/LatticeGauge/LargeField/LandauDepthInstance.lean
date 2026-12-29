/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthInduction
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitUniqueness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelLineDefectWitnessSpecialUnitary

/-!
# The induction on the depth at the carrier objects

T. Bałaban, CMP 99 (1985), 75, Theorem 4, the induction (1.61)–(1.64), read at the carrier's
tower objects.

## Main results

* `exists_norm_stepNewGauge_towerNewAverage_twistField_le_of_cone_of_ball`: the bound of the step
  correction `θ_i` of the new averages of `e^{i A₁} U` on the backward cone of a link.
* `isCriticalConfiguration_iff_of_normaliser`: criticality of `v · W` under the normaliser
  condition depends on `W` only.
* `gaugeTransform_twistField_and_normaliser_of_quotient`: (F1) and (NC) after one step, from (P2)
  in the form of the normaliser quotient.
* `exists_gaugeTransform_twistField_of_depthInduction`: the induction on the depth, reduced to the
  perturbative step and the a priori bound.
* `gaugeTransform_inv_mul_and_normaliser_of_towerLift_eq_one`: (F1) and (NC) for `U'` from those of
  `u₀ · U'`.

No new object is introduced.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- **The step correction of the new averages of `e^{i A₁} U` on the backward cone of a link**
(CMP 98 (1985), (105); CMP 99 (1985), 75, p. 90, `‖r₀‖ ≤ σ`): under the plaquette premise, for a
Hermitian `A₁` with `‖A₁ l‖ ≤ e` on the cone and `L^{K-j} e ≤ δ`, at every site `z` of level
`i ∈ [j, K)` above `{c₀₋, c₀₊}`, `‖θ_i(z)‖ ≤ q L^{K-i-1} e`. -/
theorem exists_norm_stepNewGauge_towerNewAverage_twistField_le_of_cone_of_ball {ι : Type*}
    [Fintype ι] [LinearOrder ι] (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A]
    [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ q ≥ (0 : ℝ), ∃ a₀ > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (A₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) (e : ℝ), 0 ≤ e →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(A₁ l : A)‖ ≤ e) →
      (L : ℝ) ^ (K - j) * e ≤ δ →
      ∀ i, j ≤ i → i < K → ∀ z : ι → ZMod (towerSize L N i),
        towerIndex L N i j z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
        ‖(stepNewGauge contourFamily L (towerSize L N i) (levelFieldN A L N K U (i + 1))
          (towerNewAverage contourFamily U (twistField U A₁) (i + 1)) z : A)‖ ≤
            q * ((L : ℝ) ^ (K - (i + 1)) * e) := by
  obtain ⟨q, hq, a₀, ha₀, δ, hδ, H⟩ :=
    exists_towerNewAverage_twistField_relative_eq_exp_of_cone_of_ball (ι := ι) A hL
  obtain ⟨ρ, hρ, Hθ⟩ := exists_norm_stepNewGauge_le_of_relative_eq_exp (ι := ι) A
  have hq1 : (0 : ℝ) < q + 1 := by linarith only [hq]
  refine ⟨q, hq, a₀, ha₀, min δ (ρ / 2 / (q + 1)), lt_min hδ (div_pos (half_pos hρ) hq1), ?_⟩
  intro M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam ha ha₀' hlam hlamj hU A₁ e he hA₁ hδe i hji hiK z hz
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have h0 : 0 ≤ (L : ℝ) ^ (K - (i + 1)) * e := mul_nonneg (by positivity) he
  have hpow : (L : ℝ) ^ (K - (i + 1)) * e ≤ ρ / 2 / (q + 1) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by omega)) he).trans
      (hδe.trans (min_le_right _ _))
  have h1 := (le_div_iff₀ hq1).1 hpow
  have h2 : q * ((L : ℝ) ^ (K - (i + 1)) * e) ≤ (L : ℝ) ^ (K - (i + 1)) * e * (q + 1) := by
    rw [mul_comm ((L : ℝ) ^ (K - (i + 1)) * e)]
    exact mul_le_mul_of_nonneg_right (by linarith only) h0
  have hs : q * ((L : ℝ) ^ (K - (i + 1)) * e) < ρ := by linarith only [h1, h2, hρ]
  exact Hθ (F := contourFamily) (L := L) (M := towerSize L N i) isContourChoice_contourFamily
    (levelFieldN A L N K U (i + 1)) (towerNewAverage contourFamily U (twistField U A₁) (i + 1)) z
    hs (H M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha ha₀' hlam hlamj hU A₁ e he hA₁
      (hδe.trans (min_le_left _ _)) i hji hiK z hz)

/-- info:
'LatticeGauge.LargeField.exists_norm_stepNewGauge_towerNewAverage_twistField_le_of_cone_of_ball'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_stepNewGauge_towerNewAverage_twistField_le_of_cone_of_ball

/-- **Witness of the step-correction bound at `V ≠ V₀`** (`SU(2)` in `U(2)`, `d = 2`, `L = 2`,
`K = 1`, `U = 1`): `A₁ = arg g` on every link, `g ∈ SU(2)` with `0 < ‖g - 1‖` small, satisfies the
premises of `exists_norm_stepNewGauge_towerNewAverage_twistField_le_of_cone_of_ball` jointly, the
new average `V = e^{i A₁}` of level `1` differs from `V₀ = 1`, and `‖θ₀(z)‖ ≤ q e`.
Exercises: (iii) non-degeneracy: `V ≠ V₀` is stated; the background is flat. -/
theorem exists_norm_stepNewGauge_towerNewAverage_twistField_le_witness :
    ∃ q ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∃ (N : ℕ) (_ : NeZero N)
      (A₁ : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) →
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (e : ℝ),
      0 < e ∧ (∀ l, ‖(A₁ l : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ e) ∧ 2 * e ≤ δ ∧
      towerNewAverage contourFamily 1 (twistField 1 A₁) 1 ≠
        levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 2 N 1 1 1 ∧
      ∀ (c₀ : LatticeLink (Fin 2 → ZMod (towerSize 2 N 0)) (Fin 2))
        (z : Fin 2 → ZMod (towerSize 2 N 0)),
        towerIndex 2 N 0 0 z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
        ‖(stepNewGauge contourFamily 2 (towerSize 2 N 0)
          (levelFieldN (Matrix (Fin 2) (Fin 2) ℂ) 2 N 1 1 1)
          (towerNewAverage contourFamily 1 (twistField 1 A₁) 1) z :
            Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ q * e := by
  obtain ⟨q, hq, a₀, ha₀, δ, hδ, H⟩ :=
    exists_norm_stepNewGauge_towerNewAverage_twistField_le_of_cone_of_ball (ι := Fin 2)
      (Matrix (Fin 2) (Fin 2) ℂ) (L := 2) le_rfl
  obtain ⟨g, hg0, hg1⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial
    (n := Fin 2) (r := min (δ / 4) 1) (lt_min (by positivity) one_pos)
  obtain ⟨N, hN⟩ : ∃ N, N = 2 * (coarsePlaquetteRadius (Fin 2) 2 + 1) + 4 := ⟨_, rfl⟩
  have hN0 : NeZero N := ⟨by omega⟩
  have hg2 : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2),
      ‖(((fun _ ↦ Matrix.specialUnitaryGroup.toUnitary g) :
          LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) l : Matrix (Fin 2) (Fin 2) ℂ) -
        ((1 : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) l : Matrix (Fin 2) (Fin 2) ℂ)‖ < 2 := fun l ↦ by
    simpa using (hg1.trans_le (min_le_right _ _)).trans one_lt_two
  have key := twistField_argSelfAdjoint_mul_star_eq_and_norm_le
    (1 : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (fun _ ↦ Matrix.specialUnitaryGroup.toUnitary g) hg2
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Real.pi / 2 * ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; exact mul_pos (by positivity) hg0
  have hA₁ : ∀ l : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2),
      ‖(Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary g *
        star (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))) : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ e :=
    fun l ↦ (key.2 l).trans_eq (by rw [he]; simp)
  have h2e : 2 * e ≤ δ := by
    have hx : ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ < δ / 4 := hg1.trans_le (min_le_left _ _)
    have hx0 := norm_nonneg ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1)
    rw [he]
    nlinarith [Real.pi_le_four]
  refine ⟨q, hq, δ, hδ, N, hN0, fun _ ↦ Unitary.argSelfAdjoint
    (Matrix.specialUnitaryGroup.toUnitary g * star (1 : unitary (Matrix (Fin 2) (Fin 2) ℂ))), e,
    he0, hA₁, h2e, fun h ↦ ?_, fun c₀ z hz ↦ ?_⟩
  · have h2 := (towerNewAverage_of_le contourFamily _ _ le_rfl).symm.trans h
    rw [levelFieldN_self, levelFieldN_self] at h2
    have h1 := congrFun (key.1.symm.trans h2) ⟨0, 0⟩
    have hg : g = 1 := Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
      (h1.trans (map_one _).symm)
    subst hg
    simp at hg0
  · refine (H N (by omega) (by omega) N 1 le_rfl 1 0 c₀ 0 1 le_rfl ha₀.le one_pos (by norm_num)
      (fun p _ ↦ by simp [plaquetteHolonomy, squareHolonomy]) _ e he0.le (fun l _ _ ↦ hA₁ l)
      (by norm_num; exact h2e) 0 le_rfl one_pos z hz).trans_eq ?_
    norm_num

/-- info:
'LatticeGauge.LargeField.exists_norm_stepNewGauge_towerNewAverage_twistField_le_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_norm_stepNewGauge_towerNewAverage_twistField_le_witness

/-- **Witness of the base of the induction at a curved background and a competitor `U' ≠ U`**
(`exists_gaugeTransform_twistField_and_normaliser_zero` on `SU(2)`, `d = 2`, `L = 2`, `K = 1`):
`U` has a plaquette `≠ 1`, `U' = g U` with `0 < ‖g - 1‖ < 1`, and the premise `‖U' - U‖ ≤ δ < 2`
holds at `δ = ‖g - 1‖ > 0`; (F1) and (F4) of depth `0` follow for every contour choice and
domains. Exercises: (iii) non-degeneracy: the curvature conjunct and `U' ≠ U` are stated. -/
theorem exists_gaugeTransform_twistField_and_normaliser_zero_curved_witness :
    ∃ (U U' : LevelField (Fin 2) (Fin 2) 2 1 1) (δ : ℝ),
      plaquetteHolonomy (Pi.single · 1) U ⟨0, 0, 1, by decide⟩ ≠ 1 ∧ U' ≠ U ∧ 0 < δ ∧ δ < 2 ∧
      (∀ l, ‖((toUnitaryLevelField U' l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ) - toUnitaryLevelField U l‖ ≤ δ) ∧
      ∀ (F : (Fin 2 → ℤ) → Finset (List (Fin 2 × Bool)))
        (Ω : ℕ → Finset (Fin 2 → ZMod (towerSize 2 1 1))),
      ∃ v : (Fin 2 → ZMod (towerSize 2 1 1)) → Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∃ Y : FineField (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ) 2 1 1,
        toUnitaryLevelField U' = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
            (twistField (toUnitaryLevelField U) Y) ∧
        ∀ i ≤ 1, ∀ z ∈ levelSites 2 1 1 (truncatedDomains Ω 0) i,
          Matrix.specialUnitaryGroup.toUnitary (v (towerLift 2 1 1 i z)) *
            towerNewNormalizer F (toUnitaryLevelField U)
              (twistField (toUnitaryLevelField U) Y) i z = 1 := by
  obtain ⟨g, hg0, hg1⟩ := Matrix.specialUnitaryGroup.exists_norm_sub_one_pos_lt_of_nontrivial
    (n := Fin 2) (r := 1) one_pos
  obtain ⟨U, -, hU⟩ := Multiscale.exists_specialUnitary_plaquetteHolonomy_le_div_layerScale_ne_one
    (ι := Fin 2) (n := Fin 2) (M := towerSize 2 1 1) (by decide) (μ₀ := 0) (ν₀ := 1) (by decide)
    (L := 1) (k := 0) le_rfl (fun _ ↦ (∅ : Finset (Fin 2 → ZMod (towerSize 2 1 1)))) one_pos
  have hle : ∀ l, ‖((toUnitaryLevelField (fun l ↦ g * U l) l :
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) -
        toUnitaryLevelField U l‖ ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := fun l ↦ by
    have h : ((toUnitaryLevelField (fun l ↦ g * U l) l : unitary (Matrix (Fin 2) (Fin 2) ℂ)) :
        Matrix (Fin 2) (Fin 2) ℂ) - toUnitaryLevelField U l =
          ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) * (toUnitaryLevelField U l :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) := by
      simp [toUnitaryLevelField, sub_mul]
    rw [h, CStarRing.norm_mul_coe_unitary]
  refine ⟨U, fun l ↦ g * U l, ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖, hU, fun h ↦ ?_, hg0,
    by linarith only [hg1], hle, fun F Ω ↦ ?_⟩
  · have h1 : g * U ⟨0, 0⟩ = 1 * U ⟨0, 0⟩ := (congrFun h ⟨0, 0⟩).trans (one_mul _).symm
    have hg : g = 1 := mul_right_cancel h1
    subst hg
    simp at hg0
  · obtain ⟨v, Y, h1, h4, -⟩ := exists_gaugeTransform_twistField_and_normaliser_zero F Ω U
      (fun l ↦ g * U l) hg0.le (by linarith only [hg1]) hle
    exact ⟨v, Y, h1, h4⟩

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_twistField_and_normaliser_zero_curved_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeTransform_twistField_and_normaliser_zero_curved_witness

/-- **Criticality of `v · W` under the normaliser condition depends on `W` only** (T. Bałaban,
CMP 99 (1985), 75, Theorem 4, (NC); CMP 102 (1985), 277, (4)–(6)): two special unitary gauges
`v₁`, `v₂` with `v(ẑ) a(z) = 1` at the finest lifts of the sites of the domains agree there, so
`v₂ · W = (v₂ v₁⁻¹) · (v₁ · W)` with `v₂ v₁⁻¹ = 1` at those lifts, and `v₁ · W`, `v₂ · W` are
critical together for the action on `Ω₀` in a regular class with the data `Φ`, on a domain
sequence rooted at the torus and separated by `ϱ ≥ 2 d L`. -/
theorem isCriticalConfiguration_iff_of_normaliser {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N : ℕ} [NeZero L] [NeZero N] {K m M : ℕ} {ϱ : ℝ}
    {Ω₀ Y : Set (ι → ZMod (towerSize L N K))} {Ωt Ωr : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {ε εl : ℕ → ℝ} {Φ : MixedField ι n L N K Ωt} (hΩ : IsDomainSequence L N K M ϱ Ωt)
    (hroot : Ωt 0 = Finset.univ) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (a : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary (Matrix n n ℂ))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (v₁ v₂ : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (U₁ U₂ : LevelField ι n L N K)
    (h₁ : toUnitaryLevelField U₁ = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v₁) W)
    (h₂ : toUnitaryLevelField U₂ = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v₂) W)
    (hn₁ : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ωt i,
      Matrix.specialUnitaryGroup.toUnitary (v₁ (towerLift L N K i z)) * a i z = 1)
    (hn₂ : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ωt i,
      Matrix.specialUnitaryGroup.toUnitary (v₂ (towerLift L N K i z)) * a i z = 1) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Ω₀) (mixedData Ωt)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
            toUnitaryLevelField) Φ U₁ ↔
      IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
        (domainWilsonAction Ω₀) (mixedData Ωt)
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
            toUnitaryLevelField) Φ U₂ := by
  have hu : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ωt i, (v₂ * v₁⁻¹) (towerLift L N K i z) = 1 := by
    intro i hi z hz
    have h3 : v₂ (towerLift L N K i z) = v₁ (towerLift L N K i z) :=
      Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective
        (mul_right_cancel ((hn₂ i hi z hz).trans (hn₁ i hi z hz).symm))
    simp only [Pi.mul_apply, Pi.inv_apply, h3, mul_inv_cancel]
  have hcomp : (Matrix.specialUnitaryGroup.toUnitary ∘ (v₂ * v₁⁻¹)) =
      (Matrix.specialUnitaryGroup.toUnitary ∘ v₂) *
        (Matrix.specialUnitaryGroup.toUnitary ∘ v₁)⁻¹ := by
    funext x
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
  have key : toUnitaryLevelField U₂ = toUnitaryLevelField
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) (v₂ * v₁⁻¹) U₁) := by
    rw [toUnitaryLevelField_gaugeTransform, h₁, h₂, hcomp, gaugeTransform_mul,
      gaugeTransform_inv_gaugeTransform]
  have hU : U₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (v₂ * v₁⁻¹) U₁ := funext fun l ↦
    Matrix.specialUnitaryGroup.isEmbedding_toUnitary.injective (congrFun key l)
  rw [hU]
  exact (isCriticalConfiguration_gaugeTransform_iff_of_towerLift hΩ hroot hϱ (v₂ * v₁⁻¹) hu
    U₁).symm

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_iff_of_normaliser'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCriticalConfiguration_iff_of_normaliser

/-- **The step of the induction from the normaliser quotient** (T. Bałaban, CMP 99 (1985), 75,
p. 90: `W' := e^{-iλ} · W₁`, `v' := v₁ u'`, (NC) for `(v', W')` from (P2)): if
`U' = v · e^{i A₁} W₀`, `e^{i A'} W₀ = u · e^{i A₁} W₀` and `v(ẑ) a(e^{i A₁} W₀)(z) = Q(z)` on the
sites `S`, `Q` the normaliser quotient of `u`, then `U' = (v u⁻¹) · e^{i A'} W₀` and (NC) holds for
`(v u⁻¹, e^{i A'} W₀)` on `S`. -/
theorem gaugeTransform_twistField_and_normaliser_of_quotient {ι n : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (W₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (U' : LevelField ι n L N K)
    (v u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (A₁ A' : FineField ι (Matrix n n ℂ) L N K) {S : (i : ℕ) → Finset (ι → ZMod (towerSize L N i))}
    (hF1 : toUnitaryLevelField U' = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
        (twistField W₀ A₁))
    (hA : twistField W₀ A' = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ u)
        (twistField W₀ A₁))
    (hQ : ∀ i ≤ K, ∀ z ∈ S i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
          towerNewNormalizer F W₀ (twistField W₀ A₁) i z =
        towerNormalizerQuotient F W₀ (Matrix.specialUnitaryGroup.toUnitary ∘ u)
          (twistField W₀ A₁) i z) :
    toUnitaryLevelField U' = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ (v * u⁻¹))
          (twistField W₀ A') ∧
      ∀ i ≤ K, ∀ z ∈ S i,
        Matrix.specialUnitaryGroup.toUnitary ((v * u⁻¹) (towerLift L N K i z)) *
          towerNewNormalizer F W₀ (twistField W₀ A') i z = 1 := by
  have hcomp : (Matrix.specialUnitaryGroup.toUnitary ∘ (v * u⁻¹)) =
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) *
        (Matrix.specialUnitaryGroup.toUnitary ∘ u)⁻¹ := by
    funext x
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
  refine ⟨?_, fun i hi z hz ↦ ?_⟩
  · rw [hA, hcomp, ← gaugeTransform_mul, inv_mul_cancel_right]
    exact hF1
  · have h := (mul_inv_mul_towerNewNormalizer_gaugeTransform_eq_one_iff F W₀ (twistField W₀ A₁)
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) (Matrix.specialUnitaryGroup.toUnitary ∘ u) hi
        z).2 (hQ i hi z hz)
    rw [← hA] at h
    rw [Pi.mul_apply, Pi.inv_apply, map_mul, map_inv]
    exact h

/-- info:
'LatticeGauge.LargeField.gaugeTransform_twistField_and_normaliser_of_quotient'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeTransform_twistField_and_normaliser_of_quotient

/-- **The base bound in the constants of the induction** (T. Bałaban, CMP 99 (1985), 75, p. 90,
`X(A) ≤ π α₁ < B₁ ε`, `B₀ ≥ 1`): `π δ ≤ 5 d L (2 B₀)(α₀ + α₁)` for `0 ≤ δ ≤ α₁`, `d, L, B₀ ≥ 1`,
`α₀ ≥ 0`. -/
theorem pi_mul_le_of_le_of_one_le {d L B₀ α₀ α₁ δ : ℝ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hB₀ : 1 ≤ B₀)
    (hα₀ : 0 ≤ α₀) (hδ0 : 0 ≤ δ) (hδ : δ ≤ α₁) :
    Real.pi * δ ≤ 5 * d * L * (2 * B₀) * (α₀ + α₁) := by
  have h1 : 1 ≤ d * L * B₀ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hL) hB₀
  have hα₁ : 0 ≤ α₁ := hδ0.trans hδ
  have h2 : Real.pi * δ ≤ 4 * δ := mul_le_mul_of_nonneg_right Real.pi_le_four hδ0
  have h3 : α₁ ≤ d * L * B₀ * α₁ := le_mul_of_one_le_left hα₁ h1
  have h4 : 0 ≤ d * L * B₀ * α₀ := mul_nonneg (by linarith only [h1]) hα₀
  linarith only [h2, h3, h4, hδ, hα₁]

/-- info:
'LatticeGauge.LargeField.pi_mul_le_of_le_of_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pi_mul_le_of_le_of_one_le

/-- **The domains truncated after `k ≤ K` steps of a domain sequence decrease at every step.** -/
theorem truncatedDomains_succ_subset {ι : Type*} [LinearOrder ι] {L N K M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) {k : ℕ} (hk : k ≤ K) (j : ℕ) :
    truncatedDomains Ω k (j + 1) ⊆ truncatedDomains Ω k j := by
  simp only [truncatedDomains]
  split_ifs with h1 h2
  · exact hΩ.antitone j (by omega)
  · omega
  · exact Finset.empty_subset _
  · exact Finset.empty_subset _

/-- info:
'LatticeGauge.LargeField.truncatedDomains_succ_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms truncatedDomains_succ_subset

/-- **Truncating twice after `k` steps is truncating once.** -/
theorem truncatedDomains_truncatedDomains_self {ι : Type*} {L N K : ℕ}
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ) :
    truncatedDomains (truncatedDomains Ω k) k = truncatedDomains Ω k := by
  funext j
  simp only [truncatedDomains]
  split_ifs <;> rfl

/-- info:
'LatticeGauge.LargeField.truncatedDomains_truncatedDomains_self'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms truncatedDomains_truncatedDomains_self

/-- **Reduction of the induction on the depth at the carrier objects** (T. Bałaban, CMP 99 (1985),
75, Theorem 4, (1.61)–(1.64)) to the perturbative step `hP` and the absorbed a priori bound `hA`:
a configuration `(v, Y)` is good at depth `j` when `U' = v · e^{iY} W₀` ((F1), `W₀ = U`), (NC) on
the domains truncated after `j` steps ((F4)) and `E j Y` hold; `X j` is the norm of depth `j`.
The base is `‖U' - U‖ ≤ δ ≤ α₁`, `δ < 2`; `hP` gives a step `u`, `A'` with (P2) in the form of the
normaliser quotient and the value bound `S`; `hA` is (1.62). Then every depth `k` has a good
configuration with `X k Y ≤ 5 d L (2 B₀)(α₀ + α₁)`. -/
theorem exists_gaugeTransform_twistField_of_depthInduction {ι n : Type*} [Fintype ι]
    [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : ∀ j, Ω (j + 1) ⊆ Ω j) (U U' : LevelField ι n L N K)
    (W₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (hW₀ : toUnitaryLevelField U = W₀)
    (X S : ℕ → FineField ι (Matrix n n ℂ) L N K → ℝ)
    (hX : ∀ j Y, X j Y = ‖ScaledSup.ofFun (covariantGradScaling
        (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W₀
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) j
          (truncatedDomains Ω j) l) (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) j
          (truncatedDomains Ω j) d.1) ^ 2) (fun _ ↦ sq_nonneg _))
      (fun l ↦ (Y l : Matrix n n ℂ))‖)
    (hS : ∀ j Y, 0 ≤ S j Y) (E : ℕ → FineField ι (Matrix n n ℂ) L N K → Prop)
    (hE : ∀ Y, E 0 Y) {d B₀ C₂ C₁' C_E α₀ α₁ δ : ℝ} (hd : 1 ≤ d) (hB₀ : 1 ≤ B₀)
    (hC₂ : 0 ≤ C₂) (hC₁' : 0 ≤ C₁') (hC_E : 0 ≤ C_E) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁)
    (h₁ : 72 * d * (L : ℝ) ^ 3 * (2 * B₀) * C₁' * (5 * d * L * (2 * B₀)) * (α₀ + α₁) ≤ 1)
    (h₂ : 50 * d * (L : ℝ) ^ 3 * C₁' * (5 * d * L * (2 * B₀)) * (α₀ + α₁) ≤ 1)
    (h₃ : ((20 * d * (L : ℝ) ^ 3 + 2 * C_E) * C₁' * (5 * d * L * (2 * B₀)) +
      2 * (1 + (1 + C₂)) * C₁' ^ 2 * (5 * d * L * (2 * B₀)) ^ 2) * (α₀ + α₁) ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ : δ < 2) (hδα : δ ≤ α₁)
    (hU : ∀ l, ‖((toUnitaryLevelField U' l : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      toUnitaryLevelField U l‖ ≤ δ)
    (hP : ∀ j (v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
        (A₁ : FineField ι (Matrix n n ℂ) L N K),
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω j) i,
        Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
          towerNewNormalizer F W₀
            (twistField W₀ A₁) i z = 1) →
      E j A₁ → X (j + 1) A₁ ≤ (L : ℝ) ^ 2 * (5 * d * L * (2 * B₀) * (α₀ + α₁)) →
      ∃ (u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
        (A' : FineField ι (Matrix n n ℂ) L N K),
        twistField W₀ A' = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ u)
            (twistField W₀ A₁) ∧
        (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω (j + 1)) i,
          Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
              towerNewNormalizer F W₀
                (twistField W₀ A₁) i z =
            towerNormalizerQuotient F W₀
              (Matrix.specialUnitaryGroup.toUnitary ∘ u)
                (twistField W₀ A₁) i z) ∧
        E (j + 1) A' ∧ S (j + 1) A' ≤ C₁' * (5 * d * L * (2 * B₀)) * (α₀ + α₁))
    (hA : ∀ j (v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
        (A' : FineField ι (Matrix n n ℂ) L N K),
      toUnitaryLevelField U' = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
            (twistField W₀ A') →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω (j + 1)) i,
        Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
          towerNewNormalizer F W₀
            (twistField W₀ A') i z = 1) →
      E (j + 1) A' → S (j + 1) A' ≤ C₁' * (5 * d * L * (2 * B₀)) * (α₀ + α₁) →
      X (j + 1) A' ≤ B₀ * (4 * α₀ + 2 * (2 * d * L * α₁) + 2 * (1 + C₂) * S (j + 1) A' ^ 2 +
        20 * (d * L ^ 3) * α₀ * S (j + 1) A')) :
    ∀ k, ∃ (v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
      (Y : FineField ι (Matrix n n ℂ) L N K),
      toUnitaryLevelField U' = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
            (twistField W₀ Y) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω k) i,
        Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) *
          towerNewNormalizer F W₀
            (twistField W₀ Y) i z = 1) ∧
      E k Y ∧ X k Y ≤ 5 * d * L * (2 * B₀) * (α₀ + α₁) := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hX0 : ∀ j Y, 0 ≤ X j Y := fun j Y ↦ (hX j Y).symm ▸ norm_nonneg _
  intro k
  refine (Multiscale.exists_le_of_aPrioriBound_of_step
    (Cfg := fun _ ↦ ((ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) ×
      FineField ι (Matrix n n ℂ) L N K)
    (good := fun j (c : ((ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) ×
        FineField ι (Matrix n n ℂ) L N K) ↦
      toUnitaryLevelField U' = gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ c.1)
            (twistField W₀ c.2) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω j) i,
        Matrix.specialUnitaryGroup.toUnitary (c.1 (towerLift L N K i z)) *
          towerNewNormalizer F W₀
            (twistField W₀ c.2) i z = 1) ∧ E j c.2)
    (X := fun j (c : ((ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) ×
        FineField ι (Matrix n n ℂ) L N K) ↦ X j c.2)
    (S := fun j (c : ((ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ) ×
        FineField ι (Matrix n n ℂ) L N K) ↦ S j c.2)
    hd hL1 (by linarith only [hB₀]) (by linarith only [hC₂]) hC₁' hC_E hα₀ hα₁ h₁ h₂ h₃
    (fun j c ↦ hX0 j c.2) (fun j c ↦ hS j c.2) ?_ ?_ ?_ k).elim
      fun c hc ↦ ⟨c.1, c.2, hc.1.1, hc.1.2.1, hc.1.2.2, hc.2⟩
  · obtain ⟨v, Y, h1, h4, hn⟩ :=
      exists_gaugeTransform_twistField_and_normaliser_zero F Ω U U' hδ0 hδ hU
    rw [hW₀] at h1 h4 hn
    refine ⟨(v, Y), ⟨h1, h4, hE Y⟩, ?_⟩
    have h0 : X 0 Y ≤ Real.pi * δ := (hX 0 Y).trans_le hn
    exact h0.trans (pi_mul_le_of_le_of_one_le hd hL1 hB₀ hα₀ hδ0 hδα)
  · intro j c hc hXc
    obtain ⟨h1, h4, hEc⟩ := hc
    have hx₁ : X (j + 1) c.2 ≤ (L : ℝ) ^ 2 * (5 * d * L * (2 * B₀) * (α₀ + α₁)) := by
      have hw := norm_ofFun_covariantGradScaling_truncatedDomains_succ_le (hΩ j)
        W₀ (fun l ↦ (c.2 l : Matrix n n ℂ))
      exact (hX (j + 1) c.2).trans_le (hw.trans (mul_le_mul_of_nonneg_left
        ((hX j c.2).symm.trans_le hXc) (by positivity)))
    obtain ⟨u, A', hA', hQ, hE', hS'⟩ := hP j c.1 c.2 h4 hEc hx₁
    have hg := gaugeTransform_twistField_and_normaliser_of_quotient F W₀ U'
      c.1 u c.2 A' h1 hA' hQ
    exact ⟨(c.1 * u⁻¹, A'), ⟨hg.1, hg.2, hE'⟩, hS'⟩
  · intro j c hc hSc
    obtain ⟨h1, h4, hEc⟩ := hc
    exact le_aPrioriBound_of_le_absorbed (by linarith only [hd]) (by linarith only [hL1])
      (by linarith only [hB₀]) hC_E hα₀ (hX0 _ _) (hS _ _) (hA j c.1 c.2 h1 h4 hEc hSc)

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_twistField_of_depthInduction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeTransform_twistField_of_depthInduction

/-- **Witness of `exists_gaugeTransform_twistField_of_depthInduction`**: every premise holds jointly
at `U' = U`, empty domains, `E j Y := j = 0 ∨ Y = 0`, `S = 0` and zero constants, with the step
`u = 1`, `A' = 0`. Exercises: (i) premise satisfiability only. -/
theorem exists_gaugeTransform_twistField_of_depthInduction_witness {ι n : Type*} [Finite ι]
    [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (U : LevelField ι n L N K) (k : ℕ) :
    ∃ (v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
      (Y : FineField ι (Matrix n n ℂ) L N K),
      toUnitaryLevelField U = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v)
          (twistField (toUnitaryLevelField U) Y) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine (exists_gaugeTransform_twistField_of_depthInduction F (Ω := fun _ ↦ ∅)
    (fun _ ↦ subset_refl _) U U (toUnitaryLevelField U) rfl _ (fun _ _ ↦ 0) (fun _ _ ↦ rfl)
    (fun _ _ ↦ le_rfl) (fun j Y ↦ j = 0 ∨ Y = 0) (fun _ ↦ Or.inl rfl) (d := 1) (B₀ := 1)
    (C₂ := 0) (C₁' := 0) (C_E := 0) (α₀ := 0) (α₁ := 0) (δ := 0) le_rfl le_rfl le_rfl le_rfl
    le_rfl le_rfl le_rfl (by simp) (by simp) (by simp) le_rfl two_pos le_rfl (fun l ↦ by simp)
    ?_ ?_ k).elim fun v hv ↦ hv.elim fun Y hY ↦ ⟨v, Y, hY.1⟩
  · intro j v A₁ _ _ hx
    have h0 := norm_le_zero_iff.1 (hx.trans_eq
      (by simp : (L : ℝ) ^ 2 * (5 * 1 * L * (2 * 1) * (0 + 0)) = 0))
    have hA : A₁ = 0 := funext fun l ↦ Subtype.ext (congrFun h0 l)
    subst hA
    refine ⟨1, 0, ?_, fun i _ z hz ↦ ?_, Or.inr rfl, by simp⟩
    · rw [show (Matrix.specialUnitaryGroup.toUnitary ∘
        (1 : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)) = 1 from
          funext fun _ ↦ map_one _, gaugeTransform_one]
    · simp [levelSites, truncatedDomains] at hz
  · intro j v A' _ _ hE _
    have hA : A' = 0 := hE.resolve_left (Nat.succ_ne_zero j)
    subst hA
    exact (le_of_eq norm_zero).trans (by simp)

/-- info:
'LatticeGauge.LargeField.exists_gaugeTransform_twistField_of_depthInduction_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gaugeTransform_twistField_of_depthInduction_witness

/-- **The representation of `U'` from that of `u₀ · U'`** (the step `v := u₀⁻¹ v'` after a gauge
`u₀` equal to `1` at the finest lifts): if `u₀ · U' = v · W` with (NC) for `(v, W)` on the sites
`S`, and `u₀ = 1` at the finest lifts of `S`, then `U' = (u₀⁻¹ v) · W` with (NC) for
`(u₀⁻¹ v, W)` on `S`. -/
theorem gaugeTransform_inv_mul_and_normaliser_of_towerLift_eq_one {ι n : Type*} [Finite ι]
    [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]
    (u₀ v : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (U' : LevelField ι n L N K) {S : (i : ℕ) → Finset (ι → ZMod (towerSize L N i))}
    (a : (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary (Matrix n n ℂ))
    (hF1 : toUnitaryLevelField (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u₀ U') = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ v) W)
    (hF4 : ∀ i ≤ K, ∀ z ∈ S i,
      Matrix.specialUnitaryGroup.toUnitary (v (towerLift L N K i z)) * a i z = 1)
    (hu₀ : ∀ i ≤ K, ∀ z ∈ S i, u₀ (towerLift L N K i z) = 1) :
    toUnitaryLevelField U' = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ (u₀⁻¹ * v))
          W ∧
      ∀ i ≤ K, ∀ z ∈ S i,
        Matrix.specialUnitaryGroup.toUnitary ((u₀⁻¹ * v) (towerLift L N K i z)) * a i z = 1 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h1 : (Matrix.specialUnitaryGroup.toUnitary ∘ u₀⁻¹) *
      (Matrix.specialUnitaryGroup.toUnitary ∘ u₀) = 1 := by
    funext x
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, Pi.one_apply, map_inv,
      inv_mul_cancel]
  have h2 : (Matrix.specialUnitaryGroup.toUnitary ∘ u₀⁻¹) *
      (Matrix.specialUnitaryGroup.toUnitary ∘ v) =
        Matrix.specialUnitaryGroup.toUnitary ∘ (u₀⁻¹ * v) := by
    funext x
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, map_mul]
  have key : toUnitaryLevelField U' = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘ u₀⁻¹)
        (toUnitaryLevelField (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u₀ U')) := by
    rw [toUnitaryLevelField_gaugeTransform, ← gaugeTransform_mul, h1, gaugeTransform_one]
  refine ⟨?_, fun i hi z hz ↦ ?_⟩
  · rw [key, hF1, ← gaugeTransform_mul, h2]
  · rw [Pi.mul_apply, Pi.inv_apply, hu₀ i hi z hz, inv_one, one_mul]
    exact hF4 i hi z hz

/-- info:
'LatticeGauge.LargeField.gaugeTransform_inv_mul_and_normaliser_of_towerLift_eq_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeTransform_inv_mul_and_normaliser_of_towerLift_eq_one

end LatticeGauge.LargeField
