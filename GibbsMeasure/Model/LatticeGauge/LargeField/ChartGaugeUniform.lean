/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.ImplicitFixedPoint
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeData
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeMap
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeOutput

/-!
# Joint analyticity on the uniform Landau data ball

The data radius and the site radius precede the finite tower. At every admissible
triple the projected iteration is analytic at its fixed point and contracts on
the same closed site ball. This identifies the local analytic implicit function
with the selected solution, including at the boundary of the data ball.
-/

@[expose] public section

open Filter Topology Finset Matrix Metric Complex NormedSpace ScaledSup
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

open Multiscale

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
  [Fintype n] [DecidableEq n] [Nonempty n] [Fintype κ] [DecidableEq κ]
  {L : ℕ} [NeZero L]

local notation "A" => Matrix n n ℂ
local notation "SU" => Matrix.specialUnitaryGroup n ℂ
local notation "𝔼" => EuclideanSpace ℂ κ

/-- Choose the site radius first. The smaller data radius keeps the solution
strictly inside it, while both link fields stay in the normaliser chart. -/
theorem exists_threshold_normalisedLandauStep_uniform {B P η η' α₀ δ τ : ℝ}
    (hB : 0 ≤ B) (hP : 0 ≤ P) (hη : 0 < η) (hη' : 0 < η') (hα : 0 < α₀)
    (hδ : 0 < δ) (hτ : 0 < τ) :
    ∃ c > 0, ∃ α > 0, α ≤ α₀ ∧ ∀ x r f : ℝ, 0 ≤ x → 0 ≤ r → 0 ≤ f → x + r + f ≤ c →
      let t := x + 2 * P * r + f
      r < δ ∧ x ≤ τ ∧ t ≤ η * α ∧ t ≤ η' * α ∧ t / η < α ∧ 2 * (x + B * α) ≤ τ := by
  let α := min α₀ (τ / (4 * (B + 1)))
  have ha : 0 < α := by unfold α; positivity
  let c := min (min (δ / 2) (τ / 4)) (min η η' * α / (2 * (1 + 2 * P)))
  refine ⟨c, by unfold c; positivity, α, ha, min_le_left _ _, ?_⟩
  intro x r f hx hr hf h t
  have hc := (le_div_iff₀ (by positivity : 0 < 2 * (1 + 2 * P))).mp (le_of_le_min_right h)
  have hc' : 2 * t ≤ min η η' * α := by
    unfold t
    linarith only [hc, mul_nonneg hP hx, mul_nonneg hP hf, hr]
  have ht := hc'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  have ht' := hc'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
  have hu := le_of_le_min_left (le_of_le_min_left h)
  have hv := le_of_le_min_right (le_of_le_min_left h)
  have hw := (le_div_iff₀ (by positivity : 0 < 4 * (B + 1))).mp
    (show α ≤ _ from min_le_right _ _)
  refine ⟨by linarith, by linarith, by linarith [mul_pos hη ha],
    by linarith [mul_pos hη' ha], (div_lt_iff₀ hη).mpr ?_, by linarith⟩
  linarith [mul_pos hη ha]

/-- The real Landau step with independently prescribed fine links, projected
forcing and retained special unitary target. Uniqueness in the closed site ball
uses only reality and the two equations. Analyticity is relative to the admissible
parameters and needs no regularity of the bounds on the data. -/
theorem exists_analyticWithinAt_normalisedLandauStep_uniform {𝔤 : Submodule ℝ A}
    (b : Module.Basis κ ℝ 𝔤) (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i y, p i (star y) = star (p i y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) {Cσ : ℝ} (hCσ : 0 ≤ Cσ)
    (hσ : ∀ u, ‖(σ u : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ Cσ * ‖(u : A) - 1‖)
    (hU : ∀ u i j, (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u (b j : A)))
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ c > 0, ∃ α > 0, ∃ η > 0, ∃ ε > 0, ∃ ϱ₀ : ℝ, ∃ ν : ℕ,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → Ω 0 = univ →
    let X := ι → ZMod (towerSize L N K)
    ∀ (U₀ : LevelField ι n L N K)
      (H : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (β : ℝ),
    let W := toUnitaryLevelField U₀
    0 ≤ β → β ≤ ε →
    W ∈ domainRegularSet (Pi.single · 1) H L (fun _ ↦ β) (fun _ ↦ β) Ω K Set.univ →
    let F := contourFamily (ι := ι)
    let w := layerScale L K Ω
    let U := fun l ↦ σ (W l)
    let Q := cellKernelMatrix L K Ω (fun c z ↦ gaugeAverageKernel L N K F K Ω W c z σ)
    let J := {x : X × κ // x.1 ∈ (univ : Finset X)}
    let R := multiscaleLandauProjection univ L K Ω U Q a
    let D := (torusDiffMatrix U).submatrix id (Subtype.val : J → X × κ)
    let hw := fun x ↦ layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
    let E := ScaledSupData.ofScale (fun q : J ↦ w q.1.1) (fun _ ↦ hw _) 0
      (fun j ↦ w j.1.1) (fun _ ↦ (hw _).le) 1 D.mulVecLin
    let Y : ScaledSupData ℂ J Empty ℂ := ScaledSupData.ofScale
      (fun q ↦ w q.1.1) (fun _ ↦ hw _) 2 0 (fun _ ↦ le_rfl) 0 0
    ∀ {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
      (Z : P → FineField ι A L N K) (f : P → J → ℂ)
      (R₀ : P → (i : ℕ) → (ι → ZMod (towerSize L N i)) → unitary A)
      (x₁ r : P → ℝ) (S : Set P),
    let g := fun t ↦ ofFun Y (f t)
    let size := fun t ↦ x₁ t + 2 * (∑ i, ‖p i‖) * r t + ‖g t‖
    let B := ∑ i, ‖(b i : A)‖
    let s := fun (l : ScaledSup E) (x : X) ↦
      let y := b.equivFun.symm (fun i ↦ (toFun l ⟨(x, i), mem_univ x⟩).re)
      (⟨y, (htr y.2).1⟩ : selfAdjoint A)
    let u := fun l x ↦ selfAdjoint.expUnitary (-s l x)
    let W' := fun t l ↦ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (u l) (twistField W (Z t))
    let out := fun t l j ↦ Unitary.argSelfAdjoint (W' t l j * (W j)⁻¹)
    let T := fun t l ↦ towerNormalizerQuotient F W (u l) (twistField W (Z t))
    let ball := closedBall (0 : ScaledSup E) α
    let sol := fun t l ↦ l ∈ ball ∧ star (toFun l) = toFun l ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, T t l i z = R₀ t i z) ∧
      R *ᵥ (fun q ↦ p q.1.2 (backgroundDivergence (Pi.single · 1) W (out t l) q.1.1)) = f t
    (∀ t ∈ S, 0 ≤ x₁ t ∧ 0 ≤ r t ∧ x₁ t + r t + ‖g t‖ ≤ c ∧
      (∀ l, (Z t l : A) ∈ 𝔤) ∧
      (∀ l, w l.site * ‖(Z t l : A)‖ ≤ x₁ t) ∧
      (∀ x, w x ^ 2 * ‖backgroundDivergence (Pi.single · 1) W (Z t) x‖ ≤ x₁ t) ∧
      R *ᵥ f t = f t ∧ star (f t) = f t ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        R₀ t i z ∈ (Matrix.specialUnitaryGroup.toUnitary (n := n)).range) ∧
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, ‖(R₀ t i z : A) - 1‖ ≤ r t) →
    ∃ (l : P → J → ℂ) (V : P → FineField ι A L N K), ∀ t ∈ S,
      let m := ofFun E (l t)
      sol t m ∧ (∀ y, sol t y → y = m) ∧ ‖m‖ ≤ size t / η ∧ V t = out t m ∧
      (∀ j, (V t j : A) ∈ 𝔤) ∧ twistField W (V t) = W' t m ∧
      (∀ j, w j.site * ‖(V t j : A)‖ ≤ 2 * (x₁ t + B * ‖m‖)) ∧
      (AnalyticAt ℝ Z t → AnalyticAt ℝ f t →
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, AnalyticAt ℝ (fun d ↦ (R₀ d i z : A)) t) →
        AnalyticWithinAt ℝ l S t ∧ AnalyticWithinAt ℝ V S t) := by
  classical
  have h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A := fun _ hy ↦ (htr hy).1
  have hreal (u i j) :
      starRingEnd ℂ ((σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i) =
        (σ u : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i := by
    have hj : star (b j : A) = (b j : A) := (htr (b j).2).1
    rw [hU, starRingEnd_apply, ← hp, ← unitaryConj_star, hj]
  obtain ⟨η, hη, ε₁, hε₁, α₁, hα₁, δ₁, hδ₁, ϱ₁, ν₁, step⟩ :=
    existsUnique_normalisedLandauStep_of_regular (ι := ι) b htr hge p hp hpb σ hCσ hσ hU hL ha
  obtain ⟨η', hη', δ₂, hδ₂, ε₂, hε₂, ϱ₂, ν₂, iter⟩ :=
    exists_normalisedLandauStep_contraction (ι := ι) b h𝔤 p hp hpb σ hCσ hσ hreal hL ha
  obtain ⟨ν₃, ϱ₃, ε₃, hε₃, τ₃, hτ₃, δ₃, hδ₃, normal⟩ :=
    exists_normalisedLandauStep_specialUnitary_bounds (ι := ι) b htr p hpb σ
      (exists_tracelessCoordinates_unitaryConj b htr hge p hpb σ hU) hreal hL hδ₂ hη'
  obtain ⟨ν₄, ϱ₄, ε₄, hε₄, τ₄, hτ₄, δ₄, hδ₄, output⟩ :=
    exists_analyticAt_normalisedLandauStep_output (ι := ι) A hL
  let τ := min τ₃ (min τ₄ 1)
  let δ := min (min δ₁ δ₂) (min δ₃ δ₄)
  obtain ⟨c, hc, α, hα, hα₀, small⟩ := exists_threshold_normalisedLandauStep_uniform
    (show 0 ≤ ∑ i, ‖(b i : A)‖ by positivity) (show 0 ≤ ∑ i, ‖p i‖ by positivity) hη hη'
    (show 0 < min α₁ (min η' τ₃) by positivity) (show 0 < δ by unfold δ; positivity)
    (show 0 < τ by unfold τ; positivity)
  refine ⟨c, hc, α, hα, η, hη, min (min ε₁ ε₂) (min ε₃ ε₄), by positivity,
    max (max ϱ₁ ϱ₂) (max ϱ₃ ϱ₄), max (max ν₁ ν₂) (max ν₃ ν₄), ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg hΩ X U₀ H β W hβ hε hreg F w U Q J R D hw E Y P _ _ _
    Z f R₀ x₁ r S g size B s u W' out T ball sol adm
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩ :=
    (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hN)
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃, hϱ₄⟩ :=
    (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hϱ)
  obtain ⟨⟨he₁, he₂⟩, he₃, he₄⟩ :=
    (and_congr le_min_iff le_min_iff).mp (le_min_iff.mp hε)
  have hW (l) : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)) :=
    fun _ hy ↦ hge (Matrix.unitary_mul_mul_star_mem_tracelessSelfAdjoint (W l) (htr hy))
  have hpl := norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
    NeZero.one_le hε₂.le (fun _ _ ↦ he₂) hreg
  obtain ⟨Φ, hΦ⟩ := iter N K hN₂ Ω F W hg.isMultiscaleGeometry hΩ
    isContourChoice_contourFamily
    (fun j _ hj x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      hϱ₂ (by positivity)) (hg.separated j hj x hx y hy))
    hW (fun l ↦ hU (W l)) hpl
  let Ψ := fun t ↦ Φ (Z t) (R₀ t) (g t)
  have bounds (t) (ht : t ∈ S) :=
    small (x₁ t) (r t) ‖g t‖ (adm t ht).1 (adm t ht).2.1 (norm_nonneg _) (adm t ht).2.2.1
  have existsSol (t) (ht : t ∈ S) : ∃ l, sol t l ∧ ‖l‖ ≤ size t / η ∧
      (∀ j, (out t l j : A) ∈ 𝔤) ∧ twistField W (out t l) = W' t l ∧
      ∀ j, w j.site * ‖(out t l j : A)‖ ≤ 2 * (x₁ t + B * ‖l‖) := by
    obtain ⟨hx, hr, _, hZ, hwZ, hdZ, hf, hfr, hR, hdist⟩ := adm t ht
    obtain ⟨hd, _, hsmall, _, _, hsize⟩ := bounds t ht
    obtain ⟨l, ⟨hl, hlr, hlη, hq, V, hV, he, hn, hv⟩, _⟩ :=
      step hN₁ hϱ₁ hg hΩ U₀ H β hβ he₁ hreg (Z t) (g t) α (x₁ t) (r t) (R₀ t)
        hα.le (le_of_le_min_left hα₀) hx hr (hd.trans_le ((min_le_left _ _).trans
          (min_le_left _ _))) hsmall hZ hwZ hdZ hf hfr hR hdist
    have eq : out t l = V := by
      funext j
      change twistField W V = W' t l at he
      unfold out
      rw [← he, twistField, mul_inv_cancel_right]
      apply argSelfAdjoint_expUnitary
      have ha' : 1 ≤ w j.site := one_le_pow₀ (Nat.one_le_cast.mpr (NeZero.pos L))
      have hB : 0 ≤ B := by unfold B; positivity
      have h' : 2 * (x₁ t + B * α) ≤ 1 :=
        le_of_le_min_right (le_of_le_min_right hsize)
      exact ((le_mul_of_one_le_left (norm_nonneg _) ha').trans (hn j)).trans_lt (by
        linarith only [h', Real.pi_gt_three, mul_le_mul_of_nonneg_left
          (mem_closedBall_zero_iff.mp hl) hB])
    refine ⟨l, ⟨hl, hlr, hq, ?_⟩, hlη, ?_⟩
    · rw [eq]
      exact hv
    · rw [eq]
      exact ⟨hV, he, hn⟩
  choose! l hl using existsSol
  let V := fun t ↦ out t (l t)
  have hc' (t) (ht : t ∈ S) :=
    let ha := adm t ht
    let hb := bounds t ht
    let hz := ha.2.2.2.2
    hΦ (Z t) (R₀ t) (g t) α (x₁ t) (r t) hα.le
      (le_of_le_min_left (le_of_le_min_right hα₀)) ha.1 ha.2.1
      (hb.1.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hb.2.2.2.1
      hz.1 hz.2.1 hz.2.2.2.2.2 (by
        obtain ⟨_, _, _, hZ, hwZ, _, _, _, hR, hdist⟩ := adm t ht
        obtain ⟨hd, hsmall, _, _, _, _⟩ := bounds t ht
        let A₁ : LatticeLink X ι → tracelessSelfAdjoint n := fun j ↦ ⟨Z t j, htr (hZ j)⟩
        let V₀ : LevelField ι n L N K := fun j ↦ Matrix.specialUnitaryGroup.expTracelessPart
          (Matrix.tracelessToSelfAdjoint n (A₁ j)) * U₀ j
        have heq : toUnitaryLevelField V₀ = gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) (Matrix.specialUnitaryGroup.toUnitary ∘
              (1 : X → SU)) (twistField W (Z t)) := by
          rw [show Matrix.specialUnitaryGroup.toUnitary ∘ (1 : X → SU) = 1 from
            funext fun _ ↦ map_one _, gaugeTransform_one]
          exact toUnitaryLevelField_expTracelessPart_mul U₀ A₁
        have hh := normal hN₃ hϱ₃ hg hΩ H β U₀ V₀ W (Z t) 1 α hβ he₃ rfl hreg heq hW
          (fun j ↦ (hwZ j).trans (le_of_le_min_left hsmall))
          (le_of_le_min_right (le_of_le_min_right hα₀))
        obtain ⟨_, lip⟩ := hh.2 (R₀ t) hR (fun i hi z hz ↦
          (hdist i hi z hz).trans_lt (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
        exact lip)
  have fix (t) (ht : t ∈ S) (y) (hy : sol t y) : Ψ t y = y :=
    ((hc' t ht).2 y hy.1).1 hy.2.1 hy.2.2.1 hy.2.2.2
  have uniq (t) (ht : t ∈ S) (y) (hy : y ∈ ball) (he : Ψ t y = y) : y = l t := by
    have hu : ‖Ψ t y - Ψ t (l t)‖ ≤ 1 / 2 * ‖y - l t‖ :=
      (hc' t ht).1 y hy _ (hl t ht).1.1
    rw [he, fix t ht _ (hl t ht).1] at hu
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hu]))
  refine ⟨fun t ↦ toFun (l t), V, ?_⟩
  intro t ht m
  obtain ⟨hs, hlη, htrV, he, hn⟩ := hl t ht
  refine ⟨hs, fun y hy ↦ uniq t ht y hy.1 (fix t ht y hy), hlη, rfl, htrV, he, hn, ?_⟩
  intro hZ hf hR
  obtain ⟨hd, hsmall, _, _, hint, hsize⟩ := bounds t ht
  obtain ⟨_, _, _, _, hwZ, _, _, _, _, hdist⟩ := adm t ht
  let := NormedSpace.restrictScalars ℝ ℂ (ScaledSup E)
  let := IsScalarTower.restrictScalars ℝ ℂ (ScaledSup E)
  let j := (equiv E).toContinuousLinearMap.restrictScalars ℝ
  let k := (equiv E).symm.toContinuousLinearMap.restrictScalars ℝ
  let q := (t, l t)
  have hcoord : AnalyticAt ℝ (fun d : P × ScaledSup E ↦ toFun d.2) q :=
    (j.analyticAt _).comp analyticAt_snd
  have hsyn : AnalyticAt ℝ (fun d : P × ScaledSup E ↦ s d.2) q :=
    analyticAt_selfAdjoint_synthesis b h𝔤 hcoord
  have hB : 0 ≤ B := by unfold B; positivity
  have hwV (e) : w e.site * ‖(V t e : A)‖ ≤ τ₄ := by
    refine (hn e).trans (le_trans ?_ (le_of_le_min_left (le_of_le_min_right hsize)))
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hs.1) hB)) zero_le_two
  obtain ⟨hout, herr⟩ := output hN₄ hϱ₄ hg hΩ W hβ he₄ hreg
    (fun d : P × ScaledSup E ↦ Z d.1) (fun d ↦ s d.2) (fun d ↦ R₀ d.1) q (V t) he
    (fun e ↦ (hwZ e).trans (le_of_le_min_left (le_of_le_min_right hsmall))) hwV hs.2.2.1
    (fun i hi z hz ↦ (hdist i hi z hz).trans_lt
      (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    (hZ.comp analyticAt_fst) hsyn (fun i hi z hz ↦
      (hR i hi z hz).comp (g := fun d ↦ (R₀ d i z : A)) (f := Prod.fst) (x := q) analyticAt_fst)
  have hΨ : AnalyticAt ℝ (fun d : P × ScaledSup E ↦ Ψ d.1 d.2) q :=
    (k.analyticAt _).comp (((hc' t ht).2 _ hs.1).2 (x := q)
      (fun d ↦ Z d.1) (fun d ↦ R₀ d.1) (fun d ↦ g d.1) Prod.snd rfl hcoord
      (hf.comp analyticAt_fst) hout herr)
  have hball : ball ∈ 𝓝 (l t) := closedBall_mem_nhds_of_mem
    (mem_ball_zero_iff.mpr (hlη.trans_lt hint))
  have han : AnalyticWithinAt ℝ l S t := hΨ.analyticWithinAt_fixedPoint (fix t ht _ hs) hball
    (c := 1 / 2) (by norm_num)
    (Filter.eventually_of_mem hball fun y hy ↦ (hc' t ht).1 y hy _ hs.1)
    (Filter.eventually_of_mem self_mem_nhdsWithin uniq)
  exact ⟨(j.analyticAt _).comp_analyticWithinAt han,
    hout.comp₂_analyticWithinAt (f := id) (g := l) analyticAt_id.analyticWithinAt han⟩

end LatticeGauge.LargeField
