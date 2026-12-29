/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeSynthesis
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSlice
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthSliceTrace

/-!
# Interior points of a Landau chart

The covariant jet defines an open smallness condition even for infinite-dimensional
coefficients. At an interior fixed point only the derivative of the transformed
field on the admissible product is needed to test criticality.
-/

@[expose] public section

open Finset Filter Topology ScaledSup Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- Continuity of the weighted jet norm in the unweighted field topology.
The weights on values and covariant differences need not be related. -/
theorem continuous_norm_ofFun_covariantGradScaling {X ι A : Type*}
    [AddGroup X] [Fintype X] [Fintype ι] [CStarAlgebra A]
    (e : ι → X) (W : LatticeLink X ι → unitary A)
    {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l)
    {v : LatticeLink X ι × ι → ℝ} (hv : ∀ z, 0 ≤ v z) :
    Continuous fun y : LatticeLink X ι → selfAdjoint A ↦
      ‖ofFun (covariantGradScaling e W w hw v hv) (fun l ↦ (y l : A))‖ := by
  let S := covariantGradScaling e W w hw v hv
  have hc (l : LatticeLink X ι) : Continuous fun y : LatticeLink X ι → selfAdjoint A ↦
      (y l : A) := continuous_subtype_val.comp (continuous_apply l)
  have hd (z : LatticeLink X ι × ι) : Continuous fun y : LatticeLink X ι → selfAdjoint A ↦
      S.der (fun l ↦ (y l : A)) z :=
    ((unitaryConj (W ⟨z.1.site, z.2⟩)).continuous.comp
      (hc ⟨z.1.site + e z.2, z.1.dir⟩)).sub (hc z.1)
  simp only [ScaledSup.norm_def, toFun_ofFun, ScaledSupData.embed_apply]
  exact ((continuous_pi fun l ↦ continuous_const.smul (hc l)).prodMk
    (continuous_pi fun z ↦ continuous_const.smul (hd z))).norm

/-- At each link field the trace branch is common to all nearby pairs.
The neighbourhood is independent of the site potential. -/
theorem eventually_mem_iff_of_twistField_eq_gaugeTransform
    {X ι n : Type*} [AddCommGroup X] [Finite X] [Finite ι] [Fintype n] [DecidableEq n]
    {𝔤 : Submodule ℝ (Matrix n n ℂ)} (htr : 𝔤 ≤ tracelessSelfAdjoint n)
    (hge : tracelessSelfAdjoint n ≤ 𝔤) (e : ι → X)
    (W : LatticeLink X ι → unitary (Matrix n n ℂ))
    (x : LatticeLink X ι → selfAdjoint (Matrix n n ℂ)) :
    ∀ᶠ q in 𝓝 (x, x), ∀ g : X → selfAdjoint (Matrix n n ℂ),
      (∀ a, (g a : Matrix n n ℂ) ∈ 𝔤) →
      twistField W q.2 = gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun a ↦ selfAdjoint.expUnitary (-g a)) (twistField W q.1) →
      ((∀ j, (q.2 j : Matrix n n ℂ) ∈ 𝔤) ↔ ∀ j, (q.1 j : Matrix n n ℂ) ∈ 𝔤) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite ι
  let A := Matrix n n ℂ
  let Y := LatticeLink X ι → selfAdjoint A
  have h (j : LatticeLink X ι) : ∀ᶠ q : Y × Y in 𝓝 (x, x),
      Fintype.card n * ‖(q.2 j : A) - (q.1 j : A)‖ < 2 * Real.pi := by
    have hc : Continuous fun q : Y × Y ↦
        (Fintype.card n : ℝ) * ‖(q.2 j : A) - (q.1 j : A)‖ := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [Real.pi_pos]))
  filter_upwards [eventually_all.mpr h] with q hq g hg he
  exact mem_iff_of_twistField_eq_gaugeTransform htr hge e W g hg q.1 q.2 he hq

namespace LargeField

variable {ι A H : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {L N K M : ℕ} [NeZero L] [NeZero N]
  {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "X" => ι → ZMod (towerSize L N K)
local notation "Y" => FineField ι A L N K

/-- Restrict a jointly analytic family to a fixed forcing. The field domain
only has to contain a relative neighbourhood of the fixed point. -/
theorem isCriticalConfiguration_iff_of_analytic_relativeLandauStep
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W : LatticeLink X ι → unitary A) {C D : Set Y} {T : Set H}
    {x : Y} (hx : x ∈ C) (hD : D ∈ 𝓝[C] x) {f : H} (hf : f ∈ T)
    (div : Y → H) (r : Y × H → Y) (hr : AnalyticWithinAt ℝ r (D ×ˢ T) (x, f))
    (hfix : r (x, f) = x)
    (hs : ∀ᶠ y in 𝓝[C] x, r (y, f) ∈ C ∧ div (r (y, f)) = f ∧ ∃ u : X → unitary A,
      twistField W (r (y, f)) = gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) u (twistField W y) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
        towerNormalizerQuotient F W u (twistField W y) i z = 1) ∧ ∀ z ∉ Ω 0, u z = 1)
    (O : Set Y) (hO : O ∈ 𝓝[C] x) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette X ι)) :
    let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (twistField W y)
    let Q := fun y (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i y b.1
    let B := {y | Q y = Q x}
    let s := {y ∈ C | div y = f ∧ y ∈ O}
    (IsCriticalConfiguration id S Q s (Q x) x ↔ IsCriticalConfiguration id S Q C (Q x) x) ∧
    (IsLocalMinOn S (s ∩ B) x ↔ IsLocalMinOn S (C ∩ B) x) := by
  intro S Q B s
  let j := fun y : Y ↦ (y, f)
  have hj : AnalyticWithinAt ℝ j D x := analyticWithinAt_id.prod analyticWithinAt_const
  have hm : Set.MapsTo j D (D ×ˢ T) := fun _ hy ↦ ⟨hy, hf⟩
  have hd : DifferentiableWithinAt ℝ (r ∘ j) C x :=
    (hr.comp (f := j) hj hm).differentiableWithinAt.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset hD (Set.subset_insert _ _))
  have ht : Tendsto (r ∘ j) (𝓝[C] x) (𝓝 x) := by
    have hh := hd.continuousWithinAt.tendsto
    rwa [show (r ∘ j) x = x from hfix] at hh
  have htC : Tendsto (r ∘ j) (𝓝[C] x) (𝓝[C] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, hs.mono fun _ hy ↦ hy.1⟩
  apply isCriticalConfiguration_iff_of_relative_normaliser_on hΩ hϱ hF W τ hτ P id C s
    (fun _ hy ↦ hy.1) x hx (r ∘ j) hfix (hd.mono Set.inter_subset_left)
  apply Filter.Eventually.filter_mono (nhdsWithin_mono _ Set.inter_subset_left)
  filter_upwards [hs, htC hO] with y hy ho
  obtain ⟨hc, he, hu⟩ := hy
  exact ⟨⟨hc, he, ho⟩, hu⟩

end LargeField

end LatticeGauge
