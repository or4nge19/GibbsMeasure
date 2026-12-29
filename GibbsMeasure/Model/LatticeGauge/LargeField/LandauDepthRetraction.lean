/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRegularity
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthDatum
public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation

/-!
# Criticality on the full fibre of the new averages

A relatively normalised gauge change preserves each retained coordinate
and the plaquette action. At a fixed point, a local choice into the slice
therefore transfers criticality and local minimality to the full fibre.
Only differentiability within that fibre at the point is used.
-/

@[expose] public section

open Finset Filter Topology

namespace LatticeGauge.LargeField

variable {ι A E : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {L N K M : ℕ} [NeZero L] [NeZero N]
  {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

local notation "X" => ι → ZMod (towerSize L N K)

/-- A finest retained bond has no inner endpoint. Thus a missing endpoint at that
level lies outside the first domain, where the boundary gauge is fixed. -/
theorem levelGaugeN_eq_one_of_exterior
    (hΩ : IsDomainSequence L N K M ϱ Ω) (w : X → unitary A) (ho : ∀ z ∉ Ω 0, w z = 1)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) (z : ι → ZMod (towerSize L N i))
    (hz : z = b.1.site ∨ z = b.1.target (Pi.single · 1)) (hi : (i : ℕ) = K)
    (hn : z ∉ levelSites L N K Ω i) : levelGaugeN A L N K w i z = 1 := by
  have hinner : z ∉ levelInnerSites L N K Ω i := by
    rcases hz with rfl | rfl
    · exact (mem_retainedBonds.mp b.2).2.1
    · exact (mem_retainedBonds.mp b.2).2.2
  obtain rfl : i = Fin.last K := Fin.ext hi
  change levelGaugeN A L N K w K z = 1
  rw [levelGaugeN_self]
  apply ho
  intro h
  have hs := mem_levelSites_towerIndex_iff hΩ le_rfl z
  have ht := mem_levelInnerSites_towerIndex_iff hΩ le_rfl z
  rw [towerIndex_self, Nat.sub_self] at hs ht
  exact hn (hs.mpr ⟨h, Nat.eq_zero_of_not_pos fun p ↦ hinner (ht.mpr ⟨h, p⟩)⟩)

/-- A local gauge choice into a slice suffices for both variational tests.
The chart can in particular take values in a proper real colour space.
On a proper root the gauge fixes exterior sites. No size hypothesis is needed. -/
theorem isCriticalConfiguration_iff_of_relative_normaliser_on
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W : LatticeLink X ι → unitary A) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Y : E → FineField ι A L N K) (C s : Set E) (hsC : s ⊆ C)
    (x : E) (hxC : x ∈ C) (r : E → E) (hx : r x = x) :
    let V := fun y ↦ twistField W (Y y)
    let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (V y)
    let Q := fun y (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i (Y y) b.1
    let B := {y | Q y = Q x}
    DifferentiableWithinAt ℝ r (C ∩ B) x →
    (∀ᶠ y in 𝓝[C ∩ B] x, r y ∈ s ∧ ∃ w : X → unitary A,
      V (r y) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w (V y) ∧
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, towerNormalizerQuotient F W w (V y) i z = 1) ∧
      ∀ z ∉ Ω 0, w z = 1) →
    (IsCriticalConfiguration id S Q s (Q x) x ↔ IsCriticalConfiguration id S Q C (Q x) x) ∧
    (IsLocalMinOn S (s ∩ B) x ↔ IsLocalMinOn S (C ∩ B) x) := by
  intro V S Q B hd hr
  have he : ∀ᶠ y in 𝓝[C ∩ B] x, r y ∈ s ∩ B ∧ S (r y) = S y := by
    filter_upwards [hr, self_mem_nhdsWithin] with y hy hB
    obtain ⟨hs, w, hw, hn, ho⟩ := hy
    refine ⟨⟨hs, Eq.trans ?_ (show Q y = Q x from hB.2)⟩, ?_⟩
    · funext i b
      have ha := towerNewAverage_gaugeTransform_eq_of_relative_normalizer F W hΩ hϱ hF
        w (V y) hn (levelGaugeN_eq_one_of_exterior hΩ w ho) i b
      rw [← hw] at ha
      exact congrArg (fun u ↦ Unitary.argSelfAdjoint (u * (levelFieldN A L N K W i b.1)⁻¹)) ha
    · unfold S
      rw [hw, plaquetteAction_gaugeTransform_of_trace _ τ hτ]
  have hs : x ∈ s := hx ▸ (hr.self_of_nhdsWithin (show x ∈ C ∩ B from ⟨hxC, rfl⟩)).1
  refine ⟨⟨?_, fun h ↦ h.mono hsC hs⟩,
    ⟨?_, fun h ↦ h.mono (Set.inter_subset_inter hsC Set.Subset.rfl)⟩⟩
  · intro h
    refine ⟨hxC, rfl, fun γ hγ hB hγd ↦ ?_⟩
    change DifferentiableAt ℝ γ 0 at hγd
    have hm : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ C ∩ B := hB
    have ht : Tendsto γ (𝓝 0) (𝓝[C ∩ B] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨hγ ▸ hγd.continuousAt.tendsto, hm⟩
    have hc := hd.hasFDerivWithinAt.comp_hasDerivAt_of_eq 0 hγd.hasDerivAt hm hγ.symm
    have hh := h.2.2 (r ∘ γ) (by rw [Function.comp_apply, hγ, hx])
      ((ht.eventually he).mono fun _ hy ↦ hy.1) hc.differentiableAt
    exact hh.congr_of_eventuallyEq ((ht.eventually he).mono fun _ hy ↦ hy.2.symm)
  · intro h
    have ht₀ : Tendsto r (𝓝[C ∩ B] x) (𝓝 (r x)) := hd.continuousWithinAt
    rw [hx] at ht₀
    have ht : Tendsto r (𝓝[C ∩ B] x) (𝓝[s ∩ B] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht₀, he.mono fun _ hy ↦ hy.1⟩
    have hh : ∀ᶠ y in 𝓝[s ∩ B] x, S x ≤ S y := h
    exact ((ht.eventually hh).and he).mono fun _ hy ↦ hy.1.trans_eq hy.2.2

/-- A local gauge choice into a slice suffices for both variational tests.
The chart can in particular take values in a proper real colour space.
The gauge need only exist pointwise, with relative normalisation at retained sites. -/
theorem isCriticalConfiguration_iff_of_relative_normaliser
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hroot : Ω 0 = univ)
    (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (W : LatticeLink X ι → unitary A) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (Y : E → FineField ι A L N K) (s : Set E) (x : E) (r : E → E) (hx : r x = x) :
    let V := fun y ↦ twistField W (Y y)
    let S := fun y ↦ plaquetteAction (Pi.single · 1) τ P (V y)
    let Q := fun y (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord F W i (Y y) b.1
    let B := {y | Q y = Q x}
    DifferentiableWithinAt ℝ r B x →
    (∀ᶠ y in 𝓝[B] x, r y ∈ s ∧ ∃ w : X → unitary A,
      V (r y) = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) w (V y) ∧
      ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, towerNormalizerQuotient F W w (V y) i z = 1) →
    (IsCriticalConfiguration id S Q s (Q x) x ↔
      IsCriticalConfiguration id S Q Set.univ (Q x) x) ∧
    (IsLocalMinOn S (s ∩ B) x ↔ IsLocalMinOn S B x) := by
  intro V S Q B hd hr
  have h := isCriticalConfiguration_iff_of_relative_normaliser_on hΩ hϱ hF W τ hτ P Y
    Set.univ s (Set.subset_univ _) x (Set.mem_univ _) r hx
  simp only [Set.univ_inter] at h
  apply h hd
  filter_upwards [hr] with y hy
  obtain ⟨hs, w, hw, hn⟩ := hy
  exact ⟨hs, w, hw, hn, fun z hz ↦ (hz (hroot.symm ▸ mem_univ z)).elim⟩

end LatticeGauge.LargeField
