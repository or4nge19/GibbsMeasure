/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeCone
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeDisk

/-!
# The local log of the normaliser quotient on retained sites

The site scale controls both the incoming links and differences of gauge directions.
This file gives a single small ball for a prescribed branch and Lipschitz constant,
before choosing the geometry, background and parameter space.
-/

@[expose] public section

open Finset Complex Metric NormedSpace

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]

/-- At every retained site the logarithm stays on the prescribed branch and
has the physical mean as its linear approximation, uniformly in depth. -/
theorem exists_norm_localLog_towerNormalizerQuotient_sub_le_of_levelSites
    (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A] [Nontrivial A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {δ η B : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hB : 0 ≤ B) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ τ > 0,
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω →
    ∀ {E : Type*} [NormedAddCommGroup E],
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Y : FineField ι A L N K) (s : E → (ι → ZMod (towerSize L N K)) → selfAdjoint A),
    let D := gaugeDirection (Pi.single · 1) U
    let T := fun l ↦ towerNormalizerQuotient contourFamily U
      (fun x ↦ selfAdjoint.expUnitary (-s l x)) (twistField U Y)
    let r := fun l i y ↦ I • localLog ℂ A (T l i y : A)
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    (∀ l, layerScale L K Ω l.site * ‖(Y l : A)‖ ≤ τ) →
    s 0 = 0 → (∀ l m x, ‖(s l x : A) - (s m x : A)‖ ≤ B * ‖l - m‖) →
    (∀ l m (e : LatticeLink (ι → ZMod (towerSize L N K)) ι), layerScale L K Ω e.site *
      ‖(D (s l) e : A) - (D (s m) e : A)‖ ≤ B * ‖l - m‖) →
    ∀ l ∈ closedBall (0 : E) τ, ∀ j ≤ K, ∀ y ∈ levelSites L N K Ω j,
      ‖(T l j y : A) - 1‖ < δ ∧ ∀ m ∈ closedBall (0 : E) τ,
        ‖r m j y - r l j y - (towerGaugeAverage contourFamily U j (s m - s l) y : A)‖ ≤
          η * ‖m - l‖ := by
  obtain ⟨ν, ϱ₀, ε, hε, t, ht, H, hH, hc⟩ :=
    exists_towerNewAverage_and_gaugeAverage_bounds_of_levelSites (ι := ι) A hL
  have hb : 0 < B + 1 := by positivity
  obtain ⟨a, ha, disk⟩ := exists_norm_localLog_towerNormalizerQuotient_sub_le_of_cone
    (ι := ι) A hH hδ (div_pos hη hb)
  let τ := min t (a / (B + 1))
  have hτ : 0 < τ := by unfold τ; positivity
  have hτa : (B + 1) * τ ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ hb).mp (min_le_right _ _)
  have hta : τ ≤ a := (le_mul_of_one_le_left hτ.le (by linarith : 1 ≤ B + 1)).trans hτa
  refine ⟨ν, ϱ₀, ε, hε, τ, hτ, ?_⟩
  intro N K M _ ϱ Ω hN hϱ hg E _ U Y s D T r hU hY hzero hs hD l hl j hj y hy
  have cone := hc hN hϱ hg U Y τ hτ.le (min_le_left _ _) hU hY j hj y hy
  have hla : B * ‖l‖ ≤ a := (mul_le_mul (by linarith : B ≤ B + 1)
    (mem_closedBall_zero_iff.mp hl) (norm_nonneg l) hb.le).trans hτa
  have hω (x) : ‖(s l x : A)‖ ≤ a := by
    simpa [hzero] using (hs l 0 x).trans (by rw [sub_zero]; exact hla)
  have hdω (e : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      layerScale L K Ω e.site * ‖(D (s l) e : A)‖ ≤ a := by
    simpa [hzero] using (hD l 0 e).trans (by rw [sub_zero]; exact hla)
  have run (m : E) (d : ℝ) (hd : 0 < d) (hda : d ≤ 2 * a) (hm : B * ‖m - l‖ ≤ d) :
      ‖(T l j y : A) - 1‖ < δ ∧
        ‖r m j y - r l j y - (towerGaugeAverage contourFamily U j (s m - s l) y : A)‖ ≤
          η / (B + 1) * d := by
    have hh := disk hL isContourChoice_contourFamily U (twistField U Y) j y (s l)
      (s m - s l) d hj hd hda hω (fun x ↦ (hs m l x).trans hm)
    rw [add_sub_cancel] at hh
    apply hh
    intro i hji hi z hz c g v n hn γ hγ
    obtain ⟨⟨u, hu, hu'⟩, h⟩ := cone i hji hi z hz n hn γ hγ
    refine ⟨⟨u, hu, hu'.trans ?_⟩, h _ a ha.le hdω, h _ d hd.le ?_⟩
    · have hH₀ : 0 ≤ H := zero_le_one.trans hH
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hta hH₀) (by positivity)
    · intro e
      rw [map_sub]
      exact (hD m l e).trans hm
  refine ⟨(run l a ha (by linarith) (by simpa using ha.le)).1, fun m hm ↦ ?_⟩
  by_cases he : m = l
  · subst m
    simp
  have hd := norm_sub_pos_iff.mpr he
  have hml : ‖m - l‖ ≤ 2 * τ := (norm_sub_le _ _).trans
    ((add_le_add (mem_closedBall_zero_iff.mp hm) (mem_closedBall_zero_iff.mp hl)).trans_eq
      (two_mul _).symm)
  have hda : (B + 1) * ‖m - l‖ ≤ 2 * a := by
    refine (mul_le_mul_of_nonneg_left hml hb.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hτa zero_le_two
  exact (run m _ (mul_pos hb hd) hda (by gcongr; linarith)).2.trans_eq
    (by rw [← mul_assoc, div_mul_cancel₀ _ hb.ne'])

end LatticeGauge
