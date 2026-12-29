/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.InnerLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistPremiseWitness

/-!
# The unit extension of a gauge transform and the regularity class of a smaller tower

T. Bałaban, CMP 102 (1985) 277, §F, (145)–(151): a field equal to `u · U` on the links meeting `Q`
and close to `1` everywhere lies in the class of a smaller tower at an enlarged cap.

* `layer_le_layer_of_subset_of_pos`: the first domain does not count for the layer;
* `mem_domainRegularSet_plaquetteDivergence_of_eqOn_meets`: the class at the enlarged cap.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- If `Ω'_j ⊆ Ω_j` for `1 ≤ j ≤ k`, the `Ω'`-layer of a site is at most its `Ω`-layer. -/
theorem layer_le_layer_of_subset_of_pos {V : Type*} [DecidableEq V] {k : ℕ}
    {Ω Ω' : ℕ → Finset V} (h : ∀ j, 0 < j → j ≤ k → Ω' j ⊆ Ω j) (x : V) :
    Multiscale.layer k Ω' x ≤ Multiscale.layer k Ω x := by
  unfold Multiscale.layer
  rcases Nat.eq_zero_or_pos (Nat.findGreatest (fun j ↦ x ∈ Ω' j) k) with h0 | h0
  · rw [h0]
    exact Nat.zero_le _
  · exact Nat.le_findGreatest (Nat.findGreatest_le k)
      (h _ h0 (Nat.findGreatest_le k) (Nat.findGreatest_of_ne_zero rfl h0.ne'))

/-- **The unit extension at an enlarged cap** (CMP 102b §F, (145)–(151)): if `U` is in the class
of `Ω` at `ε₀ ≥ 0`, `Ω'_j ⊆ Ω_j` (`j ≥ 1`), `W = u · U` on the links meeting `Q`, every link of `W`
is within `h` of `1` and the observations of positive `Ω'`-layer read only links meeting `Q`, then
`W` is in the class of `Ω'` at every `ε ≥ ε₀` with `4 h < ε` and `|ι| · 2 · 4 h < ε`. -/
theorem mem_domainRegularSet_plaquetteDivergence_of_eqOn_meets {X ι A : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A] (e : ι → X) {L k : ℕ}
    (hL : 1 ≤ L) {Ω Ω' : ℕ → Finset X} (hΩ : ∀ j, 0 < j → j ≤ k → Ω' j ⊆ Ω j) {Q : Set X}
    (hp : ∀ p : LatticePlaquette X ι, 0 < plaquetteLayer e k Ω' p →
      ∀ l ∈ p.links e, l.Meets e Q)
    (hl : ∀ l : LatticeLink X ι, 0 < linkLayer e k Ω' l → ∀ p : LatticePlaquette X ι,
      l ∈ p.links e → ∀ l' ∈ p.links e, l'.Meets e Q)
    {ε₀ ε h : ℝ} (hε₀ : 0 ≤ ε₀) (hε : ε₀ ≤ ε) (h4 : 4 * h < ε)
    (h8 : Fintype.card ι * (2 * (4 * h)) < ε) (u : X → unitary A)
    {U W : LatticeLink X ι → unitary A}
    (hU : U ∈ domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω k
      Set.univ)
    (hW : ∀ l, l.Meets e Q → W l = gaugeTransform LatticeLink.site (LatticeLink.target e) u U l)
    (hh : ∀ l, ‖((W l : unitary A) : A) - 1‖ ≤ h) :
    W ∈ domainRegularSet e (plaquetteDivergence e 1) L (fun _ ↦ ε) (fun _ ↦ ε) Ω' k
      Set.univ := by
  have hlay (x : X) := layer_le_layer_of_subset_of_pos hΩ x
  have hs (a b : ℕ) (hab : a ≤ b) (r : ℕ) :
      ε₀ * levelSpacing L b ^ r ≤ ε * levelSpacing L a ^ r :=
    mul_le_mul hε (pow_le_pow_left₀ (levelSpacing_nonneg L b) (levelSpacing_anti hL hab) r)
      (pow_nonneg (levelSpacing_nonneg L b) r) (hε₀.trans hε)
  have hsp0 : levelSpacing L 0 = 1 := by rw [levelSpacing, pow_zero, inv_one]
  have hP (p : LatticePlaquette X ι) :
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ 4 * h :=
    norm_plaquetteHolonomy_sub_one_le_four_mul e W hh p
  refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
  · change ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ <
      ε * levelSpacing L (plaquetteLayer e k Ω' p) ^ 2
    rcases Nat.eq_zero_or_pos (plaquetteLayer e k Ω' p) with h0 | h0
    · rw [h0, hsp0, one_pow, mul_one]
      exact (hP p).trans_lt h4
    · have hc : plaquetteHolonomy e W p =
          plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) p :=
        plaquetteHolonomy_congr_of_links fun l hl ↦ hW l (hp p h0 l hl)
      have hle : plaquetteLayer e k Ω' p ≤ plaquetteLayer e k Ω p :=
        max_le_max (max_le_max (hlay _) (hlay _)) (max_le_max (hlay _) (hlay _))
      have hb := hU.1 p (LatticePlaquette.meets_univ e p)
      rw [hc, norm_plaquetteHolonomy_gaugeTransform_sub_one]
      exact hb.trans_le (hs _ _ hle 2)
  · change ‖plaquetteDivergence e 1 W l‖ < ε * levelSpacing L (linkLayer e k Ω' l) ^ 3
    rcases Nat.eq_zero_or_pos (linkLayer e k Ω' l) with h0 | h0
    · rw [h0, hsp0, one_pow, mul_one]
      have hh0 : 0 ≤ 4 * h := by linarith [norm_nonneg (((W l : unitary A) : A) - 1), hh l]
      exact (norm_plaquetteDivergence_le_of_meets e hh0 W l fun p _ _ ↦ hP p).trans_lt h8
    · have hc : plaquetteDivergence e 1 W l = plaquetteDivergence e 1
          (gaugeTransform LatticeLink.site (LatticeLink.target e) u U) l :=
        plaquetteDivergence_congr_of_links e 1 fun p hp l' hl' ↦ hW l' (hl l h0 p hp l' hl')
      have hle : linkLayer e k Ω' l ≤ linkLayer e k Ω l := max_le_max (hlay _) (hlay _)
      have hb := hU.2 l (Or.inl (Set.mem_univ _))
      rw [hc, norm_plaquetteDivergence_gaugeTransform]
      exact hb.trans_le (hs _ _ hle 3)

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.mem_domainRegularSet_plaquetteDivergence_of_eqOn_meets'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_domainRegularSet_plaquetteDivergence_of_eqOn_meets
