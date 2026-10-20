/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.Marginal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The tree gauge: gauge fixing on a forest, without a ghost field

Let `G` carry a probability `ν` invariant under left and right multiplication (the Haar
probability of a compact group), and let a gauge field on a finite graph be distributed by the
product prior `ν^L`. A **rooted forest** in the graph is given by roots `R`, a parent `parent x`
and an edge `link x` joining `x` to its parent (in either orientation) for every non-root `x`,
with a rank strictly decreasing from a site to its parent. Its edges are `link '' Rᶜ`.

**Theorem** (`LatticeGauge.integral_eq_integral_treeGauge`). For every observable `F` invariant
under the gauge transformations equal to `1` on `R`,

  `∫ F(U) dν^L(U) = ∫ F(U with every forest edge set to 1) dν^L(U)`.

This is the Faddeev–Popov identity of the axial (tree) gauge, with the gauge-fixing
`δ`-functions `∏_{l ∈ forest} δ(U l)`: the right side integrates `F` against the image of `ν^L`
under resetting the forest edges to `1`. There is no ghost field and no Jacobian, because a
forest is fixed one edge at a time by a gauge transformation at a single new site, and product
Haar is invariant under it.

**One edge** (`map_gaugeTransform_eq_map_update`, `integral_eq_integral_update_one`). Let `u g`
be gauge transformations, measurable in `g`, sending the value `g` on the edge `l₀` to `1`. The
map `U ↦ u (U l₀) • U` sets `l₀` to `1`; its image of `ν^L` equals the image under
`U ↦ update U l₀ 1`. Resample `U l₀ = g` independently (`MeasureTheory.lintegral_lintegral_update`):
`u g • update U l₀ g = update (u g • U) l₀ 1`, and `u g` preserves `ν^L`. For `F` invariant under
every `u g`, `F (U) = F (u (U l₀) • U)`, whence `∫ F = ∫ F ∘ update · l₀ 1`.

**The forest.** Take a non-root `x` of least rank; its parent is a root, and the single-site
transformations at `x` fix the edge `link x` without moving `R`. After it, `F ∘ update · (link x) 1`
is invariant under the transformations equal to `1` on `R ∪ {x}`, and induction on the number of
non-roots fixes the rest of the forest.
-/

@[expose] public section

open MeasureTheory Function

namespace LatticeGauge

variable {L S G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Fintype L] [DecidableEq L] (src tgt : L → S)
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

/-- **Fixing one edge by a gauge transformation.** If the gauge transformations `u g`,
measurable in `g`, send the value `g` on the edge `l₀` to `1`, then the image of the product
prior under `U ↦ u (U l₀) • U` is its image under resetting `l₀` to `1`. -/
theorem map_gaugeTransform_eq_map_update {l₀ : L} {u : G → S → G}
    (hu : ∀ s, Measurable fun g ↦ u g s) (hu₀ : ∀ g, u g (src l₀) * g * (u g (tgt l₀))⁻¹ = 1) :
    (Measure.pi fun _ : L ↦ ν).map (fun U ↦ gaugeTransform src tgt (u (U l₀)) U) =
      (Measure.pi fun _ : L ↦ ν).map (update · l₀ 1) := by
  set P := Measure.pi fun _ : L ↦ ν
  have hgt : Measurable fun p : (L → G) × G ↦ gaugeTransform src tgt (u p.2) p.1 :=
    measurable_pi_iff.2 fun l ↦ (((hu _).comp measurable_snd).mul
      ((measurable_pi_apply l).comp measurable_fst)).mul ((hu _).comp measurable_snd).inv
  have hΦ : Measurable fun U : L → G ↦ gaugeTransform src tgt (u (U l₀)) U :=
    hgt.comp (measurable_id.prodMk (measurable_pi_apply l₀))
  have hupd : Measurable fun U : L → G ↦ update U l₀ (1 : G) := measurable_update_left
  have key (U : L → G) (g : G) :
      gaugeTransform src tgt (u (update U l₀ g l₀)) (update U l₀ g) =
        update (gaugeTransform src tgt (u g) U) l₀ 1 := by
    rw [update_self, gaugeTransform_update, hu₀]
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map hf hΦ, lintegral_map hf hupd]
  calc ∫⁻ U, f (gaugeTransform src tgt (u (U l₀)) U) ∂P
      = ∫⁻ U, ∫⁻ g, f (gaugeTransform src tgt (u (update U l₀ g l₀)) (update U l₀ g)) ∂ν ∂P :=
        (lintegral_lintegral_update (fun _ : L ↦ ν) l₀ (hf.comp hΦ)).symm
    _ = ∫⁻ U, ∫⁻ g, f (update (gaugeTransform src tgt (u g) U) l₀ 1) ∂ν ∂P := by simp_rw [key]
    _ = ∫⁻ g, ∫⁻ U, f (update (gaugeTransform src tgt (u g) U) l₀ 1) ∂P ∂ν :=
        lintegral_lintegral_swap (hf.comp (hupd.comp hgt)).aemeasurable
    _ = ∫⁻ _g, ∫⁻ U, f (update U l₀ 1) ∂P ∂ν := lintegral_congr fun g ↦
        (measurePreserving_gaugeTransform src tgt ν (u g)).lintegral_comp (hf.comp hupd)
    _ = ∫⁻ U, f (update U l₀ 1) ∂P := by rw [lintegral_const, measure_univ, mul_one]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Fixing one edge to `1` under the integral.** If the gauge transformations `u g`,
measurable in `g`, send the value `g` on the edge `l₀` to `1`, and `F` is invariant under all of
them, then `∫ F dν^L = ∫ F (update · l₀ 1) dν^L`. -/
theorem integral_eq_integral_update_one {l₀ : L} {u : G → S → G}
    (hu : ∀ s, Measurable fun g ↦ u g s) (hu₀ : ∀ g, u g (src l₀) * g * (u g (tgt l₀))⁻¹ = 1)
    {F : (L → G) → E} (hF : StronglyMeasurable F)
    (hFu : ∀ g U, F (gaugeTransform src tgt (u g) U) = F U) :
    ∫ U, F U ∂(Measure.pi fun _ : L ↦ ν) = ∫ U, F (update U l₀ 1) ∂(Measure.pi fun _ : L ↦ ν) := by
  set P := Measure.pi fun _ : L ↦ ν
  have hΦ : Measurable fun U : L → G ↦ gaugeTransform src tgt (u (U l₀)) U :=
    measurable_pi_iff.2 fun l ↦ ((((hu _).comp (measurable_pi_apply l₀)).mul
      (measurable_pi_apply l)).mul ((hu _).comp (measurable_pi_apply l₀)).inv)
  calc ∫ U, F U ∂P = ∫ U, F (gaugeTransform src tgt (u (U l₀)) U) ∂P := by simp_rw [hFu]
    _ = ∫ U, F U ∂(P.map fun U ↦ gaugeTransform src tgt (u (U l₀)) U) :=
        (integral_map hΦ.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ U, F U ∂(P.map (update · l₀ 1)) := by
        rw [map_gaugeTransform_eq_map_update src tgt ν hu hu₀]
    _ = ∫ U, F (update U l₀ 1) ∂P :=
        integral_map measurable_update_left.aemeasurable hF.aestronglyMeasurable

omit [DecidableEq L] in
open Classical in
/-- **The tree gauge (Faddeev–Popov identity of the axial gauge, without a ghost field).** Let
`R` be roots and `link x` an edge joining every non-root `x` to `parent x`, with
`rank (parent x) < rank x`; the edges `link '' Rᶜ` form a forest. For every strongly measurable
`F` invariant under the gauge transformations equal to `1` on `R`, integrating `F` against the
product prior equals integrating it with every forest edge set to `1`. -/
theorem integral_eq_integral_treeGauge [Finite S] (R : Set S) (parent : S → S) (link : S → L)
    (rank : S → ℕ)
    (hlink : ∀ x ∉ R, src (link x) = parent x ∧ tgt (link x) = x ∨
      src (link x) = x ∧ tgt (link x) = parent x)
    (hrank : ∀ x ∉ R, rank (parent x) < rank x) {F : (L → G) → E} (hF : StronglyMeasurable F)
    (hFu : ∀ u : S → G, (∀ r ∈ R, u r = 1) → ∀ U, F (gaugeTransform src tgt u U) = F U) :
    ∫ U, F U ∂(Measure.pi fun _ : L ↦ ν) =
      ∫ U, F (fun l ↦ if l ∈ link '' Rᶜ then 1 else U l) ∂(Measure.pi fun _ : L ↦ ν) := by
  obtain ⟨n, hn⟩ : ∃ n, (Rᶜ : Set S).ncard = n := ⟨_, rfl⟩
  induction n generalizing R F with
  | zero =>
    rw [Set.ncard_eq_zero] at hn
    simp [hn]
  | succ n ih =>
    obtain ⟨x, hx, hxmin⟩ := Set.exists_min_image (Rᶜ : Set S) rank (Set.toFinite _)
      ((Set.ncard_pos).1 (hn ▸ n.succ_pos))
    have hx : x ∉ R := hx
    have hpx : parent x ∈ R := by
      by_contra h
      exact (hrank x hx).not_ge (hxmin _ h)
    have hpx_ne : parent x ≠ x := fun h ↦ hx (h ▸ hpx)
    -- the single-site gauge transformations at `x` that fix the edge `link x`
    let c : G → G := fun g ↦ if tgt (link x) = x then g else g⁻¹
    have hc : Measurable c := by
      by_cases h : tgt (link x) = x
      · simp only [c, h, ite_true]; exact measurable_id'
      · simp only [c, h, ite_false]; exact measurable_inv
    have hu (s : S) : Measurable fun g ↦ (Pi.mulSingle x (c g) : S → G) s := by
      by_cases hs : s = x
      · subst hs; simpa using hc
      · simp only [Pi.mulSingle_eq_of_ne hs]; exact measurable_const
    have hu₀ (g : G) : (Pi.mulSingle x (c g) : S → G) (src (link x)) * g *
        ((Pi.mulSingle x (c g) : S → G) (tgt (link x)))⁻¹ = 1 := by
      rcases hlink x hx with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · simp [c, hs, ht, Pi.mulSingle_eq_of_ne hpx_ne]
      · simp [c, hs, ht, hpx_ne]
    have hu₁ (g : G) : ∀ r ∈ R, (Pi.mulSingle x (c g) : S → G) r = 1 := fun r hr ↦
      Pi.mulSingle_eq_of_ne (fun (h : r = x) ↦ hx (h ▸ hr)) _
    rw [integral_eq_integral_update_one src tgt ν hu hu₀ hF fun g ↦ hFu _ (hu₁ g)]
    -- the rest of the forest, rooted at `R ∪ {x}`
    have hn' : ((insert x R)ᶜ : Set S).ncard = n := by
      have h : (Rᶜ : Set S) = insert x (insert x R)ᶜ := by
        ext y; by_cases hy : y = x <;> simp [hy, hx]
      rw [h, Set.ncard_insert_of_notMem (by simp)] at hn
      omega
    have hends : ∀ u : S → G, (∀ r ∈ insert x R, u r = 1) →
        u (src (link x)) = 1 ∧ u (tgt (link x)) = 1 := fun u hu ↦ by
      rcases hlink x hx with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;>
        simp [hs, ht, hu _ (Set.mem_insert _ _), hu _ (Set.mem_insert_of_mem _ hpx)]
    rw [ih (insert x R) (fun y hy ↦ hlink y fun h ↦ hy (Set.mem_insert_of_mem _ h))
      (fun y hy ↦ hrank y fun h ↦ hy (Set.mem_insert_of_mem _ h))
      (F := fun U ↦ F (update U (link x) 1)) (hF.comp_measurable measurable_update_left)
      (fun u hu U ↦ ?_) hn']
    · congr 1
      ext U
      congr 1
      ext l
      by_cases hl : l = link x
      · subst hl
        simp [Set.mem_image_of_mem link (show x ∈ Rᶜ from hx)]
      · rw [update_of_ne hl]
        congr 1
        refine propext ⟨fun ⟨y, hy, hyl⟩ ↦ ⟨y, fun h ↦ hy (Set.mem_insert_of_mem _ h), hyl⟩,
          fun ⟨y, hy, hyl⟩ ↦ ⟨y, ?_, hyl⟩⟩
        rintro (rfl | h)
        · exact hl hyl.symm
        · exact hy h
    · obtain ⟨hs, ht⟩ := hends u hu
      rw [← hFu u (fun r hr ↦ hu r (Set.mem_insert_of_mem _ hr)) (update U (link x) 1),
        gaugeTransform_update, hs, ht, one_mul, inv_one, mul_one]

end LatticeGauge
