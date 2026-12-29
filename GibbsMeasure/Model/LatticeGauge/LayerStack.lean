/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.OuterLayer
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Specification.DobrushinDerivatives
public import GibbsMeasure.Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
# A Wilson DLR state on a stack of layers

On the bonds of `ℤ^{d+1}` with a time direction `μ`, the links of the stack of layers
`a ≤ x_μ ≤ b` (`layerStack`, both end points in it). For a finite block `D` of spatial bonds in the
layer `x_μ = a`, the Wilson DLR conditional law of `D` (YM4/LP (eq:lp-layer-density),
`YM4/LP/YM4_LP.tex` L860–874, upstream `58f1e2e`) has the density

  `C_D(W, u) K(u, R) / Z(W, R)` against Haar,

with `W = transportUp μ U` the bonds under `D` carried up by the two time links between the layers
(LP L851–855), `C_D(w, u) = ∏_l e^{β Re tr ρ(w_l u_l⁻¹)}` the Wilson block kernel (the time
plaquettes under `D`) and `K = stackWeight` the plaquettes through `D` based in its layer, read on
the stack `[a, b]` (`b > a`) only (`integral_eq_outerResampling`).

* Geometry: a plaquette based in the layer `x_μ = a` has its links in the stack `[a, a + 1]`
  (`links_subset_layerStack`); a plaquette through a spatial link `l` of that layer is based in
  it or is the square under `l` (`site_eq_or_eq_plaquette`), whose Wilson energy is that of
  `transportUp μ U l · U(l)⁻¹` (`wilsonEnergy_plaquetteHolonomy_plaquette_true`).
* `Specification.eq_of_isGibbsMeasure_of_eq_on_compl`: Gibbs measures agreeing off a finite
  volume are equal; hence every Wilson DLR state is invariant under the gauge transformations of
  finite support, at every coupling (`measurePreserving_gaugeTransform_of_mem_GP`, LP L238–247).
* Gauge averages over a finite set of sites (`integral_eq_integral_integral_gaugeTransform`,
  `integral_gaugeTransform_mul`) and the temporal gauge at the layer under a stack
  (`gaugeTransform_eq_stackGlue`, LP L851–857).
* `eq_on_layerStack_sub_one` (**removing an outer layer**, LP L847–943 in uniqueness form): for
  `β > 0`, two Wilson DLR states agreeing on the stack `[a, b]`, `b > a`, agree on `[a − 1, b]`
  (`map_transportUp_eq_of_eq_on_layerStack`, `OuterLayer.map_eq_of_outerLayer`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure Potential Matrix Filter Set
open scoped NNReal ENNReal

namespace LatticeGauge

variable {d : ℕ}

/-! ### Stacks of layers -/

/-- **The links of the stack of layers `a ≤ x_μ ≤ b`** of `ℤ^{d+1}`: both end points `x`, `x + e_ν`
of the link `⟨x, ν⟩` have `μ`-coordinate in `[a, b]`. -/
def layerStack (μ : Fin (d + 1)) (a b : ℤ) : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) :=
  {l | a ≤ l.site μ ∧ (l.site + Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ ≤ b}

theorem layerStack_mono {μ : Fin (d + 1)} {a a' b b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    layerStack μ a b ⊆ layerStack μ a' b' := fun _ h ↦ ⟨ha.trans h.1, h.2.trans hb⟩

/-- **A spatial link of the layer `x_μ = a`** lies in every stack `[a', b]` around `a`. -/
theorem mem_layerStack_of_site_eq {μ : Fin (d + 1)} {a a' b : ℤ} (ha : a' ≤ a) (hb : a ≤ b)
    {l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))} (hl : l.site μ = a) (hdir : l.dir ≠ μ) :
    l ∈ layerStack μ a' b := by
  refine ⟨hl ▸ ha, ?_⟩
  simp only [Pi.add_apply, Pi.single_eq_of_ne hdir.symm, add_zero, hl]
  exact hb

/-- **The plaquettes based in the layer `x_μ = a`** have their links in the stack `[a, a + 1]`. -/
theorem links_subset_layerStack (μ : Fin (d + 1)) {a : ℤ}
    (p : LatticePlaquette (Fin (d + 1) → ℤ) (Fin (d + 1))) (hp : p.site μ = a) :
    (p.links (fun i ↦ Pi.single i (1 : ℤ)) : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) ⊆
      layerStack μ a (a + 1) := by
  intro l hl
  have h12 : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  have key : ∀ i j : Fin (d + 1), i ≠ j →
      ((Pi.single i (1 : ℤ) : Fin (d + 1) → ℤ) μ + (Pi.single j (1 : ℤ) : Fin (d + 1) → ℤ) μ ≤ 1)
        ∧ 0 ≤ (Pi.single i (1 : ℤ) : Fin (d + 1) → ℤ) μ := by
    intro i j hij
    simp only [Pi.single_apply]
    by_cases hi : μ = i
    · subst hi
      simp [hij]
    · by_cases hj : μ = j <;> simp [hi, hj, hij.symm]
  obtain ⟨k1, k1'⟩ := key _ _ h12
  obtain ⟨k2, k2'⟩ := key _ _ h12.symm
  rcases LatticePlaquette.mem_links.1 (Finset.mem_coe.1 hl) with rfl | rfl | rfl | rfl <;>
    simp only [layerStack, Set.mem_ofPred_eq, Pi.add_apply, hp] <;> constructor <;> omega

/-! ### The square under a spatial link -/

/-- **The bond under `l` carried up to the layer of `l`**:
`U⟨x − e_μ, μ⟩⁻¹ U⟨x − e_μ, l.dir⟩ U⟨x − e_μ + e_{l.dir}, μ⟩`, `x = l.site` — the spatial array of
the layer below transported by the time links between the two layers (YM4/LP L851–855). -/
def transportUp {G : Type*} [Group G] (μ : Fin (d + 1))
    (U : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)
    (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) : G :=
  (U ⟨l.site - Pi.single μ 1, μ⟩)⁻¹ * U ⟨l.site - Pi.single μ 1, l.dir⟩ *
    U ⟨l.site - Pi.single μ 1 + Pi.single l.dir 1, μ⟩

/-- The square under `l` (`l.plaquette e ⟨μ, h⟩ true`) is based at `l.site − e_μ`. -/
theorem site_plaquette_true (μ : Fin (d + 1)) (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))
    (h : μ ≠ l.dir) :
    (l.plaquette (fun i ↦ Pi.single i (1 : ℤ)) ⟨μ, h⟩ true).site = l.site - Pi.single μ 1 := by
  unfold LatticeLink.plaquette
  split_ifs <;> rfl

/-- **A plaquette through a spatial link `l`** is based in the layer of `l` or is the square under
`l`. -/
theorem site_eq_or_eq_plaquette (μ : Fin (d + 1))
    {l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))} (h : μ ≠ l.dir)
    {p : LatticePlaquette (Fin (d + 1) → ℤ) (Fin (d + 1))}
    (hp : l ∈ p.links fun i ↦ Pi.single i (1 : ℤ)) :
    p.site μ = l.site μ ∨ p = l.plaquette (fun i ↦ Pi.single i (1 : ℤ)) ⟨μ, h⟩ true := by
  obtain ⟨ν, b, rfl⟩ := LatticeLink.exists_eq_plaquette hp
  have hsite : (l.plaquette (fun i ↦ Pi.single i (1 : ℤ)) ν b).site =
      cond b (l.site - Pi.single (ν : Fin (d + 1)) 1) l.site := by
    unfold LatticeLink.plaquette
    split_ifs <;> rfl
  by_cases hν : (ν : Fin (d + 1)) = μ
  · cases b
    · exact Or.inl (by rw [hsite]; rfl)
    · right
      have : ν = ⟨μ, h⟩ := Subtype.ext hν
      rw [this]
  · left
    rw [hsite]
    cases b
    · rfl
    · simp [Pi.single_eq_of_ne (Ne.symm hν)]

/-- **The Wilson energy of the square under `l`** is that of `transportUp μ U l · U(l)⁻¹`: the
holonomy is conjugate to it or to its inverse. -/
theorem wilsonEnergy_plaquetteHolonomy_plaquette_true {G : Type*} [Group G] [TopologicalSpace G]
    {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] (ρ : G →ₜ* unitaryGroup n 𝕜)
    (μ : Fin (d + 1)) (U : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)
    (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) (h : μ ≠ l.dir) :
    wilsonEnergy ρ (plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) U
        (l.plaquette (fun i ↦ Pi.single i (1 : ℤ)) ⟨μ, h⟩ true)) =
      wilsonEnergy ρ (transportUp μ U l * (U l)⁻¹) := by
  obtain ⟨x, ν⟩ := l
  have hx : x - Pi.single μ 1 + Pi.single μ 1 = x := sub_add_cancel _ _
  have htr : transportUp μ U ⟨x, ν⟩ * (U ⟨x, ν⟩)⁻¹ = (U ⟨x - Pi.single μ 1, μ⟩)⁻¹ *
      U ⟨x - Pi.single μ 1, ν⟩ * U ⟨x - Pi.single μ 1 + Pi.single ν 1, μ⟩ * (U ⟨x, ν⟩)⁻¹ := rfl
  rw [htr]
  unfold LatticeLink.plaquette
  split_ifs with hlt
  · -- `ν < μ`: the square `⟨x − e_μ, ν, μ⟩`
    have hhol : plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) U
        ⟨cond true (x - Pi.single μ 1) x, ν, μ, hlt⟩ = U ⟨x - Pi.single μ 1, μ⟩ *
          ((U ⟨x - Pi.single μ 1, μ⟩)⁻¹ * U ⟨x - Pi.single μ 1, ν⟩ *
            U ⟨x - Pi.single μ 1 + Pi.single ν 1, μ⟩ * (U ⟨x, ν⟩)⁻¹) *
          (U ⟨x - Pi.single μ 1, μ⟩)⁻¹ := by
      simp only [plaquetteHolonomy, squareHolonomy, Bool.cond_true, hx]
      group
    rw [hhol, wilsonEnergy_mul_mul_inv]
  · -- `μ < ν`: the square `⟨x − e_μ, μ, ν⟩`
    have hhol : plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) U
        ⟨cond true (x - Pi.single μ 1) x, μ, ν, lt_of_le_of_ne (not_lt.1 hlt) h⟩ =
          (U ⟨x - Pi.single μ 1, μ⟩ *
            ((U ⟨x - Pi.single μ 1, μ⟩)⁻¹ * U ⟨x - Pi.single μ 1, ν⟩ *
              U ⟨x - Pi.single μ 1 + Pi.single ν 1, μ⟩ * (U ⟨x, ν⟩)⁻¹) *
            (U ⟨x - Pi.single μ 1, μ⟩)⁻¹)⁻¹ := by
      simp only [plaquetteHolonomy, squareHolonomy, Bool.cond_true, hx]
      group
    rw [hhol, wilsonEnergy_inv, wilsonEnergy_mul_mul_inv]

/-- A spatial link lies on the square under it. -/
theorem mem_links_plaquette_true (μ : Fin (d + 1))
    (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) (h : μ ≠ l.dir) :
    l ∈ (l.plaquette (fun i ↦ Pi.single i (1 : ℤ)) ⟨μ, h⟩ true).links
      fun i ↦ Pi.single i (1 : ℤ) := by
  obtain ⟨x, ν⟩ := l
  unfold LatticeLink.plaquette
  split_ifs <;> simp [LatticePlaquette.mem_links]

/-- **The only spatial link of the layer `x_μ = a` on the square under `l`** is `l`. -/
theorem eq_of_mem_links_plaquette_true (μ : Fin (d + 1))
    {l l' : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))} (h : μ ≠ l.dir)
    (hl' : l' ∈ (l.plaquette (fun i ↦ Pi.single i (1 : ℤ)) ⟨μ, h⟩ true).links
      fun i ↦ Pi.single i (1 : ℤ)) (hsite : l'.site μ = l.site μ) (hdir : l'.dir ≠ μ) :
    l' = l := by
  obtain ⟨x, ν⟩ := l
  have hμ : (Pi.single μ (1 : ℤ) : Fin (d + 1) → ℤ) μ = 1 := Pi.single_eq_same _ _
  have hν : (Pi.single ν (1 : ℤ) : Fin (d + 1) → ℤ) μ = 0 := Pi.single_eq_of_ne h _
  unfold LatticeLink.plaquette at hl'
  split_ifs at hl' with hlt <;>
    rcases LatticePlaquette.mem_links.1 hl' with rfl | rfl | rfl | rfl <;>
    simp_all [sub_add_cancel]

/-! ### The resampling of a block of a layer -/

section Resampling

variable {G : Type*} [Group G] [TopologicalSpace G] {n : Type*} [Fintype n] [DecidableEq n]

open Classical in
/-- **The stack weight of a block** `D` of the layer `x_μ = a`: `exp(−β ∑_p (n − Re tr ρ(U_p)))`
over the plaquettes through `D` based in the layer, read on the field equal to `u` on `D`, to `r`
on the rest of the stack `[a, b]` and to `1` elsewhere — in YM4/LP (eq:lp-layer-density)
L866–874 the spatial factor `e^{−V(v; η)}` and the kernel `C_𝓑(v, w′)` toward the next layer. -/
def stackWeight (ρ : G →ₜ* unitaryGroup n ℂ) (β : ℝ) (μ : Fin (d + 1)) (a b : ℤ)
    (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) (u : D → G)
    (r : (layerStack μ a b \ (D : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) : Set _) →
      G) : ℝ :=
  Real.exp (-β * ∑ p ∈ (D.biUnion fun l ↦
      (LatticeLink.finite_setOf_mem_links (fun i ↦ Pi.single i (1 : ℤ)) l).toFinset).filter
        (fun p ↦ p.site μ = a),
    wilsonEnergy ρ (plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) (juxt (D : Set _)
      (fun l ↦ if h : l ∈ layerStack μ a b \ (D : Set _) then r ⟨l, h⟩ else 1) u) p))

/-- **The Wilson Hamiltonian of a block of a layer splits** into the plaquettes based in the layer
and the squares under the block: `H_D = ∑_{p based in x_μ = a} E(U_p) + ∑_{l ∈ D} E(W_l U_l⁻¹)`,
`W = transportUp μ U`. -/
theorem hamiltonian_wilsonPotential_eq_add (ρ : G →ₜ* unitaryGroup n ℂ) [MeasurableSpace G]
    (μ : Fin (d + 1)) {a : ℤ} (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (hD : ∀ l ∈ D, l.site μ = a ∧ l.dir ≠ μ)
    (σ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) :
    (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ).hamiltonian D σ =
      ∑ p ∈ (D.biUnion fun l ↦
          (LatticeLink.finite_setOf_mem_links (fun i ↦ Pi.single i (1 : ℤ)) l).toFinset).filter
          (fun p ↦ p.site μ = a),
        wilsonEnergy ρ (plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) σ p) +
      ∑ l : D, wilsonEnergy ρ (transportUp μ σ l * (σ l)⁻¹) := by
  set PD := D.biUnion fun l ↦
    (LatticeLink.finite_setOf_mem_links (fun i ↦ Pi.single i (1 : ℤ)) l).toFinset with hPD
  have hset : {p : LatticePlaquette (Fin (d + 1) → ℤ) (Fin (d + 1)) |
      ¬Disjoint (p.links fun i ↦ Pi.single i (1 : ℤ)) D} = ↑PD := by
    ext p
    simp only [Set.mem_ofPred_eq, Finset.not_disjoint_iff, hPD, Finset.coe_biUnion,
      Finset.mem_coe, Set.Finite.coe_toFinset, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨l, hl, hlD⟩ ↦ ⟨l, hlD, hl⟩, fun ⟨l, hlD, hl⟩ ↦ ⟨l, hl, hlD⟩⟩
  rw [hamiltonian_plaquettePotential, hset, finsum_mem_coe_finset,
    ← Finset.sum_filter_add_sum_filter_not PD (fun p ↦ p.site μ = a)]
  congr 1
  symm
  refine Finset.sum_bij (fun l _ ↦ (l : LatticeLink _ _).plaquette (fun i ↦ Pi.single i (1 : ℤ))
    ⟨μ, (hD l.1 l.2).2.symm⟩ true) (fun l _ ↦ ?_) (fun l _ l' _ hll' ↦ ?_) (fun p hp ↦ ?_)
    (fun l _ ↦ ?_)
  · refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨l.1, l.2, ?_⟩, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact mem_links_plaquette_true μ l.1 _
    · rw [site_plaquette_true]
      simp [(hD l.1 l.2).1]
  · refine Subtype.ext (eq_of_mem_links_plaquette_true μ (l := l.1) (hD l.1 l.2).2.symm ?_
      (by rw [(hD l'.1 l'.2).1, (hD l.1 l.2).1]) (hD l'.1 l'.2).2).symm
    rw [hll']
    exact mem_links_plaquette_true μ l'.1 _
  · obtain ⟨hpPD, hpa⟩ := Finset.mem_filter.1 hp
    obtain ⟨l, hlD, hl⟩ := Finset.mem_biUnion.1 hpPD
    rw [Set.Finite.mem_toFinset] at hl
    refine ⟨⟨l, hlD⟩, Finset.mem_univ _, ?_⟩
    rcases site_eq_or_eq_plaquette μ (hD l hlD).2.symm hl with h | h
    · exact absurd (h.trans (hD l hlD).1) hpa
    · exact h.symm
  · exact (wilsonEnergy_plaquetteHolonomy_plaquette_true ρ μ σ l.1 _).symm

omit [TopologicalSpace G] in
/-- **Resampling a block of a layer does not move the bonds under it carried up**: `transportUp`
reads time links and bonds of the layer below. -/
theorem transportUp_juxt (μ : Fin (d + 1)) {a : ℤ}
    {D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))}
    (hD : ∀ l ∈ D, l.site μ = a ∧ l.dir ≠ μ)
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) (ζ : D → G) (l : D) :
    transportUp μ (juxt (D : Set _) ω ζ) l = transportUp μ ω l := by
  have hnot : ∀ l' : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)),
      (l'.dir = μ ∨ l'.site μ = a - 1) → l' ∉ (D : Set _) := by
    intro l' h' hl'
    obtain ⟨h1, h2⟩ := hD l' (Finset.mem_coe.1 hl')
    rcases h' with h' | h'
    · exact h2 h'
    · omega
  have hla : (l.1.site - Pi.single μ 1 : Fin (d + 1) → ℤ) μ = a - 1 := by
    simp [(hD l.1 l.2).1]
  simp only [transportUp]
  rw [juxt_apply_of_not_mem (hnot _ (Or.inl rfl)), juxt_apply_of_not_mem (hnot _ (Or.inr hla)),
    juxt_apply_of_not_mem (hnot _ (Or.inl rfl))]

/-- **The Boltzmann factor of a block of a layer** at `juxt D ω ζ`:
`e^{−β H_D} = e^{−β n |D|} C_D(W(ω), ζ) K(ζ, ω|_{stack ∖ D})` for a stack `[a, b]`, `b > a`. -/
theorem exp_neg_hamiltonian_juxt_eq (ρ : G →ₜ* unitaryGroup n ℂ) [MeasurableSpace G] (β : ℝ)
    (μ : Fin (d + 1)) {a b : ℤ} (hab : a < b)
    (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (hD : ∀ l ∈ D, l.site μ = a ∧ l.dir ≠ μ)
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) (ζ : D → G) :
    Real.exp (-β * (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ).hamiltonian D
        (juxt (D : Set _) ω ζ)) =
      Real.exp (-(β * Fintype.card n)) ^ Fintype.card D *
        ((∏ l : D, bondWeight (ρ : G →* unitaryGroup n ℂ) β (transportUp μ ω l * (ζ l)⁻¹)) *
          stackWeight ρ β μ a b D ζ fun l ↦ ω l) := by
  classical
  rw [hamiltonian_wilsonPotential_eq_add ρ μ D hD]
  -- the plaquettes based in the layer read the stack only
  have hrest : ∀ p ∈ (D.biUnion fun l ↦
      (LatticeLink.finite_setOf_mem_links (fun i ↦ Pi.single i (1 : ℤ)) l).toFinset).filter
        (fun p ↦ p.site μ = a),
      plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) (juxt (D : Set _) ω ζ) p =
        plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ)) (juxt (D : Set _)
          (fun l ↦ if h : l ∈ layerStack μ a b \ (D : Set _) then
            (fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l) ⟨l, h⟩ else 1) ζ) p := by
    intro p hp
    have hsub := links_subset_layerStack μ p (Finset.mem_filter.1 hp).2
    have hcongr : ∀ l ∈ p.links (fun i ↦ Pi.single i (1 : ℤ)), juxt (D : Set _) ω ζ l =
        juxt (D : Set _) (fun l ↦ if h : l ∈ layerStack μ a b \ (D : Set _) then
          (fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l) ⟨l, h⟩ else 1) ζ l := by
      intro l hl
      by_cases hlD : l ∈ (D : Set _)
      · rw [juxt_apply_of_mem hlD, juxt_apply_of_mem hlD]
      · have hst : l ∈ layerStack μ a b \ (D : Set _) :=
          ⟨layerStack_mono le_rfl (by omega) (hsub (Finset.mem_coe.2 hl)), hlD⟩
        rw [juxt_apply_of_not_mem hlD, juxt_apply_of_not_mem hlD, dite_eq_left hst]
    simp only [plaquetteHolonomy, squareHolonomy]
    rw [hcongr _ (by simp [LatticePlaquette.mem_links]),
      hcongr _ (by simp [LatticePlaquette.mem_links]),
      hcongr _ (by simp [LatticePlaquette.mem_links]),
      hcongr _ (by simp [LatticePlaquette.mem_links])]
  -- the squares under `D` read `W(ω)` and `ζ`
  have hsq : ∀ l : D, transportUp μ (juxt (D : Set _) ω ζ) l * (juxt (D : Set _) ω ζ l)⁻¹ =
      transportUp μ ω l * (ζ l)⁻¹ := by
    intro l
    rw [transportUp_juxt μ hD ω ζ l, juxt_apply_of_mem (Finset.mem_coe.2 l.2)]
    rfl
  rw [Finset.sum_congr rfl fun p hp ↦ by rw [hrest p hp]]
  simp only [hsq]
  rw [mul_add, Real.exp_add, stackWeight, mul_comm (Real.exp _) _, ← mul_assoc]
  congr 1
  have hc : Real.exp (-(β * Fintype.card n)) ^ Fintype.card D *
      ∏ l : D, bondWeight (ρ : G →* unitaryGroup n ℂ) β (transportUp μ ω l * (ζ l)⁻¹) =
      ∏ l : D, (Real.exp (-(β * Fintype.card n)) *
        bondWeight (ρ : G →* unitaryGroup n ℂ) β (transportUp μ ω l * (ζ l)⁻¹)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hc, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [wilsonEnergy_apply, bondWeight, ← Real.exp_add]
  congr 1
  have e : (ρ : G →* unitaryGroup n ℂ) (transportUp μ ω l * (ζ l)⁻¹) =
      ρ (transportUp μ ω l * (ζ l)⁻¹) := rfl
  rw [e]
  ring

variable [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]

omit [TopologicalSpace G] [OpensMeasurableSpace G] in
theorem measurable_transportUp (μ : Fin (d + 1))
    (l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) :
    Measurable fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦ transportUp μ ω l := by
  unfold transportUp
  fun_prop

/-- **YM4/LP (eq:lp-layer-density), L860–874: the DLR resampling of a block of a layer.** For a
Wilson DLR state `μ_G` (`β`, prior `ν`) on the bonds of `ℤ^{d+1}`, a finite block `D` of spatial
bonds of the layer `x_μ = a` and a stack `[a, b]`, `b > a`: for every bounded measurable `H`,
`μ_G(H(W, U, R)) = μ_G((∫ C_D(W, u) K(u, R) H(W, u, R) du) / Z(W, R))` with `W = transportUp μ ω`
on `D`, `U = ω|_D`, `R = ω` on the rest of the stack, `K = stackWeight` and `Z = outerNormalizer`
— the conditional density `C_𝓑(w, v) e^{−V(v; η)} C_𝓑(v, w′)` of LP, with the lower kernel read
on the transported lower array. -/
theorem integral_eq_outerResampling (ρ : G →ₜ* unitaryGroup n ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] (β : ℝ)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (μ : Fin (d + 1)) {a b : ℤ} (hab : a < b)
    (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (hD : ∀ l ∈ D, l.site μ = a ∧ l.dir ≠ μ)
    {H : (D → G) × (D → G) × ((layerStack μ a b \ (D : Set _) : Set _) → G) → ℝ}
    (hH : Measurable H) (hHb : ∃ C, ∀ x, |H x| ≤ C) :
    ∫ ω, H (fun l ↦ transportUp μ ω l, fun l ↦ ω l, fun l ↦ ω l) ∂(μG : Measure _) =
      ∫ ω, (∫ u, (∏ l : D, bondWeight (ρ : G →* unitaryGroup n ℂ) β
          (transportUp μ ω l * (u l)⁻¹)) * stackWeight ρ β μ a b D u (fun l ↦ ω l) *
          H (fun l ↦ transportUp μ ω l, u, fun l ↦ ω l) ∂Measure.pi fun _ : D ↦ ν) /
        outerNormalizer (ρ : G →* unitaryGroup n ℂ) ν β (stackWeight ρ β μ a b D)
          (fun l ↦ transportUp μ ω l) (fun l ↦ ω l) ∂(μG : Measure _) := by
  classical
  set γ := gibbsSpecificationOfAbsolutelySummable
    (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β with hγ
  set F : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ := fun ω ↦
    H (fun l ↦ transportUp μ ω l, fun l ↦ ω l, fun l ↦ ω l) with hFd
  have hW : Measurable fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
      fun l : D ↦ transportUp μ ω l :=
    measurable_pi_iff.2 fun l ↦ measurable_transportUp μ l.1
  have hU : Measurable fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
      fun l : D ↦ ω l :=
    measurable_pi_iff.2 fun l ↦ measurable_pi_apply l.1
  have hR : Measurable fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
      fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l :=
    measurable_pi_iff.2 fun l ↦ measurable_pi_apply l.1
  have hFm : Measurable F := hH.comp (hW.prodMk (hU.prodMk hR))
  obtain ⟨C, hC⟩ := hHb
  have hFi : ∀ m : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G), IsFiniteMeasure m →
      Integrable F m := fun m _ ↦
    Integrable.of_bound hFm.aestronglyMeasurable C (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact hC _)
  -- (1) the DLR equation: `γ_D` is a conditional expectation kernel of `μ_G`
  have h1 : ∫ ω, F ω ∂(μG : Measure _) = ∫ ω, ∫ σ, F σ ∂(γ D ω) ∂(μG : Measure _) := by
    have : (γ D).IsCondExp (μG : Measure _) := hμG D
    have hle : cylinderEvents (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G)
        ((D : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))ᶜ) ≤ MeasurableSpace.pi :=
      cylinderEvents_le_pi
    rw [← integral_condExp hle]
    exact integral_congr_ae (ProbabilityTheory.Kernel.condExp_ae_eq_integral (γ.isProper _)
      cylinderEvents_le_pi F (hFi _ inferInstance))
  rw [h1]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  -- (2) the finite-volume kernel: an exponential tilt of the free measure
  set Hm := fun σ ↦ (wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ).hamiltonian D σ
    with hHm
  have hHmm : Measurable Hm := measurable_hamiltonian _
  have hmap : Specification.isssd ν D ω =
      Measure.map (juxt (D : Set _) ω) (Measure.pi fun _ : D ↦ ν) := rfl
  have hγω : γ D ω = (Specification.isssd ν D ω).tilted fun σ ↦ -β * Hm σ :=
    Dobrushin.gibbsSpecificationOfAbsolutelySummable_eq_tilted ν β D ω
  set Zγ := ∫ σ, Real.exp (-β * Hm σ) ∂(Specification.isssd ν D ω) with hZγ
  have hZ : Zγ = ∫ ζ, Real.exp (-β * Hm (juxt (D : Set _) ω ζ)) ∂Measure.pi fun _ : D ↦ ν := by
    rw [hZγ, hmap]
    exact integral_map (f := fun σ ↦ Real.exp (-β * Hm σ)) Measurable.juxt.aemeasurable
      ((hHmm.const_mul (-β)).exp).aestronglyMeasurable
  have hN : ∫ σ, (Real.exp (-β * Hm σ) / Zγ) • F σ ∂(Specification.isssd ν D ω) =
      ∫ ζ, (Real.exp (-β * Hm (juxt (D : Set _) ω ζ)) / Zγ) • F (juxt (D : Set _) ω ζ)
        ∂Measure.pi fun _ : D ↦ ν := by
    rw [hmap]
    exact integral_map (f := fun σ ↦ (Real.exp (-β * Hm σ) / Zγ) • F σ)
      Measurable.juxt.aemeasurable
      ((((hHmm.const_mul (-β)).exp).div_const _).smul hFm).aestronglyMeasurable
  rw [hγω, integral_tilted, ← hZγ, hN, hZ]
  -- (3) the Boltzmann factor and the test function at `juxt D ω ζ`
  have hF : ∀ ζ : D → G, F (juxt (D : Set _) ω ζ) =
      H (fun l ↦ transportUp μ ω l, ζ, fun l ↦ ω l) := by
    intro ζ
    simp only [hFd]
    congr 1
    refine Prod.ext (funext fun l ↦ transportUp_juxt μ hD ω ζ l) (Prod.ext ?_ ?_)
    · exact funext fun l ↦ juxt_apply_of_mem (Finset.mem_coe.2 l.2) ζ
    · exact funext fun l ↦ juxt_apply_of_not_mem l.2.2 ζ
  simp only [hHm, exp_neg_hamiltonian_juxt_eq ρ β μ hab D hD ω, hF, smul_eq_mul]
  set c₀ := Real.exp (-(β * Fintype.card n)) ^ Fintype.card D with hc₀
  have hc₀ : 0 < c₀ := pow_pos (Real.exp_pos _) _
  rw [integral_const_mul, outerNormalizer, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun ζ ↦ ?_)
  field_simp

end Resampling

end LatticeGauge

/-! ### Gibbs measures agreeing off a finite volume -/

namespace Specification

variable {S E : Type*} [MeasurableSpace E]

/-- **An event of the cylinder σ-algebra of `Δ` is read on `Δ`.** -/
theorem mem_iff_of_measurableSet_cylinderEvents {Δ : Set S} {A : Set (S → E)}
    (hA : MeasurableSet[cylinderEvents Δ] A) {ω ω' : S → E} (h : ∀ i ∈ Δ, ω i = ω' i) :
    ω ∈ A ↔ ω' ∈ A := by
  have hm : Measurable[cylinderEvents Δ] (A.indicator fun _ ↦ (1 : ℝ)) :=
    measurable_const.indicator hA
  have h1 := hm.dependsOn_of_cylinderEvents h
  by_cases hω : ω ∈ A <;> by_cases hω' : ω' ∈ A <;> simp_all

/-- **Gibbs measures agreeing off a finite volume are equal**: `μ = μ γ_Λ`, and `γ_Λ(A | ·)` is
`𝓕_{Λᶜ}`-measurable. -/
theorem eq_of_isGibbsMeasure_of_eq_on_compl {γ : Specification S E} {μ μ' : Measure (S → E)}
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (hμ : γ.IsGibbsMeasure μ)
    (hμ' : γ.IsGibbsMeasure μ') (Λ : Finset S)
    (h : ∀ A, MeasurableSet[cylinderEvents ((Λ : Set S)ᶜ)] A → μ A = μ' A) : μ = μ' := by
  have hb := (isGibbsMeasure_iff_forall_bind_eq.1 hμ) Λ
  have hb' := (isGibbsMeasure_iff_forall_bind_eq.1 hμ') Λ
  have hle : cylinderEvents (X := fun _ : S ↦ E) ((Λ : Set S)ᶜ) ≤ MeasurableSpace.pi :=
    cylinderEvents_le_pi
  have htrim : μ.trim hle = μ'.trim hle :=
    @Measure.ext _ (cylinderEvents ((Λ : Set S)ᶜ)) _ _ fun A hA ↦ by
      rw [trim_measurableSet_eq hle hA, trim_measurableSet_eq hle hA]
      exact h A hA
  have hκ : ∀ m : Measure (S → E), AEMeasurable (⇑(γ Λ)) m := fun m ↦
    ((γ Λ).measurable.mono hle le_rfl).aemeasurable
  refine Measure.ext fun A hA ↦ ?_
  have hf : Measurable[cylinderEvents ((Λ : Set S)ᶜ)] fun ω ↦ γ Λ ω A :=
    (γ Λ).measurable_coe hA
  calc μ A = (μ.bind (γ Λ)) A := by rw [hb]
    _ = ∫⁻ ω, γ Λ ω A ∂μ := Measure.bind_apply hA (hκ μ)
    _ = ∫⁻ ω, γ Λ ω A ∂μ' := by rw [← lintegral_trim hle hf, ← lintegral_trim hle hf, htrim]
    _ = (μ'.bind (γ Λ)) A := (Measure.bind_apply hA (hκ μ')).symm
    _ = μ' A := by rw [hb']

/-- **Finite measures agreeing on the cylinder events of the finite subsets of `T`** agree on the
cylinder events of `T` (these form a π-system generating them). -/
theorem eq_on_cylinderEvents_of_forall_finset {μ μ' : Measure (S → E)} [IsFiniteMeasure μ]
    (T : Set S) (h : ∀ Λ : Finset S, (Λ : Set S) ⊆ T →
      ∀ A, MeasurableSet[cylinderEvents (Λ : Set S)] A → μ A = μ' A) :
    ∀ A, MeasurableSet[cylinderEvents T] A → μ A = μ' A := by
  classical
  set C : Set (Set (S → E)) :=
    {A | ∃ Λ : Finset S, (Λ : Set S) ⊆ T ∧ MeasurableSet[cylinderEvents (Λ : Set S)] A} with hC
  intro A hA
  refine ext_on_measurableSpace_of_generate_finite MeasurableSpace.pi C ?_ cylinderEvents_le_pi ?_
    ?_ ?_ hA
  · rintro s ⟨Λ, hΛ, hs⟩
    exact h Λ hΛ s hs
  · refine le_antisymm (iSup₂_le fun i hi s hs ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, by simpa using hi, ?_⟩
      exact (measurable_cylinderEvent_apply (X := fun _ : S ↦ E)
        (Finset.mem_coe.2 (Finset.mem_singleton_self i))).comap_le s hs
    · rintro s ⟨Λ, hΛ, hs⟩
      exact cylinderEvents_mono hΛ s hs
  · rintro s ⟨Λ₁, h₁, hs⟩ t ⟨Λ₂, h₂, ht⟩ -
    refine ⟨Λ₁ ∪ Λ₂, by rw [Finset.coe_union]; exact Set.union_subset h₁ h₂, ?_⟩
    exact (cylinderEvents_mono (by simp) s hs).inter (cylinderEvents_mono (by simp) t ht)
  · exact h ∅ (by simp) _ MeasurableSet.univ

end Specification

namespace LatticeGauge

variable {d : ℕ}

/-! ### Gauge invariance of the Wilson DLR states -/

section Gauge

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Every Wilson DLR state is invariant under the gauge transformations of finite support**
(YM4/LP L238–247): its image is a DLR state for the gauge-invariant specification
(`isInvariant_gaugeTransformation_gibbsSpecification`) which agrees with it off the finitely many
links at the sites of the support (`Specification.eq_of_isGibbsMeasure_of_eq_on_compl`). Every
coupling `β`; the prior left and right invariant (Haar). -/
theorem measurePreserving_gaugeTransform_of_mem_GP (ρ : G →ₜ* unitaryGroup n ℂ) (ν : Measure G)
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (β : ℝ)
    {μG : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (V : Finset (Fin (d + 1) → ℤ)) {u : (Fin (d + 1) → ℤ) → G} (hu : ∀ x ∉ V, u x = 1) :
    MeasurePreserving (gaugeTransform LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) u)
      (μG : Measure _) μG := by
  classical
  set τ := gaugeTransformation (G := G) LatticeLink.site
    (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) u with hτ
  have hinv := isInvariant_gaugeTransformation_gibbsSpecification
    (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ν (f := wilsonEnergy ρ) β
    (wilsonEnergy_mul_mul_inv ρ) u
  have hG' := hinv.map_isGibbsMeasure (μ := (μG : Measure _)) (by exact hμG)
  change MeasurePreserving τ.toFun (μG : Measure _) μG
  set Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) :=
    (V ×ˢ Finset.univ).image (fun p ↦ (⟨p.1, p.2⟩ : LatticeLink _ _)) ∪
      (V ×ˢ Finset.univ).image (fun p ↦ (⟨p.1 - Pi.single p.2 1, p.2⟩ : LatticeLink _ _)) with hΛ
  have hoff : ∀ ω, ∀ l ∉ (Λ : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))),
      τ.toFun ω l = ω l := by
    intro ω l hl
    have h1 : u l.site = 1 := hu _ fun hx ↦ hl (Finset.mem_coe.2 (Finset.mem_union_left _
      (Finset.mem_image.2 ⟨(l.site, l.dir), Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩, rfl⟩)))
    have h2 : u (LatticeLink.target (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) l) = 1 :=
      hu _ fun hx ↦ hl (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(_, l.dir), Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩,
          by simp⟩)))
    simp [hτ, gaugeTransform_apply, h1, h2]
  refine ⟨τ.measurable_toFun, Specification.eq_of_isGibbsMeasure_of_eq_on_compl hG'
    (by exact hμG) Λ fun A hA ↦ ?_⟩
  rw [Measure.map_apply τ.measurable_toFun (cylinderEvents_le_pi _ hA)]
  congr 1
  ext ω
  exact Specification.mem_iff_of_measurableSet_cylinderEvents hA fun l hl ↦ hoff ω l hl

end Gauge

/-! ### Averaging over the gauges of a finite set of sites -/

section Average

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  {X L : Type*} [DecidableEq X] (src tgt : L → X) (V : Finset X)

theorem measurable_gaugeTransform_finGauge :
    Measurable fun p : (L → G) × (V → G) ↦
      gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then p.2 ⟨x, hx⟩ else 1) p.1 := by
  refine measurable_pi_iff.2 fun l ↦ ?_
  simp only [gaugeTransform_apply]
  have hg : ∀ x, Measurable fun p : (L → G) × (V → G) ↦
      (if hx : x ∈ V then p.2 ⟨x, hx⟩ else (1 : G)) := fun x ↦ by
    by_cases hx : x ∈ V
    · simp only [hx, dite_true]
      exact (measurable_pi_apply _).comp measurable_snd
    · simp only [hx, dite_false]
      exact measurable_const
  exact ((hg _).mul ((measurable_pi_apply l).comp measurable_fst)).mul (hg _).inv

/-- **Averaging a test over the gauges of `V`** does not change its integral against a law
invariant under them (Fubini). -/
theorem integral_eq_integral_integral_gaugeTransform {μG : Measure (L → G)}
    [IsProbabilityMeasure μG] (ν : Measure G) [IsProbabilityMeasure ν]
    (hinv : ∀ h : V → G, MeasurePreserving
      (gaugeTransform src tgt fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) μG μG)
    {F : (L → G) → ℝ} (hF : Measurable F) (hFb : ∃ C, ∀ ω, |F ω| ≤ C) :
    ∫ ω, F ω ∂μG = ∫ ω, ∫ h, F (gaugeTransform src tgt
      (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) ω) ∂Measure.pi (fun _ : V ↦ ν) ∂μG := by
  obtain ⟨C, hC⟩ := hFb
  have hm := hF.comp (measurable_gaugeTransform_finGauge (G := G) src tgt V)
  have hint : Integrable (Function.uncurry fun (ω : L → G) (h : V → G) ↦ F (gaugeTransform src tgt
      (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) ω))
      (μG.prod (Measure.pi fun _ : V ↦ ν)) :=
    Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hC _)
  rw [integral_integral_swap hint]
  have hconst : ∀ h : V → G, ∫ ω, F (gaugeTransform src tgt
      (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) ω) ∂μG = ∫ ω, F ω ∂μG := fun h ↦ by
    rw [← integral_map (hinv h).measurable.aemeasurable hF.aestronglyMeasurable, (hinv h).map_eq]
  simp only [hconst, integral_const, probReal_univ, one_smul]

omit [MeasurableInv G] in
/-- **The gauge average of a test is gauge invariant** on `V` (right invariance of Haar). -/
theorem integral_gaugeTransform_mul (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulRightInvariant] (F : (L → G) → ℝ) (k : V → G) (ω : L → G) :
    ∫ h, F (gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1)
        (gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then k ⟨x, hx⟩ else 1) ω))
        ∂Measure.pi (fun _ : V ↦ ν) =
      ∫ h, F (gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) ω)
        ∂Measure.pi (fun _ : V ↦ ν) := by
  have hmul : ∀ h : V → G, gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1)
      (gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then k ⟨x, hx⟩ else 1) ω) =
        gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then (h * k) ⟨x, hx⟩ else 1) ω := by
    intro h
    rw [← gaugeTransform_mul]
    congr 1
    funext x
    by_cases hx : x ∈ V <;> simp [hx]
  simp only [hmul]
  exact (measurePreserving_mul_right (Measure.pi fun _ : V ↦ ν) k).integral_comp
    (MeasurableEquiv.mulRight k).measurableEmbedding
    (fun h ↦ F (gaugeTransform src tgt (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) ω))

end Average

/-! ### The stack weight is bounded and measurable -/

section StackWeight

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n] [DecidableEq n]
  (ρ : G →ₜ* unitaryGroup n ℂ) (β : ℝ) (μ : Fin (d + 1)) (a b : ℤ)
  (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))

theorem measurable_stackWeight : Measurable (Function.uncurry (stackWeight ρ β μ a b D)) := by
  classical
  have hglue : Measurable fun x : (D → G) × ((layerStack μ a b \ (D : Set _) : Set _) → G) ↦
      juxt (D : Set _) (fun l ↦ if h : l ∈ layerStack μ a b \ (D : Set _) then x.2 ⟨l, h⟩ else 1)
        x.1 := by
    refine measurable_pi_iff.2 fun l ↦ ?_
    by_cases hl : l ∈ (D : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    · simp only [juxt_apply_of_mem hl]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [juxt_apply_of_not_mem hl]
      by_cases hr : l ∈ layerStack μ a b \ (D : Set _)
      · simp only [hr, dite_true]
        exact (measurable_pi_apply _).comp measurable_snd
      · simp only [hr, dite_false]
        exact measurable_const
  refine (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦ ?_)).exp
  exact (wilsonEnergy ρ).continuous.measurable.comp
    ((measurable_squareHolonomy _ p.site p.dir1 p.dir2).comp hglue)

omit [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] in
/-- `e^{−|β| |P| ‖E‖} ≤ K ≤ e^{|β| |P| ‖E‖}`, `P` the plaquettes of the stack weight and `E`
Wilson's energy. -/
theorem stackWeight_mem_Icc (u : D → G)
    (r : (layerStack μ a b \ (D : Set (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) : Set _) →
      G) :
    stackWeight ρ β μ a b D u r ∈ Set.Icc
      (Real.exp (-(|β| * (((D.biUnion fun l ↦ (LatticeLink.finite_setOf_mem_links
        (fun i ↦ Pi.single i (1 : ℤ)) l).toFinset).filter fun p ↦ p.site μ = a).card *
          ‖wilsonEnergy ρ‖))))
      (Real.exp (|β| * (((D.biUnion fun l ↦ (LatticeLink.finite_setOf_mem_links
        (fun i ↦ Pi.single i (1 : ℤ)) l).toFinset).filter fun p ↦ p.site μ = a).card *
          ‖wilsonEnergy ρ‖))) := by
  classical
  set P := (D.biUnion fun l ↦ (LatticeLink.finite_setOf_mem_links
    (fun i ↦ Pi.single i (1 : ℤ)) l).toFinset).filter fun p ↦ p.site μ = a with hP
  set S := ∑ p ∈ P, wilsonEnergy ρ (plaquetteHolonomy (fun i ↦ Pi.single i (1 : ℤ))
    (juxt (D : Set _) (fun l ↦ if h : l ∈ layerStack μ a b \ (D : Set _) then r ⟨l, h⟩ else 1)
      u) p) with hS
  have hSb : |S| ≤ P.card * ‖wilsonEnergy ρ‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ ↦ ‖wilsonEnergy ρ‖) fun p _ ↦ ?_).trans_eq ?_)
    · rw [← Real.norm_eq_abs]; exact (wilsonEnergy ρ).norm_coe_le_norm _
    · rw [Finset.sum_const, nsmul_eq_mul]
  have hb : |-β * S| ≤ |β| * (P.card * ‖wilsonEnergy ρ‖) := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hSb (abs_nonneg _)
  exact ⟨Real.exp_le_exp.2 (neg_le_of_abs_le hb), Real.exp_le_exp.2 (le_of_abs_le hb)⟩

end StackWeight

/-! ### Removing an outer layer of a stack -/

section Downward

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **The layer under a block is determined by the stack** (`β > 0`): two Wilson DLR states
agreeing on the stack `[a, b]`, `b > a`, give the same law to `(W, U, R)` — the bonds under a block
`D` of the layer `x_μ = a` carried up, the block, the rest of the stack (`map_eq_of_outerLayer` at
the DLR resampling `integral_eq_outerResampling`). -/
theorem map_transportUp_eq_of_eq_on_layerStack (ρ : G →ₜ* unitaryGroup n ℂ)
    (hρ : Function.Injective ρ) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
    {β : ℝ} (hβ : 0 < β)
    {μG μG' : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hμG' : μG' ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (μ : Fin (d + 1)) {a b : ℤ} (hab : a < b)
    (heq : ∀ A, MeasurableSet[cylinderEvents (layerStack μ a b)] A →
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) A = (μG' : Measure _) A)
    (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (hD : ∀ l ∈ D, l.site μ = a ∧ l.dir ≠ μ) :
    Measure.map (fun ω ↦ ((fun l : D ↦ transportUp μ ω l), (fun l : D ↦ ω l),
        (fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l)))
        (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) =
      Measure.map (fun ω ↦ ((fun l : D ↦ transportUp μ ω l), (fun l : D ↦ ω l),
        (fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l)))
        (μG' : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
  have hρc : Continuous fun g ↦ ((ρ : G →* unitaryGroup n ℂ) g : Matrix n n ℂ) :=
    continuous_subtype_val.comp ρ.continuous
  have hW : Measurable fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
      fun l : D ↦ transportUp μ ω l :=
    measurable_pi_iff.2 fun l ↦ measurable_transportUp μ l.1
  have hUc : Measurable[cylinderEvents (layerStack μ a b)]
      fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦ fun l : D ↦ ω l := by
    rw [@measurable_pi_iff]
    exact fun l ↦ measurable_cylinderEvent_apply
      (mem_layerStack_of_site_eq le_rfl hab.le (hD l.1 l.2).1 (hD l.1 l.2).2)
  have hRc : Measurable[cylinderEvents (layerStack μ a b)]
      fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
        fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l := by
    rw [@measurable_pi_iff]
    exact fun l ↦ measurable_cylinderEvent_apply l.2.1
  have hle := cylinderEvents_le_pi (X := fun _ : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) ↦ G)
    (Δ := layerStack μ a b)
  refine map_eq_of_outerLayer (ρ : G →* unitaryGroup n ℂ) ν hρc hρ hβ hW (hUc.mono hle le_rfl)
    (hRc.mono hle le_rfl) (measurable_stackWeight ρ β μ a b D) (Real.exp_pos _)
    (fun u r ↦ (stackWeight_mem_Icc ρ β μ a b D u r).1)
    (fun u r ↦ (stackWeight_mem_Icc ρ β μ a b D u r).2)
    (fun H hH hHb ↦ integral_eq_outerResampling ρ ν β hμG μ hab D hD hH hHb)
    (fun H hH hHb ↦ integral_eq_outerResampling ρ ν β hμG' μ hab D hD hH hHb) ?_
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply ((hUc.prodMk hRc).mono hle le_rfl) hS,
    Measure.map_apply ((hUc.prodMk hRc).mono hle le_rfl) hS]
  exact heq _ ((hUc.prodMk hRc) hS)

end Downward

/-! ### The temporal gauge at the layer under a stack -/

section GaugeFix

variable {G : Type*} [Group G]

/-- **The sites of the layer `x_μ = c` met by a finite set `Λ` of links** (as end points). -/
def layerSites (μ : Fin (d + 1)) (c : ℤ)
    (Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) : Finset (Fin (d + 1) → ℤ) :=
  ((Λ.image LatticeLink.site) ∪
    (Λ.image (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)))).filter
      fun x ↦ x μ = c

/-- **The block above the spatial links of `Λ` in the layer `x_μ = c`**: their translates by
`e_μ`, spatial links of the layer `x_μ = c + 1`. -/
def blockAbove (μ : Fin (d + 1)) (c : ℤ)
    (Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) :
    Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))) :=
  (Λ.filter fun l ↦ l.site μ = c ∧ l.dir ≠ μ).image fun l ↦ ⟨l.site + Pi.single μ 1, l.dir⟩

theorem site_dir_of_mem_blockAbove {μ : Fin (d + 1)} {c : ℤ}
    {Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))} :
    ∀ l ∈ blockAbove μ c Λ, l.site μ = c + 1 ∧ l.dir ≠ μ := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hl
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hl'
  exact ⟨by simp [h1], h2⟩

open Classical in
/-- **A field of the stack `[a, b]` with the bonds under a block `D` carried up**: `u` on `D`, `r`
on the rest of the stack, `w` on the bonds under `D` (the transported lower array), `1`
elsewhere. -/
def stackGlue (μ : Fin (d + 1)) (a b : ℤ)
    (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))))
    (x : (D → G) × (D → G) × ((layerStack μ a b \ (D : Set _) : Set _) → G)) :
    LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G := fun l ↦
  if h1 : l ∈ D then x.2.1 ⟨l, h1⟩
  else if h2 : l ∈ layerStack μ a b \ (D : Set _) then x.2.2 ⟨l, h2⟩
  else if h3 : (⟨l.site + Pi.single μ 1, l.dir⟩ : LatticeLink _ _) ∈ D then x.1 ⟨_, h3⟩
  else 1

theorem measurable_stackGlue [MeasurableSpace G] (μ : Fin (d + 1)) (a b : ℤ)
    (D : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))) :
    Measurable (stackGlue (G := G) μ a b D) := by
  classical
  refine measurable_pi_iff.2 fun l ↦ ?_
  unfold stackGlue
  by_cases h1 : l ∈ D
  · simp only [h1, dite_true]
    exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
  · simp only [h1, dite_false]
    by_cases h2 : l ∈ layerStack μ a b \ (D : Set _)
    · simp only [h2, dite_true]
      exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd)
    · simp only [h2, dite_false]
      by_cases h3 : (⟨l.site + Pi.single μ 1, l.dir⟩ : LatticeLink _ _) ∈ D
      · simp only [h3, dite_true]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [h3, dite_false]
        exact measurable_const

/-- **The temporal gauge at the layer under the stack**: on the links of `Λ ⊆ [c, b]`, the field
gauge transformed by `ω⟨x, μ⟩⁻¹` at the sites `x` of the layer `x_μ = c` met by `Λ` is the glued
field of the stack `[a, b]`, `a = c + 1`, with the bonds under the block above `Λ` carried up —
the time links between the two layers become `1` (YM4/LP L851–857). -/
theorem gaugeTransform_eq_stackGlue (μ : Fin (d + 1)) {c a b : ℤ} (hca : a = c + 1)
    {Λ : Finset (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)))}
    (hΛ : (Λ : Set _) ⊆ layerStack μ c b)
    (ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)
    {l : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1))} (hl : l ∈ Λ) :
    gaugeTransform LatticeLink.site (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        (fun x ↦ if x ∈ layerSites μ c Λ then (ω ⟨x, μ⟩)⁻¹ else 1) ω l =
      stackGlue μ a b (blockAbove μ c Λ)
        ((fun l' : blockAbove μ c Λ ↦ transportUp μ ω l'),
          (fun l' : blockAbove μ c Λ ↦ ω l'),
          (fun l' : (layerStack μ a b \ (blockAbove μ c Λ : Set _) : Set _) ↦ ω l')) l := by
  classical
  subst hca
  obtain ⟨hl1, hl2⟩ := hΛ (Finset.mem_coe.2 hl)
  -- the end points of `l` in the layer `x_μ = c` are sites of the gauge
  have hsite : l.site μ = c → l.site ∈ layerSites μ c Λ := fun h ↦
    Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl), h⟩
  have htgt : (l.site + Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ = c →
      l.site + Pi.single l.dir 1 ∈ layerSites μ c Λ := fun h ↦
    Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl), h⟩
  have hnot : ∀ x, x μ ≠ c → x ∉ layerSites μ c Λ := fun x hx hx' ↦
    hx (Finset.mem_filter.1 hx').2
  by_cases hst : l ∈ layerStack μ (c + 1) b
  · -- a link of the stack: unchanged, read on `D` or on the rest of the stack
    have hs1 : c + 1 ≤ l.site μ := hst.1
    have hpos : (0 : ℤ) ≤ (Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ := by
      simp only [Pi.single_apply]
      split_ifs <;> omega
    have h1 : l.site ∉ layerSites μ c Λ := hnot _ (by omega)
    have h2 : l.site + Pi.single l.dir 1 ∉ layerSites μ c Λ :=
      hnot _ (by simp only [Pi.add_apply]; omega)
    simp only [gaugeTransform_apply, LatticeLink.target, h1, h2, ite_false, inv_one, one_mul,
      mul_one, stackGlue]
    by_cases hD : l ∈ blockAbove μ c Λ
    · simp only [hD, dite_true]
    · simp only [hD, dite_false, Set.mem_sdiff, hst, Finset.mem_coe, not_false_eq_true, and_self,
        dite_true]
  · -- a link out of the stack starts in the layer `x_μ = c`
    have hsa : l.site μ = c := by
      by_contra h
      exact hst ⟨by omega, hl2⟩
    have hDl : l ∉ blockAbove μ c Λ := fun h ↦ by
      have := (site_dir_of_mem_blockAbove l h).1; omega
    have hRl : l ∉ layerStack μ (c + 1) b \ (blockAbove μ c Λ : Set _) := fun h ↦ hst h.1
    by_cases hdir : l.dir = μ
    · -- a time link between the layers: gauged to `1`
      obtain ⟨x, ν⟩ := l
      simp only at hdir hsa
      subst ν
      have h2 : x + Pi.single μ 1 ∉ layerSites μ c Λ := hnot _ (by simp [hsa])
      have hup : (⟨x + Pi.single μ 1, μ⟩ : LatticeLink _ _) ∉ blockAbove μ c Λ :=
        fun h ↦ (site_dir_of_mem_blockAbove _ h).2 rfl
      simp only [gaugeTransform_apply, LatticeLink.target, hsite hsa, ite_true, h2, ite_false,
        inv_one, mul_one, inv_mul_cancel, stackGlue, hDl, dite_false, hRl, hup]
    · -- a bond of the layer `x_μ = c`: carried up by the time links at its end points
      have hup : (⟨l.site + Pi.single μ 1, l.dir⟩ : LatticeLink _ _) ∈ blockAbove μ c Λ :=
        Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨hl, hsa, hdir⟩, rfl⟩
      have htg : (l.site + Pi.single l.dir (1 : ℤ) : Fin (d + 1) → ℤ) μ = c := by
        simp [Pi.single_eq_of_ne (Ne.symm hdir), hsa]
      simp only [gaugeTransform_apply, LatticeLink.target, hsite hsa, ite_true, htgt htg,
        inv_inv, stackGlue, hDl, dite_false, hRl, hup, dite_true, transportUp,
        add_sub_cancel_right]

end GaugeFix

/-! ### Two DLR states agreeing on a stack agree on the next stack down -/

section Extension

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  [TopologicalSpace.PseudoMetrizableSpace G] {n : Type*} [Fintype n] [DecidableEq n]

/-- **Removing an outer layer** (YM4/LP L847–943, in uniqueness form): two Wilson DLR states
(`β > 0`; `G` compact metrizable with a faithful continuous unitary `ρ`, the Haar probability)
that agree on the stack `[a, b]`, `b > a`, agree on the stack `[a − 1, b]`. A local test of
`[a − 1, b]` is averaged over the gauges of the sites of the layer `x_μ = a − 1` it meets (gauge
invariance, `measurePreserving_gaugeTransform_of_mem_GP`), which makes it a function of the stack
`[a, b]` and of the bonds under the block above it carried up (`gaugeTransform_eq_stackGlue`), whose
law is determined by the stack (`map_transportUp_eq_of_eq_on_layerStack`). -/
theorem eq_on_layerStack_sub_one (ρ : G →ₜ* unitaryGroup n ℂ) (hρ : Function.Injective ρ)
    (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsHaarMeasure] {β : ℝ} (hβ : 0 < β)
    {μG μG' : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)}
    (hμG : μG ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (hμG' : μG' ∈ GP (gibbsSpecificationOfAbsolutelySummable
      (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β))
    (μ : Fin (d + 1)) {a b : ℤ} (hab : a < b)
    (heq : ∀ A, MeasurableSet[cylinderEvents (layerStack μ a b)] A →
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) A = (μG' : Measure _) A) :
    ∀ A, MeasurableSet[cylinderEvents (layerStack μ (a - 1) b)] A →
      (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) A = (μG' : Measure _) A := by
  classical
  refine Specification.eq_on_cylinderEvents_of_forall_finset _ fun Λ hΛ A hA ↦ ?_
  set V := layerSites μ (a - 1) Λ with hV
  set D := blockAbove μ (a - 1) Λ with hDdef
  have hD : ∀ l ∈ D, l.site μ = a ∧ l.dir ≠ μ := fun l hl ↦ by
    obtain ⟨h1, h2⟩ := site_dir_of_mem_blockAbove l hl
    exact ⟨by omega, h2⟩
  have hlaw := map_transportUp_eq_of_eq_on_layerStack ρ hρ ν hβ hμG hμG' μ hab heq D hD
  have hAm : MeasurableSet A := cylinderEvents_le_pi _ hA
  set F : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ := A.indicator fun _ ↦ 1 with hFd
  have hFm : Measurable F := measurable_const.indicator hAm
  have hFb : ∃ C, ∀ ω, |F ω| ≤ C := ⟨1, fun ω ↦ by by_cases h : ω ∈ A <;> simp [hFd, h]⟩
  set Fbar : (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G) → ℝ := fun ω ↦
    ∫ h, F (gaugeTransform LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
      (fun x ↦ if hx : x ∈ V then h ⟨x, hx⟩ else 1) ω) ∂Measure.pi (fun _ : V ↦ ν) with hFbar
  have hFbm : Measurable Fbar :=
    ((hFm.comp (measurable_gaugeTransform_finGauge (G := G) LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        V)).stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : V ↦ ν)).measurable
  -- the average reads `Λ` only
  have hloc : ∀ ω ω' : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G,
      (∀ l ∈ Λ, ω l = ω' l) → Fbar ω = Fbar ω' := by
    intro ω ω' h
    refine integral_congr_ae (Eventually.of_forall fun k ↦ ?_)
    have hmem := Specification.mem_iff_of_measurableSet_cylinderEvents hA
      (ω := gaugeTransform LatticeLink.site
        (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        (fun x ↦ if hx : x ∈ V then k ⟨x, hx⟩ else 1) ω)
      (ω' := gaugeTransform LatticeLink.site
        (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ))
        (fun x ↦ if hx : x ∈ V then k ⟨x, hx⟩ else 1) ω')
      fun l hl ↦ by simp only [gaugeTransform_apply, h l (Finset.mem_coe.1 hl)]
    simp only [hFd, Set.indicator, hmem]
  -- the temporal gauge makes the average a function of the stack and the carried bonds
  have hfix : ∀ ω, Fbar ω = Fbar (stackGlue μ a b D ((fun l : D ↦ transportUp μ ω l),
      (fun l : D ↦ ω l), (fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l))) := by
    intro ω
    have hinv := integral_gaugeTransform_mul (G := G) LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) V ν F
      (fun x ↦ (ω ⟨x.1, μ⟩)⁻¹) ω
    refine hinv.symm.trans (hloc _ _ fun l hl ↦ ?_)
    rw [← gaugeTransform_eq_stackGlue μ (by omega : a = a - 1 + 1) hΛ ω hl]
    congr 1
  -- the integral of the indicator is that of the glued average under the law of `(W, U, R)`
  have chain : ∀ μ₀ : ProbabilityMeasure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G),
      μ₀ ∈ GP (gibbsSpecificationOfAbsolutelySummable
        (Φ := wilsonPotential (fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) ρ) ν β) →
      (μ₀ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).real A =
        ∫ x, Fbar (stackGlue μ a b D x) ∂Measure.map (fun ω ↦ ((fun l : D ↦ transportUp μ ω l),
          (fun l : D ↦ ω l), (fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l)))
          (μ₀ : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)) := by
    intro μ₀ hμ₀
    have hWUR : Measurable fun ω : LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G ↦
        ((fun l : D ↦ transportUp μ ω l), (fun l : D ↦ ω l),
          (fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦ ω l)) :=
      (measurable_pi_iff.2 fun l : D ↦ measurable_transportUp μ l.1).prodMk
        ((measurable_pi_iff.2 fun l : D ↦ measurable_pi_apply l.1).prodMk
          (measurable_pi_iff.2 fun l : (layerStack μ a b \ (D : Set _) : Set _) ↦
            measurable_pi_apply l.1))
    rw [← integral_indicator_one hAm, integral_map (f := fun x ↦ Fbar (stackGlue μ a b D x))
      hWUR.aemeasurable (hFbm.comp (measurable_stackGlue μ a b D)).aestronglyMeasurable]
    change ∫ ω, F ω ∂(μ₀ : Measure _) = _
    rw [integral_eq_integral_integral_gaugeTransform LatticeLink.site
      (LatticeLink.target fun i : Fin (d + 1) ↦ Pi.single i (1 : ℤ)) V ν
      (fun k ↦ measurePreserving_gaugeTransform_of_mem_GP ρ ν β hμ₀ V
        fun x hx ↦ by simp [hx]) hFm hFb]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ hfix ω)
  have hreal : (μG : Measure (LatticeLink (Fin (d + 1) → ℤ) (Fin (d + 1)) → G)).real A =
      (μG' : Measure _).real A := by
    rw [chain μG hμG, chain μG' hμG', hlaw]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal

end Extension

end LatticeGauge
