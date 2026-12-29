/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.EnvelopeWindow

/-!
# The hull forest: the corrected domains `Z_t″` inside a component acting

T. Bałaban, CMP 122 (1989) 175, p. 192 after (1.73): "`Z_k″ = (Ω^{-5}_{k₀+1})ᶜ ∩ Z` … is a
rectangular parallelepiped", and p. 195 uses the nested parallelepipeds
`Λ ⊃ Z_k″ ⊃ ⋯ ⊃ Z_{h+1}″` to fix the gauge. The printed set is the erosion `E₅(Ω_tᶜ) ∩ Z_t` of
`preparedDomains` (`coe_sdiff_preparedDomains_eq`). It need not be a parallelepiped
(`ParallelepipedCounterexample.not_forall_regionBox_cubeInterior_smallFieldComplement_inter_…`
`…subset`), and no parallelepiped lies between it and `Z_t` once the cells of level `t` of a
component acting meet two components of `Z_t` (`…_inter_subset_largeFieldRegion`). The repair
(Divergences m16-par, ruling 2; the hull redefined by the coordinator's componentHull ruling,
round 73) is one hull per component of `Z_t`:

* `componentHull t D` is `Z_t″(D)`, the smallest chain-connected box of cells between the erosion
  `E₅(Ω_tᶜ) ∩ D` and a component `D` of `Z_t`: `D ∩ ⋂₀ 𝓡`, `𝓡` the chain-connected boxes `R`
  (`R = regionBox R`, any two cells joined by a chain in `R`) with `E₅(Ω_tᶜ) ∩ D ⊆ R ⊆ D`. The
  box `regionBox (E₅(Ω_tᶜ) ∩ D)` (the product of the coordinate projections) is not one when a
  projection is not a run of consecutive cells (two diagonally offset blobs of `Ω_tᶜ` in one
  boxed component), so it is not the hull;
* `hullForest j C t` is `Z_t″`, the union of the `Z_t″(D)` over the components `D` of `Z_t`
  whose points lie in the component `C` of `Z_j` (containment of the points of the torus, the
  convention of `AcceptsAction`).

Proved:

* **window**: if `D` is a chain-connected box of cells of offsets `< m < N` from a cell `y` and
  `E₅(Ω_tᶜ) ∩ D ≠ ∅`, then `Z_t″(D)` is the least member of `𝓡`, the image `π [lo, hi]` of the
  integer box of the coordinatewise minima and maxima of the lift of `E₅(Ω_tᶜ) ∩ D` to the window
  box `[ȳ, ȳ + m - 1]`, and it lifts to `[lo, hi]` (`exists_componentHull_eq_image_Icc`, from
  `exists_inter_sInter_eq_image_Icc`);
* **sandwich**: `E₅(Ω_tᶜ) ∩ D ⊆ Z_t″(D) ⊆ D` (`inter_subset_componentHull`,
  `componentHull_subset`); for the forest, the erosion inside the components lies in `Z_t″`, and
  `Z_t″` lies in those components (`cubeInterior_inter_subset_hullForest`, `hullForest_subset`),
  one hull per component (`hullForest_inter_regionComponent`), empty for a component missing the
  erosion (`componentHull_eq_empty`);
* **seven-cell collar** (Codex rs44 (6.5), coordinator ruling 3): for a component `D` of `Z_t`
  that is a box with `N₁(D)` in a window, `N₇(Z_t″(D)) ⊆ D`, so the components are fixed
  envelopes of their hulls and the collar enlargements `N_s(Z_t″(D))`, `s ≤ 6`, lie in `E₁(D)`
  (`cubeNbhd_seven_componentHull_subset`, `cubeNbhd_componentHull_subset_cubeInterior_one`,
  `AcceptsAction.cubeNbhd_seven_…`, from `cubeNbhd_inter_sInter_subset`); inside a component
  acting the window is the `102` cells around a component fitting in `100`
  (`AcceptsAction.exists_cubeNbhd_one_regionComponent`, `FitsIn.exists_cubeNbhd_one`), so the
  collar holds when `102 < N_t`;
* **nesting**: a component `D` of `Z_t` not acted upon at level `t` (`D ⊆ Z_t^post`) lies, with
  its hull, in the erosion `E₅(Ω_{t+1}ᶜ)` inside its parent `D′`, the component of `Z_{t+1}` of
  its parent cells, three cells of level `t + 1` inside
  (`cubeNbhd_image_regionComponent_subset_cubeInterior_inter_regionComponent`,
  `preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent`,
  `preimage_componentHull_subset_preimage_componentHull`,
  `preimage_componentHull_subset_preimage_hullForest`, with its parent in `C` when the ancestors
  are not acted upon, `AcceptsAction.preimage_regionComponent_subset_of_forall`; at the top the
  parent is `C`, `AcceptsAction.preimage_componentHull_subset_preimage_componentHull_self`); a
  component removed by an action has no parent;
* **forest**: the parent is the only component of `Z_{t+1}` meeting the points of `D`
  (`eq_of_preimage_regionComponent_inter_nonempty`), and distinct components of `Z_t`, hence
  their hulls, have no touching cells (`not_cellsTouch_of_regionComponent_ne`,
  `not_cellsTouch_of_mem_componentHull`);
* **one component**: when the cells of level `t` of `C` meet one component `D` of `Z_t`, the
  printed set `E₅(Ω_tᶜ) ∩ C` is `E₅(Ω_tᶜ) ∩ D` and the forest is its single hull `Z_t″(D)`
  (`hullForest_eq_componentHull_of_inter_subset`; at the top, `AcceptsAction.hullForest_self_eq`);
* **size** (CMP 122 p. 192, "`Λ` is contained in a cube of the size `100 M`"): the points of
  `Z_t″` lie in `100` cells of level `j` per axis
  (`AcceptsAction.exists_forall_mem_preimage_hullForest`). The cells of level `j` of the
  physical tower have side `M R_j` in the units of level `j` (`physicalCell`), so this is the
  corrected bound `100 M R_k`; the printed `100 M` is its case `R_k = 1`.

The printed contour family of the gauge-fixing trees (CMP 122 pp. 195–196, `annulusWord`) is
for one hole; it does not extend to a parent with several children
(`PocketCounterexample.not_exists_forall_pathEnd_take_annulusWord_not_mem`). The several-hole
gauge is the envelope gauge (`exists_integral_eq_integral_envelopeGauge_of_window`); its instance
at the components of `Z_t` and their hulls is
`AcceptsAction.exists_integral_eq_integral_envelopeGauge_hullForest` (`IslandWindow`).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

section Host

variable {ι : Type*} {N : ℕ}

/-- **An enlargement lies in the interior of a larger one**: `A^{∼r} ⊆ E_s(A^{∼n})` for
`r + s ≤ n`. -/
theorem cubeNbhd_subset_cubeInterior_cubeNbhd {r s n : ℕ} (hn : r + s ≤ n)
    (A : Set (ι → ZMod N)) : cubeNbhd r A ⊆ cubeInterior s (cubeNbhd n A) := by
  rintro c ⟨t, ht, hc⟩ u hu
  refine ⟨t - u, fun i ↦ ?_, ?_⟩
  · have h₁ := ht i
    have h₂ := hu i
    simp only [Pi.sub_apply]
    have h₃ : ((r : ℤ) + s) ≤ n := by exact_mod_cast hn
    exact (abs_sub _ _).trans (by linarith)
  · convert hc using 1
    ext i
    simp

/-- **A cell touching a component is in it**: if `a` lies in the component of `x` in `Z` and
`b ∈ Z` touches `a`, then `b` lies in that component. -/
theorem mem_regionComponent_of_cellsTouch {Z : Set (ι → ZMod N)} {x a b : ι → ZMod N}
    (ha : a ∈ regionComponent Z x) (hb : b ∈ Z) (hab : CellsTouch a b) :
    b ∈ regionComponent Z x :=
  ⟨hb, ha.2.tail ⟨ha.1, hb, hab⟩⟩

/-- **Distinct components do not touch**: no cell of the component of `y₁` in `Z` touches a cell
of another component, the component of `y₂`. -/
theorem not_cellsTouch_of_regionComponent_ne {Z : Set (ι → ZMod N)} {y₁ y₂ a b : ι → ZMod N}
    (hne : regionComponent Z y₁ ≠ regionComponent Z y₂) (ha : a ∈ regionComponent Z y₁)
    (hb : b ∈ regionComponent Z y₂) : ¬ CellsTouch a b := fun hab ↦
  hne ((regionComponent_eq_of_mem (mem_regionComponent_of_cellsTouch ha hb.1 hab)).symm.trans
    (regionComponent_eq_of_mem hb))

/-- **The box of a part of the interior of a box lies in that interior**: if `D` is its box and
`A ⊆ E_k(D)`, then `regionBox A ⊆ E_k(D)`. -/
theorem regionBox_subset_cubeInterior {k : ℕ} {A D : Set (ι → ZMod N)} (hD : D = regionBox D)
    (hA : A ⊆ cubeInterior k D) : regionBox A ⊆ cubeInterior k D := by
  intro x hx t ht
  have hx' : ∀ ν, ∃ c ∈ D, c ν = (x + fun i ↦ (t i : ZMod N)) ν := fun ν ↦ by
    obtain ⟨a, ha, hax⟩ := hx ν
    exact ⟨a + fun i ↦ (t i : ZMod N), hA ha t ht, by simp [hax]⟩
  rw [hD]
  exact hx'

/-- **A component is chain-connected**: two cells of the component of `x` in `X` are joined by
a chain in the component. -/
theorem chainIn_regionComponent {X : Set (ι → ZMod N)} {x c c' : ι → ZMod N}
    (hc : c ∈ regionComponent X x) (hc' : c' ∈ regionComponent X x) :
    ChainIn (regionComponent X x) c c' :=
  Relation.ReflTransGen.trans hc.2.inRegionComponent.symm hc'.2.inRegionComponent

/-- **A cell of the window lifts to the window box**: a cell `c` of offsets `< m` from `y` is the
reduction of a site of `[ȳ, ȳ + m - 1]`, `ȳ = ZMod.torusLift y` (the site `ȳ + (c - y)‾`). -/
theorem exists_mem_Icc_torusCast_eq [NeZero N] {m : ℕ} {y c : ι → ZMod N}
    (hc : ∀ μ, (c μ - y μ).val < m) :
    ∃ v ∈ Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1),
      ZMod.torusCast N v = c := by
  refine ⟨ZMod.torusLift y + ZMod.torusLift (c - y), ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩, ?_⟩
  · have := ZMod.torusLift_nonneg (c - y) μ
    simp only [Pi.add_apply]
    omega
  · have := hc μ
    simp only [Pi.add_apply, ZMod.torusLift_apply, Pi.sub_apply]
    omega
  · rw [map_add, ZMod.torusCast_torusLift, ZMod.torusCast_torusLift, add_sub_cancel]

/-- **Neighbouring sites reduce to touching cells.** -/
theorem cellsTouch_torusCast_of_hasse_adj {x x' : ι → ℤ}
    (h : (SimpleGraph.hasse (ι → ℤ)).Adj x x') :
    CellsTouch (ZMod.torusCast N x) (ZMod.torusCast N x') := by
  classical
  intro ν
  obtain ⟨μ, h | h⟩ := (SimpleGraph.hasse_pi_int_adj x x').1 h <;> subst h <;>
    rcases eq_or_ne ν μ with rfl | hν <;> simp [*]

/-- **The image of an integer box is chain-connected**: two cells of `π [lo, hi]` are joined by
a chain in it, the images of monotone walks from `lo`. -/
theorem chainIn_image_torusCast_Icc [Finite ι] {lo hi a b : ι → ℤ} (ha : a ∈ Icc lo hi)
    (hb : b ∈ Icc lo hi) :
    ChainIn (ZMod.torusCast N '' Icc lo hi) (ZMod.torusCast N a) (ZMod.torusCast N b) := by
  have := Fintype.ofFinite ι
  have key : ∀ {u v : ι → ℤ} (p : (SimpleGraph.hasse (ι → ℤ)).Walk u v),
      (∀ w ∈ p.support, w ∈ Icc lo hi) →
        ChainIn (ZMod.torusCast N '' Icc lo hi) (ZMod.torusCast N u) (ZMod.torusCast N v) := by
    intro u v p
    induction p with
    | nil => exact fun _ ↦ Relation.ReflTransGen.refl
    | cons h p ih =>
      intro hp
      exact Relation.ReflTransGen.head ⟨⟨_, hp _ (by simp), rfl⟩,
        ⟨_, hp _ (by simp), rfl⟩, cellsTouch_torusCast_of_hasse_adj h⟩
        (ih fun w hw ↦ hp w (by simp [hw]))
  obtain ⟨p, -, hp⟩ := SimpleGraph.exists_walk_hasse_pi_int_of_le ha.1
  obtain ⟨q, -, hq⟩ := SimpleGraph.exists_walk_hasse_pi_int_of_le hb.1
  exact (key p fun w hw ↦ ⟨(hp w hw).1, (hp w hw).2.trans ha.2⟩).symm.trans
    (key q fun w hw ↦ ⟨(hq w hw).1, (hq w hw).2.trans hb.2⟩)

/-- **The image of an integer box is a box of cells**: `π [lo, hi] = regionBox (π [lo, hi])`. -/
theorem image_torusCast_Icc_eq_regionBox (lo hi : ι → ℤ) :
    ZMod.torusCast N '' Icc lo hi = regionBox (ZMod.torusCast N '' Icc lo hi) := by
  refine (subset_regionBox _).antisymm fun x hx ↦ ?_
  have hx' : ∀ ν, ∃ c ∈ ZMod.torusCast N '' Icc lo hi, c ν = x ν := hx
  choose c hc hcx using hx'
  choose v hv hvc using hc
  refine ⟨fun ν ↦ v ν ν, ⟨fun ν ↦ (hv ν).1 ν, fun ν ↦ (hv ν).2 ν⟩, funext fun ν ↦ ?_⟩
  rw [ZMod.torusCast_apply, ← hcx ν, ← hvc ν, ZMod.torusCast_apply]

/-- **The smallest chain-connected box between two sets, in a window** (the hull of
`componentHull`): let `D` be a chain-connected box of cells of offsets `< m < N` from `y`, and
`E ⊆ D` nonempty; let `lo μ`, `hi μ` be the least and the greatest `μ`-coordinate of the lift
`P ∩ π⁻¹ E` of `E` to the window box `P = [ȳ, ȳ + m - 1]`. Then `D ∩ ⋂₀ 𝓡`, `𝓡` the
chain-connected boxes `R` with `E ⊆ R ⊆ D`, is `π [lo, hi]`, lifts to `[lo, hi]`, and is the
least member of `𝓡`. -/
theorem exists_inter_sInter_eq_image_Icc [Finite ι] [NeZero N] {m : ℕ} (hmN : m < N)
    {y : ι → ZMod N} {E D : Set (ι → ZMod N)} (hD : D = regionBox D)
    (hDc : ∀ c ∈ D, ∀ c' ∈ D, ChainIn D c c') (hDy : ∀ c ∈ D, ∀ μ, (c μ - y μ).val < m)
    (hED : E ⊆ D) (hE : E.Nonempty) :
    ∃ lo hi : ι → ℤ,
      (∀ μ, IsLeast ((fun v ↦ v μ) '' (Icc (ZMod.torusLift y)
        (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast N ⁻¹' E)) (lo μ)) ∧
      (∀ μ, IsGreatest ((fun v ↦ v μ) '' (Icc (ZMod.torusLift y)
        (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast N ⁻¹' E)) (hi μ)) ∧
      D ∩ ⋂₀ {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧ E ⊆ R ∧ R ⊆ D} =
        ZMod.torusCast N '' Icc lo hi ∧
      Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast N ⁻¹'
        (D ∩ ⋂₀ {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧ E ⊆ R ∧
          R ⊆ D}) = Icc lo hi ∧
      IsLeast {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧ E ⊆ R ∧ R ⊆ D}
        (D ∩ ⋂₀ {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧ E ⊆ R ∧
          R ⊆ D}) := by
  set F := {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧ E ⊆ R ∧ R ⊆ D}
  obtain ⟨e, he⟩ := hE
  obtain ⟨Lo, Hi, -, hDl⟩ := exists_Icc_eq_inter_preimage_torusCast hmN hD hDc hDy ⟨e, hED he⟩
  obtain ⟨ve, hveP, hve⟩ := exists_mem_Icc_torusCast_eq (hDy e (hED he))
  have hAne : ∀ μ, ∃ z, z ∈ (fun v ↦ v μ) '' (Icc (ZMod.torusLift y)
      (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast N ⁻¹' E) :=
    fun μ ↦ ⟨ve μ, ve, ⟨hveP, by rwa [mem_preimage, hve]⟩, rfl⟩
  have hlo : ∀ μ, ∃ l, IsLeast ((fun v ↦ v μ) '' (Icc (ZMod.torusLift y)
      (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast N ⁻¹' E)) l := fun μ ↦ by
    obtain ⟨l, hl, hle⟩ := Int.exists_least_of_bdd ⟨ZMod.torusLift y μ, by
      rintro _ ⟨a, ha, rfl⟩; exact ha.1.1 μ⟩ (hAne μ)
    exact ⟨l, hl, fun z hz ↦ hle z hz⟩
  have hhi : ∀ μ, ∃ l, IsGreatest ((fun v ↦ v μ) '' (Icc (ZMod.torusLift y)
      (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast N ⁻¹' E)) l := fun μ ↦ by
    obtain ⟨l, hl, hle⟩ := Int.exists_greatest_of_bdd
      ⟨(ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1 : ι → ℤ) μ, by
        rintro _ ⟨a, ha, rfl⟩; exact ha.1.2 μ⟩ (hAne μ)
    exact ⟨l, hl, fun z hz ↦ hle z hz⟩
  choose lo hlo using hlo
  choose hi hhi using hhi
  have hsub : ∀ {l h : ι → ℤ}, Icc (ZMod.torusLift y)
      (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast N ⁻¹' E ⊆ Icc l h →
        Icc lo hi ⊆ Icc l h := fun hAlh v hv ↦ by
    refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
    · obtain ⟨a, ha, hav⟩ := (hlo μ).1
      have hav' : a μ = lo μ := hav
      exact ((hAlh ha).1 μ).trans (hav'.trans_le (hv.1 μ))
    · obtain ⟨a, ha, hav⟩ := (hhi μ).1
      have hav' : a μ = hi μ := hav
      exact ((hv.2 μ).trans_eq hav'.symm).trans ((hAlh ha).2 μ)
  have hIccD : Icc lo hi ⊆ Icc Lo Hi := hsub fun a ha ↦ hDl.subset ⟨ha.1, hED ha.2⟩
  have hIccP : Icc lo hi ⊆ Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) :=
    fun v hv ↦ (hDl.symm.subset (hIccD hv)).1
  have hR₀ : ZMod.torusCast N '' Icc lo hi ∈ F := by
    refine ⟨image_torusCast_Icc_eq_regionBox lo hi, ?_, fun c hc ↦ ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact chainIn_image_torusCast_Icc ha hb
    · obtain ⟨v, hvP, rfl⟩ := exists_mem_Icc_torusCast_eq (hDy c (hED hc))
      exact ⟨v, ⟨fun μ ↦ (hlo μ).2 ⟨v, ⟨hvP, hc⟩, rfl⟩, fun μ ↦ (hhi μ).2 ⟨v, ⟨hvP, hc⟩, rfl⟩⟩,
        rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (hDl.symm.subset (hIccD hv)).2
  have hlow : ∀ R ∈ F, ZMod.torusCast N '' Icc lo hi ⊆ R := by
    rintro R ⟨hR, hRc, hER, hRD⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨l, h, -, hRl⟩ := exists_Icc_eq_inter_preimage_torusCast hmN hR hRc
      (fun c hc ↦ hDy c (hRD hc)) ⟨e, hER he⟩
    exact (hRl.symm.subset (hsub (fun a ha ↦ hRl.subset ⟨ha.1, hER ha.2⟩) hv)).2
  have hhull : D ∩ ⋂₀ F = ZMod.torusCast N '' Icc lo hi :=
    (inter_subset_right.trans (sInter_subset_of_mem hR₀)).antisymm fun x hx ↦
      ⟨hR₀.2.2.2 hx, mem_sInter.2 fun R hR ↦ hlow R hR hx⟩
  refine ⟨lo, hi, hlo, hhi, hhull, ?_, ?_⟩
  · rw [hhull]
    ext v
    refine ⟨fun ⟨hvP, w, hw, hwv⟩ ↦ ?_, fun hv ↦ ⟨hIccP hv, v, hv, rfl⟩⟩
    have hinj := ZMod.injOn_torusCast_Icc (N := N) (a := ZMod.torusLift y)
      (b := ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) fun ν ↦ by
        simp only [Pi.add_apply, add_sub_cancel_left]
        omega
    rwa [← hinj (hIccP hw) hvP hwv]
  · rw [hhull]
    exact ⟨hR₀, fun R hR ↦ hlow R hR⟩

/-- **The collar of the smallest box** (Codex rs44 (6.5), in a window): let `D` be a
chain-connected box with the cells of `N₁(D)` of offsets `< m < N` from `y`, and `E ⊆ D` with
`N_k(E) ⊆ D`. Then the `k`-cell enlargement of `D ∩ ⋂₀ 𝓡` (`𝓡` the chain-connected boxes between
`E` and `D`) lies in `D`: the lift of `D` reaches `k` sites beyond the extreme coordinates of the
lift of `E`. -/
theorem cubeNbhd_inter_sInter_subset [Finite ι] [NeZero N] {m k : ℕ} (hmN : m < N)
    {y : ι → ZMod N} {E D : Set (ι → ZMod N)} (hD : D = regionBox D)
    (hDc : ∀ c ∈ D, ∀ c' ∈ D, ChainIn D c c')
    (hDy : ∀ c ∈ cubeNbhd 1 D, ∀ μ, (c μ - y μ).val < m) (hED : E ⊆ D)
    (hk : cubeNbhd k E ⊆ D) :
    cubeNbhd k (D ∩ ⋂₀ {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧ E ⊆ R ∧
      R ⊆ D}) ⊆ D := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rintro c ⟨t, -, hc⟩
    have hct : (c + fun i ↦ (t i : ZMod N)) = c := Subsingleton.elim _ _
    rw [hct] at hc
    exact hc.1
  rcases E.eq_empty_or_nonempty with rfl | hE
  · have h0 : D ∩ ⋂₀ {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧ ∅ ⊆ R ∧
        R ⊆ D} ⊆ ∅ := inter_subset_right.trans (sInter_subset_of_mem
          ⟨by ext x; simp [regionBox], fun c hc ↦ hc.elim, subset_rfl, empty_subset D⟩)
    rintro c ⟨t, -, hc⟩
    exact (h0 hc).elim
  have hDy' : ∀ c ∈ D, ∀ μ, (c μ - y μ).val < m := fun c hc ↦ hDy c (subset_cubeNbhd 1 D hc)
  obtain ⟨lo, hi, hlo, hhi, hhull, -, -⟩ :=
    exists_inter_sInter_eq_image_Icc hmN hD hDc hDy' hED hE
  obtain ⟨Lo, Hi, hLH, hDl⟩ := exists_Icc_eq_inter_preimage_torusCast hmN hD hDc hDy'
    (hE.mono hED)
  have hP := Icc_sub_one_add_one_subset_of_cubeNbhd hmN hDy hLH hDl
  have hstep : ∀ a ∈ Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩
      ZMod.torusCast N ⁻¹' E, ∀ s ≤ k, ∀ t : ι → ℤ, (∀ ν, |t ν| ≤ s) →
        a + t ∈ Icc Lo Hi := by
    intro a ha s
    induction s with
    | zero =>
      intro _ t ht
      have ht0 : t = 0 := funext fun ν ↦ abs_nonpos_iff.1 (by exact_mod_cast ht ν)
      subst ht0
      rw [add_zero]
      exact hDl.subset ⟨ha.1, hED ha.2⟩
    | succ s ih =>
      intro hs t ht
      have hc := ih (by omega) (fun ν ↦ max (-(s : ℤ)) (min s (t ν))) fun ν ↦ by
        rw [abs_le]
        constructor <;> omega
      refine hDl.subset ⟨hP ⟨fun ν ↦ ?_, fun ν ↦ ?_⟩, ?_⟩
      · have h₁ : Lo ν ≤ a ν + max (-(s : ℤ)) (min s (t ν)) := hc.1 ν
        have h₂ := abs_le.1 (ht ν)
        push_cast at h₂
        simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
        omega
      · have h₁ : a ν + max (-(s : ℤ)) (min s (t ν)) ≤ Hi ν := hc.2 ν
        have h₂ := abs_le.1 (ht ν)
        push_cast at h₂
        simp only [Pi.add_apply, Pi.one_apply]
        omega
      · refine hk ⟨-t, fun ν ↦ ?_, ?_⟩
        · rw [Pi.neg_apply, abs_neg]
          exact (ht ν).trans (by exact_mod_cast hs)
        · have hat : (ZMod.torusCast N (a + t) + fun ν ↦ ((-t) ν : ZMod N)) =
              ZMod.torusCast N a := by
            funext ν
            simp
          rw [hat]
          exact ha.2
  have hlok : ∀ μ, Lo μ + k ≤ lo μ := fun μ ↦ by
    obtain ⟨a, ha, hav⟩ := (hlo μ).1
    have hav' : a μ = lo μ := hav
    have h := (hstep a ha k le_rfl (fun _ ↦ -(k : ℤ)) fun _ ↦ by simp).1 μ
    simp only [Pi.add_apply] at h
    omega
  have hhik : ∀ μ, hi μ + k ≤ Hi μ := fun μ ↦ by
    obtain ⟨a, ha, hav⟩ := (hhi μ).1
    have hav' : a μ = hi μ := hav
    have h := (hstep a ha k le_rfl (fun _ ↦ (k : ℤ)) fun _ ↦ by simp).2 μ
    simp only [Pi.add_apply] at h
    omega
  rintro c ⟨t, ht, hc⟩
  obtain ⟨v, hv, hvc⟩ := hhull.subset hc
  have hvt : v - t ∈ Icc Lo Hi := by
    refine ⟨fun μ ↦ ?_, fun μ ↦ ?_⟩
    · have h₁ := hlok μ
      have h₂ : lo μ ≤ v μ := hv.1 μ
      have h₃ := abs_le.1 (ht μ)
      simp only [Pi.sub_apply]
      omega
    · have h₁ := hhik μ
      have h₂ : v μ ≤ hi μ := hv.2 μ
      have h₃ := abs_le.1 (ht μ)
      simp only [Pi.sub_apply]
      omega
  have hcv : c = ZMod.torusCast N (v - t) := by
    funext ν
    have h := congrFun hvc ν
    simp only [ZMod.torusCast_apply, Pi.add_apply, Pi.sub_apply, Int.cast_sub] at h ⊢
    linear_combination -h
  rw [hcv]
  exact (hDl.symm.subset hvt).2

/-- **The one-cell enlargement of a small region lies in a window**: if `S` fits in `s` cells per
axis (offsets `< s` from `y`) and `s + 2 ≤ N`, the cells of `N₁(S)` have offsets `< s + 2` from
`y - 1`. -/
theorem FitsIn.exists_cubeNbhd_one {s : ℕ} {S : Set (ι → ZMod N)} (hS : FitsIn s S)
    (hsN : s + 2 ≤ N) : ∃ w : ι → ZMod N, ∀ c ∈ cubeNbhd 1 S, ∀ μ, (c μ - w μ).val < s + 2 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨y, hy⟩ := hS
  refine ⟨y - 1, fun c ⟨t, ht, hc⟩ μ ↦ ?_⟩
  have ha := hy _ hc μ
  have htμ := abs_le.1 (ht μ)
  push_cast at htμ
  obtain ⟨b, hb2, hbt⟩ : ∃ b : ℕ, b ≤ 2 ∧ (b : ℤ) = 1 - t μ := ⟨(1 - t μ).toNat, by omega, by omega⟩
  have key : c μ - (y - 1) μ =
      ((((c + fun i ↦ (t i : ZMod N)) μ - y μ).val + b : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ← Int.cast_natCast b, hbt]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    push_cast
    ring
  rw [key, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

end Host

section History

variable {ι X : Type*} {Nc : ℕ → ℕ} (cell : (j : ℕ) → X → (ι → ZMod (Nc j)))
  (h : (j : ℕ) → HistoryStep (ι → ZMod (Nc j)))

/-- **The hull of a component** `Z_t″(D)` (Divergences m16-par, ruling 2, the repair of CMP 122
p. 192 after (1.73); the coordinator's componentHull ruling): the smallest chain-connected box of
cells between the erosion `E₅(Ω_tᶜ) ∩ D` of the small-field complement and `D`, the intersection
`D ∩ ⋂₀ 𝓡` over the chain-connected boxes `R` with `E₅(Ω_tᶜ) ∩ D ⊆ R ⊆ D`. In a window it is the
least member of `𝓡`, the image of the integer box of the extreme coordinates of the lift of
`E₅(Ω_tᶜ) ∩ D` (`exists_componentHull_eq_image_Icc`). -/
def componentHull (t : ℕ) (D : Set (ι → ZMod (Nc t))) : Set (ι → ZMod (Nc t)) :=
  D ∩ ⋂₀ {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧
    cubeInterior 5 (smallFieldComplement cell h t) ∩ D ⊆ R ∧ R ⊆ D}

/-- **The hull forest** `Z_t″` inside a component `C` of `Z_j` (Divergences m16-par, ruling 2):
the union of the hulls `Z_t″(D)` of the components `D` of `Z_t` whose points lie in `C`. -/
noncomputable def hullForest (j : ℕ) (C : Set (ι → ZMod (Nc j))) (t : ℕ) :
    Set (ι → ZMod (Nc t)) :=
  ⋃ y ∈ {y | y ∈ largeFieldRegion cell h t ∧
      cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C},
    componentHull cell h t (regionComponent (largeFieldRegion cell h t) y)

/-- **A component missing the erosion has an empty hull**: if `E₅(Ω_tᶜ) ∩ D = ∅`, then
`Z_t″(D) = ∅`, the empty box being chain-connected and between them. -/
theorem componentHull_eq_empty [Nonempty ι] {t : ℕ} {D : Set (ι → ZMod (Nc t))}
    (hD : cubeInterior 5 (smallFieldComplement cell h t) ∩ D = ∅) :
    componentHull cell h t D = ∅ := by
  have hbox : (∅ : Set (ι → ZMod (Nc t))) = regionBox ∅ :=
    (eq_empty_of_subset_empty fun x hx ↦ by
      obtain ⟨c, hc, -⟩ := hx (Classical.arbitrary ι)
      exact hc).symm
  exact eq_empty_of_subset_empty fun c hc ↦
    mem_sInter.1 hc.2 ∅ ⟨hbox, fun _ h ↦ h.elim, hD.subset, empty_subset _⟩

/-- **The erosion lies in the hull**: `E₅(Ω_tᶜ) ∩ D ⊆ Z_t″(D)`. -/
theorem inter_subset_componentHull (t : ℕ) (D : Set (ι → ZMod (Nc t))) :
    cubeInterior 5 (smallFieldComplement cell h t) ∩ D ⊆ componentHull cell h t D :=
  fun _ hx ↦ ⟨hx.2, mem_sInter.2 fun _ hR ↦ hR.2.2.1 hx⟩

/-- **Sandwich**: the hull lies in the component, `Z_t″(D) ⊆ D`. -/
theorem componentHull_subset (t : ℕ) (D : Set (ι → ZMod (Nc t))) :
    componentHull cell h t D ⊆ D :=
  inter_subset_left

variable {cell h}

/-- **The hull in a window** (the coordinator's componentHull ruling): let `D` be a
chain-connected box of cells of level `t` of offsets `< m < N_t` from `y`, meeting `E₅(Ω_tᶜ)`,
and let `lo μ`, `hi μ` be the least and the greatest `μ`-coordinate of the lift of
`E₅(Ω_tᶜ) ∩ D` to the window box `P = [ȳ, ȳ + m - 1]`. Then `Z_t″(D) = π [lo, hi]`, it lifts to
`[lo, hi]`, and it is the least chain-connected box between `E₅(Ω_tᶜ) ∩ D` and `D`. -/
theorem exists_componentHull_eq_image_Icc [Finite ι] {t m : ℕ} [NeZero (Nc t)]
    (hmN : m < Nc t) {y : ι → ZMod (Nc t)} {D : Set (ι → ZMod (Nc t))} (hD : D = regionBox D)
    (hDc : ∀ c ∈ D, ∀ c' ∈ D, ChainIn D c c') (hDy : ∀ c ∈ D, ∀ μ, (c μ - y μ).val < m)
    (hne : (cubeInterior 5 (smallFieldComplement cell h t) ∩ D).Nonempty) :
    ∃ lo hi : ι → ℤ,
      (∀ μ, IsLeast ((fun v ↦ v μ) '' (Icc (ZMod.torusLift y)
        (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast (Nc t) ⁻¹'
          (cubeInterior 5 (smallFieldComplement cell h t) ∩ D))) (lo μ)) ∧
      (∀ μ, IsGreatest ((fun v ↦ v μ) '' (Icc (ZMod.torusLift y)
        (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩ ZMod.torusCast (Nc t) ⁻¹'
          (cubeInterior 5 (smallFieldComplement cell h t) ∩ D))) (hi μ)) ∧
      componentHull cell h t D = ZMod.torusCast (Nc t) '' Icc lo hi ∧
      Icc (ZMod.torusLift y) (ZMod.torusLift y + fun _ ↦ (m : ℤ) - 1) ∩
        ZMod.torusCast (Nc t) ⁻¹' componentHull cell h t D = Icc lo hi ∧
      IsLeast {R | R = regionBox R ∧ (∀ c ∈ R, ∀ c' ∈ R, ChainIn R c c') ∧
        cubeInterior 5 (smallFieldComplement cell h t) ∩ D ⊆ R ∧ R ⊆ D}
        (componentHull cell h t D) :=
  exists_inter_sInter_eq_image_Icc hmN hD hDc hDy inter_subset_right hne

/-- **The seven-cell collar of a hull** (Codex rs44 (6.5), coordinator ruling 3): a component `D`
of `Z_t` that is a box, with the cells of `N₁(D)` of offsets `< m < N_t` from a cell `w`,
contains the seven-cell enlargement of its hull, `N₇(Z_t″(D)) ⊆ D`. The seven-cell cubes around
`E₅(Ω_tᶜ)` lie in `N₂(Ω_tᶜ) ⊆ Z_t`, hence in their component (`cubeNbhd_inter_sInter_subset`). -/
theorem cubeNbhd_seven_componentHull_subset [Finite ι] {t m : ℕ} [NeZero (Nc t)]
    (hmN : m < Nc t) {w y : ι → ZMod (Nc t)}
    (hD : regionComponent (largeFieldRegion cell h t) y =
      regionBox (regionComponent (largeFieldRegion cell h t) y))
    (hDw : ∀ c ∈ cubeNbhd 1 (regionComponent (largeFieldRegion cell h t) y), ∀ μ,
      (c μ - w μ).val < m) :
    cubeNbhd 7 (componentHull cell h t (regionComponent (largeFieldRegion cell h t) y)) ⊆
      regionComponent (largeFieldRegion cell h t) y := by
  have h7 : cubeNbhd 7 (cubeInterior 5 (smallFieldComplement cell h t)) ⊆
      largeFieldRegion cell h t :=
    (cubeNbhd_cubeNbhd 2 5 _).symm.subset.trans ((cubeNbhd_mono 2
      ((cubeNbhd_subset_iff 5).2 subset_rfl)).trans (cubeNbhd_two_subset_largeFieldRegion cell h t))
  exact cubeNbhd_inter_sInter_subset hmN hD (fun c hc c' hc' ↦ chainIn_regionComponent hc hc')
    hDw inter_subset_right (cubeNbhd_inter_regionComponent_subset h7 y)

/-- **The collar enlargements of a hull stay one cell inside its component** (the class (6.6)
of Codex rs44, coordinator ruling 3): for a component `D` of `Z_t` that is a box with `N₁(D)` in
a window and `s ≤ 6`, `N_s(Z_t″(D)) ⊆ E₁(D)`. -/
theorem cubeNbhd_componentHull_subset_cubeInterior_one [Finite ι] {t s m : ℕ} [NeZero (Nc t)]
    (hs : s ≤ 6) (hmN : m < Nc t) {w y : ι → ZMod (Nc t)}
    (hD : regionComponent (largeFieldRegion cell h t) y =
      regionBox (regionComponent (largeFieldRegion cell h t) y))
    (hDw : ∀ c ∈ cubeNbhd 1 (regionComponent (largeFieldRegion cell h t) y), ∀ μ,
      (c μ - w μ).val < m) :
    cubeNbhd s (componentHull cell h t (regionComponent (largeFieldRegion cell h t) y)) ⊆
      cubeInterior 1 (regionComponent (largeFieldRegion cell h t) y) :=
  (cubeNbhd_subset_iff 1).1 ((cubeNbhd_cubeNbhd 1 s _).subset.trans
    ((cubeNbhd_mono_left (by omega) _).trans (cubeNbhd_seven_componentHull_subset hmN hD hDw)))

/-- **The window of a component inside a component acting** (the witness of the window
hypotheses of the collar lemmas): for `C` acting at level `j` and `j - 𝖭_j < t < j`, a component
`D` of `Z_t` whose points lie in `C` fits in `100` cells per axis (the tail of condition (ii) of
CMP 122 p. 178), so the cells of `N₁(D)` lie in a window of `102` cells when `102 ≤ N_t`. -/
theorem AcceptsAction.exists_cubeNbhd_one_regionComponent {Nwait : ℕ → ℕ} {j t : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) (ht : j - Nwait j < t)
    (htj : t < j) {y : ι → ZMod (Nc t)} (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C)
    (hN : 102 ≤ Nc t) :
    ∃ w : ι → ZMod (Nc t), ∀ c ∈ cubeNbhd 1 (regionComponent (largeFieldRegion cell h t) y),
      ∀ μ, (c μ - w μ).val < 102 :=
  (hC.2.2.2.2 t ht htj y hy hyC).exists_cubeNbhd_one hN

/-- **The seven-cell collar inside a component acting** (Codex rs44 (6.5), ruling 3): for `C`
acting at level `j`, `j - 𝖭_j < t < j` and `102 < N_t`, a component `D` of `Z_t` whose points lie
in `C` contains `N₇(Z_t″(D))`; `D` is a box and fits in `100` cells by the tail of condition (ii)
of CMP 122 p. 178. -/
theorem AcceptsAction.cubeNbhd_seven_componentHull_subset [Finite ι] {Nwait : ℕ → ℕ}
    {j t : ℕ} [NeZero (Nc t)] {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C)
    (ht : j - Nwait j < t) (htj : t < j) {y : ι → ZMod (Nc t)}
    (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C)
    (hN : 102 < Nc t) :
    cubeNbhd 7 (componentHull cell h t (regionComponent (largeFieldRegion cell h t) y)) ⊆
      regionComponent (largeFieldRegion cell h t) y := by
  obtain ⟨w, hw⟩ := hC.exists_cubeNbhd_one_regionComponent ht htj hy hyC hN.le
  exact _root_.LatticeGauge.LargeField.cubeNbhd_seven_componentHull_subset hN
    (hC.regionComponent_eq_regionBox_of_subset ht htj hy hyC) hw

/-- **The seven-cell collar at the top** (Codex rs44 (6.5), ruling 3): a component `C` acting at
level `j`, with `102 < N_j`, contains `N₇(Z_j″(C))`; `C` is a box and fits in `100` cells by
condition (i) of CMP 122 p. 178. -/
theorem AcceptsAction.cubeNbhd_seven_componentHull_self_subset [Finite ι] {Nwait : ℕ → ℕ}
    {j : ℕ} [NeZero (Nc j)] {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C)
    (hN : 102 < Nc j) :
    cubeNbhd 7 (componentHull cell h j C) ⊆ C := by
  obtain ⟨w, hw⟩ := hC.2.1.exists_cubeNbhd_one hN.le
  obtain ⟨z, -, rfl⟩ := hC.1
  exact _root_.LatticeGauge.LargeField.cubeNbhd_seven_componentHull_subset hN hC.eq_regionBox hw

/-- **The erosion inside a component of `C` lies in the forest**: `E₅(Ω_tᶜ) ∩ D ⊆ Z_t″` for a
component `D` of `Z_t` whose points lie in `C`. -/
theorem cubeInterior_inter_subset_hullForest {j t : ℕ} {C : Set (ι → ZMod (Nc j))}
    {y : ι → ZMod (Nc t)} (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C) :
    cubeInterior 5 (smallFieldComplement cell h t) ∩
        regionComponent (largeFieldRegion cell h t) y ⊆ hullForest cell h j C t :=
  fun _ hx ↦ mem_biUnion (x := y) ⟨hy, hyC⟩ (inter_subset_componentHull cell h t _ hx)

/-- **The forest lies in the components inside `C`** (Divergences m16-par, ruling 2): `Z_t″` lies
in the union of the components of `Z_t` whose points lie in `C`. -/
theorem hullForest_subset {j t : ℕ} {C : Set (ι → ZMod (Nc j))} :
    hullForest cell h j C t ⊆ ⋃ y ∈ {y | y ∈ largeFieldRegion cell h t ∧
      cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C},
        regionComponent (largeFieldRegion cell h t) y :=
  iUnion₂_mono fun _ _ ↦ componentHull_subset cell h t _

/-- **The forest lies in `Z_t` and in the points of `C`.** -/
theorem hullForest_subset_largeFieldRegion {j t : ℕ} {C : Set (ι → ZMod (Nc j))} :
    hullForest cell h j C t ⊆ largeFieldRegion cell h t ∧
      cell t ⁻¹' hullForest cell h j C t ⊆ cell j ⁻¹' C := by
  refine ⟨hullForest_subset.trans (iUnion₂_subset fun y _ ↦ regionComponent_subset _ y),
    fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hullForest_subset hx)
  exact hy.2 hxy

/-- **One hull per component**: the forest meets a component `D` of `Z_t` inside `C` in its hull,
`Z_t″ ∩ D = Z_t″(D)`. -/
theorem hullForest_inter_regionComponent {j t : ℕ} {C : Set (ι → ZMod (Nc j))}
    {y : ι → ZMod (Nc t)} (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C) :
    hullForest cell h j C t ∩ regionComponent (largeFieldRegion cell h t) y =
      componentHull cell h t (regionComponent (largeFieldRegion cell h t) y) := by
  refine Subset.antisymm (fun x ⟨hx, hxD⟩ ↦ ?_) fun x hx ↦
    ⟨mem_biUnion (x := y) ⟨hy, hyC⟩ hx, componentHull_subset cell h t _ hx⟩
  obtain ⟨z, -, hxz⟩ := mem_iUnion₂.1 hx
  have hxz' := componentHull_subset cell h t _ hxz
  rwa [← (regionComponent_eq_of_mem hxz').symm.trans (regionComponent_eq_of_mem hxD)]

/-- **The points of the forest lie in `100` cells of level `j` per axis** (CMP 122 p. 192 after
(1.73), "`Λ` is contained in a cube of the size `100 M`", corrected by Divergences m16-par): for
`C` acting at level `j`, one cube of `100` cells of level `j` per axis contains the points of
`Z_t″` for every `t`, by `Z_t″ ⊆ C` and condition (i). The cells of level `j` of the physical
tower have side `M R_j` in the units of level `j` (`physicalCell`): this is the bound `100 M R_k`,
and the printed `100 M` is its case `R_k = 1`. -/
theorem AcceptsAction.exists_forall_mem_preimage_hullForest {Nwait : ℕ → ℕ} {j : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) :
    ∃ z : ι → ZMod (Nc j), ∀ t, ∀ x ∈ cell t ⁻¹' hullForest cell h j C t, ∀ ν,
      (cell j x ν - z ν).val < 100 := by
  obtain ⟨z, hz⟩ := hC.2.1
  exact ⟨z, fun t x hx ↦ hz _ (hullForest_subset_largeFieldRegion.2 hx)⟩

variable (cell h) in
/-- **A component not acted upon lies in the erosion inside its parent** (the nesting of
Divergences m16-par, ruling 2, through the margin `Ŷ̃⁸ ⊆ Ω_{t+1}ᶜ` of [CA] (4.15.a)): if the
cell maps factor through a parent map `q` preserving touching and the cells of level `t` are
onto, the points of a component `D` of `Z_t` with `D ⊆ Z_t^post` lie in `E₅(Ω_{t+1}ᶜ) ∩ D′`,
`D′` the component of `Z_{t+1}` of the parent of a cell of `D`. -/
theorem preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent {t : ℕ}
    (q : (ι → ZMod (Nc t)) → ι → ZMod (Nc (t + 1))) (hq : ∀ x, cell (t + 1) x = q (cell t x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell t))
    {y : ι → ZMod (Nc t)}
    (hD : regionComponent (largeFieldRegion cell h t) y ⊆ postRegion cell h t) :
    cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆
      cell (t + 1) ⁻¹' (cubeInterior 5 (smallFieldComplement cell h (t + 1)) ∩
        regionComponent (largeFieldRegion cell h (t + 1)) (q y)) := by
  intro x hx
  rw [mem_preimage] at hx ⊢
  have hY : cell (t + 1) x ∈ incomingHull cell h (t + 1) :=
    preimage_postRegion_subset_preimage_incomingHull cell h t (hD hx)
  refine ⟨cubeInterior_mono 5
    (cubeNbhd_eight_incomingHull_subset_smallFieldComplement cell h (t + 1))
    (cubeNbhd_subset_cubeInterior_cubeNbhd (r := 0) (by norm_num) _ (subset_cubeNbhd 0 _ hY)), ?_⟩
  have hmem := image_regionComponent_postRegion_subset cell h q hq hqt hsurj y
    ⟨cell t x, mem_regionComponent_of_regionComponent_subset hD hx, rfl⟩
  rwa [hq]

variable (cell h) in
/-- **A child lies three cells inside its parent** (the margin of the nesting of Divergences
m16-par, ruling 2): under the hypotheses of
`preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent`, the three-cell
enlargement of the parent cells of `D` lies in the erosion `E₅(Ω_{t+1}ᶜ)` inside the parent `D′`,
hence in `Z_{t+1}″(D′)` (`inter_subset_componentHull`): `Ŷ̃³ ⊆ E₅(Ŷ̃⁸)` and `Ŷ̃¹⁰ ⊆ Z_{t+1}`. -/
theorem cubeNbhd_image_regionComponent_subset_cubeInterior_inter_regionComponent {t : ℕ}
    (q : (ι → ZMod (Nc t)) → ι → ZMod (Nc (t + 1))) (hq : ∀ x, cell (t + 1) x = q (cell t x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell t))
    {y : ι → ZMod (Nc t)}
    (hD : regionComponent (largeFieldRegion cell h t) y ⊆ postRegion cell h t) :
    cubeNbhd 3 (q '' regionComponent (largeFieldRegion cell h t) y) ⊆
      cubeInterior 5 (smallFieldComplement cell h (t + 1)) ∩
        regionComponent (largeFieldRegion cell h (t + 1)) (q y) := by
  rintro c ⟨s, hs, d, hd, hdc⟩
  obtain ⟨x, rfl⟩ := hsurj d
  have hY : q (cell t x) ∈ incomingHull cell h (t + 1) := by
    rw [← hq]
    exact preimage_postRegion_subset_preimage_incomingHull cell h t (hD hd)
  have hc3 : c ∈ cubeNbhd 3 (incomingHull cell h (t + 1)) := ⟨s, hs, hdc ▸ hY⟩
  have hcE : c ∈ cubeInterior 5 (smallFieldComplement cell h (t + 1)) :=
    cubeInterior_mono 5 (cubeNbhd_eight_incomingHull_subset_smallFieldComplement cell h (t + 1))
      (cubeNbhd_subset_cubeInterior_cubeNbhd (by norm_num) _ hc3)
  have hZ : cubeNbhd 3 (incomingHull cell h (t + 1)) ⊆ largeFieldRegion cell h (t + 1) :=
    fun e he ↦ cubeNbhd_two_subset_largeFieldRegion cell h (t + 1) (subset_cubeNbhd 2 _
      (cubeInterior_subset 5 _ (cubeInterior_mono 5
        (cubeNbhd_eight_incomingHull_subset_smallFieldComplement cell h (t + 1))
        (cubeNbhd_subset_cubeInterior_cubeNbhd (by norm_num) _ he))))
  have hpar := image_regionComponent_postRegion_subset cell h q hq hqt hsurj y
    ⟨cell t x, mem_regionComponent_of_regionComponent_subset hD hd, rfl⟩
  obtain ⟨p, hp, hcp⟩ := exists_chainIn_cubeNbhd 3 {q (cell t x)} c ⟨s, hs, by rw [hdc]; rfl⟩
  rw [mem_singleton_iff] at hp
  subst hp
  have hsub : cubeNbhd 3 {q (cell t x)} ⊆ largeFieldRegion cell h (t + 1) :=
    (cubeNbhd_mono 3 (singleton_subset_iff.2 hY)).trans hZ
  refine ⟨hcE, ?_⟩
  rw [← regionComponent_eq_of_mem hpar]
  exact ⟨hZ hc3, (hcp.mono hsub).symm⟩

/-- **Nesting of the hulls** (Divergences m16-par, ruling 2): under the hypotheses of
`preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent`, the points of
`Z_t″(D)` lie in `Z_{t+1}″(D′)`. -/
theorem preimage_componentHull_subset_preimage_componentHull {t : ℕ}
    (q : (ι → ZMod (Nc t)) → ι → ZMod (Nc (t + 1))) (hq : ∀ x, cell (t + 1) x = q (cell t x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell t))
    {y : ι → ZMod (Nc t)}
    (hD : regionComponent (largeFieldRegion cell h t) y ⊆ postRegion cell h t) :
    cell t ⁻¹' componentHull cell h t (regionComponent (largeFieldRegion cell h t) y) ⊆
      cell (t + 1) ⁻¹' componentHull cell h (t + 1)
        (regionComponent (largeFieldRegion cell h (t + 1)) (q y)) :=
  (preimage_mono (componentHull_subset cell h t _)).trans
    ((preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent cell h q hq hqt
      hsurj hD).trans (preimage_mono (inter_subset_componentHull cell h _ _)))

/-- **The parent is unique** (the forest property of Divergences m16-par, ruling 2): under the
hypotheses of `preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent`, a
component of `Z_{t+1}` meeting the points of `D` is the parent `D′`. -/
theorem eq_of_preimage_regionComponent_inter_nonempty {t : ℕ}
    (q : (ι → ZMod (Nc t)) → ι → ZMod (Nc (t + 1))) (hq : ∀ x, cell (t + 1) x = q (cell t x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell t))
    {y : ι → ZMod (Nc t)}
    (hD : regionComponent (largeFieldRegion cell h t) y ⊆ postRegion cell h t)
    {z : ι → ZMod (Nc (t + 1))}
    (hz : (cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ∩
      cell (t + 1) ⁻¹' regionComponent (largeFieldRegion cell h (t + 1)) z).Nonempty) :
    regionComponent (largeFieldRegion cell h (t + 1)) z =
      regionComponent (largeFieldRegion cell h (t + 1)) (q y) := by
  obtain ⟨x, hx, hxz⟩ := hz
  have hx' := (preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent cell h q
    hq hqt hsurj hD hx).2
  exact (regionComponent_eq_of_mem hxz).symm.trans (regionComponent_eq_of_mem hx')

/-- **Survival of a component** (the parent chain of the forest of Divergences m16-par, ruling
2): under a tower of parent maps `q` preserving touching on the levels `t, …, j - 1`, with the
cells of those levels onto, if the component of `Z_s` of the cell of `x₀` is not acted upon at
any level `t ≤ s < j` (it lies in `Z_s^post`, e.g. `regionComponent_subset_postRegion`), the
points of the component of `Z_t` of the cell of `x₀` lie in the component of `Z_j` of the cell of
`x₀`. -/
theorem preimage_regionComponent_subset_preimage_regionComponent {t j : ℕ} (htj : t ≤ j)
    (q : (s : ℕ) → (ι → ZMod (Nc s)) → ι → ZMod (Nc (s + 1)))
    (hq : ∀ s, t ≤ s → s < j → ∀ x, cell (s + 1) x = q s (cell s x))
    (hqt : ∀ s, t ≤ s → s < j → ∀ a b, CellsTouch a b → CellsTouch (q s a) (q s b))
    (hsurj : ∀ s, t ≤ s → s < j → Function.Surjective (cell s)) (x₀ : X)
    (hpost : ∀ s, t ≤ s → s < j → regionComponent (largeFieldRegion cell h s) (cell s x₀) ⊆
      postRegion cell h s) :
    cell t ⁻¹' regionComponent (largeFieldRegion cell h t) (cell t x₀) ⊆
      cell j ⁻¹' regionComponent (largeFieldRegion cell h j) (cell j x₀) := by
  have key : ∀ s, t ≤ s → s ≤ j →
      cell t ⁻¹' regionComponent (largeFieldRegion cell h t) (cell t x₀) ⊆
        cell s ⁻¹' regionComponent (largeFieldRegion cell h s) (cell s x₀) := by
    refine Nat.le_induction (fun _ ↦ subset_rfl) fun s hts ih hsj ↦ ?_
    have hstep := preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent cell
      h (q s) (hq s hts (by omega)) (hqt s hts (by omega)) (hsurj s hts (by omega))
      (hpost s hts (by omega))
    rw [← hq s hts (by omega) x₀] at hstep
    exact (ih (by omega)).trans (hstep.trans (preimage_mono inter_subset_right))
  exact key j htj le_rfl

/-- **The ancestors of a component meeting `C` lie in `C`** (the witness of the parent hypothesis
of `preimage_componentHull_subset_preimage_hullForest`): if the cell of level `j`
of `x₀` lies in `C`, a component of `Z_j`, and the components of the cells of `x₀` are not acted
upon at the levels `t ≤ s < j`, the points of the component of `Z_t` of the cell of `x₀` lie in
`C`. -/
theorem AcceptsAction.preimage_regionComponent_subset_of_forall {Nwait : ℕ → ℕ} {t j : ℕ}
    {C : Set (ι → ZMod (Nc j))} (hC : AcceptsAction cell h Nwait j C) (htj : t ≤ j)
    (q : (s : ℕ) → (ι → ZMod (Nc s)) → ι → ZMod (Nc (s + 1)))
    (hq : ∀ s, t ≤ s → s < j → ∀ x, cell (s + 1) x = q s (cell s x))
    (hqt : ∀ s, t ≤ s → s < j → ∀ a b, CellsTouch a b → CellsTouch (q s a) (q s b))
    (hsurj : ∀ s, t ≤ s → s < j → Function.Surjective (cell s)) {x₀ : X} (hx₀ : cell j x₀ ∈ C)
    (hpost : ∀ s, t ≤ s → s < j → regionComponent (largeFieldRegion cell h s) (cell s x₀) ⊆
      postRegion cell h s) :
    cell t ⁻¹' regionComponent (largeFieldRegion cell h t) (cell t x₀) ⊆ cell j ⁻¹' C := by
  obtain ⟨z, -, rfl⟩ := hC.1
  rw [← regionComponent_eq_of_mem hx₀]
  exact preimage_regionComponent_subset_preimage_regionComponent htj q hq hqt hsurj x₀ hpost

/-- **Nesting in the forest** (Divergences m16-par, ruling 2): the points of the hull of a
component `D` of `Z_t`, not acted upon at level `t`, lie in `Z_{t+1}″` when its parent `D′` lies
in `C`. -/
theorem preimage_componentHull_subset_preimage_hullForest {j t : ℕ} {C : Set (ι → ZMod (Nc j))}
    (q : (ι → ZMod (Nc t)) → ι → ZMod (Nc (t + 1))) (hq : ∀ x, cell (t + 1) x = q (cell t x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell t))
    {y : ι → ZMod (Nc t)} (hy : y ∈ largeFieldRegion cell h t)
    (hD : regionComponent (largeFieldRegion cell h t) y ⊆ postRegion cell h t)
    (hD'C : cell (t + 1) ⁻¹' regionComponent (largeFieldRegion cell h (t + 1)) (q y) ⊆
      cell j ⁻¹' C) :
    cell t ⁻¹' componentHull cell h t (regionComponent (largeFieldRegion cell h t) y) ⊆
      cell (t + 1) ⁻¹' hullForest cell h j C (t + 1) := by
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hx₀' : x₀ ∈ cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y := by
    rw [mem_preimage, hx₀]
    exact mem_regionComponent_self hy
  have hqy := (preimage_regionComponent_subset_preimage_cubeInterior_inter_regionComponent cell h q
    hq hqt hsurj hD hx₀').2.1
  rw [hq, hx₀] at hqy
  exact (preimage_componentHull_subset_preimage_componentHull q hq hqt hsurj hD).trans
    (preimage_mono fun _ hx ↦ mem_biUnion (x := q y) ⟨hqy, hD'C⟩ hx)

/-- **Nesting at the top** (Divergences m16-par, ruling 2): for `C` a component of `Z_{t+1}`
accepting the action, the parent of a component `D` of `Z_t` inside `C`, not acted upon at level
`t`, is `C`, and the points of `Z_t″(D)` lie in `Z_{t+1}″(C)`. -/
theorem AcceptsAction.preimage_componentHull_subset_preimage_componentHull_self
    {Nwait : ℕ → ℕ} {t : ℕ} {C : Set (ι → ZMod (Nc (t + 1)))}
    (hC : AcceptsAction cell h Nwait (t + 1) C)
    (q : (ι → ZMod (Nc t)) → ι → ZMod (Nc (t + 1))) (hq : ∀ x, cell (t + 1) x = q (cell t x))
    (hqt : ∀ a b, CellsTouch a b → CellsTouch (q a) (q b)) (hsurj : Function.Surjective (cell t))
    {y : ι → ZMod (Nc t)} (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell (t + 1) ⁻¹' C)
    (hD : regionComponent (largeFieldRegion cell h t) y ⊆ postRegion cell h t) :
    cell t ⁻¹' componentHull cell h t (regionComponent (largeFieldRegion cell h t) y) ⊆
      cell (t + 1) ⁻¹' componentHull cell h (t + 1) C := by
  obtain ⟨x₀, hx₀⟩ := hsurj y
  have hx₀' : x₀ ∈ cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y := by
    rw [mem_preimage, hx₀]
    exact mem_regionComponent_self hy
  obtain ⟨z, -, rfl⟩ := hC.1
  have hpar := eq_of_preimage_regionComponent_inter_nonempty q hq hqt hsurj hD (z := z)
    ⟨x₀, hx₀', hyC hx₀'⟩
  rw [hpar]
  exact preimage_componentHull_subset_preimage_componentHull q hq hqt hsurj hD

/-- **Siblings are separated** (the forest property of Divergences m16-par, ruling 2): no cell of
the hull of a component of `Z_t` touches a cell of the hull of another one; in particular the
hulls are disjoint. -/
theorem not_cellsTouch_of_mem_componentHull {t : ℕ} {y₁ y₂ : ι → ZMod (Nc t)}
    (hne : regionComponent (largeFieldRegion cell h t) y₁ ≠
      regionComponent (largeFieldRegion cell h t) y₂)
    {a b : ι → ZMod (Nc t)}
    (ha : a ∈ componentHull cell h t (regionComponent (largeFieldRegion cell h t) y₁))
    (hb : b ∈ componentHull cell h t (regionComponent (largeFieldRegion cell h t) y₂)) :
    ¬ CellsTouch a b :=
  not_cellsTouch_of_regionComponent_ne hne (componentHull_subset cell h t _ ha)
    (componentHull_subset cell h t _ hb)

/-- **One component: the forest is the single hull of the printed set** (Divergences m16-par):
if the cells of level `t` are onto and the cells of level `t` of `C` meet `Z_t` only in the
component `D` of `y`, whose points lie in `C`, then the printed set `E₅(Ω_tᶜ) ∩ C` (on the cells
of level `t` of `C`) is `E₅(Ω_tᶜ) ∩ D`, and `Z_t″` is the single hull `Z_t″(D)` of the first
ruling. -/
theorem hullForest_eq_componentHull_of_inter_subset {j t : ℕ} {C : Set (ι → ZMod (Nc j))}
    (hsurj : Function.Surjective (cell t)) {y : ι → ZMod (Nc t)}
    (hy : y ∈ largeFieldRegion cell h t)
    (hyC : cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y ⊆ cell j ⁻¹' C)
    (hone : largeFieldRegion cell h t ∩ cell t '' (cell j ⁻¹' C) ⊆
      regionComponent (largeFieldRegion cell h t) y) :
    cubeInterior 5 (smallFieldComplement cell h t) ∩ cell t '' (cell j ⁻¹' C) =
        cubeInterior 5 (smallFieldComplement cell h t) ∩
          regionComponent (largeFieldRegion cell h t) y ∧
      hullForest cell h j C t =
        componentHull cell h t (regionComponent (largeFieldRegion cell h t) y) := by
  have hD : regionComponent (largeFieldRegion cell h t) y ⊆ cell t '' (cell j ⁻¹' C) :=
    fun c hc ↦ by
      obtain ⟨x, rfl⟩ := hsurj c
      exact ⟨x, hyC hc, rfl⟩
  refine ⟨Subset.antisymm (fun c hc ↦ ⟨hc.1, hone ⟨cubeNbhd_two_subset_largeFieldRegion cell h t
    (subset_cubeNbhd 2 _ (cubeInterior_subset 5 _ hc.1)), hc.2⟩⟩) fun c hc ↦ ⟨hc.1, hD hc.2⟩,
    Subset.antisymm (iUnion₂_subset fun z hz ↦ ?_) fun c hc ↦ mem_biUnion (x := y) ⟨hy, hyC⟩ hc⟩
  obtain ⟨x, rfl⟩ := hsurj z
  have hzD : cell t x ∈ regionComponent (largeFieldRegion cell h t) y :=
    hone ⟨hz.1, x, hz.2 (mem_regionComponent_self hz.1), rfl⟩
  rw [regionComponent_eq_of_mem hzD]

/-- **At the top the forest is the hull of `C`** (the witness of the hypotheses of
`hullForest_eq_componentHull_of_inter_subset`): for `C` a component of `Z_j` accepting the action
and the cells of level `j` onto, `Z_j″ = Z_j″(C)`. -/
theorem AcceptsAction.hullForest_self_eq {Nwait : ℕ → ℕ} {j : ℕ} {C : Set (ι → ZMod (Nc j))}
    (hC : AcceptsAction cell h Nwait j C) (hsurj : Function.Surjective (cell j)) :
    hullForest cell h j C j = componentHull cell h j C := by
  obtain ⟨z, hz, rfl⟩ := hC.1
  exact (hullForest_eq_componentHull_of_inter_subset hsurj hz subset_rfl
    fun c hc ↦ image_preimage_subset _ _ hc.2).2

end History

end LatticeGauge.LargeField
