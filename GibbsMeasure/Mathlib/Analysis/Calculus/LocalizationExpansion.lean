/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.MixedFwdDiff
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Bałaban's localization expansion

T. Bałaban, CMP 116 (1988) 1, §6 (journal numbering; §1 in the numbering of the decoupling
expansion `sum_powerset_filter_mixedFwdDiff`, which cites it as (1.9)–(1.10)). A nonlocal function
`E` (a propagator, a minimiser, a term of the action built from them) is localized as follows:

* **the `s`-dependence** (p. 5): interpolation parameters `s(Δ)` are attached to the cubes `Δ` of a
  family `σ₀`; a term of a random walk expansion with localization domain `D` is multiplied by
  `∏_{Δ ∈ D} s(Δ)`: the carrier's weakened sums `Parametrix.weakenedSum` of polymer parts
  (`Analysis/Matrix/Parametrix/Polymer`, with the component restriction of
  `Parametrix/WeakenedLocalize`);
* **(6.9)**: `E(1) = ∑_{σ ⊆ σ₀} Δ^σ E(0)`, Newton's formula on the cube of the parameters
  (`sum_powerset_mixedFwdDiff`);
* **(6.10)**: at `s(σᶜ) = 0` the function sees only the parameters of the part of `σ` joined to
  the root (the cube `□̃⁴` where `E` is localized, or the boundary layer in CMP 122 (1.61)–(1.63))
  through the unparametrized cubes `N` and `σ` (`SimpleGraph.rootPart`). The terms with
  `σ ⊄ rootPart σ` vanish, and `E(1)` is the sum over the domains `σ` joined to the root:
  `sum_powerset_filter_rootPart_mixedFwdDiff` (mixed differences, the form the Cauchy bound
  `norm_mixedFwdDiff_le_exp` estimates, CMP 116 (6.23)–(6.24)) and
  `sum_powerset_filter_rootPart_setIntegral_iteratedFDeriv` (Bałaban's integral form).

The NL1 form of the same expansion, for polymer activities with the parameters `P₀ X` of the
polymer set to `1`, is `Localization.localize` with `Localization.sum_localize` and
`Localization.interpolate_eq_zero_of_not_connected` (`Analysis/Complex/Localize`); the statements
here are the general form with an arbitrary root `ρ` and set `N` of unparametrized cubes, which
CMP 122 (1.61)–(1.63) need (`N = Λ`, `ρ` the boundary layer).

The locality hypothesis of (6.10) is checked on the terms of a localized sum: a term whose
localization domain is connected, lies in `N ∪ u` and meets the part joined to the root has all
its parametrized cubes in that part (`inter_subset_rootPart_of_connected`); "the kernels vanish
unless both arguments are in one component of `Y(σ)`" (CMP 116 p. 6).

The reachability of the root is `Relation.ReflTransGen` of adjacency inside `N ∪ u`; the
monotonicity `rootPart_mono` and the restriction identity `rootPart_inter_rootPart` (the part of
`u ⊆ t` joined to the root is unchanged when `u` is cut down to the part of `t` joined to it) turn
the locality at each vertex of the cube into the hypothesis of the decoupling expansion.

## Numbering

CMP 116 continues the section numbering of CMP 109 (§§0–5): its sections are §6 (localizations)
and §7 (the cluster expansion), and CMP 122 cites them as `(6.10) [I]`, `(7.1) [I]`,
`(7.13) [I]`. The extraction used by the carrier numbers them §1, §2, so the carrier's
"CMP 116 (1.10)", "(2.13)" are the journal's (6.10), (7.13).
-/

@[expose] public section

noncomputable section

open Finset

namespace SimpleGraph

variable {B : Type*} [DecidableEq B] (G : SimpleGraph B)

open Classical in
/-- **The part of `u` joined to the root** (CMP 116 (6.10)): the vertices of `u` reached from a
vertex of `ρ` by a chain of adjacent vertices of `N ∪ u`. For `N = ∅` and `ρ` the root cube, the
component `Y₀` of `□̃⁴ ∪ σ` containing `□̃⁴`, without `□̃⁴`. -/
def rootPart (N ρ u : Finset B) : Finset B :=
  u.filter fun c => ∃ r ∈ ρ,
    Relation.ReflTransGen (fun a b => a ∈ N ∪ u ∧ b ∈ N ∪ u ∧ G.Adj a b) r c

variable {G}

theorem mem_rootPart {N ρ u : Finset B} {c : B} :
    c ∈ G.rootPart N ρ u ↔ c ∈ u ∧ ∃ r ∈ ρ,
      Relation.ReflTransGen (fun a b => a ∈ N ∪ u ∧ b ∈ N ∪ u ∧ G.Adj a b) r c := by
  classical
  simp [rootPart]

theorem rootPart_subset (N ρ u : Finset B) : G.rootPart N ρ u ⊆ u := fun _ hc =>
  (mem_rootPart.1 hc).1

/-- The part joined to the root grows with the parametrized set. -/
theorem rootPart_mono {N ρ u t : Finset B} (hut : u ⊆ t) :
    G.rootPart N ρ u ⊆ G.rootPart N ρ t := fun c hc => by
  obtain ⟨hcu, r, hr, hrc⟩ := mem_rootPart.1 hc
  refine mem_rootPart.2 ⟨hut hcu, r, hr, Relation.ReflTransGen.mono (fun a b hab => ?_) _ _ hrc⟩
  exact ⟨union_subset_union_right hut hab.1, union_subset_union_right hut hab.2.1, hab.2.2⟩

/-- **Cutting `u ⊆ t` down to the part of `t` joined to the root** does not change the part of `u`
joined to the root: the chains from the root inside `N ∪ u` only visit vertices of `u` joined to
it. -/
theorem rootPart_inter_rootPart {N ρ u t : Finset B} (hut : u ⊆ t) :
    G.rootPart N ρ (u ∩ G.rootPart N ρ t) = G.rootPart N ρ u := by
  refine (rootPart_mono inter_subset_left).antisymm fun c hc => ?_
  obtain ⟨hcu, r, hr, hrc⟩ := mem_rootPart.1 hc
  have hin : ∀ v, v ∈ N ∪ u →
      Relation.ReflTransGen (fun a b => a ∈ N ∪ u ∧ b ∈ N ∪ u ∧ G.Adj a b) r v →
        v ∈ N ∪ (u ∩ G.rootPart N ρ t) := fun v hv hrv => by
    rcases mem_union.1 hv with hvN | hvu
    · exact mem_union_left _ hvN
    · exact mem_union_right _ (mem_inter.2 ⟨hvu,
        rootPart_mono hut (mem_rootPart.2 ⟨hvu, r, hr, hrv⟩)⟩)
  have key : ∀ v, Relation.ReflTransGen (fun a b => a ∈ N ∪ u ∧ b ∈ N ∪ u ∧ G.Adj a b) r v →
      Relation.ReflTransGen
        (fun a b => a ∈ N ∪ (u ∩ G.rootPart N ρ t) ∧ b ∈ N ∪ (u ∩ G.rootPart N ρ t) ∧ G.Adj a b)
        r v := by
    intro v hrv
    induction hrv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c' hrb hbc ih =>
      exact ih.tail ⟨hin b hbc.1 hrb, hin c' hbc.2.1 (hrb.tail hbc), hbc.2.2⟩
  exact mem_rootPart.2 ⟨mem_inter.2 ⟨hcu, rootPart_mono hut hc⟩, r, hr, key c hrc⟩

/-- The part joined to the root is joined to the root. -/
theorem rootPart_rootPart (N ρ u : Finset B) :
    G.rootPart N ρ (G.rootPart N ρ u) = G.rootPart N ρ u := by
  have h := rootPart_inter_rootPart (G := G) (N := N) (ρ := ρ) (subset_refl u)
  rwa [inter_eq_right.2 (rootPart_subset N ρ u)] at h

end SimpleGraph

namespace SimpleGraph

variable {B : Type*} [DecidableEq B] {G : SimpleGraph B}

/-- **The terms of a localized sum lie in the part joined to the root** (CMP 116 p. 6): a
connected localization domain `D` inside `N ∪ u` that contains a vertex reached from the root
inside `N ∪ u` has all its vertices of `u` in the part joined to the root. -/
theorem inter_subset_rootPart_of_connected {N ρ u D : Finset B}
    (hD : (G.induce (D : Set B)).Connected) (hDu : D ⊆ N ∪ u) {r v : B} (hr : r ∈ ρ)
    (hv : v ∈ D)
    (hrv : Relation.ReflTransGen (fun a b => a ∈ N ∪ u ∧ b ∈ N ∪ u ∧ G.Adj a b) r v) :
    D ∩ u ⊆ G.rootPart N ρ u := fun c hc => by
  obtain ⟨hcD, hcu⟩ := mem_inter.1 hc
  have hvc := (reachable_iff_reflTransGen _ _).1 (hD.preconnected ⟨v, hv⟩ ⟨c, hcD⟩)
  have hvc' : Relation.ReflTransGen (fun a b => a ∈ N ∪ u ∧ b ∈ N ∪ u ∧ G.Adj a b) v c :=
    hvc.lift Subtype.val fun a b hab => ⟨hDu a.2, hDu b.2, hab⟩
  exact mem_rootPart.2 ⟨hcu, r, hr, hrv.trans hvc'⟩

end SimpleGraph

section Expansion

variable {B M E : Type*} [DecidableEq B] [AddCommMonoid M] [AddCommGroup E] {G : SimpleGraph B}
  {N ρ : Finset B}

/-- **The terms not joined to the root vanish** (CMP 116 (6.10)): under the locality hypothesis of
`sum_powerset_filter_rootPart_mixedFwdDiff`, the mixed difference over `t ⊆ s` vanishes unless `t`
is joined to the root. -/
theorem mixedFwdDiff_eq_zero_of_rootPart_ne (h : B → M) (f : M → E) {s t : Finset B}
    (hts : t ⊆ s) (y : M)
    (hf : ∀ u ⊆ s, f (y + ∑ j ∈ u, h j) = f (y + ∑ j ∈ G.rootPart N ρ u, h j))
    (ht : G.rootPart N ρ t ≠ t) : mixedFwdDiff h t f y = 0 :=
  mixedFwdDiff_eq_zero_of_not_subset h f
    (fun hsub => ht ((SimpleGraph.rootPart_subset N ρ t).antisymm hsub)) fun u hut => by
      rw [hf u (hut.trans hts), hf _ (inter_subset_left.trans (hut.trans hts)),
        SimpleGraph.rootPart_inter_rootPart hut]

/-- **Bałaban's localization expansion** (CMP 116 (6.9)–(6.10)), with mixed differences: if at
every vertex `y + ∑_{j ∈ u} h j`, `u ⊆ s`, of the cube of the parameters the function only sees
the parameters of the part of `u` joined to the root, then
`f (y + ∑_{i ∈ s} h i) = ∑_{t ⊆ s joined to the root} Δ^t f (y)`. -/
theorem sum_powerset_filter_rootPart_mixedFwdDiff (h : B → M) (f : M → E) (s : Finset B) (y : M)
    (hf : ∀ u ⊆ s, f (y + ∑ j ∈ u, h j) = f (y + ∑ j ∈ G.rootPart N ρ u, h j)) :
    ∑ t ∈ s.powerset with G.rootPart N ρ t = t, mixedFwdDiff h t f y = f (y + ∑ i ∈ s, h i) := by
  rw [← sum_powerset_filter_mixedFwdDiff h f s (G.rootPart N ρ) y fun t hts u hut => by
    rw [hf u (hut.trans hts), hf _ (inter_subset_left.trans (hut.trans hts)),
      SimpleGraph.rootPart_inter_rootPart hut]]
  exact sum_congr (filter_congr fun t _ =>
    ⟨fun h => h.symm ▸ subset_rfl, fun h => (SimpleGraph.rootPart_subset N ρ t).antisymm h⟩)
    fun _ _ => rfl

end Expansion

section Integral

variable {B V F : Type*} [DecidableEq B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {G : SimpleGraph B}
  {N ρ : Finset B} {f : V → F} {U : Set V}

/-- **Bałaban's localization expansion in integral form** (CMP 116 (6.10)): under the locality
hypothesis of `sum_powerset_filter_rootPart_mixedFwdDiff`, if `f` is `C^{#s}` on an open set
containing the cube of the parameters,
`f (y + ∑_{i ∈ s} h i) = ∑_{t ⊆ s joined to the root} ∫_{[0,1]^t} (∏_{i ∈ t} ∂_{h i}) f`. -/
theorem sum_powerset_filter_rootPart_setIntegral_iteratedFDeriv {s : Finset B}
    (e : ∀ t : Finset B, Fin #t ≃ t) (hU : IsOpen U) (hf : ContDiffOn ℝ #s f U) (h : B → V)
    (y : V) (hyU : ∀ u : B → ℝ, (∀ i ∈ s, u i ∈ Set.Icc 0 1) → y + ∑ i ∈ s, u i • h i ∈ U)
    (hloc : ∀ u ⊆ s, f (y + ∑ j ∈ u, h j) = f (y + ∑ j ∈ G.rootPart N ρ u, h j)) :
    ∑ t ∈ s.powerset with G.rootPart N ρ t = t, ∫ u in Set.Icc (0 : t → ℝ) 1,
        iteratedFDeriv ℝ #t f (y + ∑ i : t, u i • h i) (fun l => h (e t l)) =
      f (y + ∑ i ∈ s, h i) := by
  rw [← sum_powerset_filter_rootPart_mixedFwdDiff (G := G) (N := N) (ρ := ρ) h f s y hloc]
  refine sum_congr rfl fun t ht => ?_
  have hts := mem_powerset.1 (mem_filter.1 ht).1
  exact (mixedFwdDiff_eq_setIntegral_iteratedFDeriv (e t) hU
    (hf.of_le (by exact_mod_cast card_le_card hts)) h y
    (add_sum_smul_mem_of_subset hts h y hyU)).symm

end Integral
