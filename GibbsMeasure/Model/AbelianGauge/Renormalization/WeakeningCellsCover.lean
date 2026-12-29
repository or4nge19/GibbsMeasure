/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalization
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSeparation
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.CubeWallGraphMap

/-!
# The weakening cells under the reduction of the torus

The parameters of the first localization on the torus `(ℤ/n)³` of `M`-cubes are the photon
reconstruction cubes (labels on `(ℤ/n)³`), the photon square-root cubes (labels on `(ℤ/K)³`,
`n = L K`) and the fermion partition cubes (labels on `(ℤ/n)³`); `Polymer.weakeningCells L q` is
the set of `M`-cubes met by `q` (NLM1 §5.1). For a cover `n ∣ n'`, `K ∣ K'` (QED3.tex 31a47c5
l.13024–13036: "A lifted parameter component maps into one smaller component, since shared sites
and common faces project"):

* `torusReduce_mem_weakeningCells`: the reduction of a cell of a parameter `q` of the cover is a
  cell of the reduced parameter (labels reduced componentwise);
* `torusReduce_eq_or_adj`: two cells that are equal or share a wall reduce to cells that are equal
  or share a wall (`SimpleGraph.cubeWallGraph_adj_map`);
* `torusReduce_mem_weakeningCells_witness`: two distinct cells of one parameter of `(ℤ/2)³` that
  share a wall reduce to one cell of `(ℤ/1)³` (the reduction is not injective on cells).

Only the direction from the cover down is stated; the lifting direction (a cell of a reduced
parameter is the reduction of a cell of some lift of it) is not.
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.Polymer

/-- **The reduction of a weakening cell is a weakening cell of the reduced parameter**: for
`n ∣ n'`, `K ∣ K'` and `L K = n`, if `u` is a cell of the parameter `q` of the first localization
on `(ℤ/n')³`, then its reduction is a cell, on `(ℤ/n)³`, of the parameter whose label is the
reduction of the label of `q` (`inParamCube_torusReduce` for the two photon kinds). -/
theorem torusReduce_mem_weakeningCells {n n' K K' L : ℕ} [NeZero n] [NeZero n'] [NeZero K']
    (hn : n ∣ n') (hK : K ∣ K') (hLK : L * K = n)
    {q : ((Fin 3 → ZMod n') ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod n')} {u : Fin 3 → ZMod n'}
    (hu : u ∈ weakeningCells L q) :
    torusReduce (Fin 3) hn u ∈ weakeningCells L
      (Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK))
        (torusReduce (Fin 3) hn) q) := by
  rcases q with (c | c) | c
  · simp only [weakeningCells, Sum.map_inl, mem_filter, mem_univ, true_and] at hu ⊢
    exact inParamCube_torusReduce hn hn (one_mul n) hu
  · simp only [weakeningCells, Sum.map_inl, Sum.map_inr, mem_filter, mem_univ, true_and] at hu ⊢
    exact inParamCube_torusReduce hn hK hLK hu
  · simp only [weakeningCells, Sum.map_inr, mem_singleton] at hu ⊢
    rw [hu]

/-- **Cells that are equal or share a wall reduce to cells that are equal or share a wall**:
the reduction `(ℤ/n')^ι → (ℤ/n)^ι` fixes the unit vectors (`torusReduce_single`). -/
theorem torusReduce_eq_or_adj {ι : Type*} [DecidableEq ι] {n n' : ℕ} (hn : n ∣ n')
    {u v : ι → ZMod n'} (h : u = v ∨ (SimpleGraph.cubeWallGraph ι (ZMod n')).Adj u v) :
    torusReduce ι hn u = torusReduce ι hn v ∨
      (SimpleGraph.cubeWallGraph ι (ZMod n)).Adj (torusReduce ι hn u) (torusReduce ι hn v) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact SimpleGraph.cubeWallGraph_adj_map (torusReduce ι hn) (torusReduce_single hn) h

/-- **Witness: the reduction is not injective on cells.** On `(ℤ/2)³` the cells `0` and `e₀` of
the photon reconstruction parameter with label `0` are distinct and share a wall; their
reductions to `(ℤ/1)³` coincide, and lie in the cells of the reduced parameter. -/
theorem torusReduce_mem_weakeningCells_witness :
    (0 : Fin 3 → ZMod 2) ∈ weakeningCells (n := 2) (K := 2) 1 (.inl (.inl 0)) ∧
      Pi.single 0 1 ∈ weakeningCells (n := 2) (K := 2) 1 (.inl (.inl 0)) ∧
      (SimpleGraph.cubeWallGraph (Fin 3) (ZMod 2)).Adj 0 (Pi.single 0 1) ∧
      torusReduce (Fin 3) (one_dvd 2) 0 = torusReduce (Fin 3) (one_dvd 2) (Pi.single 0 1) ∧
      torusReduce (Fin 3) (one_dvd 2) 0 ∈ weakeningCells (K := 1) 1
        (Sum.map (Sum.map (torusReduce (Fin 3) (one_dvd 2)) (torusReduce (Fin 3) (one_dvd 2)))
          (torusReduce (Fin 3) (one_dvd 2)) (.inl (.inl 0))) := by
  have h0 : (0 : Fin 3 → ZMod 2) ∈ weakeningCells (n := 2) (K := 2) 1 (.inl (.inl 0)) := by
    simp only [weakeningCells, mem_filter, mem_univ, true_and]
    decide
  refine ⟨h0, ?_, SimpleGraph.cubeWallGraph_adj_iff.2 ⟨by decide, 0, Or.inl (zero_add _)⟩,
    funext fun _ ↦ @Subsingleton.elim _ (ZMod.subsingleton_iff.2 rfl) _ _,
    torusReduce_mem_weakeningCells (one_dvd 2) (one_dvd 2) (one_mul 1) h0⟩
  simp only [weakeningCells, mem_filter, mem_univ, true_and]
  decide

end AbelianGauge.Polymer
