/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakeningCellsCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverRowWitnessCover

/-!
# The weakening cells under the lift to the cover

For a cover `(ℤ/n')³ → (ℤ/n)³` of tori of `M`-cubes (`n ∣ n'`, `K ∣ K'`, `L K = n`, `L K' = n'`)
the parameters of the first localization lift with their cells (QED3.tex 31a47c5 l.13024–13036:
"lift a support and its meeting parameter cubes together"; "A lifted parameter component maps
into one smaller component"):

* `OddCover.exists_torusReduce_eq_inParamCube_of_inParamCube_torusReduce`: if the reduction of a
  site `x` lies in the parameter cube of `c`, some lift of `c` has `x` itself in its parameter cube
  (the lift at a GIVEN lift of the site, by a deck translation of the lift at any site);
* `Polymer.exists_torusReduce_eq_mem_weakeningCells`: if the reduction of a cell `d` is a cell of
  a parameter `q`, `d` is a cell of some lift of `q`;
* `Polymer.componentPremises_comp_torusReduce`: the four premises of the component restriction
  (closure of the parameter component under shared and wall-adjacent cells, equality on it,
  closure at the cells next to `X`, the cells of `D`) pass from the smaller torus to the cover,
  for the parameters and sets pulled back by the reduction;
* `Polymer.exists_torusReduce_eq_mem_weakeningCells_witness`: on `(ℤ/2)³ → (ℤ/1)³` two distinct
  lifts of one parameter have the same cell (the lift is not unique).
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.OddCover

variable {ι : Type*}

/-- **The lift of a parameter cube at a given lift of the site**: if the cubes of side `s` tile
both tori (`s K = T_b`, `s K' = T`), `T_b ∣ T`, `K ∣ K'`, and the reduction of `x` lies in the
parameter cube of half-side `s` of `c`, then some lift `c'` of `c` has `x` in its parameter cube.
The lift at another site of the fibre (`exists_torusReduce_eq_of_inParamCube_torusReduce`) is
moved by the deck translation that carries that site to `x` (`inParamCube_blockSymm_smul_iff`). -/
theorem exists_torusReduce_eq_inParamCube_of_inParamCube_torusReduce {s T Tb K K' : ℕ}
    [NeZero T] [NeZero Tb] [NeZero K] [NeZero K'] (hdvd : Tb ∣ T) (hK : K ∣ K')
    (hTb : s * K = Tb) (hT : s * K' = T) {c : ι → ZMod K} {x : ι → ZMod T}
    (h : InParamCube s c (torusReduce ι hdvd x)) :
    ∃ c' : ι → ZMod K', torusReduce ι hK c' = c ∧ InParamCube s c' x := by
  obtain ⟨c₀, rfl⟩ := torusReduce_surjective (ι := ι) hK c
  obtain ⟨x₀, hx₀, hc₀⟩ := exists_torusReduce_eq_of_inParamCube_torusReduce hdvd hK hTb h
  obtain ⟨m, hm⟩ := exists_eq_add_of_torusReduce_eq hdvd hx₀.symm
  refine ⟨AffineSignedPerm.blockSymm 1 1 (fun i ↦ (K : ℤ) * (m i : ℤ)) • c₀,
    torusReduce_blockSymm_one_one_smul hK _ c₀, ?_⟩
  have hx : x = AffineSignedPerm.blockSymm s 1 (fun i ↦ (K : ℤ) * (m i : ℤ)) • x₀ := by
    rw [hm, blockSymm_translation_smul]
    congr 1
    funext μ
    rw [← hTb]
    push_cast
    ring
  rw [hx]
  exact (inParamCube_blockSymm_smul_iff hT 1 _ c₀ x₀).2 hc₀

end AbelianGauge.OddCover

namespace AbelianGauge.Polymer

/-- **A cell of the cover whose reduction is a cell of a parameter is a cell of a lift of it**:
for `n ∣ n'`, `K ∣ K'`, `L K = n`, `L K' = n'`, if the reduction of `d` lies in the cells of `q`,
then `d` lies in the cells of some `q'` whose reduction (labels reduced componentwise) is `q`
(`OddCover.exists_torusReduce_eq_inParamCube_of_inParamCube_torusReduce` for the two photon kinds;
the fermion partition cube of `d` itself for the third). -/
theorem exists_torusReduce_eq_mem_weakeningCells {n n' K K' L : ℕ} [NeZero n] [NeZero n']
    [NeZero K] [NeZero K'] (hn : n ∣ n') (hK : K ∣ K') (hLK : L * K = n) (hLK' : L * K' = n')
    {q : ((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)} {d : Fin 3 → ZMod n'}
    (hd : torusReduce (Fin 3) hn d ∈ weakeningCells L q) :
    ∃ q' : ((Fin 3 → ZMod n') ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod n'),
      Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) hn)
        q' = q ∧ d ∈ weakeningCells L q' := by
  rcases q with (c | c) | c
  · simp only [weakeningCells, mem_filter, mem_univ, true_and] at hd
    obtain ⟨c', hc', hd'⟩ :=
      OddCover.exists_torusReduce_eq_inParamCube_of_inParamCube_torusReduce hn hn (one_mul n)
        (one_mul n') hd
    refine ⟨.inl (.inl c'), by simp only [Sum.map_inl, hc'], ?_⟩
    simpa only [weakeningCells, mem_filter, mem_univ, true_and] using hd'
  · simp only [weakeningCells, mem_filter, mem_univ, true_and] at hd
    obtain ⟨c', hc', hd'⟩ :=
      OddCover.exists_torusReduce_eq_inParamCube_of_inParamCube_torusReduce hn hK hLK hLK' hd
    refine ⟨.inl (.inr c'), by simp only [Sum.map_inl, Sum.map_inr, hc'], ?_⟩
    simpa only [weakeningCells, mem_filter, mem_univ, true_and] using hd'
  · simp only [weakeningCells, mem_singleton] at hd
    exact ⟨.inr d, by simp only [Sum.map_inr, hd], by simp only [weakeningCells, mem_singleton]⟩

/-- **The premises of the component restriction pass to the cover** (QED3.tex 31a47c5
l.13024–13036, "A lifted parameter component maps into one smaller component, since shared sites
and common faces project"): for `n ∣ n'`, `K ∣ K'`, `L K = n`, `L K' = n'` and the reduction
`P₃` of the parameters, if `Y` is closed under parameters active at `t` or `t'` with a cell equal
or wall-adjacent to a cell of `Y`, `t = t'` on `Y`, the active parameters with a cell at or next
to `X` lie in `Y`, and every cell of `D` lies in `X` or in a cell of `Y`, then the same four
premises hold on the cover for `P₃⁻¹ Y`, `t ∘ P₃`, `t' ∘ P₃`, `p⁻¹ X` and `p⁻¹ D`. The first and
third carry the cells DOWN (`torusReduce_mem_weakeningCells`, `torusReduce_eq_or_adj`), the
fourth carries a cell UP (`exists_torusReduce_eq_mem_weakeningCells`). -/
theorem componentPremises_comp_torusReduce {n n' K K' L : ℕ} [NeZero n] [NeZero n'] [NeZero K]
    [NeZero K'] (hn : n ∣ n') (hK : K ∣ K') (hLK : L * K = n) (hLK' : L * K' = n')
    {X : Finset (Fin 3 → ZMod n)}
    {Y : Finset (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n))}
    {t t' : (((Fin 3 → ZMod n) ⊕ (Fin 3 → ZMod K)) ⊕ (Fin 3 → ZMod n)) → ℂ}
    (hc : ∀ q ∈ Y, ∀ q', (∃ u ∈ weakeningCells L q, ∃ v ∈ weakeningCells L q',
      u = v ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod n)).Adj u v) →
        t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y)
    (ha : ∀ q ∈ Y, t q = t' q)
    (hat : ∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ weakeningCells L q, ∃ x ∈ X,
      u = x ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod n)).Adj u x) → q ∈ Y)
    {D : Finset (Fin 3 → ZMod n)}
    (hD : ∀ d ∈ D, d ∈ X ∨ ∃ q ∈ Y, d ∈ weakeningCells L q) :
    (∀ q ∈ univ.filter fun q ↦ Sum.map (Sum.map (torusReduce (Fin 3) hn)
        (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) hn) q ∈ Y,
      ∀ q', (∃ u ∈ weakeningCells L q, ∃ v ∈ weakeningCells L q',
        u = v ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod n')).Adj u v) →
        t (Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK))
          (torusReduce (Fin 3) hn) q') ≠ 0 ∨
        t' (Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK))
          (torusReduce (Fin 3) hn) q') ≠ 0 →
        q' ∈ univ.filter fun q ↦ Sum.map (Sum.map (torusReduce (Fin 3) hn)
          (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) hn) q ∈ Y) ∧
    (∀ q ∈ univ.filter fun q ↦ Sum.map (Sum.map (torusReduce (Fin 3) hn)
        (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) hn) q ∈ Y,
      t (Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK))
          (torusReduce (Fin 3) hn) q) =
        t' (Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK))
          (torusReduce (Fin 3) hn) q)) ∧
    (∀ q, t (Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK))
          (torusReduce (Fin 3) hn) q) ≠ 0 ∨
        t' (Sum.map (Sum.map (torusReduce (Fin 3) hn) (torusReduce (Fin 3) hK))
          (torusReduce (Fin 3) hn) q) ≠ 0 →
      (∃ u ∈ weakeningCells L q, ∃ x ∈ univ.filter fun x ↦ torusReduce (Fin 3) hn x ∈ X,
        u = x ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod n')).Adj u x) →
      q ∈ univ.filter fun q ↦ Sum.map (Sum.map (torusReduce (Fin 3) hn)
        (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) hn) q ∈ Y) ∧
    (∀ d ∈ univ.filter fun d ↦ torusReduce (Fin 3) hn d ∈ D,
      d ∈ (univ.filter fun x ↦ torusReduce (Fin 3) hn x ∈ X) ∨
        ∃ q ∈ univ.filter fun q ↦ Sum.map (Sum.map (torusReduce (Fin 3) hn)
          (torusReduce (Fin 3) hK)) (torusReduce (Fin 3) hn) q ∈ Y,
          d ∈ weakeningCells L q) := by
  refine ⟨fun q hq q' huv hne ↦ ?_, fun q hq ↦ ha _ (mem_filter.1 hq).2,
    fun q hne hux ↦ ?_, fun d hd ↦ ?_⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := huv
    exact mem_filter.2 ⟨mem_univ _, hc _ (mem_filter.1 hq).2 _
      ⟨_, torusReduce_mem_weakeningCells hn hK hLK hu, _,
        torusReduce_mem_weakeningCells hn hK hLK hv, torusReduce_eq_or_adj hn huv⟩ hne⟩
  · obtain ⟨u, hu, x, hx, hux⟩ := hux
    exact mem_filter.2 ⟨mem_univ _, hat _ hne
      ⟨_, torusReduce_mem_weakeningCells hn hK hLK hu, _, (mem_filter.1 hx).2,
        torusReduce_eq_or_adj hn hux⟩⟩
  · rcases hD _ (mem_filter.1 hd).2 with hX | ⟨q, hq, hdq⟩
    · exact .inl (mem_filter.2 ⟨mem_univ _, hX⟩)
    · obtain ⟨q', hq', hdq'⟩ := exists_torusReduce_eq_mem_weakeningCells hn hK hLK hLK' hdq
      exact .inr ⟨q', mem_filter.2 ⟨mem_univ _, by rw [hq']; exact hq⟩, hdq'⟩

/-- **Witness: the lift of a cell is not unique.** On `(ℤ/2)³` the cell `e₀` lies in the cells of
the photon reconstruction parameters with labels `0` and `e₀`, which are distinct and reduce to
the same parameter of `(ℤ/1)³`. -/
theorem exists_torusReduce_eq_mem_weakeningCells_witness :
    (Pi.single 0 1 : Fin 3 → ZMod 2) ∈ weakeningCells (n := 2) (K := 2) 1 (.inl (.inl 0)) ∧
      (Pi.single 0 1 : Fin 3 → ZMod 2) ∈
        weakeningCells (n := 2) (K := 2) 1 (.inl (.inl (Pi.single 0 1))) ∧
      (0 : Fin 3 → ZMod 2) ≠ Pi.single 0 1 ∧
      torusReduce (Fin 3) (one_dvd 2) 0 = torusReduce (Fin 3) (one_dvd 2) (Pi.single 0 1) := by
  refine ⟨?_, ?_, by decide, funext fun _ ↦ @Subsingleton.elim _ (ZMod.subsingleton_iff.2 rfl) _ _⟩
  · simp only [weakeningCells, mem_filter, mem_univ, true_and]
    decide
  · simp only [weakeningCells, mem_filter, mem_univ, true_and]
    decide

end AbelianGauge.Polymer
