/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationAdjacent
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveContour
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedRows

/-!
# The photon field of the first localization in the parameters

NLM1 prop:rgnl-finite-locality, eq:rgnl-restricted-photon (QED3.tex 31a47c5 l.11620–11633): "on
any fine bond `b` meeting `Y'_1`, `Z(s')(b) = ∑_{b', Υ, Υ' ⊂ Y'_1} H_k^ph(s')(b, b') C(b', Υ)
C_k^{1/2}(s')(Υ, Υ') ζ(Υ')" — "These rows are unchanged if the parameters outside `Y'_1` are
changed while their common zero set outside `Ps` is kept." This file states it in the form of the
locality premise of the face-adjacent supplier of the first localization
(`AbelianGauge.Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj`): for parameters
`t`, `t'` equal on a set `Y` that is closed under stepping to active parameters whose cells meet
or are wall-adjacent to a cell of a member, and that contains the active parameters attached to
`X`, the photon field agrees on every fine bond with an end in an `M`-cube of `X` or of a cell of
a member of `Y`.

* `Localization.mem_of_cells_adj_hull`: an active parameter with a cell meeting or adjacent to a
  cube of `X` or to a cell of a member of `Y` lies in `Y`.
* `AbelianGauge.weakenedBasisFluctuation_apply_congr_of_weakeningCells`: the photon field
  `Z(t; z)` of the chain at such a bond is that at `t'`.

## References

* NLM1 (*The nonlinear renormalization step*), §5.2, prop:rgnl-finite-locality.
* MBM1 (*Maxwell block analysis*), §5, the component restriction of the weakened families.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace Localization

/-- **The hull of the attached parameters** (the attachment step of the component argument,
NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11610–11614): under the locality premises of
`interpolate_eq_zero_of_not_connected_cells_adj` — `Y` closed under stepping to active parameters
with a cell meeting or `G`-adjacent to a cell of a member, and containing the active parameters
with a cell meeting or adjacent to `X'` — an active parameter `q` with a cell `u` meeting or
adjacent to a cube `d` of `X'` or of a cell of a member of `Y` lies in `Y`. -/
theorem mem_of_cells_adj_hull {ι B : Type*} {G : SimpleGraph B} {N : ι → Finset B}
    {X' : Finset B} {Y : Finset ι} {t t' : ι → ℂ}
    (hc : ∀ q ∈ Y, ∀ q', (∃ u ∈ N q, ∃ v ∈ N q', u = v ∨ G.Adj u v) → t q' ≠ 0 ∨ t' q' ≠ 0 →
      q' ∈ Y)
    (hat : ∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ N q, ∃ x ∈ X', u = x ∨ G.Adj u x) → q ∈ Y)
    {q : ι} (hq : t q ≠ 0 ∨ t' q ≠ 0) {u d : B} (hu : u ∈ N q) (hd : d ∈ X' ∨ ∃ p ∈ Y, d ∈ N p)
    (hud : u = d ∨ G.Adj u d) : q ∈ Y := by
  rcases hd with hd | ⟨p, hp, hd⟩
  · exact hat q hq ⟨u, hu, d, hd, hud⟩
  · exact hc p hp q ⟨d, hd, u, hu, hud.imp Eq.symm SimpleGraph.Adj.symm⟩ hq

end Localization

namespace AbelianGauge

open Polymer

/-- **The photon field of the chain in the weakening parameters** (NLM1 eq:rgnl-restricted-photon,
QED3.tex 31a47c5 l.11620–11633, at a level `k ≥ 1`, `L` odd, `L ∣ M`): let the parameters `t`, `t'`
of the first localization (`((s'_M, s'_{LM}), s'')`, cells `Polymer.weakeningCells L`) agree on a
set `Y` that is closed under stepping to parameters active under `t` or `t'` with a cell meeting
or wall-adjacent to a cell of a member, and that contains every active parameter with a cell
meeting or wall-adjacent to a cube of `X`. Let every cube of `D` be a cube of `X` or a cell of a
member of `Y`. Then on every fine link with an end in an `M`-cube of `D` the weakened photon field
`Z(t'_M, t'_{LM}; z)` at the photon parameters of `t` is that of `t'`. -/
theorem weakenedBasisFluctuation_apply_congr_of_weakeningCells {L : ℕ} [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {k : ℕ} (hk : 1 ≤ k) {M K' : ℕ} [NeZero M] [NeZero K'] (hLM : L ∣ M)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    {X : Finset (Fin 3 → ZMod (L * K'))}
    {Y : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))}
    {t t' : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) → ℂ}
    (hc : ∀ q ∈ Y, ∀ q', (∃ u ∈ weakeningCells L q, ∃ v ∈ weakeningCells L q',
      u = v ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).Adj u v) →
        t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y)
    (ha : ∀ q ∈ Y, t q = t' q)
    (hat : ∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ weakeningCells L q, ∃ x ∈ X,
      u = x ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).Adj u x) → q ∈ Y)
    {D : Finset (Fin 3 → ZMod (L * K'))} (hD : ∀ d ∈ D, d ∈ X ∨ ∃ q ∈ Y, d ∈ weakeningCells L q)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3))
    (hl : cubeIndex (L ^ k * M) (L * K') l.site ∈ D ∨
      cubeIndex (L ^ k * M) (L * K') (l.site + Pi.single l.dir 1) ∈ D) :
    weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z (fun i ↦ t (.inl i)) l =
      weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z (fun i ↦ t' (.inl i)) l := by
  classical
  have hull : ∀ q, t q ≠ 0 ∨ t' q ≠ 0 → ∀ u ∈ weakeningCells L q, u ∈ D → q ∈ Y :=
    fun q hq u hu huD ↦ Localization.mem_of_cells_adj_hull hc hat hq hu (hD u huD) (Or.inl rfl)
  have hk1 : L ^ k ≠ 1 := (Nat.one_lt_pow (by omega) hL1).ne'
  have hLK : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hMK : M * (L * K') = L * (M * K') := by ring
  have hM : 0 < M := NeZero.pos M
  have hpos : 0 < L ^ k * M := Nat.mul_pos (pow_pos (NeZero.pos L) k) hM
  -- the cells of the two photon kinds through the `M`-cubes
  have hcell₀ : ∀ (c : Fin 3 → ZMod (L * K')) (y : Fin 3 → ZMod (L ^ k * (L * (M * K')))),
      InParamCube (L ^ k * M) c y →
        cubeIndex (L ^ k * M) (L * K') y ∈ weakeningCells L
          (Sum.inl (Sum.inl c) : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
            (Fin 3 → ZMod (L * K'))) := fun c y h ↦ by
    simp only [weakeningCells, mem_filter, mem_univ, true_and]
    exact inParamCube_cubeIndex hLK hpos odd_one (by rwa [one_mul])
  have hcell₁ : ∀ (c : Fin 3 → ZMod K') (y : Fin 3 → ZMod (L * (M * K'))),
      InParamCube (L * M) c y →
        cubeIndex M (L * K') y ∈ weakeningCells L
          (Sum.inl (Sum.inr c) : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
            (Fin 3 → ZMod (L * K'))) := fun c y h ↦ by
    simp only [weakeningCells, mem_filter, mem_univ, true_and]
    exact inParamCube_cubeIndex hMK hM hL h
  simp only [weakenedBasisFluctuation, mulVec, dotProduct]
  refine sum_congr rfl fun Υ' _ ↦ congrArg (· * _) ?_
  refine weakenedFluctuation_apply_congr_of_params
    (Y₀ := univ.filter fun c ↦ Sum.inl (Sum.inl c) ∈ Y)
    (Y := univ.filter fun c ↦ Sum.inl (Sum.inr c) ∈ Y) hL hMK hM rfl hM hk1 k bE ?_ ?_ ?_ ?_ ?_
    l ?_ Υ'
  · intro c hc₀ c' hadj hact
    obtain ⟨u, hu⟩ := inter_nonempty_of_paramLinkGraph_adj (j := 1) hLK hpos odd_one
      (by rwa [one_mul])
    refine mem_filter.2 ⟨mem_univ _, hc _ (mem_filter.1 hc₀).2 _ ?_ hact⟩
    exact ⟨u, (mem_inter.1 hu).1, u, (mem_inter.1 hu).2, Or.inl rfl⟩
  · exact fun c hc₀ ↦ ha _ (mem_filter.1 hc₀).2
  · intro c hc₁ c' hadj hact
    obtain ⟨u, hu⟩ := inter_nonempty_of_paramLinkGraph_adj hMK hM hL hadj
    refine mem_filter.2 ⟨mem_univ _, hc _ (mem_filter.1 hc₁).2 _ ?_ hact⟩
    exact ⟨u, (mem_inter.1 hu).1, u, (mem_inter.1 hu).2, Or.inl rfl⟩
  · exact fun c hc₁ ↦ ha _ (mem_filter.1 hc₁).2
  · intro c₀ hc₀ y hy x hxy c hcx hact
    have h2 : cubeIndex (L ^ k * M) (L * K') (torusBlockCenter (L ^ k) (L * (M * K')) y) =
        cubeIndex M (L * K') y := by
      have h := cubeIndex_torusBlockIndex (Mc := M) (K := L * K')
        (torusBlockCenter (L ^ k) (L * (M * K')) y)
      rw [torusBlockIndex_torusBlockCenter, mul_comm M (L ^ k)] at h
      exact h.symm
    have h3 : cubeIndex M (L * K') x = cubeIndex M (L * K') y := by
      have hx := cubeIndex_torusBlockIndex (Mc := M / L) (K := L * K') x
      have hy' := cubeIndex_torusBlockIndex (Mc := M / L) (K := L * K') y
      rw [Nat.div_mul_cancel hLM] at hx hy'
      rw [← hx, ← hy', hxy]
    have hu₀ := hcell₀ c₀ _ hy
    have hu₁ := hcell₁ c x hcx
    rw [h2] at hu₀
    rw [h3] at hu₁
    exact mem_filter.2 ⟨mem_univ _, hc _ (mem_filter.1 hc₀).2 _ ⟨_, hu₀, _, hu₁, Or.inl rfl⟩ hact⟩
  · intro c hcut hact
    obtain ⟨h1, h2⟩ := inParamCube_of_linkCutoff_ne_zero hM hcut
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hl with hl | hl
    · exact hull _ hact _ (hcell₀ c _ h1) hl
    · exact hull _ hact _ (hcell₀ c _ h2) hl

end AbelianGauge
