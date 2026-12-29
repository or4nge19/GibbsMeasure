/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationPhoton
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedSideOne

/-!
# The photon field of the first localization at level zero

NLM1 prop:rgnl-finite-locality, eq:rgnl-restricted-photon (QED3.tex 31a47c5 l.11620–11633) at
level zero (l.11646–11653): "These rows are unchanged if the parameters outside `Y'_1` are changed
while their common zero set outside `Ps` is kept." At side `1` the weakened photon field is
`H_0(s₀) T (C E) C^{1/2}(s)` with the diagonal family `H_0` (`weakenedFluctuation_one_side`), so
the `k ≥ 1` statement `weakenedBasisFluctuation_apply_congr_of_weakeningCells` (which asks
`1 ≤ k`) does not apply; this file states its level-zero twin in the form of the locality premise
of `AbelianGauge.Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj`.

**The data hypothesis `L ∣ M`** follows from the print's standing `M = L^m ≥ L²` (l.6072, l.7210,
l.10243); it is used at l.11628–11629 ("each block lies in the `M`-cube of the
corresponding end", which holds when the `M`-cubes are unions of `L`-blocks).

* `AbelianGauge.weakenedBasisFluctuation_apply_congr_of_weakeningCells_of_eq_one`: at side
  `n = 1` and every root level `k`, the photon field `Z(t'_M, t'_{LM}; z)` at the photon parameters
  of `t` is that of `t'` on every fine link with an end in an `M`-cube of `D`.
* `AbelianGauge.weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells`: the same at
  `n = L^0`, `k = 0` (the photon field of the level-zero first families).

Proof: if a minimiser parameter containing the link is active, every active one is attached
(`Localization.mem_of_cells_adj_hull`), the diagonal entries agree and the root rows read by the
coordinate map lie in the `L`-blocks of the ends, hence in the `M`-cubes of the ends, which that
parameter's cell meets (`weakenedFluctuation_one_apply_congr`,
`weakenedSliceCovarianceRoot_apply_congr`,
`torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero`, `cubeIndex_torusBlockIndex`);
otherwise both diagonal entries vanish (the link lies in a parameter cube,
`exists_inParamCube_add_single`). No carrier statement is edited.

## References

* QED3.tex (31a47c5): prop:rgnl-finite-locality (l.11593, proof l.11602–11692),
  eq:rgnl-restricted-photon (l.11620–11633), the level-zero sentence (l.11646–11653).
* MBM1 (*Maxwell block analysis*): (photon-weakened-level-zero).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Polymer

/-- **The photon field at side one in the weakening parameters** (NLM1 eq:rgnl-restricted-photon,
QED3.tex 31a47c5 l.11620–11633 at level zero, l.11646–11653; the side-one twin of
`weakenedBasisFluctuation_apply_congr_of_weakeningCells`, which asks `1 ≤ k`). The data hypothesis
`L ∣ M` follows from the print's standing `M = L^m` (l.6072, l.7210, l.10243; used at
l.11628–11629, the `L`-blocks lie in the `M`-cubes). At
side `n = 1` (`hn`), `L` odd, every root level `k`: let the parameters `t`, `t'` of the first
localization (cells `Polymer.weakeningCells L` on `(ℤ/L K')³`) agree on a set `Y` that is closed
under stepping to parameters active under `t` or `t'` with a cell meeting or wall-adjacent to a
cell of a member, and that contains every active parameter with a cell meeting or wall-adjacent to
a cube of `X`; let every cube of `D` be a cube of `X` or a cell of a member of `Y`. Then on every
fine link with an end in an `M`-cube of `D` the photon field `Z(t'_M, t'_{LM}; z)` at the photon
parameters of `t` is that of `t'`. -/
theorem weakenedBasisFluctuation_apply_congr_of_weakeningCells_of_eq_one {L : ℕ} [NeZero L]
    (hL : Odd L) {n : ℕ} [NeZero n] (hn : n = 1) {M K' : ℕ} [NeZero M] [NeZero K']
    (hLM : L ∣ M) (k : ℕ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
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
    (l : LatticeLink (Fin 3 → ZMod (n * (L * (M * K')))) (Fin 3))
    (hl : cubeIndex M (L * K') l.site ∈ D ∨
      cubeIndex M (L * K') (l.site + Pi.single l.dir 1) ∈ D) :
    weakenedBasisFluctuation n L M (L * K') M K' k bE z (fun i ↦ t (.inl i)) l =
      weakenedBasisFluctuation n L M (L * K') M K' k bE z (fun i ↦ t' (.inl i)) l := by
  classical
  subst hn
  have hull : ∀ q, t q ≠ 0 ∨ t' q ≠ 0 → ∀ u ∈ weakeningCells L q, u ∈ D → q ∈ Y :=
    fun q hq u hu huD ↦ Localization.mem_of_cells_adj_hull hc hat hq hu (hD u huD) (Or.inl rfl)
  have hM : 0 < M := NeZero.pos M
  have hLK : M * (L * K') = 1 * (L * (M * K')) := by ring
  have hMK : M * (L * K') = L * (M * K') := by ring
  have hLK' : 1 * M * (L * K') = 1 * (L * (M * K')) := by ring
  have hcell₀ : ∀ (c : Fin 3 → ZMod (L * K')) (y : Fin 3 → ZMod (1 * (L * (M * K')))),
      InParamCube (1 * M) c y →
        cubeIndex M (L * K') y ∈ weakeningCells L
          (Sum.inl (Sum.inl c) : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
            (Fin 3 → ZMod (L * K'))) := fun c y h ↦ by
    simp only [weakeningCells, mem_filter, mem_univ, true_and]
    exact inParamCube_cubeIndex hLK hM odd_one h
  have hcell₁ : ∀ (c : Fin 3 → ZMod K') (y : Fin 3 → ZMod (L * (M * K'))),
      InParamCube (L * M) c y →
        cubeIndex M (L * K') y ∈ weakeningCells L
          (Sum.inl (Sum.inr c) : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
            (Fin 3 → ZMod (L * K'))) := fun c y h ↦ by
    simp only [weakeningCells, mem_filter, mem_univ, true_and]
    exact inParamCube_cubeIndex hMK hM hL h
  have hrel : ∀ y : Fin 3 → ZMod (1 * (L * (M * K'))),
      cubeIndex M (L * K') (fun σ ↦ ZMod.ringEquivCongr (one_mul (L * (M * K'))) (y σ)) =
        cubeIndex M (L * K') y := fun y ↦ by
    funext σ
    simp only [cubeIndex, ZMod.ringEquivCongr_val]
  have hrel1 : ((fun σ ↦ ZMod.ringEquivCongr (one_mul (L * (M * K'))) (l.site σ)) +
      Pi.single l.dir 1 : Fin 3 → ZMod (L * (M * K'))) = fun σ ↦
        ZMod.ringEquivCongr (one_mul (L * (M * K')))
          ((l.site + Pi.single l.dir 1 : Fin 3 → ZMod (1 * (L * (M * K')))) σ) := by
    funext σ
    by_cases h : σ = l.dir
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  have hblk : ∀ x y : Fin 3 → ZMod (L * (M * K')),
      torusBlockIndex L (M * K') x = torusBlockIndex L (M * K') y →
        cubeIndex M (L * K') x = cubeIndex M (L * K') y := fun x y hxy ↦ by
    have hx := cubeIndex_torusBlockIndex (Mc := M / L) (K := L * K') x
    have hy := cubeIndex_torusBlockIndex (Mc := M / L) (K := L * K') y
    rw [Nat.div_mul_cancel hLM] at hx hy
    rw [← hx, ← hy, hxy]
  have hends : ∀ a ∈ linkParams (1 * M) (L * K') l,
      cubeIndex M (L * K') l.site ∈ weakeningCells L
          (Sum.inl (Sum.inl a) : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
            (Fin 3 → ZMod (L * K'))) ∧
        cubeIndex M (L * K') (l.site + Pi.single l.dir 1) ∈ weakeningCells L
          (Sum.inl (Sum.inl a) : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕
            (Fin 3 → ZMod (L * K'))) := fun a haL ↦
    ⟨hcell₀ a _ (mem_filter.1 haL).2.1, hcell₀ a _ (mem_filter.1 haL).2.2⟩
  have hmem : ∀ a ∈ linkParams (1 * M) (L * K') l,
      t (.inl (.inl a)) ≠ 0 ∨ t' (.inl (.inl a)) ≠ 0 → (Sum.inl (Sum.inl a) :
        ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) ∈ Y :=
    fun a haL hact ↦ hl.elim (hull _ hact _ (hends a haL).1) (hull _ hact _ (hends a haL).2)
  simp only [weakenedBasisFluctuation, mulVec, dotProduct]
  refine sum_congr rfl fun Υ' _ ↦ congrArg (· * _) ?_
  by_cases hex : ∃ a ∈ linkParams (1 * M) (L * K') l,
      t (.inl (.inl a)) ≠ 0 ∨ t' (.inl (.inl a)) ≠ 0
  · obtain ⟨a₀, ha₀, hact₀⟩ := hex
    have hY₀ := hmem a₀ ha₀ hact₀
    refine weakenedFluctuation_one_apply_congr k bE l (fun a haL ↦ ?_) (fun Υ hC Υ'' ↦ ?_) Υ'
    · by_cases hact : t (.inl (.inl a)) ≠ 0 ∨ t' (.inl (.inl a)) ≠ 0
      · exact ha _ (hmem a haL hact)
      · push Not at hact
        rw [hact.1, hact.2]
    · refine weakenedSliceCovarianceRoot_apply_congr hL rfl hM k bE
        (Y := univ.filter fun c ↦ Sum.inl (Sum.inr c) ∈ Y) ?_ ?_ ?_ Υ''
      · intro c hc₁ c' hadj hact
        obtain ⟨u, hu⟩ := inter_nonempty_of_paramLinkGraph_adj hMK hM hL hadj
        refine mem_filter.2 ⟨mem_univ _, hc _ (mem_filter.1 hc₁).2 _ ?_ hact⟩
        exact ⟨u, (mem_inter.1 hu).1, u, (mem_inter.1 hu).2, Or.inl rfl⟩
      · exact fun c hc₁ ↦ ha _ (mem_filter.1 hc₁).2
      · intro c x hx hcx hact
        have hu₁ := hcell₁ c x hcx
        rcases torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero hL bE hC hx with
          he | he
        · have h1 : cubeIndex M (L * K') x = cubeIndex M (L * K') l.site :=
            (hblk _ _ he).trans (hrel l.site)
          rw [h1] at hu₁
          exact mem_filter.2 ⟨mem_univ _,
            hc _ hY₀ _ ⟨_, (hends a₀ ha₀).1, _, hu₁, Or.inl rfl⟩ hact⟩
        · have h1 : cubeIndex M (L * K') x =
              cubeIndex M (L * K') (l.site + Pi.single l.dir 1) :=
            (hblk _ _ he).trans ((congrArg (cubeIndex M (L * K')) hrel1).trans (hrel _))
          rw [h1] at hu₁
          exact mem_filter.2 ⟨mem_univ _,
            hc _ hY₀ _ ⟨_, (hends a₀ ha₀).2, _, hu₁, Or.inl rfl⟩ hact⟩
  · push Not at hex
    obtain ⟨a₀, ha₀⟩ : (linkParams (1 * M) (L * K') l).Nonempty := by
      obtain ⟨c, h1, h2⟩ := exists_inParamCube_add_single (K := L * K') hLK'
        (Nat.mul_pos one_pos hM) l.site l.dir
      exact ⟨c, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩
    rw [weakenedFluctuation_one_side, weakenedFluctuation_one_side]
    simp only [Matrix.mul_assoc, weakenedDiagonal, Matrix.diagonal_mul]
    rw [prod_eq_zero ha₀ (hex a₀ ha₀).1, prod_eq_zero ha₀ (hex a₀ ha₀).2, zero_mul, zero_mul]

/-- **The photon field of the level-zero first families in the weakening parameters**
(NLM1 eq:rgnl-restricted-photon, QED3.tex 31a47c5 l.11620–11633 at level zero, l.11646–11653; the
`k = 0` twin of `weakenedBasisFluctuation_apply_congr_of_weakeningCells`). The data hypothesis
`L ∣ M` follows from the print's standing `M = L^m` (l.6072, l.7210, l.10243; used at
l.11628–11629). The photon field
`Z(s') = weakenedBasisFluctuation (L^0) L M (L K') M K' 0 b z` at the photon parameters of `t` is
that of `t'` on every fine link of `(ℤ/L^0 L M K')³` with an end in an `M`-cube of `D`, under the
locality premises of `Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj`
(`weakenedBasisFluctuation_apply_congr_of_weakeningCells_of_eq_one` at `n = L^0`, `k = 0`). -/
theorem weakenedBasisFluctuation_levelZero_apply_congr_of_weakeningCells {L : ℕ} [NeZero L]
    (hL : Odd L) {M K' : ℕ} [NeZero M] [NeZero K'] (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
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
    (l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3))
    (hl : cubeIndex M (L * K') l.site ∈ D ∨
      cubeIndex M (L * K') (l.site + Pi.single l.dir 1) ∈ D) :
    weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE z (fun i ↦ t (.inl i)) l =
      weakenedBasisFluctuation (L ^ 0) L M (L * K') M K' 0 bE z (fun i ↦ t' (.inl i)) l :=
  weakenedBasisFluctuation_apply_congr_of_weakeningCells_of_eq_one hL (pow_zero L) hLM 0 bE z hc
    ha hat hD l hl

end AbelianGauge
