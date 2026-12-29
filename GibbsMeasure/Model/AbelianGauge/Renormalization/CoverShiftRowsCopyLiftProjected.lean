/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShiftRowsCopyLiftAgree

/-!
# The clauses `i = 1, 2` of the ingredient `hV` at the projected photon family

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13245–13269 at `k ≥ 1`: for a connected
admissible `Ũ` the photon composition agrees on `N(Ũ)` (l.13249–13254), so the connections
`B_i(t) = A_i + 𝒞_i + t Z_i(s')` (l.13256) of the two tori agree at `t = 1` on the links based
within one cube of `Ỹ` as soon as they do at `t = 0`; the supported-row lemma then identifies
`H_k`, `H̄_k` at the rows used by ordinary fields and admissible pair endpoints, and "`t = 0, 1`
give the same `J_k^#`" (l.13259–13267). In
`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_of_agree` and its form at `i = 2`
(`Renormalization/CoverShiftRowsCopyLiftAgree`) the agreement at `t = 1` and the vanishing and
agreement of the fermion parameters are hypotheses. Here the smaller torus carries the projection
of the top torus's own weakened photon family (l.12953–12967), the parameters are a localization
vertex and its lift, and those hypotheses are PROVED: the photon fields agree by
`projectedFluctuationFamily_apply_eq_vertex` at an admissible set `Ũ ⊇ Ỹ^{~1}` (the one-layer
enlargement carries the admissible pair endpoints, l.13100–13102, l.13259–13261), and the lifts
of the parameters into the copies of `Ỹ` and of `Ũ` are equal
(`eq_of_weakeningCells_subset_image`).

* `Extraction.projectedFluctuationFamily_vertex_linkLatticeProj_eq`: the projected photon family
  at a localization vertex and the top family at its lift agree at the reductions of every link
  with an end over the admissible set `Ũ`.
* `Extraction.vertex_add_sum_single_paramCopyLift_data`: the fermion parameters of a localization
  vertex and of its lift vanish off the copies of `Ỹ` and agree along the lift, and the photon
  fields agree on the links based within one cube of `Ỹ`.
* **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_projected`**,
  **`Extraction.copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_projected`**: the
  clauses at the sizes `N₁ = L M K'`, `N₂ = L M K''`, cubes of side `L^k M`.

NARROWER THAN THE PRINT, said first: the photon family only (the projection of the top torus's own
family); the incoming activities and the family `y` enter through their correspondence under the
signed generator map and their legs (hypotheses, the print's own; theorems of
`Renormalization/ChamberIncomingRemainderCopyLift` at the incoming remainder of the flow).
Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge.Extraction

open OddCover Polymer

/-- HYPOTHESES, said first: odd `L > 1`, `k ≥ 1`, odd `M`, `K''`, `K' ∣ K''`, `L ∣ M`; `Ỹ ⊆ Ũ`,
and `Ũ` spans with margin `2L + 1` below the side `L K'` of the smaller torus of cubes; the
parameters of `P₀ ∪ Q` have their cells in the reduction of `Ỹ`; the pulled-back photon
coordinates `z₁ ∘ ρ` agree with `z₂` over the copy of `Ũ` (QED3.tex 31a47c5 l.13246–13248).
**The photon fields of a localization vertex and of its lift agree on the links with an end over
`Ũ`** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13249–13254): at
`σ₁ = vertex P₀ + ∑_{j ∈ Q} e_j` and `σ₂ = vertex (g P₀) + ∑_{j ∈ g Q} e_j`,
`g = paramCopyLift` into the copy of `Ỹ`, the projection of the top photon family at `σ₁` and the
top family at `σ₂` agree at the reductions of every link of `ℤ³` one of whose ends lies over a
cube of `Ũ` (`projectedFluctuationFamily_apply_eq_vertex` at `Ũ`; the lifts into the copies of
`Ỹ` and `Ũ` are equal on `P₀ ∪ Q`, `eq_of_weakeningCells_subset_image`). The last clause of
`vertex_add_sum_single_paramCopyLift_data` is the case of a link based within one cube of `Ỹ`. -/
theorem projectedFluctuationFamily_vertex_linkLatticeProj_eq {L k M K' K'' : ℕ} [NeZero L]
    [NeZero M] [NeZero K'] [NeZero K''] (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M)
    (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt Yn : Finset (Fin 3 → ℤ)} (hYY : Yt ⊆ Yn)
    (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yn.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (l : LatticeLink (Fin 3 → ℤ) (Fin 3))
    (hl : latticeCoarse (L ^ k * M) l.site ∈ Yn ∨
      latticeCoarse (L ^ k * M) (l.site + Pi.single l.dir 1) ∈ Yn) :
    projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁
        (fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i))
        (linkLatticeProj (L ^ k * (L * (M * K'))) l) =
      weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂
        (fun i ↦ (vertex (P₀.image (paramCopyLift L h Yt)) +
          ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inl i))
        (linkLatticeProj (L ^ k * (L * (M * K''))) l) := by
  have hadmY : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ) :=
    fun y hy y' hy' μ ↦ hadm y (hYY hy) y' (hYY hy') μ
  have hinjn := injOn_latticeProj_of_admissible hadm
  have hg₂ : ∀ c ∈ P₀ ∪ Q, weakeningCells L (paramCopyLift L h Yt c) ⊆
      Yt.image (latticeProj (L * K'')) := fun c hc ↦ (paramCopyLift_spec h hadmY c).2 (hP c hc)
  have hPn : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yn.image (latticeProj (L * K')) :=
    fun c hc ↦ (hP c hc).trans (image_subset_image hYY)
  have hsz : L ^ k * M * (L * K'') = L ^ k * (L * (M * K'')) := by ring
  have hmem : cubeIndex (L ^ k * M) (L * K'')
        (linkLatticeProj (L ^ k * (L * (M * K''))) l).site ∈ Yn.image (latticeProj (L * K'')) ∨
      cubeIndex (L ^ k * M) (L * K'') ((linkLatticeProj (L ^ k * (L * (M * K''))) l).site +
        Pi.single (linkLatticeProj (L ^ k * (L * (M * K''))) l).dir 1) ∈
          Yn.image (latticeProj (L * K'')) := by
    rcases hl with hl | hl
    · refine Or.inl ?_
      change cubeIndex (L ^ k * M) (L * K'') (latticeProj (L ^ k * (L * (M * K''))) l.site) ∈ _
      rw [cubeIndex_latticeProj hsz]
      exact mem_image_of_mem _ hl
    · refine Or.inr ?_
      change cubeIndex (L ^ k * M) (L * K'')
        (latticeProj (L ^ k * (L * (M * K''))) l.site + Pi.single l.dir 1) ∈ _
      rw [← latticeProj_single (L ^ k * (L * (M * K''))) l.dir, ← latticeProj_add,
        cubeIndex_latticeProj hsz]
      exact mem_image_of_mem _ hl
  have hZ := projectedFluctuationFamily_apply_eq_vertex hL hL1 hk hM hK'' h hLM bE z₁ z₂ hadm
    P₀ Q hPn hz (linkLatticeProj (L ^ k * (L * (M * K''))) l) hmem
  have hgg : ∀ c ∈ P₀ ∪ Q, paramCopyLift L h Yn c = paramCopyLift L h Yt c := fun c hc ↦
    eq_of_weakeningCells_subset_image h hinjn ((paramCopyLift_spec h hadm c).2 (hPn c hc))
      ((hg₂ c hc).trans (image_subset_image hYY))
      (by rw [(paramCopyLift_spec h hadm c).1, (paramCopyLift_spec h hadmY c).1])
  have hP₀ : P₀.image (paramCopyLift L h Yn) = P₀.image (paramCopyLift L h Yt) :=
    Finset.image_congr fun c hc ↦ hgg c (mem_union_left _ (mem_coe.1 hc))
  have hQ : Q.image (paramCopyLift L h Yn) = Q.image (paramCopyLift L h Yt) :=
    Finset.image_congr fun c hc ↦ hgg c (mem_union_right _ (mem_coe.1 hc))
  rw [hP₀, hQ] at hZ
  have hred : (⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
        (mul_dvd_mul_left M h))) (linkLatticeProj (L ^ k * (L * (M * K''))) l).site,
        (linkLatticeProj (L ^ k * (L * (M * K''))) l).dir⟩ :
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) =
      linkLatticeProj (L ^ k * (L * (M * K'))) l :=
    congrArg (fun x : Fin 3 → ZMod (L ^ k * (L * (M * K'))) ↦
      (⟨x, l.dir⟩ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)))
      (torusReduce_latticeProj (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
        (mul_dvd_mul_left M h))) l.site)
  rw [hred] at hZ
  exact hZ


/-- HYPOTHESES, said first: odd `L > 1`, `k ≥ 1`, odd `M`, `K''`, `K' ∣ K''`, `L ∣ M`; `Ũ ⊇ Ỹ^{~1}`
(`hYn`: every cube at distance at most one from `Ỹ` lies in `Ũ`) spans with margin `2L + 1`
below the side `L K'` of the smaller torus of cubes; the parameters of `P₀ ∪ Q` have their cells
in the reduction of `Ỹ`; the pulled-back photon coordinates `z₁ ∘ ρ` agree with `z₂` over the
copy of `Ũ` (QED3.tex 31a47c5 l.13246–13248).
**The data of a localization vertex and of its lift, at the projected photon family** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13245–13254; prop:rgcov-supported-rows
l.13115–13116): at `σ₁ = vertex P₀ + ∑_{j ∈ Q} e_j` and `σ₂ = vertex (g P₀) + ∑_{j ∈ g Q} e_j`,
`g = paramCopyLift` into the copy of `Ỹ`: the fermion parameters of `σ₁`, `σ₂` vanish off the
reductions of `Ỹ` and agree along the lift, and the projection of the top photon family at
`σ₁` and the top family at `σ₂` agree at the reductions of every link based within one cube of
`Ỹ` (the case of a link based there of
`projectedFluctuationFamily_vertex_linkLatticeProj_eq`). -/
theorem vertex_add_sum_single_paramCopyLift_data {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero
    K'] [NeZero K''] (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (h : K' ∣
    K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin
    3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt Yn : Finset (Fin 3 → ℤ)}
    (hYn : ∀ c : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |c μ - y μ| ≤ 1) → c ∈ Yn)
    (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ Yn.image (latticeProj
        (L * K''))) → z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ) :
    (∀ a, a ∉ Yt.image (latticeProj (L * K')) → (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inr a)
        = 0) ∧ (∀ a, a ∉ Yt.image (latticeProj (L * K'')) → (vertex (P₀.image (paramCopyLift L h
        Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inr a) = 0) ∧ (∀ p ∈ Yt,
        (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inr (latticeProj (L * K') p)) = (vertex
        (P₀.image (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 :
        ℂ)) (.inr (latticeProj (L * K'') p))) ∧ ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀
        μ, |latticeCoarse (L ^ k * M) l.site μ - y μ| ≤ 1) → (projectedFluctuationFamily hL h
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁) (fun i ↦ (vertex P₀ + ∑ j ∈
        Q, Pi.single j (1 : ℂ)) (.inl i)) (linkLatticeProj (L ^ k * (L * (M * K'))) l) =
        (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) (fun i ↦ (vertex (P₀.image
        (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) (.inl
        i)) (linkLatticeProj (L ^ k * (L * (M * K''))) l) := by
  have hYY : Yt ⊆ Yn := fun y hy ↦ hYn y ⟨y, hy, fun μ ↦ by rw [sub_self, abs_zero]; exact
      zero_le_one⟩
  have hadmY : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ)
      := fun y hy y' hy' μ ↦ hadm y (hYY hy) y' (hYY hy') μ
  have hinj := injOn_latticeProj_of_admissible hadmY
  have hg := paramCopyLift_injective h hadmY
  have hg₂ : ∀ c ∈ P₀ ∪ Q, weakeningCells L (paramCopyLift L h Yt c) ⊆ Yt.image (latticeProj (L *
      K'')) := fun c hc ↦ (paramCopyLift_spec h hadmY c).2 (hP c hc)
  have himg : ∀ c, (vertex (P₀.image (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt),
      Pi.single j (1 : ℂ)) c ≠ 0 → ∃ a ∈ P₀ ∪ Q, paramCopyLift L h Yt a = c := by
    intro c hc
    have hm := mem_union_of_vertex_add_sum_single_apply_ne_zero hc
    rw [← Finset.image_union] at hm
    exact Finset.mem_image.1 hm
  have hcm : ∀ c, weakeningCells L c ⊆ Yt.image (latticeProj (L * K'')) → (vertex P₀ + ∑ j ∈ Q,
      Pi.single j (1 : ℂ)) (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c) = (vertex (P₀.image
      (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) c := by
    intro c hc
    by_cases hm : Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (torusReduce (Fin 3)
        h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c ∈ P₀ ∪ Q
    · have hgc := eq_of_weakeningCells_subset_image h hinj hc (hg₂ _ hm) (paramCopyLift_spec h hadmY
        _).1.symm
      exact (vertex_add_sum_single_image_apply hg P₀ Q _).symm.trans (congrArg (vertex (P₀.image
          (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ))
          hgc.symm)
    · have h1 : (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (Sum.map (Sum.map (torusReduce (Fin 3)
        (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L
        h)) c) = 0 := by
        by_contra hne
        exact hm (mem_union_of_vertex_add_sum_single_apply_ne_zero hne)
      have h2 : (vertex (P₀.image (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt),
          Pi.single j (1 : ℂ)) c = 0 := by
        by_contra hne
        obtain ⟨a, ha, rfl⟩ := himg c hne
        exact hm (by rw [(paramCopyLift_spec h hadmY a).1]; exact ha)
      rw [h1, h2]
  refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_, fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · by_contra hne
    exact ha (singleton_subset_iff.1 (hP _ (mem_union_of_vertex_add_sum_single_apply_ne_zero hne)))
  · by_contra hne
    obtain ⟨c₀, hc₀, hc₀e⟩ := himg _ hne
    have h2 := hg₂ c₀ hc₀
    rw [hc₀e] at h2
    exact ha (singleton_subset_iff.1 h2)
  · have h3 := hcm (.inr (latticeProj (L * K'') p)) (singleton_subset_iff.2 (mem_image_of_mem _ hp))
    rw [Sum.map_inr, torusReduce_latticeProj] at h3
    exact h3
  · exact projectedFluctuationFamily_vertex_linkLatticeProj_eq hL hL1 hk hM hK'' h hLM bE z₁ z₂
      hYY hadm P₀ Q hP hz l (Or.inl (hYn _ hl))

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- HYPOTHESES, said first. Sizes: odd `L > 1`, `k ≥ 1`, odd `M`, `K''`, `K' ∣ K''`, `L ∣ M`,
`3 M + L ≤ L M K'`, `4 L < M`; aligned coarse blocks `π_i` of side `L L^k`. The common lift: the
reductions injective on `B_u` and on `B`, the sites over the cubes at distance at most one from
`Ỹ` in `B`, their blocks in `B_u`, the polymer `X` in the reduction of `Ỹ`; an admissible
`Ũ ⊇ Ỹ^{~1}` (margin `2L + 1` below the side `L K'`). Photon: the parameters of `P₀ ∪ Q` have
their cells in the reduction of `Ỹ`, and the pulled-back coordinates `z₁ ∘ ρ` agree with `z₂`
over the copy of `Ũ` (QED3.tex 31a47c5 l.13246–13248). `h𝒜`: `A_i + 𝒞_i` have equal lifts on the
links based within one cube of `Ỹ` (the agreement at `t = 0`, l.13095–13097). `hsupp`, `hE0`,
`hEZ`: the incoming activity of the smaller torus at the shifted pair is a polynomial in the
legs admissible for `X`, and the incoming activities correspond under the signed generator map
at `(A_i, 𝒞_i)` and `(A_i + Z_i(s'), 𝒞_i)` (l.13268–13269). No analytic premise and no
hypothesis on the connections at `t = 1`.
**The clause `i = 1` of the ingredient `hV` at the projected photon family, with the agreement
at `t = 1` proved** (NLM1 eq:rgnl-G2; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13245–13269 at `k ≥ 1`): `copyFirstAlgMap` carries `G₂(σ₁, X)` of the smaller torus with the
projected photon family at the vertex `σ₁ = vertex P₀ + ∑_{j ∈ Q} e_j` to
`G₂(σ₂, copyLift '' X)` of the top torus with its own family at the vertex of the lifted
parameters (`vertex_add_sum_single_paramCopyLift_data`, then
`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_of_agree` at `P̃ = Ỹ`). -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_projected
    {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] {Bc₁ Bc₂ : Type v}
    [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂] (h : K' ∣ K'')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K''))))]
    (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h4 : 4 * L < M)
    (π₁ : (Fin 3 → ZMod (L * (M * K'))) → Bc₁) (π₂ : (Fin 3 → ZMod (L * (M * K''))) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k)
      (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K'))))
    (hπ₂ : IsTorusBlocks (L * L ^ k)
      (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K''))))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod (L * K'')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)
    {Bu B Yt Yn : Finset (Fin 3 → ℤ)} {X : Finset (Fin 3 → ZMod (L * K'))}
    (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (hYn : ∀ c : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |c μ - y μ| ≤ 1) → c ∈ Yn)
    (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ Yn.image (latticeProj
        (L * K''))) → z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (h𝒜 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse (L ^ k * M) l.site μ
        - y μ| ≤ 1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * (L * (M * K'))) l) = (𝒜₂ + 𝒞₂)
        (linkLatticeProj (L ^ k * (L * (M * K''))) l))
    (hsupp : E₁ X (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q) +
        (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
        z₁) fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i), 𝒞₁) ∈ supportAlg ℂ (Sum.inr
        '' {ξ : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s | IsActivityLeg (ZMod.torusCast
        (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}))
    (hE0 : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
        (mul_dvd_mul_left M h))) (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s) (E₁
        X (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q), 𝒞₁)) = E₂ (X.image
        (copyLift (mul_dvd_mul_left L h) Yt)) (𝒜₂ + (chamberSeamField (L ^ k * (L * (M * K''))) fun
        _ ↦ Real.pi / q), 𝒞₂))
    (hEZ : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
        (mul_dvd_mul_left M h))) (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s) (E₁
        X (𝒜₁ + (chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q) +
        (projectedFluctuationFamily hL h (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE)
        z₁) fun i ↦ (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (.inl i), 𝒞₁)) = E₂ (X.image
        (copyLift (mul_dvd_mul_left L h) Yt)) (𝒜₂ + (chamberSeamField (L ^ k * (L * (M * K''))) fun
        _ ↦ Real.pi / q) + (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) fun i ↦
        (vertex (P₀.image (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single
        j (1 : ℂ)) (.inl i), 𝒞₂)) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
        (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s
        (ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
              (L * (M * K'))))
            q a b' α (L ^ k) V V'
            (projectedFluctuationFamily hL h
              (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁)
            (𝒜₁ + chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q)
            𝒞₁ E₁ y₁ 1 X (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)))) =
      ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K'')))) L
          (torusBlockIndex (L ^ k) (L * (M * K''))) m Γ
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k ZMod.torusLift) π₂
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k
            (L * (M * K''))))
          q a b' α (L ^ k) V V' (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂)
          (𝒜₂ + chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q)
          𝒞₂ E₂ y₂ 1 (X.image (copyLift (mul_dvd_mul_left L h) Yt))
          (vertex (P₀.image (paramCopyLift L h Yt)) +
            ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ))) := by
  obtain ⟨J, hJe⟩ := id h
  have hKJ : Odd (K' * J) := by
    rw [← hJe]
    exact hK''
  have hJ : Odd J := (Nat.odd_mul.1 hKJ).2
  have : NeZero J := ⟨fun h0 ↦ NeZero.ne K'' (by rw [hJe, h0, mul_zero])⟩
  have hN₂ : L * (M * K'') = J * (L * (M * K')) := by
    rw [hJe]
    ring
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact mul_dvd_mul_left _ hLM
  have hodd : Odd (L ^ k * M / (L * L ^ k)) := by
    rw [mul_comm L (L ^ k), Nat.mul_div_mul_left _ _ hLk]
    have h1 : Odd (L * (M / L)) := by
      rw [Nat.mul_div_cancel' hLM]
      exact hM
    exact (Nat.odd_mul.1 h1).2
  have hN3 : 3 * (L ^ k * M) + L * L ^ k ≤ L ^ k * (L * (M * K')) := by
    rw [show 3 * (L ^ k * M) + L * L ^ k = L ^ k * (3 * M + L) by ring]
    exact Nat.mul_le_mul_left _ h3
  have hsc : 4 * (L * L ^ k) < L ^ k * M := by
    rw [show 4 * (L * L ^ k) = L ^ k * (4 * L) by ring]
    exact (Nat.mul_lt_mul_left hLk).2 h4
  have hYY : Yt ⊆ Yn := fun y hy ↦ hYn y ⟨y, hy, fun μ ↦ by rw [sub_self, abs_zero]; exact
      zero_le_one⟩
  have hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ ((L * K' : ℕ) : ℤ) := fun y hy y' hy' μ ↦
      by
    have h1 := hadm y (hYY hy) y' (hYY hy') μ
    have h2 := hadm y' (hYY hy') y (hYY hy) μ
    have h5 : (1 : ℤ) ≤ ((2 * L + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 1 (2 * L)
    have h6 : |y μ - y' μ| ≤ ((L * K' : ℕ) : ℤ) - 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hD := vertex_add_sum_single_paramCopyLift_data (k := k) hL hL1 hk hM hK'' h hLM bE z₁ z₂ hYn
      hadm P₀ Q hP hz
  refine copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_of_agree γ w ρ (L := L) (k
      := k) (N₁ := L * (M * K')) (N₂ := L * (M * K'')) (J := J) (K₁ := L * K') (K₂ := L * K'') (K₁'
      := K') (K₂' := K'') (sc := L ^ k * M) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
      (mul_dvd_mul_left L h) hJ hN₂ (by ring) (by ring) hdvd hodd hN3 hsc hL (dvd_mul_right L _)
      (dvd_mul_right L _) π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' (projectedFluctuationFamily hL h
      (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁) E₁ y₁ 𝒜₁ 𝒞₁
      (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) E₂ y₂ 𝒜₂ 𝒞₂ hBu hB hBY hBBu (Pt
      := Yt) subset_rfl hYt hX (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (vertex (P₀.image
      (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) hD.1
      hD.2.1 hD.2.2.1 h𝒜 (fun l hl ↦ ?_) hsupp hE0 hEZ
  change (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * (L * (M * K'))) l) + _ = (𝒜₂ + 𝒞₂) (linkLatticeProj (L
      ^ k * (L * (M * K''))) l) + _
  rw [h𝒜 l hl]
  exact (add_right_inj _).2 (hD.2.2.2 l hl)

/-- HYPOTHESES, said first: those of
`copyFirstAlgMap_map_inr_weakenedFirstFamily_one_chain_copyLift_projected` on the sizes, the
common lift, the photon data and the connections; `hsupp`, `hy`: `y₁(X)` is a polynomial in the
legs admissible for `X`, and the families `y_i` correspond at `X` and its cube lift under the
signed generator map. No analytic premise.
**The clause `i = 2` of the ingredient `hV` at the projected photon family, with the agreement
at `t = 1` proved** (NLM1 eq:rgnl-G3; QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13245–13267 at `k ≥ 1`): `copyFirstAlgMap` carries `G₃(σ₁, X)` of the smaller torus with the
projected photon family to `G₃(σ₂, copyLift '' X)` of the top torus. -/
theorem copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_projected
    {L k M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K''] {Bc₁ Bc₂ : Type v}
    [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂] (h : K' ∣ K'')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
      (Fin 3 → ZMod (L * (M * K''))))]
    (hL : Odd L) (hL1 : 1 < L) (hk : 1 ≤ k) (hM : Odd M) (hK'' : Odd K'') (hLM : L ∣ M)
    (h3 : 3 * M + L ≤ L * (M * K')) (h4 : 4 * L < M)
    (π₁ : (Fin 3 → ZMod (L * (M * K'))) → Bc₁) (π₂ : (Fin 3 → ZMod (L * (M * K''))) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k)
      (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K'))))
    (hπ₂ : IsTorusBlocks (L * L ^ k)
      (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) (L * (M * K''))))
    (Γ : Matrix s s ℂ) (m q : ℝ) (hq : q ≠ 0) (a b' α : ℝ) (V V' : Matrix s s ℂ)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    (E₁ : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y₁ : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (𝒜₁ 𝒞₁ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (y₂ : Finset (Fin 3 → ZMod (L * K'')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K''))) (L ^ k * M) s
        (Fin 3 → ZMod (L * (M * K''))) ×ₗ Fin 2 → ℂ))
    (𝒜₂ 𝒞₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K'')))) (Fin 3) → ℂ)
    {Bu B Yt Yn : Finset (Fin 3 → ℤ)} {X : Finset (Fin 3 → ZMod (L * K'))}
    (hBu : Set.InjOn (latticeProj (L * (M * K'))) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * (L * (M * K')))) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse (L ^ k * M) z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hX : X ⊆ Yt.image (latticeProj (L * K')))
    (hYn : ∀ c : Fin 3 → ℤ, (∃ y ∈ Yt, ∀ μ, |c μ - y μ| ≤ 1) → c ∈ Yn)
    (hadm : ∀ y ∈ Yn, ∀ y' ∈ Yn, ∀ μ, y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ, cubeIndex M (L * K'') x ∈ Yn.image (latticeProj
        (L * K''))) → z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (h𝒜 : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse (L ^ k * M) l.site μ
        - y μ| ≤ 1) → (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * (L * (M * K'))) l) = (𝒜₂ + 𝒞₂)
        (linkLatticeProj (L ^ k * (L * (M * K''))) l))
    (hsupp : y₁ X ∈ supportAlg ℂ (Sum.inr '' {ξ : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) s
        | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X ξ}))
    (hy : ExteriorAlgebra.map (copyFirstLegMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L
        (mul_dvd_mul_left M h))) (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s) (y₁
        X) = y₂ (X.image (copyLift (mul_dvd_mul_left L h) Yt))) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) (mul_dvd_mul_left L (mul_dvd_mul_left M h)))
        (mul_dvd_mul_left L (mul_dvd_mul_left M h)) Bu B (L ^ k * M) s
        (ExteriorAlgebra.map
          (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2 → ℂ) _)
          (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K')))) L
            (torusBlockIndex (L ^ k) (L * (M * K'))) m Γ
            (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift) π₁
            (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
              (L * (M * K'))))
            q a b' α (L ^ k) V V'
            (projectedFluctuationFamily hL h
              (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁)
            (𝒜₁ + chamberSeamField (L ^ k * (L * (M * K'))) fun _ ↦ Real.pi / q)
            𝒞₁ E₁ y₁ 2 X (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)))) =
      ExteriorAlgebra.map
        (LinearMap.inr ℂ (((Fin 3 → ZMod (L * (M * K''))) × s) ×ₗ Fin 2 → ℂ) _)
        (weakenedFirstFamily γ w ρ (ZMod.torusCast (L ^ k * (L * (M * K'')))) L
          (torusBlockIndex (L ^ k) (L * (M * K''))) m Γ
          (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k ZMod.torusLift) π₂
          (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K'')))) L k
            (L * (M * K''))))
          q a b' α (L ^ k) V V' (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂)
          (𝒜₂ + chamberSeamField (L ^ k * (L * (M * K''))) fun _ ↦ Real.pi / q)
          𝒞₂ E₂ y₂ 2 (X.image (copyLift (mul_dvd_mul_left L h) Yt))
          (vertex (P₀.image (paramCopyLift L h Yt)) +
            ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ))) := by
  obtain ⟨J, hJe⟩ := id h
  have hKJ : Odd (K' * J) := by
    rw [← hJe]
    exact hK''
  have hJ : Odd J := (Nat.odd_mul.1 hKJ).2
  have : NeZero J := ⟨fun h0 ↦ NeZero.ne K'' (by rw [hJe, h0, mul_zero])⟩
  have hN₂ : L * (M * K'') = J * (L * (M * K')) := by
    rw [hJe]
    ring
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact mul_dvd_mul_left _ hLM
  have hodd : Odd (L ^ k * M / (L * L ^ k)) := by
    rw [mul_comm L (L ^ k), Nat.mul_div_mul_left _ _ hLk]
    have h1 : Odd (L * (M / L)) := by
      rw [Nat.mul_div_cancel' hLM]
      exact hM
    exact (Nat.odd_mul.1 h1).2
  have hN3 : 3 * (L ^ k * M) + L * L ^ k ≤ L ^ k * (L * (M * K')) := by
    rw [show 3 * (L ^ k * M) + L * L ^ k = L ^ k * (3 * M + L) by ring]
    exact Nat.mul_le_mul_left _ h3
  have hsc : 4 * (L * L ^ k) < L ^ k * M := by
    rw [show 4 * (L * L ^ k) = L ^ k * (4 * L) by ring]
    exact (Nat.mul_lt_mul_left hLk).2 h4
  have hYY : Yt ⊆ Yn := fun y hy ↦ hYn y ⟨y, hy, fun μ ↦ by rw [sub_self, abs_zero]; exact
      zero_le_one⟩
  have hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ ((L * K' : ℕ) : ℤ) := fun y hy y' hy' μ ↦
      by
    have h1 := hadm y (hYY hy) y' (hYY hy') μ
    have h2 := hadm y' (hYY hy') y (hYY hy) μ
    have h5 : (1 : ℤ) ≤ ((2 * L + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left 1 (2 * L)
    have h6 : |y μ - y' μ| ≤ ((L * K' : ℕ) : ℤ) - 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  have hD := vertex_add_sum_single_paramCopyLift_data (k := k) hL hL1 hk hM hK'' h hLM bE z₁ z₂ hYn
      hadm P₀ Q hP hz
  refine copyFirstAlgMap_map_inr_weakenedFirstFamily_two_chain_copyLift_of_agree γ w ρ (L := L) (k
      := k) (N₁ := L * (M * K')) (N₂ := L * (M * K'')) (J := J) (K₁ := L * K') (K₂ := L * K'') (K₁'
      := K') (K₂' := K'') (sc := L ^ k * M) (mul_dvd_mul_left L (mul_dvd_mul_left M h))
      (mul_dvd_mul_left L h) hJ hN₂ (by ring) (by ring) hdvd hodd hN3 hsc hL (dvd_mul_right L _)
      (dvd_mul_right L _) π₁ π₂ hπ₁ hπ₂ Γ m q hq a b' α V V' (projectedFluctuationFamily hL h
      (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE) z₁) E₁ y₁ 𝒜₁ 𝒞₁
      (weakenedBasisFluctuation (L ^ k) L M (L * K'') M K'' k bE z₂) E₂ y₂ 𝒜₂ 𝒞₂ hBu hB hBY hBBu (Pt
      := Yt) subset_rfl hYt hX (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) (vertex (P₀.image
      (paramCopyLift L h Yt)) + ∑ j ∈ Q.image (paramCopyLift L h Yt), Pi.single j (1 : ℂ)) hD.1
      hD.2.1 hD.2.2.1 h𝒜 (fun l hl ↦ ?_) hsupp hy
  change (𝒜₁ + 𝒞₁) (linkLatticeProj (L ^ k * (L * (M * K'))) l) + _ = (𝒜₂ + 𝒞₂) (linkLatticeProj (L
      ^ k * (L * (M * K''))) l) + _
  rw [h𝒜 l hl]
  exact (add_right_inj _).2 (hD.2.2.2 l hl)

end AbelianGauge.Extraction
