/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroProjectedFirstFamilyAdmissible
public import GibbsMeasure.Mathlib.Analysis.Complex.PolydiscVertexImage

/-!
# The first-family and mass inputs of the level-zero finite activity at the two tori

Two of the three local inputs of `map_levelZeroFiniteActivity_image` (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13245–13288 at `k = 0`) between the smaller torus, carrying the
projection of the top's own level-zero photon family, and the top torus with its own family.

* `map_levelZeroFirstFamily_projectedFluctuationFamily_image_vertex`: the first families at the
  vertex `vertex P₀ + ∑_{j ∈ Q} e_j` of the smaller torus and at the vertex of the images under an
  injective lift `g` of the parameters into the copy of an admissible `Ỹ` correspond under a
  signed lift of the chamber sites (the input `hV`, at one localization datum).
* `map_levelZeroLocalInteraction_image`: the local terms `I(X) = -[X = □] m ⟨ψ̄, ψ⟩_□` at the
  site measure `1/48` and a common mass correspond, through the second factor of the generators,
  under a signed lift of the chamber sites over `X` onto the sites over its image (the input `hI`).

NOT HERE, said first: the shift input `hW` (the rows of `W_0^#` at the two seams), the geometry
of the localizations (`h𝒳`, `hP₀`, `hP`), the existence of the lifts `f`, `g`, `e` with the
stated properties, and the finite activity at the chamber. NARROWER THAN THE PRINT: the photon
family only.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra Localization LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction OddCover Polymer

variable {L M K' K'' : ℕ} [NeZero L] [NeZero M] [NeZero K'] [NeZero K'']

/-- **The level-zero first families at a localization vertex and at its lift** (QED3.tex
31a47c5, proof of thm:rgcov-step-comparison l.13271–13274 at `k = 0`, at the indicator vertices
of eq:rgnl-finite-difference l.11435–11441 and the common parameter values of
prop:rgcov-supported-rows l.13114–13116): let `Ỹ ⊆ ℤ³` span with margin `2L + 1` below the side
`L K'` of the smaller torus of cubes, let the parameters of `P₀ ∪ Q` have their cells in the
reduction of `Ỹ`, and let the injective `g` lift each of them (its reduction is the parameter)
into the copy of `Ỹ`, every parameter of the top torus with its cells in the copy and its
reduction in `P₀ ∪ Q` being the lift of its reduction. Under the coordinate, site and generator
hypotheses of `map_levelZeroFirstFamily_projectedFluctuationFamily_image_of_admissible`, the
first families of the projection at `vertex P₀ + ∑_{j ∈ Q} e_j` and of the top family at
`vertex (g P₀) + ∑_{j ∈ g Q} e_j` correspond under `φ`. -/
theorem map_levelZeroFirstFamily_projectedFluctuationFamily_image_vertex (hL : Odd L)
    (hM : Odd M) (hK'' : Odd K'') (h : K' ∣ K'') (hLM : L ∣ M) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {sc : ℕ} {s : Type*}
    [DecidableEq s] [Fintype s] [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s)]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ q : ℝ)
    (z₁ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (z₂ : (Fin 3 → ZMod (M * K'')) × κb ⊕ NoncentralFace (Fin 3) L (M * K'') → ℝ)
    {Yt : Finset (Fin 3 → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      y μ - y' μ + 1 + ((2 * L + 1 : ℕ) : ℤ) ≤ ((L * K' : ℕ) : ℤ))
    (P₀ Q : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))))
    {g : (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K'))) →
      (((Fin 3 → ZMod (L * K'')) ⊕ (Fin 3 → ZMod K'')) ⊕ (Fin 3 → ZMod (L * K'')))}
    (hg : Function.Injective g)
    (hP : ∀ c ∈ P₀ ∪ Q, weakeningCells L c ⊆ Yt.image (latticeProj (L * K')))
    (hg₁ : ∀ c ∈ P₀ ∪ Q, Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
      (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (g c) = c)
    (hg₂ : ∀ c ∈ P₀ ∪ Q, weakeningCells L (g c) ⊆ Yt.image (latticeProj (L * K'')))
    (hg₃ : ∀ q, weakeningCells L q ⊆ Yt.image (latticeProj (L * K'')) →
      Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h)) (torusReduce (Fin 3) h))
        (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q ∈ P₀ ∪ Q →
      q = g (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) q))
    (hz : ∀ Υ, (∀ x ∈ sliceBasisSites L (M * K'') Υ,
        cubeIndex M (L * K'') x ∈ Yt.image (latticeProj (L * K''))) →
      z₁ (sliceIndexReduce κb hL (mul_dvd_mul_left M h) Υ) = z₂ Υ)
    (φ : ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ (ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2 → ℂ))
    {f : (Fin 3 → ZMod (L * K')) → (Fin 3 → ZMod (L * K''))} (hf : Function.Injective f)
    (e : ChamberSite (L ^ 0 * (L * (M * K'))) → ChamberSite (L ^ 0 * (L * (M * K''))))
    (ε εb : ChamberSite (L ^ 0 * (L * (M * K'))) → ℂ) (X : Finset (Fin 3 → ZMod (L * K')))
    (i : Fin 3) :
    let S₁ := ({x | cubeIndex sc (L * K') x.1 ∈ X} :
      Finset (ChamberSite (L ^ 0 * (L * (M * K')))))
    let S₂ := ({x | cubeIndex sc (L * K'') x.1 ∈ X.image f} :
      Finset (ChamberSite (L ^ 0 * (L * (M * K'')))))
    Set.InjOn e ↑S₁ → S₂ = S₁.image e → (∀ x ∈ S₁, εb x * ε x = 1) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 0) : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) =
        ε x • gen (toLex (Sum.inl (e x, β), 0) :
          ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2)) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 1) : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2)) =
        εb x • gen (toLex (Sum.inl (e x, β), 1) :
          ActivityLeg (L ^ 0 * (L * (M * K''))) sc s ×ₗ Fin 2)) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (pairGen (sc := sc) 0
          (x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K')))) x (Fin.last 3), β))) =
        ε x • gen (pairGen (sc := sc) 0
          (e x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) (e x) (Fin.last 3),
            β))) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (pairGen (sc := sc) 1
          (x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K')))) x (Fin.last 3), β))) =
        εb x • gen (pairGen (sc := sc) 1
          (e x, chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) (e x) (Fin.last 3),
            β))) →
    (∀ x ∈ S₁, torusReduce (Fin 3) (mul_dvd_mul_left (L ^ 0) (mul_dvd_mul_left L
      (mul_dvd_mul_left M h))) (e x).1 = x.1 ∧ (e x).2 = x.2) →
    (∀ x ∈ S₁, cubeIndex M (L * K'') (e x).1 ∈ Yt.image (latticeProj (L * K''))) →
    φ (levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K')))) q
        (projectedFluctuationFamily hL h
          (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE) z₁) i X
        (vertex P₀ + ∑ j ∈ Q, Pi.single j 1)) =
      levelZeroFirstFamily (sc := sc) γ w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'')))) q
        (weakenedBasisFluctuation (L ^ 0) L M (L * K'') M K'' 0 bE z₂) i (X.image f)
        (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j 1) := by
  intro S₁ S₂ he hsite hε hψ hψb hχ hχb hlift hDe
  have hz₁ : ∀ c, (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ)) c ≠ 0 →
      weakeningCells L c ⊆ Yt.image (latticeProj (L * K')) :=
    fun c hc ↦ hP c (mem_union_of_vertex_add_sum_single_apply_ne_zero hc)
  have himg : ∀ c, (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j (1 : ℂ)) c ≠ 0 →
      ∃ a ∈ P₀ ∪ Q, g a = c := by
    intro c hc
    have hm := mem_union_of_vertex_add_sum_single_apply_ne_zero hc
    rw [← Finset.image_union] at hm
    exact Finset.mem_image.1 hm
  have hz₂ : ∀ c, (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j (1 : ℂ)) c ≠ 0 →
      weakeningCells L c ⊆ Yt.image (latticeProj (L * K'')) := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := himg c hc
    exact hg₂ a ha
  have hcm : ∀ c, weakeningCells L c ⊆ Yt.image (latticeProj (L * K'')) →
      (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ))
          (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
            (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c) =
        (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j (1 : ℂ)) c := by
    intro c hc
    by_cases hm : Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
        (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c ∈ P₀ ∪ Q
    · exact (vertex_add_sum_single_image_apply hg P₀ Q _).symm.trans
        (congrArg (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j (1 : ℂ))
          (hg₃ c hc hm).symm)
    · have h1 : (vertex P₀ + ∑ j ∈ Q, Pi.single j (1 : ℂ))
          (Sum.map (Sum.map (torusReduce (Fin 3) (mul_dvd_mul_left L h))
            (torusReduce (Fin 3) h)) (torusReduce (Fin 3) (mul_dvd_mul_left L h)) c) = 0 := by
        by_contra hne
        exact hm (mem_union_of_vertex_add_sum_single_apply_ne_zero hne)
      have h2 : (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j (1 : ℂ)) c = 0 := by
        by_contra hne
        obtain ⟨a, ha, rfl⟩ := himg c hne
        exact hm (by rw [hg₁ a ha]; exact ha)
      rw [h1, h2]
  exact map_levelZeroFirstFamily_projectedFluctuationFamily_image_of_admissible hL hM hK'' h hLM
    bE γ w ρ q z₁ z₂ hadm (vertex P₀ + ∑ j ∈ Q, Pi.single j 1)
    (vertex (P₀.image g) + ∑ j ∈ Q.image g, Pi.single j 1) hz₁ hz₂ hcm hz φ hf e ε εb X i he
    hsite hε hψ hψb hχ hχb hlift hDe

/-- **The level-zero local terms along a signed lift of the chamber sites** (QED3.tex 31a47c5,
proof of thm:rgcov-step-comparison l.13222–13224 and l.13271–13274 at `k = 0`: the mass forms
`-m ⟨ψ̄, ψ⟩_□` at the common mass and the chamber measure `1/48`; the local terms
`localInteraction` of eq:rgnl-finite-activity l.11563–11579 with no incoming activity): let `Φ`
act on the generators of the second factor through `φ`, let `f` be injective, and let `e` map
the chamber sites over `X` injectively onto the sites over `f(X)`, with reciprocal factors `ε`,
`εb` on the ordinary legs. Then `Φ` carries the local term of `X` to the local term of `f(X)`. -/
theorem map_levelZeroLocalInteraction_image {N₁ N₂ K₁ K₂ sc : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero K₁] [NeZero K₂] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (ActivityLeg N₁ sc s)] [LinearOrder (ActivityLeg N₂ sc s)]
    (Φ : ExteriorAlgebra ℂ (((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ)) →ₐ[ℂ]
      ExteriorAlgebra ℂ (((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ)))
    (φ : ExteriorAlgebra ℂ (ActivityLeg N₁ sc s ×ₗ Fin 2 → ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ (ActivityLeg N₂ sc s ×ₗ Fin 2 → ℂ))
    (hΦ : ∀ a, Φ (map (LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) _) a) =
      map (LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) _) (φ a))
    {f : (Fin 3 → ZMod K₁) → (Fin 3 → ZMod K₂)} (hf : Function.Injective f)
    (e : ChamberSite N₁ → ChamberSite N₂) (ε εb : ChamberSite N₁ → ℂ) (m' : ℂ)
    (X : Finset (Fin 3 → ZMod K₁)) :
    let S₁ := sitesOver (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1) X
    Set.InjOn e ↑S₁ →
    sitesOver (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1) (X.image f) = S₁.image e →
    (∀ x ∈ S₁, εb x * ε x = 1) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 0) : ActivityLeg N₁ sc s ×ₗ Fin 2)) =
        ε x • gen (toLex (Sum.inl (e x, β), 0) : ActivityLeg N₂ sc s ×ₗ Fin 2)) →
    (∀ x ∈ S₁, ∀ β,
      φ (gen (toLex (Sum.inl (x, β), 1) : ActivityLeg N₁ sc s ×ₗ Fin 2)) =
        εb x • gen (toLex (Sum.inl (e x, β), 1) : ActivityLeg N₂ sc s ×ₗ Fin 2)) →
    Φ (map (LinearMap.inr ℂ ((ChamberSite N₁ × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) =
      map (LinearMap.inr ℂ ((ChamberSite N₂ × s) ×ₗ Fin 2 → ℂ) _)
        (localInteraction (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 (X.image f)) := by
  intro S₁ he hsite hε hψ hψb
  have hdiag := map_diagBilin_image (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
    (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
    (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc s ×ₗ Fin 2))
    (fun a ↦ toLex (Sum.inl a, 1))
    (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc s ×ₗ Fin 2))
    (fun a ↦ toLex (Sum.inl a, 1)) φ X (X.image f) he hsite ε εb hε hψ hψb (1 / 48) 1
  have hloc := map_localInteraction_zero_image (fun x : ChamberSite N₁ ↦ cubeIndex sc K₁ x.1)
    (fun x : ChamberSite N₂ ↦ cubeIndex sc K₂ x.1)
    (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₁ sc s ×ₗ Fin 2))
    (fun a ↦ toLex (Sum.inl a, 1))
    (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N₂ sc s ×ₗ Fin 2))
    (fun a ↦ toLex (Sum.inl a, 1)) φ X (X.image f) (card_image_of_injective X hf) (1 / 48) m'
    hdiag
  rw [hΦ, hloc]

end AbelianGauge
