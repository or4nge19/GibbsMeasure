/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockIntertwining
public import GibbsMeasure.Model.ChamberDirac.DeterminantGauge

/-!
# The local pieces of the walk expansion under a finite cover

The probe of the fermion half of the projected kernel system (coordinator ruling 35 item 2:
"theorem F", the projected fermion families are the torus's own at the vertices). The polymer
families of the step are weakened sums of the polymer propagators of `perturbedPolymerKernel`,
walk products of the pieces `h_k S_k h_k` and defects `⁅h_k, F'⁆ S_k h_k` at the corners `k`
(FBM1 §3.3, §4.1). This file compiles the first intertwining: a piece (a defect) of the cover
at a corner `k₂` and the piece (defect) of the smaller torus at a corner `k₁` agree along the
two charts up to the sign gauge of the antiperiodic cover, and the charts themselves project.

* `AffineSignedPerm.perturbedParametrixPiece_gauge`, `perturbedParametrixDefect_gauge`: the pieces
  and defects are gauge covariant (the two steps inside `perturbedPolymerKernel_gauge`).
* `AffineSignedPerm.perturbedParametrixPiece_apply_eq_of_chart_gauge`,
  `perturbedParametrixDefect_apply_eq_of_chart_gauge`: REDUCTION (premises `hR`, `hF` first): if
  the auxiliary operators agree at the two corners up to the folded gauge of `h` and the operators
  agree along the charts up to the gauge `h` on the second torus, the pieces (defects) agree
  along the charts up to the same gauge. At the chain's data `h` is the antiperiodic sign
  `fermionSignCircle` and the second operator is at the signed pullback of the link field
  (`signedPullbackLinkField`, `u₂ = σ(x) σ(x + e_μ) p^* u₁`): the volume-independence lemmas
  `perturbedParametrixPiece_apply_eq_of_chart` need EXACT agreement, which fails at the corners
  whose chart meets a lift of the seam of the smaller torus; the gauge absorbs it.
* `AbelianGauge.OddCover.siteProj_chartSite`: the chart of a corner of the cover projects onto the
  chart of the projected corner when the block side divides the side of the smaller torus;
  `OddCover.chartResidue_siteProj`: the residue hypothesis of the volume-independence lemmas.

Not compiled here (owed for theorem F): the image of the sum of the pieces over the lifts of a
corner (`Matrix.IsWeightedImage` of `∑_{p k₂ = k₁} P₂ k₂`), the walk products, the polymer parts
(a `tsum` over walks, which needs the summability of the walk expansion), and the premises `hR`,
`hF` at the chain's operators (`penalizedOperatorC` at the signed pullback data and
`chartPenalizedOperatorC`).

## References

* QED3.tex 31a47c5 prop:rgcov-projected-system (l.12941–13054), the exact intertwining
  (l.12941–12952) and the polymer families `Õ(X) = ∑_{p X' = X} O₂(X')` (l.12965–12972).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge CubicalCell Parametrix

namespace AffineSignedPerm

section GaugePiece

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {N K : ℕ} [NeZero N] (L ℓ₁ : ℕ)
  [NeZero L] [NeZero ℓ₁] (J sc : ℕ) (h : (Fin (n + 1) → ZMod N) → Circle)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (R R' : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- **The local pieces of a perturbation are gauge covariant**: if the auxiliary operator of the
corner `k` is conjugated by the folded gauge of `h`, the piece `h_k S_k h_k` of the gauge
transform of `F'` is the conjugate of the piece of `F'`. -/
theorem perturbedParametrixPiece_gauge (k : Fin (n + 1) → ZMod K)
    (hR : R' k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ * R k *
      gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J))) :
    perturbedParametrixPiece L ℓ₁ J sc R'
        ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) k =
      (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedParametrixPiece L ℓ₁ J sc R F' k *
        gaugeDiag (n := n) (s := s) h := by
  have h1 := gaugeDiag_mul_conjTranspose (n := n) (s := s) h
  rw [perturbedParametrixPiece, perturbedParametrixPiece,
    chartInverse_perturbedLocalOperator_gauge L ℓ₁ _ sc h F' R R' k hR]
  conv_lhs => rw [← cutoffMatrix_conj_gaugeDiag sc h k]
  rw [conj_mul_conj h1, conj_mul_conj h1]

/-- **The defects of a perturbation are gauge covariant**: under the hypothesis of
`perturbedParametrixPiece_gauge`, the defect `⁅h_k, F'⁆ S_k h_k` of the gauge transform of `F'`
is the conjugate of the defect of `F'`. -/
theorem perturbedParametrixDefect_gauge (k : Fin (n + 1) → ZMod K)
    (hR : R' k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ * R k *
      gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J))) :
    perturbedParametrixDefect L ℓ₁ J sc R'
        ((gaugeDiag (n := n) (s := s) h)ᴴ * F' * gaugeDiag (n := n) (s := s) h) k =
      (gaugeDiag (n := n) (s := s) h)ᴴ * perturbedParametrixDefect L ℓ₁ J sc R F' k *
        gaugeDiag (n := n) (s := s) h := by
  have h1 := gaugeDiag_mul_conjTranspose (n := n) (s := s) h
  rw [perturbedParametrixDefect, perturbedParametrixDefect,
    chartInverse_perturbedLocalOperator_gauge L ℓ₁ _ sc h F' R R' k hR]
  conv_lhs => rw [← cutoffMatrix_conj_gaugeDiag sc h k]
  rw [Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1]

end GaugePiece

/-- A unit complex number sandwiches: `u (ū F v) v̄ = F`. -/
theorem circle_mul_star_mul_mul_star (u v : Circle) (F : ℂ) :
    (u : ℂ) * (star (u : ℂ) * F * v) * star (v : ℂ) = F := by
  have hu : (u : ℂ) * star (u : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  have hv : (v : ℂ) * star (v : ℂ) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  linear_combination (F * v * star (v : ℂ)) * hu + F * hv

/-- The entries of a gauge conjugation: `(diag(h)ᴴ A diag(h))(a, b) = h̄(a) A(a, b) h(b)`. -/
theorem gaugeDiag_conj_apply {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*}
    [DecidableEq s] [Fintype s] (h : X → Circle)
    (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    ((gaugeDiag (n := n) (s := s) h)ᴴ * A * gaugeDiag (n := n) (s := s) h) a b =
      star (h a.1.1 : ℂ) * A a b * h b.1.1 := by
  simp only [gaugeDiag, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]

/-- The entries of the inverse gauge conjugation:
`(diag(h) A diag(h)ᴴ)(a, b) = h(a) A(a, b) h̄(b)`. -/
theorem gaugeDiag_conj_symm_apply {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*}
    [DecidableEq s] [Fintype s] (h : X → Circle)
    (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    (gaugeDiag (n := n) (s := s) h * A * (gaugeDiag (n := n) (s := s) h)ᴴ) a b =
      (h a.1.1 : ℂ) * A a b * star (h b.1.1 : ℂ) := by
  simp only [gaugeDiag, diagonal_conjTranspose, mul_diagonal, diagonal_mul, Pi.star_apply]

/-- A gauge conjugation undone: `diag(h)ᴴ (diag(h) A diag(h)ᴴ) diag(h) = A`. -/
theorem gaugeDiag_conj_conj_symm {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*}
    [DecidableEq s] [Fintype s] (h : X → Circle)
    (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    (gaugeDiag (n := n) (s := s) h)ᴴ *
        (gaugeDiag (n := n) (s := s) h * A * (gaugeDiag (n := n) (s := s) h)ᴴ) *
        gaugeDiag (n := n) (s := s) h = A := by
  have h1 := conjTranspose_mul_gaugeDiag (n := n) (s := s) h
  simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, h1, Matrix.mul_one]

/-- The inverse gauge conjugation undone: `diag(h) (diag(h)ᴴ A diag(h)) diag(h)ᴴ = A`. -/
theorem gaugeDiag_conj_symm_conj {n : ℕ} {X : Type*} [DecidableEq X] [Fintype X] {s : Type*}
    [DecidableEq s] [Fintype s] (h : X → Circle)
    (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    gaugeDiag (n := n) (s := s) h *
        ((gaugeDiag (n := n) (s := s) h)ᴴ * A * gaugeDiag (n := n) (s := s) h) *
        (gaugeDiag (n := n) (s := s) h)ᴴ = A := by
  have h1 := gaugeDiag_mul_conjTranspose (n := n) (s := s) h
  simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [Matrix.mul_assoc, h1, Matrix.mul_one]

section Chart

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]

/-- **The pieces of two tori agree along the charts up to a gauge** (REDUCTION, premises first:
`hR`, the auxiliary operators of the two corners agree up to the folded gauge of `h`; `hF`, the
operators agree along the charts up to the gauge `h` of the second torus, on the rows of the
cutoff). Then the piece `h_k S_k h_k` of the second torus at `k₂` is the piece of the first at
`k₁` along the charts, up to the same gauge: `P₂(e₂ x, e₂ y) = h̄(e₂ x) P₁(e₁ x, e₁ y) h(e₂ y)`.
The first intertwining of the probe of theorem F (coordinator ruling 35 item 2): at an odd cover
the second torus is the cover, `h` the antiperiodic sign and `hF` the exact intertwining along
the chart (`signedPullbackLinkField`); at `h = 1` it is
`perturbedParametrixPiece_apply_eq_of_chart`.
The premises at the chain's operators are not proved here. -/
theorem perturbedParametrixPiece_apply_eq_of_chart_gauge {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁]
    [NeZero N₂] {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}
    (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % (L * ℓ₁) = sc * (k₂ ν).val % (L * ℓ₁))
    (h : (Fin (n + 1) → ZMod N₂) → Circle)
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : R₂ k₂ = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))ᴴ *
          R₁ k₁ * gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))
    (hF : ∀ x ∈ chartRows s N₁ (L * ℓ₁) J sc k₁, ∀ y, y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) =
        star (h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ x.1.1) : ℂ) *
          F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
            (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) *
          h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y.1.1))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) :
    perturbedParametrixPiece L ℓ₁ J sc R₂ F₂ k₂
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) =
      star (h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ x.1.1) : ℂ) *
        perturbedParametrixPiece L ℓ₁ J sc R₁ F₁ k₁
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) *
        h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y.1.1) := by
  have key := perturbedParametrixPiece_gauge L ℓ₁ J sc h
    (gaugeDiag (n := n) (s := s) h * F₂ * (gaugeDiag (n := n) (s := s) h)ᴴ)
    (fun k ↦ gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) * R₂ k *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ) R₂ k₂
    (gaugeDiag_conj_conj_symm _ _).symm
  rw [gaugeDiag_conj_conj_symm] at key
  have hR' : R₁ k₁ = gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)) * R₂ k₂ *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))ᴴ := by
    rw [hR, gaugeDiag_conj_symm_conj]
  have hF' : ∀ x ∈ chartRows s N₁ (L * ℓ₁) J sc k₁, ∀ y, y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
        (gaugeDiag (n := n) (s := s) h * F₂ * (gaugeDiag (n := n) (s := s) h)ᴴ)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) := fun x hx y hy ↦ by
    rw [gaugeDiag_conj_symm_apply, hF x hx y hy]
    exact (circle_mul_star_mul_mul_star _ _ _).symm
  have hvol := perturbedParametrixPiece_apply_eq_of_chart h₁ h₂ hk (R₁ := R₁)
    (R₂ := fun k ↦ gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) * R₂ k *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ)
    hR' hF' hx hy
  rw [key, gaugeDiag_conj_apply, ← hvol]
  try rfl

/-- **The defects of two tori agree along the charts up to a gauge** (REDUCTION, premises first:
`hR` as in `perturbedParametrixPiece_apply_eq_of_chart_gauge`; `hF`, the operators agree along
the charts up to the gauge `h` at all chamber spinors over the window): the defect
`⁅h_k, F'⁆ S_k h_k` of the second torus at `k₂` is the defect of the first at `k₁` along the
charts, up to the same gauge. At `h = 1` it is `perturbedParametrixDefect_apply_eq_of_chart`. -/
theorem perturbedParametrixDefect_apply_eq_of_chart_gauge {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁]
    [NeZero N₂] {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂}
    (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % (L * ℓ₁) = sc * (k₂ ν).val % (L * ℓ₁))
    (h : (Fin (n + 1) → ZMod N₂) → Circle)
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : R₂ k₂ = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))ᴴ *
          R₁ k₁ * gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))
    (hF : ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) =
        star (h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ x.1.1) : ℂ) *
          F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
            (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) *
          h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y.1.1))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) :
    perturbedParametrixDefect L ℓ₁ J sc R₂ F₂ k₂
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) =
      star (h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ x.1.1) : ℂ) *
        perturbedParametrixDefect L ℓ₁ J sc R₁ F₁ k₁
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) *
        h (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y.1.1) := by
  have key := perturbedParametrixDefect_gauge L ℓ₁ J sc h
    (gaugeDiag (n := n) (s := s) h * F₂ * (gaugeDiag (n := n) (s := s) h)ᴴ)
    (fun k ↦ gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) * R₂ k *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ) R₂ k₂
    (gaugeDiag_conj_conj_symm _ _).symm
  rw [gaugeDiag_conj_conj_symm] at key
  have hR' : R₁ k₁ = gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)) * R₂ k₂ *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ ∘ chartFold (L * ℓ₁) J)))ᴴ := by
    rw [hR, gaugeDiag_conj_symm_conj]
  have hF' : ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
        (gaugeDiag (n := n) (s := s) h * F₂ * (gaugeDiag (n := n) (s := s) h)ᴴ)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) := fun x y hx hy ↦ by
    rw [gaugeDiag_conj_symm_apply, hF x y hx hy]
    exact (circle_mul_star_mul_mul_star _ _ _).symm
  have hvol := perturbedParametrixDefect_apply_eq_of_chart h₁ h₂ hk (R₁ := R₁)
    (R₂ := fun k ↦ gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)) * R₂ k *
      (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k ∘ chartFold (L * ℓ₁) J)))ᴴ)
    hR' hF' hx hy
  rw [key, gaugeDiag_conj_apply, ← hvol]
  try rfl

/-- **Witness of the premises at the trivial gauge**: on one torus, at one corner, with the same
auxiliary operators and operator and the gauge `h = 1`, the premises of
`perturbedParametrixPiece_apply_eq_of_chart_gauge` hold, and its conclusion is the
volume-independence identity. -/
theorem perturbedParametrixPiece_apply_eq_of_chart_gauge_one {N K : ℕ} [NeZero N]
    (hN : 2 * (L * ℓ₁ * (J + 1)) ≤ N) (k : Fin (n + 1) → ZMod K)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N (L * ℓ₁) J) :
    perturbedParametrixPiece L ℓ₁ J sc R F k
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) =
      star ((1 : Circle) : ℂ) * perturbedParametrixPiece L ℓ₁ J sc R F k
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) * ((1 : Circle) : ℂ) :=
  perturbedParametrixPiece_apply_eq_of_chart_gauge hN hN (fun _ ↦ rfl) (fun _ ↦ 1)
    (by simp [gaugeDiag]) (fun _ _ _ _ ↦ by simp) hx hy

end Chart

end AffineSignedPerm

namespace AbelianGauge.OddCover

open AffineSignedPerm

variable {n : ℕ} {J N K : ℕ} [NeZero J] [NeZero N] [NeZero K]

omit [NeZero N] in
/-- **The residue of a corner of the cover** (the hypothesis `hk` of the volume-independence
lemmas): for `sc K = N` and a block side `a ∣ N`, a corner `k` of the cover `(ℤ/J K)^{n+1}` and
its projection have `sc k mod a = sc (p k) mod a`. -/
theorem chartResidue_siteProj {a sc : ℕ} (hN : sc * K = N) (ha : a ∣ N)
    (k : Fin (n + 1) → ZMod (J * K)) (ν : Fin (n + 1)) :
    sc * (siteProj J K k ν).val % a = sc * (k ν).val % a := by
  obtain ⟨c, hc⟩ := ha
  have hv : sc * (k ν).val = sc * (siteProj J K k ν).val + a * (c * ((k ν).val / K)) := by
    rw [val_siteProj]
    calc sc * (k ν).val = sc * ((k ν).val % K + K * ((k ν).val / K)) := by
          rw [Nat.mod_add_div]
      _ = sc * ((k ν).val % K) + sc * K * ((k ν).val / K) := by ring
      _ = sc * ((k ν).val % K) + a * (c * ((k ν).val / K)) := by rw [hN, hc]; ring
  rw [hv, Nat.add_mul_mod_self_left]

omit [NeZero J] [NeZero N] in
/-- The projection of the cover commutes with the integer casts. -/
theorem siteProj_torusCast (v : Fin (n + 1) → ℤ) :
    siteProj J N (ZMod.torusCast (J * N) v) = ZMod.torusCast N v := by
  funext μ
  simp only [siteProj, ZMod.torusCast_apply, map_intCast]

omit [NeZero N] in
/-- **The chart of a corner of the cover projects onto the chart of the projected corner**
(the charts of the smaller torus and of the cover agree): for `sc K = N` and a block side
`a ∣ N`, `p (z_k + d(y)) = z_{p k} + d(y)` on the auxiliary torus. -/
theorem siteProj_chartSite {a : ℕ} (Jc sc : ℕ) (hN : sc * K = N) (ha : a ∣ N)
    (k : Fin (n + 1) → ZMod (J * K)) (y : Fin (n + 1) → ZMod (chartSide a Jc)) :
    siteProj J N (chartSite (ZMod.torusCast (J * N)) a Jc sc k y) =
      chartSite (ZMod.torusCast N) a Jc sc (siteProj J K k) y := by
  have hoff : chartOffset a Jc sc (siteProj J K k) = chartOffset a Jc sc k :=
    chartOffset_eq_of_mod_eq fun ν ↦ chartResidue_siteProj hN ha k ν
  have hval : ∀ μ, ((sc * (k μ).val + sc / 2 : ℕ) : ZMod N) =
      ((sc * (siteProj J K k μ).val + sc / 2 : ℕ) : ZMod N) := fun μ ↦ by
    rw [val_siteProj]
    have hv : sc * (k μ).val + sc / 2 =
        sc * ((k μ).val % K) + sc / 2 + N * ((k μ).val / K) := by
      conv_lhs => rw [← Nat.mod_add_div (k μ).val K]
      rw [← hN]
      ring
    rw [hv, Nat.cast_add (sc * ((k μ).val % K) + sc / 2), Nat.cast_mul, ZMod.natCast_self,
      zero_mul, add_zero]
  unfold chartSite
  rw [hoff, siteProj_torusCast]
  funext μ
  rw [ZMod.torusCast_apply, ZMod.torusCast_apply]
  simp only [Int.cast_add, Int.cast_natCast]
  rw [hval μ]

/-- **The pieces of an odd cover and of the smaller torus along the charts** (REDUCTION, premises
first: `hR`, `hF` of `perturbedParametrixPiece_apply_eq_of_chart_gauge` at the corner `k` of the
cover and its projection `p k`): for `sc K = N` with the block side `L ℓ₁ ∣ N` and the charts
embedded in the smaller torus (`2 L ℓ₁ (J_c + 1) ≤ N`), the piece of the cover at `k` along its
chart is the piece of the smaller torus at `p k` along its chart, up to the gauge `h` of the cover;
the residue and size hypotheses are discharged (`chartResidue_siteProj`), and the chart of `p k` is
the projection of the chart of `k` (`siteProj_chartSite`). -/
theorem perturbedParametrixPiece_cover_apply_eq {s : Type*} [DecidableEq s] [Fintype s]
    {L ℓ₁ Jc sc : ℕ} [NeZero L] [NeZero ℓ₁] (hN : sc * K = N) (ha : L * ℓ₁ ∣ N)
    (hside : 2 * (L * ℓ₁ * (Jc + 1)) ≤ N) (h : (Fin (n + 1) → ZMod (J * N)) → Circle)
    {R₁ : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod (J * K)) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (J * N)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (k : Fin (n + 1) → ZMod (J * K))
    (hR : R₂ k = (gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))ᴴ *
          R₁ (siteProj J K k) * gaugeDiag (n := n) (s := s)
        (h ∘ (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k ∘ chartFold (L * ℓ₁) Jc)))
    (hF : ∀ x ∈ chartRows s N (L * ℓ₁) Jc sc (siteProj J K k), ∀ y,
      y.1.1 ∈ chartWindow N (L * ℓ₁) Jc →
      F₂ (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
          (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) y) =
        star (h (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) : ℂ) *
          F₁ (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) x)
            (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) y) *
          h (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k y.1.1))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) Jc)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N (L * ℓ₁) Jc) (hy : y.1.1 ∈ chartWindow N (L * ℓ₁) Jc) :
    perturbedParametrixPiece L ℓ₁ Jc sc R₂ F₂ k
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) x)
        (chartIndex (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k) y) =
      star (h (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k x.1.1) : ℂ) *
        perturbedParametrixPiece L ℓ₁ Jc sc R₁ F₁ (siteProj J K k)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) x)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) Jc sc (siteProj J K k)) y) *
        h (chartSite (ZMod.torusCast (J * N)) (L * ℓ₁) Jc sc k y.1.1) :=
  perturbedParametrixPiece_apply_eq_of_chart_gauge hside
    (hside.trans (Nat.le_mul_of_pos_left N (NeZero.pos J)))
    (fun ν ↦ chartResidue_siteProj hN ha k ν) h hR hF hx hy

end AbelianGauge.OddCover
