/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxTransport
public import GibbsMeasure.Model.AbelianGauge.LinkLocality

/-!
# The thin-layer recursions inside a box of the infinite lattice

The thin-layer recursions of [LP1, §8.3] on the integrands of a box `B` of `ℤ^{n+1}`
(`BoxTransport`), with one result valid on every torus injective on the box (`BoxEquiv`):

* `exists_boxEquiv_layer_linkSubring`: the elimination of a matched layer of box chamber sites,
  with the matching data read on `ℤ^{n+1}` and coefficients tracked in the link polynomials of a
  set of links `Λ` (the box form of `AbelianGauge.exists_chamberFunctional_layer_eq_linkSubring`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3 (eq:diag-thin-layer-identity, thm:diag-polynomial-reduction).
-/

@[expose] public section

noncomputable section

open CubicalCell ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

universe u

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*}

variable (B) in
/-- **The chamber sites over a box.** -/
abbrev BoxSite := {x // x ∈ B} × SignedPerm (Fin (n + 1))

/-- The chamber site of `ℤ^{n+1}` of a box chamber site. -/
def BoxSite.incl (x : BoxSite B) : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) := (x.1.1, x.2)

theorem BoxSite.incl_injective : Function.Injective (BoxSite.incl (B := B)) := by
  intro x y h
  simp only [BoxSite.incl, Prod.mk.injEq] at h
  exact Prod.ext (Subtype.ext h.1) h.2

theorem BoxSite.incl_mem (x : BoxSite B) : x.incl.1 ∈ B := x.1.2

/-! ### One matched layer -/

section Layer

variable [Fintype s] [DecidableEq s] [LinearOrder (BoxSpinor B s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle)

/-- **The elimination of a matched layer of the box, on every torus at once, with tracked
links**: let `L` be a set of chamber sites of the box disjoint from `T'`, each `x ∈ L` matched to
the box site `m x` over `x^{(t x)}` along a simple non-loop bond of `ℤ^{n+1}`, with `m x` and its
other neighbours over sites of `T'`, the links `bondLink (m x)` in `Λ`, and `m x` deep in the box.
For a Clifford family, nonzero weights and `ρ² ≠ 1`, every box integrand `y` with coefficients
polynomials in the links of `Λ` and fields over `L ∪ T'` has a box integrand `y'` of the same kind
with fields over `T'` and the same functional on every torus (`BoxEquiv`). -/
theorem exists_boxEquiv_layer_linkSubring
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (L T' : Finset (BoxSite B)) (hLT : Disjoint L T') (t : BoxSite B → Fin (n + 2))
    (m : BoxSite B → BoxSite B)
    (hm : ∀ x ∈ L, (m x).incl = chamberNeighbor (AddMonoidHom.id _) x.incl (t x))
    (hloop : ∀ x ∈ L, chamberNeighbor (AddMonoidHom.id _) x.incl (t x) ≠ x.incl)
    (huniq : ∀ x ∈ L, ∀ i, chamberNeighbor (AddMonoidHom.id _) x.incl i =
      chamberNeighbor (AddMonoidHom.id _) x.incl (t x) → i = t x)
    (huniq' : ∀ x ∈ L, ∀ i, chamberNeighbor (AddMonoidHom.id _)
      (chamberNeighbor (AddMonoidHom.id _) x.incl (t x)) i = x.incl → i = t x)
    (hT : ∀ x ∈ L, m x ∈ T' ∧ ∀ i, chamberNeighbor (AddMonoidHom.id _) (m x).incl i = x.incl ∨
      ∃ z ∈ T', z.incl = chamberNeighbor (AddMonoidHom.id _) (m x).incl i)
    (hΛ : ∀ x ∈ L, bondLink (AddMonoidHom.id _) (m x).incl ∈ Λ)
    (hdeep : ∀ x ∈ L, IsDeepIn B (m x).1.1)
    {y : ExteriorAlgebra (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      (BoxSpinor B s ×ₗ Fin 2 → linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (BoxSpinor B s ×ₗ Fin 2) q)) '' {q | (ofLex q).1.1 ∈ L ∪ T'})) :
    ∃ y' ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
            (BoxSpinor B s ×ₗ Fin 2) q)) '' {q | (ofLex q).1.1 ∈ T'}),
      BoxEquiv.{u} γ w ρ M τ₀
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y)
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y') := by
  classical
  have hTi (x : BoxSite B) (hx : x ∈ L) :
      chamberNeighbor (AddMonoidHom.id _) x.incl (t x) ∈ T'.image BoxSite.incl ∧ ∀ j,
        chamberNeighbor (AddMonoidHom.id _) (chamberNeighbor (AddMonoidHom.id _) x.incl (t x))
          j = x.incl ∨
        chamberNeighbor (AddMonoidHom.id _) (chamberNeighbor (AddMonoidHom.id _) x.incl (t x)) j ∈
          T'.image BoxSite.incl := by
    rw [← hm x hx]
    refine ⟨Finset.mem_image_of_mem _ (hT x hx).1, fun j ↦ ?_⟩
    rcases (hT x hx).2 j with h | ⟨z, hz, h⟩
    · exact .inl h
    · exact .inr (Finset.mem_image.2 ⟨z, hz, h⟩)
  have hback (x : BoxSite B) (hx : x ∈ L) :
      t x = Fin.last (n + 1) → bondLink (AddMonoidHom.id _) x.incl ∈ Λ := fun hl ↦ by
    have h := hΛ x hx
    rw [hm x hx, hl, bondLink_chamberNeighbor_last] at h
    exact h
  refine exists_boxIntegrand_layer_eq τ₀ _ L T' m hLT (fun x hx i hi hT' β ↦ ?_)
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun x hx i _ β ↦ ?_) (fun x hx α β ↦ ?_) hdeep hy
  · have h := chamberDiracCoeff_matching_eq_zero (p := AddMonoidHom.id _) γ w ρ M τ₀
      (le_refl (BoxCoeff n r)) (hTi x hx) (z := BoxSite.incl i.1)
      (fun h' ↦ hi (BoxSite.incl_injective h'))
      (fun h' ↦ hT' (by
        obtain ⟨z, hz, hz'⟩ := Finset.mem_image.1 h'
        exact BoxSite.incl_injective hz' ▸ hz)) i.2 β
    rw [← hm x hx] at h
    exact h
  · have h := isUnit_det_submatrix_chamberDiracCoeff (p := AddMonoidHom.id _) γ w ρ M τ₀
      (le_refl (BoxCoeff n r)) hγ (hm x hx).symm (by rw [hm x hx]; exact hloop x hx)
      (fun i hi ↦ huniq x hx i (hi.trans (hm x hx))) (hw _) hρ
    exact h
  · have h := isUnit_det_submatrix_chamberDiracCoeff (p := AddMonoidHom.id _) γ w ρ M τ₀
      (le_refl (BoxCoeff n r)) hγ (x := BoxSite.incl (m x)) (y := BoxSite.incl x) (i := t x)
      (by rw [hm x hx, chamberNeighbor_chamberNeighbor])
      (by rw [hm x hx]; exact (hloop x hx).symm)
      (fun i hi ↦ huniq' x hx i (by rw [← hm x hx]; exact hi)) (hw _) hρ
    exact h
  · exact ⟨chamberDiracCoeff_apply_mem_linkSubring_of_right (AddMonoidHom.id _) M τ₀ r
      (le_refl (BoxCoeff n r)) (BoxSpinor.incl i) (BoxSite.incl (m x), β) (hΛ x hx),
      chamberDiracCoeff_apply_mem_linkSubring_of_left (AddMonoidHom.id _) M τ₀ r
      (le_refl (BoxCoeff n r)) (BoxSite.incl (m x), β) (BoxSpinor.incl i) (hΛ x hx)⟩
  · exact ⟨inv_submatrix_chamberDiracCoeff_apply_mem_linkSubring (AddMonoidHom.id _) M τ₀ r
      (le_refl (BoxCoeff n r)) hγ (hm x hx).symm (by rw [hm x hx]; exact hloop x hx)
      (fun i hi ↦ huniq x hx i (hi.trans (hm x hx))) (hw _) hρ (hback x hx) α β,
      inv_submatrix_chamberDiracCoeff_apply_mem_linkSubring (AddMonoidHom.id _) M τ₀ r
      (le_refl (BoxCoeff n r)) hγ (x := BoxSite.incl (m x)) (y := BoxSite.incl x) (i := t x)
      (by rw [hm x hx, chamberNeighbor_chamberNeighbor])
      (by rw [hm x hx]; exact (hloop x hx).symm)
      (fun i hi ↦ huniq' x hx i (by rw [← hm x hx]; exact hi)) (hw _) hρ
      (fun _ ↦ hΛ x hx) α β⟩

end Layer

end AbelianGauge
