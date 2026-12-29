/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationFamily

/-!
# Weakened photon fluctuation families in the box coordinates

The step of QED3.tex 31a47c5 §RGNL reads the photon fluctuation through the composite field
`Z(s')ζ` of the box coordinates `ζ` (eq:rgnl-weakened-photon, l.11271–11273), linear in `ζ`. The
step's local terms are continuous functions of the box coordinates (l.11589, "They are continuous
in these arguments"), the box reflection `ζ ↦ -ζ` changes the sign of the field (l.12481–12483),
and the lattice symmetries act on the box by a signed permutation of the coordinates
(l.12312–12317). This file proves these facts for every family that is linear in the box
coordinates, and for every family of `IsWeakenedFluctuationFamily`:

* `continuous_apply_of_map_add_of_map_smul`, `IsWeakenedFluctuationFamily.continuous_apply`:
  continuity in the box coordinates;
* `apply_neg_of_map_smul`, `apply_piCongrRight_iccNeg_of_map_smul`: oddness, also at the
  reflected box point; with `star_apply`, `apply_piCongrRight_iccNeg_eq_neg_star_of_map_smul` at
  real parameters; the predicate's forms `IsWeakenedFluctuationFamily.apply_neg`,
  `.apply_piCongrRight_iccNeg`, `.apply_piCongrRight_iccNeg_eq_neg_star`;
* `exists_apply_boxSignedPerm_hZ_of_linkMap_blockSymm` (and its two steps): the lattice
  covariance at the box map of the signed basis permutation, from the covariance with transformed
  parameters and the signs of a reflection eigenbasis; `IsWeakenedFluctuationFamily.
  exists_apply_boxSignedPerm_hZ` for every family of the predicate.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction

section Linear

variable {I P Λ : Type*}

/-- **A family linear in finitely many real coordinates is continuous in them**: if
`Z(z + z') = Z(z) + Z(z')` and `Z(c z) = c Z(z)` for real `c`, then for every parameter `σ'` and
every `l`, `z ↦ Z(z, σ')(l)` is continuous (a real-linear map on a finite-dimensional space). -/
theorem continuous_apply_of_map_add_of_map_smul [Finite I] {Z : (I → ℝ) → P → Λ → ℂ}
    (hadd : ∀ z z' σ', Z (z + z') σ' = Z z σ' + Z z' σ')
    (hsmul : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ') (σ' : P) (l : Λ) :
    Continuous fun z ↦ Z z σ' l := by
  let f : (I → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ Z z σ' l
      map_add' := fun z z' ↦ by
        rw [hadd]
        rfl
      map_smul' := fun c z ↦ by
        rw [hsmul, RingHom.id_apply, Complex.real_smul]
        rfl }
  exact f.continuous_of_finiteDimensional

/-- **A family homogeneous in the real coordinates is odd**: `Z(-z) = -Z(z)` (`Z(c z) = c Z(z)`
at `c = -1`). -/
theorem apply_neg_of_map_smul {Z : (I → ℝ) → P → Λ → ℂ}
    (hsmul : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ') (z : I → ℝ) (σ' : P) :
    Z (-z) σ' = -Z z σ' := by
  have h := hsmul (-1) z σ'
  rwa [neg_one_smul, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at h

/-- **Oddness at the reflected box point** `-z ∈ ∏ [-p₀, p₀]` (`iccNeg` on every coordinate, the
box reflection that preserves `⊗ boxGaussian p₀`): `Z(σ'; -z) = -Z(σ'; z)`. -/
theorem apply_piCongrRight_iccNeg_of_map_smul {Z : (I → ℝ) → P → Λ → ℂ}
    (hsmul : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ') {p₀ : ℝ}
    (Φ : I → Set.Icc (-p₀) p₀) (σ' : P) :
    Z (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))) σ' =
      -Z (fun c ↦ (Φ c : ℝ)) σ' := by
  have h : (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))) =
      -fun c ↦ (Φ c : ℝ) := by
    funext c
    simp [ProbabilityTheory.coe_iccNeg]
  rw [h, apply_neg_of_map_smul hsmul]

/-- **Oddness and reality at the reflected box point**: at real parameters `star σ' = σ'`,
`Z(σ'; -z) = -conj Z(σ'; z)`, for a family homogeneous in the box coordinates and real at real
box coordinates (`star (Z z σ') = Z z (star σ')`). -/
theorem apply_piCongrRight_iccNeg_eq_neg_star_of_map_smul [Star P] {Z : (I → ℝ) → P → Λ → ℂ}
    (hsmul : ∀ (c : ℝ) z σ', Z (c • z) σ' = (c : ℂ) • Z z σ')
    (hstar : ∀ z σ', star (Z z σ') = Z z (star σ')) {p₀ : ℝ} (Φ : I → Set.Icc (-p₀) p₀)
    {σ' : P} (hσ' : star σ' = σ') :
    Z (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))) σ' =
      -star (Z (fun c ↦ (Φ c : ℝ)) σ') := by
  rw [apply_piCongrRight_iccNeg_of_map_smul hsmul, hstar, hσ']

end Linear

section BoxSymmetry

variable {L M K K' : ℕ} [NeZero L] [NeZero M] [NeZero K'] {κb : Type*} [Fintype κb]

/-- **The lattice covariance at the box map of the signed basis permutation**, for a family with
the covariance with transformed parameters (the clause `linkMap_blockSymm` of
`IsWeakenedFluctuationFamily`, here at a parameter cube count `K`): for box coordinates
`z ∈ ∏ [-p₀, p₀]` and the box map `σ_g = boxSignedPerm` of the signed slice permutation,
`Z(σ'; σ_g z)(G l) = ε(l) Z(σ' ∘ g; z)(l)` (`ProbabilityTheory.coe_boxSignedPerm_apply`). -/
theorem apply_boxSignedPerm_of_linkMap_blockSymm (k : ℕ)
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hZsym : ∀ (hL : Odd L), Odd M → Odd K' → ∀ {r : SignedPerm (Fin 3)}
      (hr : r.right = 1) (aH aR : Fin 3 → ℤ), blockSymm M r aH = blockSymm (M * L) r aR →
      ∀ t : κb → ℤˣ, (∀ i, blockSignChange (Fin 3) L r.left (b i) =
        ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond (Fin 3) L))) →
      ∀ z z' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ Υ, z' ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) =
        (((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) : ℤ) : ℝ) * z Υ) →
      ∀ (σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ)
        (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)),
        Z z' σ' (linkMap (fun i ↦ Pi.single i 1)
            (MulAction.toPerm (blockSymm (L ^ k * M) r aH) :
              Equiv.Perm (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
            r.right (fun i ↦ r.left (r.right i)) l) =
          ((r.left (r.right l.dir) : ℤ) : ℂ) *
            Z z (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c)) l)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (aH aR : Fin 3 → ℤ) (hG : blockSymm M r aH = blockSymm (M * L) r aR) (t : κb → ℤˣ)
    (ht : ∀ i, blockSignChange (Fin 3) L r.left (b i) =
      ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond (Fin 3) L))) (p₀ : ℝ)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀)
    (σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) :
    Z (fun Υ ↦ (ProbabilityTheory.boxSignedPerm
        (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right
        (fun Υ' ↦ (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ')) p₀ z Υ : ℝ)) σ'
        (linkMap (fun i ↦ Pi.single i 1)
          (MulAction.toPerm (blockSymm (L ^ k * M) r aH) :
            Equiv.Perm (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
          r.right (fun i ↦ r.left (r.right i)) l) =
      ((r.left (r.right l.dir) : ℤ) : ℂ) *
        Z (fun Υ ↦ (z Υ : ℝ))
          (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c)) l :=
  hZsym hL hM hK' hr aH aR hG t ht _ _
    (fun Υ ↦ ProbabilityTheory.coe_boxSignedPerm_apply _ _ p₀ z Υ) σ' l

/-- **The lattice covariance at the box map as an action on link fields**: for a reflection
eigenbasis `b` there are signs `t` such that, for a family with the covariance with transformed
parameters at `b`, `Z(σ'; σ_g z) = g Z(σ' ∘ g_p; z)` for every box point `z` and all parameters
(`IsReflectionEigenbasis.exists_signs`, `connectionAct_linkMap`). -/
theorem exists_apply_boxSignedPerm_eq_connectionAct_of_linkMap_blockSymm (k : ℕ)
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hZsym : ∀ (hL : Odd L), Odd M → Odd K' → ∀ {r : SignedPerm (Fin 3)}
      (hr : r.right = 1) (aH aR : Fin 3 → ℤ), blockSymm M r aH = blockSymm (M * L) r aR →
      ∀ t : κb → ℤˣ, (∀ i, blockSignChange (Fin 3) L r.left (b i) =
        ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond (Fin 3) L))) →
      ∀ z z' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ Υ, z' ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) =
        (((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) : ℤ) : ℝ) * z Υ) →
      ∀ (σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ)
        (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)),
        Z z' σ' (linkMap (fun i ↦ Pi.single i 1)
            (MulAction.toPerm (blockSymm (L ^ k * M) r aH) :
              Equiv.Perm (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
            r.right (fun i ↦ r.left (r.right i)) l) =
          ((r.left (r.right l.dir) : ℤ) : ℂ) *
            Z z (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c)) l)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (aH aR : Fin 3 → ℤ) (hG : blockSymm M r aH = blockSymm (M * L) r aR) :
    ∃ t : κb → ℤˣ, ∀ (p₀ : ℝ) (z : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀)
      (σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ),
      Z (fun Υ ↦ (ProbabilityTheory.boxSignedPerm
          (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right
          (fun Υ' ↦ (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR +
            (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
              ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR +
                (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ'))
          p₀ z Υ : ℝ)) σ' =
        connectionAct (blockSymm (L ^ k * M) r aH)
          (Z (fun Υ ↦ (z Υ : ℝ))
            (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c))) := by
  obtain ⟨t, ht⟩ := hb.exists_signs hL r.left
  refine ⟨t, fun p₀ z σ' ↦ funext fun l' ↦ ?_⟩
  obtain ⟨l, rfl⟩ := (linkMap (fun i ↦ (Pi.single i 1 : Fin 3 → ZMod (L ^ k * (L * (M * K')))))
    (MulAction.toPerm (blockSymm (L ^ k * M) r aH)) r.right
      (fun i ↦ r.left (r.right i))).surjective l'
  exact (apply_boxSignedPerm_of_linkMap_blockSymm k b hZsym hL hM hK' hr aH aR hG t ht p₀ z σ'
    l).trans (connectionAct_linkMap (blockSymm (L ^ k * M) r aH) _ l).symm

/-- **The lattice covariance at the box map in the form of the first families** (the photon
premise of the level-zero lattice line): for a relabelling `ψ` of the weakening parameters acting
on the photon parameters by `g_p = (g_H, g_R)`, `Z'(σ_inl) = g Z((σ ∘ ψ)_inl)` with `Z = Z(·; z)`
and `Z' = Z(·; σ_g z)`, for a family with the covariance with transformed parameters at a
reflection eigenbasis `b`. -/
theorem exists_apply_boxSignedPerm_hZ_of_linkMap_blockSymm (k : ℕ)
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
      ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}
    (hZsym : ∀ (hL : Odd L), Odd M → Odd K' → ∀ {r : SignedPerm (Fin 3)}
      (hr : r.right = 1) (aH aR : Fin 3 → ℤ), blockSymm M r aH = blockSymm (M * L) r aR →
      ∀ t : κb → ℤˣ, (∀ i, blockSignChange (Fin 3) L r.left (b i) =
        ((t i : ℤ) : ℝ) • (b i : EuclideanSpace ℝ (BlockBond (Fin 3) L))) →
      ∀ z z' : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ,
      (∀ Υ, z' ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) =
        (((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
          r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
            ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
              r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ) : ℤ) : ℝ) * z Υ) →
      ∀ (σ' : (Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ)
        (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)),
        Z z' σ' (linkMap (fun i ↦ Pi.single i 1)
            (MulAction.toPerm (blockSymm (L ^ k * M) r aH) :
              Equiv.Perm (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
            r.right (fun i ↦ r.left (r.right i)) l) =
          ((r.left (r.right l.dir) : ℤ) : ℂ) *
            Z z (fun c ↦ σ' (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c)) l)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (aH aR : Fin 3 → ℤ) (hG : blockSymm M r aH = blockSymm (M * L) r aR) (C : Type*) :
    ∃ t : κb → ℤˣ, ∀ (p₀ : ℝ) (z : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀)
      (ψ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ C ≃
        ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ C),
      (∀ j, ψ (Sum.inl j) = Sum.inl (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) j)) →
      ∀ σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ C → ℂ,
      Z (fun Υ ↦ (ProbabilityTheory.boxSignedPerm
          (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right
          (fun Υ' ↦ (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR +
            (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
              ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • aR +
                (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ'))
          p₀ z Υ : ℝ))
          (fun j ↦ σ (Sum.inl j)) =
        connectionAct (blockSymm (L ^ k * M) r aH)
          (Z (fun Υ ↦ (z Υ : ℝ)) (fun j ↦ σ (ψ (Sum.inl j)))) := by
  obtain ⟨t, ht⟩ := exists_apply_boxSignedPerm_eq_connectionAct_of_linkMap_blockSymm k hb hZsym
    hL hM hK' hr aH aR hG
  refine ⟨t, fun p₀ z ψ hψ σ ↦ (ht p₀ z _).trans ?_⟩
  have h : (fun c ↦ σ (Sum.inl (Sum.map (blockSymm 1 r aH • ·) (blockSymm 1 r aR • ·) c))) =
      fun j ↦ σ (ψ (Sum.inl j)) := funext fun j ↦ by rw [hψ]
  rw [h]

end BoxSymmetry

namespace IsWeakenedFluctuationFamily

variable {L k M K' : ℕ} [NeZero L] [NeZero M] [NeZero K'] {κb : Type*} [Fintype κb]
  {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} {r p₀ e ε θ : ℝ}
  {Z : ((Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ) →
    ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
    LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}

/-- **A weakened fluctuation family is continuous in the box coordinates** (QED3.tex 31a47c5
l.11589, "They are continuous in these arguments"; linear by `map_add`, `map_smul`). -/
theorem continuous_apply (hZ : IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ Z)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ)
    (l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3)) :
    Continuous fun z ↦ Z z σ' l :=
  continuous_apply_of_map_add_of_map_smul hZ.map_add hZ.map_smul σ' l

/-- **A weakened fluctuation family is odd in the box coordinates**: `Z(-z) = -Z(z)`
(QED3.tex 31a47c5 l.12481–12483, "use `ζ ↦ -ζ`"; `map_smul` at `-1`). -/
theorem apply_neg (hZ : IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ Z)
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) : Z (-z) σ' = -Z z σ' :=
  apply_neg_of_map_smul hZ.map_smul z σ'

/-- **Oddness at the reflected box point** for a weakened fluctuation family. -/
theorem apply_piCongrRight_iccNeg (hZ : IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ Z)
    {q : ℝ} (Φ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
      Set.Icc (-q) q)
    (σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) :
    Z (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg q) Φ c : ℝ))) σ' =
      -Z (fun c ↦ (Φ c : ℝ)) σ' :=
  apply_piCongrRight_iccNeg_of_map_smul hZ.map_smul Φ σ'

/-- **Oddness and reality at the reflected box point** for a weakened fluctuation family: at real
parameters, `Z(σ'; -z) = -conj Z(σ'; z)` (`map_smul`, `star_apply`). -/
theorem apply_piCongrRight_iccNeg_eq_neg_star
    (hZ : IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ Z) {q : ℝ}
    (Φ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → Set.Icc (-q) q)
    {σ' : (Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ} (hσ' : star σ' = σ') :
    Z (fun c ↦ ((Homeomorph.piCongrRight (fun _ ↦ ProbabilityTheory.iccNeg q) Φ c : ℝ))) σ' =
      -star (Z (fun c ↦ (Φ c : ℝ)) σ') :=
  apply_piCongrRight_iccNeg_eq_neg_star_of_map_smul hZ.map_smul hZ.star_apply Φ hσ'

/-- **The lattice covariance at the box map for a weakened fluctuation family** at a reflection
eigenbasis `bE` (the clause `linkMap_blockSymm` read at the box map; QED3.tex 31a47c5
l.12312–12317): `exists_apply_boxSignedPerm_hZ_of_linkMap_blockSymm`. -/
theorem exists_apply_boxSignedPerm_hZ
    (hZ : IsWeakenedFluctuationFamily L k M K' bE r p₀ e ε θ Z) (hb : IsReflectionEigenbasis bE)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') {s : SignedPerm (Fin 3)} (hs : s.right = 1)
    (aH aR : Fin 3 → ℤ) (hG : blockSymm M s aH = blockSymm (M * L) s aR) (C : Type*) :
    ∃ t : κb → ℤˣ, ∀ (q : ℝ) (z : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') → Set.Icc (-q) q)
      (ψ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ C ≃
        ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ C),
      (∀ j, ψ (Sum.inl j) = Sum.inl (Sum.map (blockSymm 1 s aH • ·) (blockSymm 1 s aR • ·) j)) →
      ∀ σ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ C → ℂ,
      Z (fun Υ ↦ (ProbabilityTheory.boxSignedPerm
          (sliceBasisSignedPerm (M * K') hL hs ((M : ℤ) • aR + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
            s • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right
          (fun Υ' ↦ (sliceBasisSignedPerm (M * K') hL hs ((M : ℤ) • aR +
            (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - s • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
              ((sliceBasisSignedPerm (M * K') hL hs ((M : ℤ) • aR +
                (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - s • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ'))
          q z Υ : ℝ))
          (fun j ↦ σ (Sum.inl j)) =
        connectionAct (blockSymm (L ^ k * M) s aH)
          (Z (fun Υ ↦ (z Υ : ℝ)) (fun j ↦ σ (ψ (Sum.inl j)))) :=
  exists_apply_boxSignedPerm_hZ_of_linkMap_blockSymm k hb hZ.linkMap_blockSymm hL hM hK' hs aH aR
    hG C

end IsWeakenedFluctuationFamily

end AbelianGauge
