/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ConfigurationComap
public import GibbsMeasure.Model.AbelianGauge.ChamberFunctional

/-!
# The chamber objects of the infinite lattice read on a torus

Let `p : ℤ^{n+1} →+ X` be the quotient map of a torus (or any additive map), and regard
`ℤ^{n+1}` itself as the lattice with the identity map. The chamber graph, the bond phases and the
chamber Dirac matrix are natural in the lattice:

* `chamberNeighbor_map`, `bondPhase_map`: the neighbours and bond phases over `X` of the image of
  a chamber site of `ℤ^{n+1}` are the images of those over `ℤ^{n+1}`, for the pulled-back link
  field `b ↦ u ⟨p b.site, b.dirs⟩`;
* `chamberDirac_map_apply`: the entry of the chamber Dirac matrix over `X` between the images of
  two chamber spinors of `ℤ^{n+1}` is the entry over `ℤ^{n+1}` of the pulled-back link field,
  when `p` separates the photon site of the column from that of the row and its neighbours.

On the configurations, `p` pulls a configuration of the torus back to one of `ℤ^{n+1}`
(`AbelianGauge.comapConfig`), with the pulled-back link field (`linkField_comapConfig`); reading
coefficient functions of `ℤ^{n+1}` on the pulled-back configuration is a ring homomorphism
(`comapCoeff`), and it carries the link polynomials of `ℤ^{n+1}` into those of the torus
(`comapCoeff_mem_linkPolynomials`).
-/

@[expose] public section

open CubicalCell

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The chamber graph is natural in the lattice.** -/
theorem chamberNeighbor_map (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    chamberNeighbor p (p x.1, x.2) i =
      (p (chamberNeighbor (AddMonoidHom.id _) x i).1,
        (chamberNeighbor (AddMonoidHom.id _) x i).2) := by
  simp [chamberNeighbor, chamberAct, map_add]

/-- **The bond phases are natural in the lattice**, for the pulled-back link field. -/
theorem bondPhase_map (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p u (p x.1, x.2) i =
      bondPhase (AddMonoidHom.id _) (fun b ↦ u ⟨p b.site, b.dirs⟩) x i := by
  unfold bondPhase
  split_ifs <;> simp [linkEquiv_apply, map_sub]

variable [DecidableEq X] {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The chamber Dirac matrix is natural in the lattice**: between the images of two chamber
spinors of `ℤ^{n+1}`, the entry over `X` is the entry over `ℤ^{n+1}` of the pulled-back link field,
when `p` separates the photon site of the column from that of the row and from those of the
neighbours of the row with the linear part of the column. -/
theorem chamberDirac_map_apply (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (a b : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)
    (hab : p a.1.1 = p b.1.1 → a.1.1 = b.1.1)
    (hnb : ∀ i, p (chamberNeighbor (AddMonoidHom.id _) a.1 i).1 = p b.1.1 →
      (chamberNeighbor (AddMonoidHom.id _) a.1 i).2 = b.1.2 →
        (chamberNeighbor (AddMonoidHom.id _) a.1 i).1 = b.1.1) :
    chamberDirac p γ w ρ M u ((p a.1.1, a.1.2), a.2) ((p b.1.1, b.1.2), b.2) =
      chamberDirac (AddMonoidHom.id _) γ w ρ M (fun c ↦ u ⟨p c.site, c.dirs⟩) a b := by
  rw [chamberDirac_apply, chamberDirac_apply]
  congr 1
  · refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩ rfl rfl
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (hab h.1.1) h.1.2) h.2
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [chamberNeighbor_map, bondPhase_map]
    refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩ rfl rfl
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hnb i h.1 h.2) h.2

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ}

/-- **The link field of the pulled-back configuration** is the pulled-back link field. -/
theorem linkField_comapConfig (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) :
    linkField (comapConfig p (e := fun μ ↦ (AddMonoidHom.id _) (Pi.single μ 1))
      (fun _ ↦ rfl) r 1 c) b = linkField c ⟨p b.site, b.dirs⟩ := by
  simp only [linkField, phase_comapConfig]
  rfl

variable (r) in
/-- **Reading coefficient functions of `ℤ^{n+1}` on the pulled-back configuration**, as a ring
homomorphism. -/
noncomputable def comapCoeff :
    (Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 → ℂ) →+*
      (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ) :=
  RingHom.pi fun c ↦ Pi.evalRingHom (fun _ ↦ ℂ)
    (comapConfig p (e := fun μ ↦ (AddMonoidHom.id _) (Pi.single μ 1)) (fun _ ↦ rfl) r 1 c)

theorem comapCoeff_apply
    (f : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 → ℂ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    comapCoeff p r f c =
      f (comapConfig p (e := fun μ ↦ (AddMonoidHom.id _) (Pi.single μ 1)) (fun _ ↦ rfl) r 1 c) :=
  rfl

/-- **Link polynomials of `ℤ^{n+1}` read on the pulled-back configuration are link polynomials of
the torus.** -/
theorem comapCoeff_mem_linkPolynomials
    {f : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 → ℂ}
    (hf : f ∈ linkPolynomials (AddMonoidHom.id _) r) :
    comapCoeff p r f ∈ linkPolynomials p r := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨z, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩
    · exact const_mem_linkPolynomials p r z
    · refine Algebra.subset_adjoin (Or.inr (Or.inl ⟨⟨p b.site, b.dirs⟩, funext fun c ↦ ?_⟩))
      simp only [comapCoeff_apply, linkField_comapConfig]
    · refine Algebra.subset_adjoin (Or.inr (Or.inr ⟨⟨p b.site, b.dirs⟩, funext fun c ↦ ?_⟩))
      simp only [comapCoeff_apply, linkField_comapConfig]
  | algebraMap q =>
    have h : comapCoeff p r (algebraMap ℚ _ q) = algebraMap ℚ _ q := by
      funext c
      simp [comapCoeff_apply]
    rw [h]
    exact Subalgebra.algebraMap_mem _ q
  | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | mul f g _ _ hf hg => rw [map_mul]; exact mul_mem hf hg

end AbelianGauge
