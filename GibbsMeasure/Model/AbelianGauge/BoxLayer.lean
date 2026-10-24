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

open CubicalCell ExteriorAlgebra AffineSignedPerm MeasureTheory SemidirectProduct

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

/-! ### Depth in the box -/

section Depth

variable (B) in
/-- **The box contains the cube of radius `d` about `x`.** -/
def IsInnerIn (d : ℕ) (x : Fin (n + 1) → ℤ) : Prop :=
  ∀ v : Fin (n + 1) → ℤ, (∀ μ, |v μ| ≤ d) → x + v ∈ B

theorem IsInnerIn.mem {d : ℕ} {x : Fin (n + 1) → ℤ} (hx : IsInnerIn B d x) : x ∈ B := by
  simpa using hx 0 fun μ ↦ by simp

theorem IsInnerIn.mono {d d' : ℕ} {x : Fin (n + 1) → ℤ} (hx : IsInnerIn B d x) (h : d' ≤ d) :
    IsInnerIn B d' x :=
  fun v hv ↦ hx v fun μ ↦ (hv μ).trans (by exact_mod_cast h)

theorem IsInnerIn.isDeepIn {d : ℕ} {x : Fin (n + 1) → ℤ} (hx : IsInnerIn B d x) (h : 2 ≤ d) :
    IsDeepIn B x :=
  fun v hv ↦ hx v fun μ ↦ (hv μ).trans (by exact_mod_cast h)

/-- **One chamber step costs one unit of depth.** -/
theorem IsInnerIn.chamberNeighbor {d : ℕ} {x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))}
    (hx : IsInnerIn B (d + 1) x.1) (j : Fin (n + 2)) :
    IsInnerIn B d (chamberNeighbor (AddMonoidHom.id _) x j).1 := by
  obtain ⟨e, he, h⟩ := exists_chamberNeighbor_fst_eq_add x j
  rw [h]
  intro v hv
  rw [add_assoc]
  refine hx (e + v) fun μ ↦ ?_
  have h1 := he μ
  have h2 := hv μ
  rw [Pi.add_apply, Nat.cast_add, Nat.cast_one]
  exact (abs_add_le _ _).trans (by linarith)

/-- **A box chamber site of a chamber site of `ℤ^{n+1}` over the box.** -/
def BoxSite.ofMem (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (hx : x.1 ∈ B) :
    BoxSite B :=
  (⟨x.1, hx⟩, x.2)

@[simp]
theorem BoxSite.incl_ofMem (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (hx : x.1 ∈ B) :
    (BoxSite.ofMem x hx).incl = x :=
  rfl

end Depth

/-! ### The upward thin-layer map in the box -/

section Thin

variable [Fintype s] [DecidableEq s] [LinearOrder (BoxSpinor B s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle)

/-- **One upward thin-layer map in the box, on every torus at once** (`R^+_𝕃` of
[LP1, eq:diag-thin-layer-identity], `𝕃` the thin layer `a` of the plane `h`): a box integrand over
the planes `W ∋ h, h + 1` whose fields in the plane `h` lie in the thin layers `≥ a`, at depth
`d + 3` in the box, has a box integrand of the same kind with the fields of the plane `h` in the
thin layers `≥ a + 1`, at depth `d + 1`, with the same functional on every torus. -/
theorem exists_boxEquiv_thinLayer_up
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : (Fin (n + 1) → ℤ) →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H v = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (hN' : ((2 * n + 2 : ℕ) : ZMod N) ≠ 0) (W : Set (ZMod N)) (h : ZMod N) (hW : h ∈ W)
    (hW' : h + ((2 * n + 2 : ℕ) : ZMod N) ∈ W)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, H b.site = h → b ∈ Λ)
    (d a : ℕ)
    {y : ExteriorAlgebra (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      (BoxSpinor B s ×ₗ Fin 2 → linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (BoxSpinor B s ×ₗ Fin 2) q)) ''
        {q | H (ofLex q).1.1.1.1 ∈ W ∧
          (H (ofLex q).1.1.1.1 = h → a ≤ (thinLayer μ (inr (ofLex q).1.1.2) : ℕ)) ∧
          IsInnerIn B (d + 3) (ofLex q).1.1.1.1})) :
    ∃ y' ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
            (BoxSpinor B s ×ₗ Fin 2) q)) ''
          {q | H (ofLex q).1.1.1.1 ∈ W ∧
            (H (ofLex q).1.1.1.1 = h → a + 1 ≤ (thinLayer μ (inr (ofLex q).1.1.2) : ℕ)) ∧
            IsInnerIn B (d + 1) (ofLex q).1.1.1.1}),
      BoxEquiv.{u} γ w ρ M τ₀
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y)
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y') := by
  classical
  have hH' : ∀ v, H ((AddMonoidHom.id (Fin (n + 1) → ℤ)) v) =
      (((2 * n + 2) * v μ : ℤ) : ZMod N) := hH
  have hmatch (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) :=
    siteLayer_matching_upwardType (p := AddMonoidHom.id _) hN hH' x
  have hnb (z : BoxSite B) (hz : IsInnerIn B (d + 3) z.1.1) :
      IsInnerIn B (d + 2) (chamberNeighbor (AddMonoidHom.id _) z.incl
        (upwardType (thinLayer μ (inr z.2)))).1 :=
    IsInnerIn.chamberNeighbor (x := z.incl) hz _
  refine (exists_boxEquiv_layer_linkSubring M τ₀ hγ hw hρ Λ
    (Finset.univ.filter fun z : BoxSite B ↦ H z.1.1 = h ∧
      (thinLayer μ (inr z.2) : ℕ) = a ∧ IsInnerIn B (d + 3) z.1.1)
    (Finset.univ.filter fun z : BoxSite B ↦ H z.1.1 ∈ W ∧
      (H z.1.1 = h → a + 1 ≤ (thinLayer μ (inr z.2) : ℕ)) ∧ IsInnerIn B (d + 1) z.1.1)
    (Finset.disjoint_left.2 fun z hzL hzT ↦ by
      have h1 := (Finset.mem_filter.1 hzL).2
      have h2 := (Finset.mem_filter.1 hzT).2.2.1 h1.1
      omega)
    (fun z ↦ upwardType (thinLayer μ (inr z.2)))
    (fun z ↦ if hz : (chamberNeighbor (AddMonoidHom.id _) z.incl
        (upwardType (thinLayer μ (inr z.2)))).1 ∈ B then BoxSite.ofMem _ hz else z)
    (fun z hz ↦ by
      rw [dite_eq_left ((hnb z (Finset.mem_filter.1 hz).2.2.2).mem)]
      rfl)
    (fun z _ hx ↦ (hmatch z.incl).1 (congrArg (siteLayer H μ) hx))
    (fun z _ ↦ (hmatch z.incl).2.1)
    (fun z _ i hi ↦ (hmatch z.incl).2.2 i (congrArg (siteLayer H μ) hi))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy)).imp
    fun y' hy' ↦ ⟨Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy'.1, hy'.2⟩
  · -- the matching site and its neighbours
    have hzL := (Finset.mem_filter.1 hz).2
    have hm := (hnb z hzL.2.2).mem
    rw [dite_eq_left hm]
    have hup := upward_matching_mem (AddMonoidHom.id _) hH' hN' hW hW' z.incl hzL.1
    rw [show (thinLayer μ (inr z.incl.2) : ℕ) = a from hzL.2.1] at hup
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hup.1.1, hup.1.2,
      (hnb z hzL.2.2).mono (by omega)⟩, fun i ↦ ?_⟩
    rcases hup.2 i with h1 | h1
    · exact .inl h1
    · have hd := IsInnerIn.chamberNeighbor (x := chamberNeighbor (AddMonoidHom.id _) z.incl
        (upwardType (thinLayer μ (inr z.2)))) (hnb z hzL.2.2) i
      exact .inr ⟨BoxSite.ofMem _ hd.mem, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1,
        h1.2, hd⟩, rfl⟩
  · have hzL := (Finset.mem_filter.1 hz).2
    rw [dite_eq_left (hnb z hzL.2.2).mem]
    refine hΛ _ ?_
    rw [BoxSite.incl_ofMem]
    exact (height_site_bondLink_upward (AddMonoidHom.id _) hH' z.incl).trans hzL.1
  · have hzL := (Finset.mem_filter.1 hz).2
    rw [dite_eq_left (hnb z hzL.2.2).mem]
    exact (hnb z hzL.2.2).isDeepIn (by omega)
  · change (ofLex q).1.1 ∈ Finset.univ.filter _ ∪ Finset.univ.filter _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hq' : H (ofLex q).1.1.1.1 = h
    · have := hq.2.1 hq'
      by_cases hqa : (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) = a
      · exact .inl ⟨Finset.mem_univ _, hq', hqa, hq.2.2⟩
      · exact .inr ⟨Finset.mem_univ _, hq.1, fun _ ↦ by omega, hq.2.2.mono (by omega)⟩
    · exact .inr ⟨Finset.mem_univ _, hq.1, fun h' ↦ absurd h' hq', hq.2.2.mono (by omega)⟩
  · exact (Finset.mem_filter.1 hq).2

/-- **One downward thin-layer map in the box, on every torus at once** (`R^-_𝕃`, `𝕃` the thin
layer `a` of the plane `h`): a box integrand over the planes `W ∋ h, h - 1` whose fields in the
plane `h` lie in the thin layers `≤ a`, at depth `d + 3`, has a box integrand of the same kind with
the fields of the plane `h` in the thin layers `< a`, at depth `d + 1`, with the same functional on
every torus, when `Λ` contains the spatial links of the plane `h` and the temporal links entering
it. -/
theorem exists_boxEquiv_thinLayer_down
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : (Fin (n + 1) → ℤ) →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H v = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (hN' : ((2 * n + 2 : ℕ) : ZMod N) ≠ 0) (W : Set (ZMod N)) (h : ZMod N) (hW : h ∈ W)
    (hW' : h - ((2 * n + 2 : ℕ) : ZMod N) ∈ W)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ x ν, H x = h → ν ≠ μ → linkEquiv (x, ν) ∈ Λ)
    (hΛ' : ∀ x, H x = h - ((2 * n + 2 : ℕ) : ZMod N) → linkEquiv (x, μ) ∈ Λ)
    (d a : ℕ)
    {y : ExteriorAlgebra (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      (BoxSpinor B s ×ₗ Fin 2 → linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (BoxSpinor B s ×ₗ Fin 2) q)) ''
        {q | H (ofLex q).1.1.1.1 ∈ W ∧
          (H (ofLex q).1.1.1.1 = h → (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) < a + 1) ∧
          IsInnerIn B (d + 3) (ofLex q).1.1.1.1})) :
    ∃ y' ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (BoxSpinor B s ×ₗ Fin 2) q)) ''
          {q | H (ofLex q).1.1.1.1 ∈ W ∧
            (H (ofLex q).1.1.1.1 = h → (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) < a) ∧
            IsInnerIn B (d + 1) (ofLex q).1.1.1.1}),
      BoxEquiv.{u} γ w ρ M τ₀
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y)
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y') := by
  classical
  have hH' : ∀ v, H ((AddMonoidHom.id (Fin (n + 1) → ℤ)) v) =
      (((2 * n + 2) * v μ : ℤ) : ZMod N) := hH
  have hmatch (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) :=
    siteLayer_matching_downwardType (p := AddMonoidHom.id _) hN hH' x
  have hnb (z : BoxSite B) (hz : IsInnerIn B (d + 3) z.1.1) :
      IsInnerIn B (d + 2) (chamberNeighbor (AddMonoidHom.id _) z.incl
        (downwardType (thinLayer μ (inr z.2)))).1 :=
    IsInnerIn.chamberNeighbor (x := z.incl) hz _
  refine (exists_boxEquiv_layer_linkSubring M τ₀ hγ hw hρ Λ
    (Finset.univ.filter fun z : BoxSite B ↦ H z.1.1 = h ∧
      (thinLayer μ (inr z.2) : ℕ) = a ∧ IsInnerIn B (d + 3) z.1.1)
    (Finset.univ.filter fun z : BoxSite B ↦ H z.1.1 ∈ W ∧
      (H z.1.1 = h → (thinLayer μ (inr z.2) : ℕ) < a) ∧ IsInnerIn B (d + 1) z.1.1)
    (Finset.disjoint_left.2 fun z hzL hzT ↦ by
      have h1 := (Finset.mem_filter.1 hzL).2
      have h2 := (Finset.mem_filter.1 hzT).2.2.1 h1.1
      omega)
    (fun z ↦ downwardType (thinLayer μ (inr z.2)))
    (fun z ↦ if hz : (chamberNeighbor (AddMonoidHom.id _) z.incl
        (downwardType (thinLayer μ (inr z.2)))).1 ∈ B then BoxSite.ofMem _ hz else z)
    (fun z hz ↦ by
      rw [dite_eq_left ((hnb z (Finset.mem_filter.1 hz).2.2.2).mem)]
      rfl)
    (fun z _ hx ↦ (hmatch z.incl).1 (congrArg (siteLayer H μ) hx))
    (fun z _ ↦ (hmatch z.incl).2.1)
    (fun z _ i hi ↦ (hmatch z.incl).2.2 i (congrArg (siteLayer H μ) hi))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy)).imp
    fun y' hy' ↦ ⟨Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy'.1, hy'.2⟩
  · -- the matching site and its neighbours
    have hzL := (Finset.mem_filter.1 hz).2
    have hm := (hnb z hzL.2.2).mem
    rw [dite_eq_left hm]
    have hdn := downward_matching_mem (AddMonoidHom.id _) hH' hN' hW hW' z.incl hzL.1
    rw [show (thinLayer μ (inr z.incl.2) : ℕ) = a from hzL.2.1] at hdn
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hdn.1.1, fun h' ↦ hdn.1.2 h',
      (hnb z hzL.2.2).mono (by omega)⟩, fun i ↦ ?_⟩
    rcases hdn.2 i with h1 | h1
    · exact .inl h1
    · have hd := IsInnerIn.chamberNeighbor (x := chamberNeighbor (AddMonoidHom.id _) z.incl
        (downwardType (thinLayer μ (inr z.2)))) (hnb z hzL.2.2) i
      exact .inr ⟨BoxSite.ofMem _ hd.mem, Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.1,
        fun h' ↦ h1.2 h', hd⟩, rfl⟩
  · have hzL := (Finset.mem_filter.1 hz).2
    rw [dite_eq_left (hnb z hzL.2.2).mem, BoxSite.incl_ofMem, bondLink_eq_linkEquiv_site]
    rcases bondLink_downward_mem (AddMonoidHom.id _) hH' z.incl with ⟨hb, hdir⟩ | ⟨hb, hdir⟩
    · exact hΛ _ _ (hb.trans hzL.1) hdir
    · have hdir' : (chamberNeighbor (AddMonoidHom.id _) z.incl
          (downwardType (thinLayer μ (inr z.2)))).2.right 0 = μ := hdir
      rw [hdir']
      exact hΛ' _ (hb.trans (by rw [show H z.incl.1 = h from hzL.1]))
  · have hzL := (Finset.mem_filter.1 hz).2
    rw [dite_eq_left (hnb z hzL.2.2).mem]
    exact (hnb z hzL.2.2).isDeepIn (by omega)
  · change (ofLex q).1.1 ∈ Finset.univ.filter _ ∪ Finset.univ.filter _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hq' : H (ofLex q).1.1.1.1 = h
    · have := hq.2.1 hq'
      by_cases hqa : (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) = a
      · exact .inl ⟨Finset.mem_univ _, hq', hqa, hq.2.2⟩
      · exact .inr ⟨Finset.mem_univ _, hq.1, fun _ ↦ by omega, hq.2.2.mono (by omega)⟩
    · exact .inr ⟨Finset.mem_univ _, hq.1, fun h' ↦ absurd h' hq', hq.2.2.mono (by omega)⟩
  · exact (Finset.mem_filter.1 hq).2

/-- **One downward thin-layer map in the box keeping the plane below at its last thin
layer**, on every torus at once: for `a ≥ 1`, a box integrand whose fields lie in the thin layers
`≤ a` of the plane `h` and in the last thin layer of the plane `h - 1`, at depth `d + 3`, has a box
integrand of the same kind with the fields of the plane `h` in the thin layers `< a`, at depth
`d + 1`, with the same functional on every torus. -/
theorem exists_boxEquiv_thinLayer_down_of_below
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : (Fin (n + 1) → ℤ) →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H v = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (hN' : ((2 * n + 2 : ℕ) : ZMod N) ≠ 0) (h : ZMod N)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ x ν, H x = h → ν ≠ μ → linkEquiv (x, ν) ∈ Λ)
    (hΛ' : ∀ x, H x = h - ((2 * n + 2 : ℕ) : ZMod N) → linkEquiv (x, μ) ∈ Λ)
    (d a : ℕ) (ha : 1 ≤ a)
    {y : ExteriorAlgebra (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      (BoxSpinor B s ×ₗ Fin 2 → linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)}
    (hy : y ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
      ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (BoxSpinor B s ×ₗ Fin 2) q)) ''
        {q | ((H (ofLex q).1.1.1.1 = h ∧ (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) < a + 1) ∨
          (H (ofLex q).1.1.1.1 = h - ((2 * n + 2 : ℕ) : ZMod N) ∧
            (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1)) ∧
          IsInnerIn B (d + 3) (ofLex q).1.1.1.1})) :
    ∃ y' ∈ Algebra.adjoin (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        ((fun q ↦ ι (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
        (Pi.basisFun (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ)
          (BoxSpinor B s ×ₗ Fin 2) q)) ''
          {q | ((H (ofLex q).1.1.1.1 = h ∧ (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) < a) ∨
            (H (ofLex q).1.1.1.1 = h - ((2 * n + 2 : ℕ) : ZMod N) ∧
              (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1)) ∧
            IsInnerIn B (d + 1) (ofLex q).1.1.1.1}),
      BoxEquiv.{u} γ w ρ M τ₀
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y)
        (mapRingHom (linkSubring (AddMonoidHom.id _) r (BoxCoeff n r) Λ).subtype y') := by
  classical
  have hH' : ∀ v, H ((AddMonoidHom.id (Fin (n + 1) → ℤ)) v) =
      (((2 * n + 2) * v μ : ℤ) : ZMod N) := hH
  have hmatch (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) :=
    siteLayer_matching_downwardType (p := AddMonoidHom.id _) hN hH' x
  have hnb (z : BoxSite B) (hz : IsInnerIn B (d + 3) z.1.1) :
      IsInnerIn B (d + 2) (chamberNeighbor (AddMonoidHom.id _) z.incl
        (downwardType (thinLayer μ (inr z.2)))).1 :=
    IsInnerIn.chamberNeighbor (x := z.incl) hz _
  refine (exists_boxEquiv_layer_linkSubring M τ₀ hγ hw hρ Λ
    (Finset.univ.filter fun z : BoxSite B ↦ H z.1.1 = h ∧
      (thinLayer μ (inr z.2) : ℕ) = a ∧ IsInnerIn B (d + 3) z.1.1)
    (Finset.univ.filter fun z : BoxSite B ↦ ((H z.1.1 = h ∧ (thinLayer μ (inr z.2) : ℕ) < a) ∨
      (H z.1.1 = h - ((2 * n + 2 : ℕ) : ZMod N) ∧ (thinLayer μ (inr z.2) : ℕ) = 2 * n + 1)) ∧
      IsInnerIn B (d + 1) z.1.1)
    (Finset.disjoint_left.2 fun z hzL hzT ↦ by
      have h1 := (Finset.mem_filter.1 hzL).2
      rcases (Finset.mem_filter.1 hzT).2.1 with h2 | h2
      · omega
      · exact hN' (by linear_combination h1.1.symm.trans h2.1))
    (fun z ↦ downwardType (thinLayer μ (inr z.2)))
    (fun z ↦ if hz : (chamberNeighbor (AddMonoidHom.id _) z.incl
        (downwardType (thinLayer μ (inr z.2)))).1 ∈ B then BoxSite.ofMem _ hz else z)
    (fun z hz ↦ by
      rw [dite_eq_left ((hnb z (Finset.mem_filter.1 hz).2.2.2).mem)]
      rfl)
    (fun z _ hx ↦ (hmatch z.incl).1 (congrArg (siteLayer H μ) hx))
    (fun z _ ↦ (hmatch z.incl).2.1)
    (fun z _ i hi ↦ (hmatch z.incl).2.2 i (congrArg (siteLayer H μ) hi))
    (fun z hz ↦ ?_) (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    (Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy)).imp
    fun y' hy' ↦ ⟨Algebra.adjoin_mono (Set.image_mono fun q hq ↦ ?_) hy'.1, hy'.2⟩
  · -- the matching site and its neighbours
    have hzL := (Finset.mem_filter.1 hz).2
    have hm := (hnb z hzL.2.2).mem
    rw [dite_eq_left hm]
    have hza : (thinLayer μ (inr z.incl.2) : ℕ) = a := hzL.2.1
    have hdn := downward_matching_below (AddMonoidHom.id _) hH' z.incl hzL.1 (hza ▸ ha)
    rw [hza] at hdn
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hdn.1.imp (fun h' ↦ ⟨h'.1, Nat.lt_of_succ_le h'.2⟩) id, (hnb z hzL.2.2).mono (by omega)⟩,
      fun i ↦ ?_⟩
    rcases hdn.2 i with h1 | h1
    · exact .inl h1
    · have hd := IsInnerIn.chamberNeighbor (x := chamberNeighbor (AddMonoidHom.id _) z.incl
        (downwardType (thinLayer μ (inr z.2)))) (hnb z hzL.2.2) i
      exact .inr ⟨BoxSite.ofMem _ hd.mem, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        h1.imp (fun h' ↦ ⟨h'.1, Nat.lt_of_succ_le h'.2⟩) id, hd⟩, rfl⟩
  · have hzL := (Finset.mem_filter.1 hz).2
    rw [dite_eq_left (hnb z hzL.2.2).mem, BoxSite.incl_ofMem, bondLink_eq_linkEquiv_site]
    rcases bondLink_downward_mem (AddMonoidHom.id _) hH' z.incl with ⟨hb, hdir⟩ | ⟨hb, hdir⟩
    · exact hΛ _ _ (hb.trans hzL.1) hdir
    · have hdir' : (chamberNeighbor (AddMonoidHom.id _) z.incl
          (downwardType (thinLayer μ (inr z.2)))).2.right 0 = μ := hdir
      rw [hdir']
      exact hΛ' _ (hb.trans (by rw [show H z.incl.1 = h from hzL.1]))
  · have hzL := (Finset.mem_filter.1 hz).2
    rw [dite_eq_left (hnb z hzL.2.2).mem]
    exact (hnb z hzL.2.2).isDeepIn (by omega)
  · change (ofLex q).1.1 ∈ Finset.univ.filter _ ∪ Finset.univ.filter _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hq.1 with hq' | hq'
    · by_cases hqa : (thinLayer μ (inr (ofLex q).1.1.2) : ℕ) = a
      · exact .inl ⟨Finset.mem_univ _, hq'.1, hqa, hq.2⟩
      · exact .inr ⟨Finset.mem_univ _, .inl ⟨hq'.1, by omega⟩, hq.2.mono (by omega)⟩
    · exact .inr ⟨Finset.mem_univ _, .inr hq', hq.2.mono (by omega)⟩
  · exact (Finset.mem_filter.1 hq).2

end Thin

end AbelianGauge
