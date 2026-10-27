/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxPlane

/-!
# One outer-plane elimination in a box, on every torus

The elimination of the lowest and of the highest plane of a slab of a box `B` of `ℤ^{n+1}`
([LP1, §8.3]), chosen once on `ℤ^{n+1}` and valid on every torus injective on the box:

* `planeShift_ne_zero`, `planeShiftDown_ne_zero`, `isInnerIn_of_codiff_coboundary_ne_zero`: the
  plane shifts of a box exponent and their `d* d` live one step inside its support;
* `exists_boxReducesTo_lowestPlane`, `exists_boxReducesTo_highestPlane`: the thick-layer maps
  (`exists_boxEquiv_planeUp`, `exists_boxEquiv_planeDown`), the selected expansion
  (`exists_boxSelected`), the plane shift of each selected exponent, which cancels it on the
  eliminated plane, and the contour shift on every torus (`norm_tilted_sub_sum_outer_le` with the
  plaquettes `exists_plaquette_boxLinks`) reduce a box integrand of a slab to one of the slab
  without its lowest (highest) plane, up to the outer errors of the box outer polynomials
  (`boxOuter`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3 (eq:diag-lowest-plane-charge, eq:diag-outer-cancellation, eq:diag-outer-error).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-! ### Plane shifts of box exponents -/

section Shifts

variable (μ : Fin (n + 1))

omit [Fintype s] [DecidableEq s] in
/-- **The plane shift of a box exponent lies on the spatial links of the next plane**, one step
less deep. -/
theorem planeShift_ne_zero {k : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ} {E : ℕ}
    (hk : ∀ b, k b ≠ 0 → IsInnerIn B (E + 1) b.site) (lo : ℤ)
    (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)
    (hb : planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
      (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo k b ≠ 0) :
    IsInnerIn B E b.site ∧ b.site μ = lo + 1 ∧ (linkEquiv.symm b).2 ≠ μ := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [planeShift_apply] at hb
  split_ifs at hb with h
  · have hin := (hk _ hb).add (k := 1) (v := Pi.single μ 1) (abs_single_le μ)
    simp only [linkEquiv_apply, AddMonoidHom.id_apply, sub_add_cancel] at hin
    refine ⟨hin, ?_, ?_⟩
    · simpa using h.1
    · rw [Equiv.symm_apply_apply]
      exact h.2
  · exact absurd rfl hb

omit [Fintype s] [DecidableEq s] in
/-- **`d* d` of a box cochain lives one step around its support.** -/
theorem isInnerIn_of_codiff_coboundary_ne_zero
    {κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ} {E : ℕ}
    (hκ : ∀ b, κ b ≠ 0 → IsInnerIn B (E + 1) b.site)
    (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)
    (hb : codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
      (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1 κ) b ≠ 0) :
    IsInnerIn B E b.site := by
  obtain ⟨⟨x, μ'⟩, rfl⟩ := linkEquiv.surjective b
  by_contra hx
  apply hb
  have h0 : ∀ z ν, (∀ μ, |z μ - x μ| ≤ 1) → κ (linkEquiv (z, ν)) = 0 := fun z ν hz ↦ by
    by_contra h
    refine hx ?_
    have := (hκ _ h).add (k := 1) (v := x - z) fun μ ↦ by
      rw [Pi.sub_apply, abs_sub_comm]
      exact hz μ
    simpa using this
  have t0 : ∀ ν, κ (linkEquiv (x, ν)) = 0 := fun ν ↦ h0 _ _ fun μ ↦ by simp
  have t1 : ∀ ν ν', κ (linkEquiv (x + (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1), ν')) =
      0 := fun ν ν' ↦ h0 _ _ fun μ ↦ by simpa using abs_single_le ν μ
  have t2 : ∀ ν ν', κ (linkEquiv (x - (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1), ν')) =
      0 := fun ν ν' ↦ h0 _ _ fun μ ↦ by simpa using abs_single_le ν μ
  have t3 : ∀ ν ν', κ (linkEquiv (x + (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1) -
      (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν' 1), ν')) = 0 := fun ν ν' ↦
    h0 _ _ fun μ ↦ by simpa [add_sub_assoc] using abs_single_sub_single_le ν ν' μ
  rw [codiff_coboundary_one_apply]
  simp only [t0, t1, t2, t3, mul_zero, sub_self, Finset.sum_const_zero]

omit [Fintype s] [DecidableEq s] in
/-- The link under the bond of type `n + 1` of a chamber site, when transverse to `μ`, lies in
the plane of the site. -/
theorem bondLink_site_apply_of_ne (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (h : (linkEquiv.symm (bondLink (AddMonoidHom.id _) x)).2 ≠ μ) :
    (bondLink (AddMonoidHom.id _) x).site μ = x.1 μ := by
  rw [bondLink_eq_linkEquiv_site, Equiv.symm_apply_apply] at h
  unfold bondLink
  split_ifs
  · rfl
  · simp [Ne.symm h]

omit [Fintype s] [DecidableEq s] in
/-- **The downward plane shift of a box exponent lies on the spatial links of the preceding
plane**, one step less deep. -/
theorem planeShiftDown_ne_zero {k : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ} {E : ℕ}
    (hk : ∀ b, k b ≠ 0 → IsInnerIn B (E + 1) b.site) (hi : ℤ)
    (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)
    (hb : planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
      (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ hi k b ≠ 0) :
    IsInnerIn B E b.site ∧ b.site μ = hi - 1 ∧ (linkEquiv.symm b).2 ≠ μ := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  rw [planeShiftDown_apply] at hb
  split_ifs at hb with h
  · have hin := (hk _ hb).add (k := 1) (v := -Pi.single μ 1) fun μ' ↦ by
      rw [Pi.neg_apply, abs_neg]
      exact abs_single_le μ μ'
    simp only [linkEquiv_apply, AddMonoidHom.id_apply, add_neg_cancel_right] at hin
    refine ⟨hin, ?_, ?_⟩
    · simpa using h.1
    · rw [Equiv.symm_apply_apply]
      exact h.2
  · exact absurd rfl hb

end Shifts

/-! ### The outer error of finitely many box outer polynomials -/

section OuterError

omit [Fintype s] [DecidableEq s] in
/-- **The outer error of the torus readings of finitely many box outer polynomials.** -/
theorem outerError_ofFn_pushOuter {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X)
    (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ)
    (Bd : (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) → ℝ) {m : ℕ}
    (f : Fin m → ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)) :
    outerError p r cV t Bd ((List.ofFn f).map (pushOuter r p)) =
      ∑ a, (Real.exp (t * AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift (fun β ↦
          RandomField.pairing β
        (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (boxPush B p (f a).2)))) cV -
          cV)) - 1) * Bd (boxIntegrand p (f a).1) := by
  rw [outerError, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

end OuterError

/-! ### The elimination of the lowest plane of a slab -/

section Lowest

variable [LinearOrder (BoxSpinor B s)]

/-- **The elimination of the lowest plane of a slab in the box** ([LP1, §8.3]), chosen once on
`ℤ^{n+1}` and valid on every torus injective on the box: a box integrand of the slab
`lo, …, lo + ℓ + 2`, with coefficient links at depth `D + 3` and fields at depth `D + 4n + 7`,
reduces, up to the outer errors of finitely many box outer polynomials, to a box integrand of the
slab `lo + 1, …, lo + ℓ + 2` at depth `D`. -/
theorem exists_boxReducesTo_lowestPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) (μ : Fin (n + 1)) (lo : ℤ) (ℓ D : ℕ)
    {y : ExteriorAlgebra (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3)))
      (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3)))}
    (hy : y ∈ boxFields B s (boxSlabLinks B μ lo (ℓ + 2) (D + 3))
      (boxSlabFields B s μ lo (ℓ + 2) (D + 4 * n + 7))) :
    ∃ y' : ExteriorAlgebra (BoxLinks n r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D))
        (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)),
      y' ∈ boxFields B s (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)
        (boxSlabFields B s μ (lo + 1) (ℓ + 1) D) ∧
      ∃ L, BoxReducesTo γ w ρ M τ₀
        (mapRingHom (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3))).subtype y)
        (mapRingHom (BoxLinks n r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)).subtype y') L := by
  classical
  have hH0 : (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) μ) = 1 := by simp
  have hHs : ∀ ν, ν ≠ μ → (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) ν) = 0 := fun ν hν ↦ by
    simp [Ne.symm hν]
  -- 1. the upward maps of the thick layer of the plane `lo`
  have hΛ₁ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site μ = lo →
      IsInnerIn B (D + 3) b.site → b ∈ boxSlabLinks B μ lo (ℓ + 2) (D + 3) :=
    fun b hb hb' ↦ ⟨hb.ge, by omega, fun h ↦ absurd (h.symm.trans hb) (by omega), hb'⟩
  have hy₀ : y ∈ boxFields B s (boxSlabLinks B μ lo (ℓ + 2) (D + 3))
      (boxSlabFields B s μ lo (ℓ + 1 + 1) (D + 2 + 4 * n + 5)) :=
    boxFields_mono (fun q hq ↦ by exact ⟨hq.1, by have := hq.2.1; push_cast at this ⊢; omega,
      hq.2.2.mono (by omega)⟩) hy
  refine (exists_boxEquiv_planeUp (M := M) (τ₀ := τ₀) hγ hw hρ μ lo (ℓ + 1) _ (D + 3) hΛ₁
    (D + 2) le_rfl hy₀).elim fun y₁ hy₁ ↦ ?_
  -- 2. the selected expansion
  refine (exists_boxSelected γ w ρ M (fun b hb ↦ hb.2.2.2.mono (by omega)) hy₁.1).elim
    fun m h ↦ h.elim fun k h ↦ h.elim fun Ψ h ↦ ?_
  have hk := h.1
  have hΨ := h.2.1
  have hdiv := h.2.2.1
  have hsel := h.2.2.2
  -- 3. the plane shifts
  have hk1 (a : Fin m) : ∀ b, k a b ≠ 0 → IsInnerIn B (D + 2 + 1) b.site := fun b hb ↦ by
    by_contra h'
    exact hb (hk a b fun hm ↦ h' hm.2.2.2)
  have hκs (a : Fin m) := planeShift_ne_zero μ (hk1 a) lo
  have hdd (a : Fin m) := isInnerIn_of_codiff_coboundary_ne_zero (E := D + 1)
    (κ := planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
      (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)) fun b hb ↦ (hκs a b hb).1
  have hcancel (a : Fin m) (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) (hx : x μ = lo) :
      k a (linkEquiv (x, ν)) + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) 1 (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single ν 1)) 1 (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)))
              (linkEquiv (x, ν)) = 0 := by
    refine add_codiff_coboundary_planeShift_eq_zero
      (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
      (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs two_ne_zero (fun x' hx' ↦ ?_)
      (fun x' hx' ↦ hdiv a x' fun q hq hqx ↦ ?_) (by simpa using hx) ν
    · refine hk a _ fun hm ↦ ?_
      have h1 := hm.1
      have h2 : x' μ = lo - 1 := by simpa using hx'
      change lo ≤ x' μ at h1
      omega
    · have h1 := hq.1
      have h2 : x' μ = lo := by simpa using hx'
      rw [hqx] at h1
      omega
  have hfar (a : Fin m) (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) (h0 : x μ ≠ lo)
      (h1 : x μ ≠ lo + 1) (h2 : x μ ≠ lo + 2) :
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
            (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))) (linkEquiv (x, ν)) = 0 :=
    codiff_coboundary_planeShift_eq_zero (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) (μ₀ := μ)
      (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs (by simpa using h0) (by simpa using h1)
      (by simpa using h2) ν
  have htop (a : Fin m) (x : Fin (n + 1) → ℤ) (hx : x μ = lo + 2) :
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
            (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))) (linkEquiv (x, μ)) = 0 :=
    codiff_coboundary_planeShift_top_eq_zero (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) (μ₀ := μ)
      (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs two_ne_zero (by simpa using hx)
  -- the supports of the outer data
  have hkκ (a : Fin m) : k a + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single ν 1)) 1 (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) 1 (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))) ∈
            supportedIn (boxSlabLinks B μ (lo + 1) (ℓ + 1) D) := by
    intro b hb
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    rw [Pi.add_apply]
    by_cases hx : x μ = lo
    · exact hcancel a x ν hx
    have hk0 : k a (linkEquiv (x, ν)) = 0 := hk a _ fun hm ↦ hb ⟨by
      have := hm.1; change lo ≤ x μ at this; change lo + 1 ≤ x μ; omega, by
      have := hm.2.1; change x μ ≤ lo + ((ℓ + 2 : ℕ) : ℤ) at this
      change x μ ≤ lo + 1 + ((ℓ + 1 : ℕ) : ℤ); push_cast at this ⊢; omega, fun h ↦ hm.2.2.1 (by
        change x μ = lo + 1 + ((ℓ + 1 : ℕ) : ℤ) at h; change x μ = lo + ((ℓ + 2 : ℕ) : ℤ)
        push_cast at h ⊢; omega), hm.2.2.2.mono (by omega)⟩
    rw [hk0, zero_add]
    by_contra hd
    have hin := hdd a _ hd
    have h12 : x μ = lo + 1 ∨ x μ = lo + 2 := by
      by_contra h'
      push Not at h'
      exact hd (hfar a x ν hx h'.1 h'.2)
    refine hb ⟨?_, ?_, fun h hν ↦ ?_, hin.mono (by omega)⟩
    · change lo + 1 ≤ x μ
      omega
    · change x μ ≤ lo + 1 + ((ℓ + 1 : ℕ) : ℤ)
      push_cast
      omega
    · change x μ = lo + 1 + ((ℓ + 1 : ℕ) : ℤ) at h
      have hν' : ν = μ := by
        change (linkEquiv.symm (linkEquiv (x, ν))).2 = μ at hν
        rwa [Equiv.symm_apply_apply] at hν
      subst hν'
      exact hd (htop a x (by push_cast at h; rcases h12 with h12 | h12 <;> omega))
  have hκΛ (a : Fin m) : ∀ b ∉ boxSlabLinks B μ (lo + 1) (ℓ + 1) D, intShift r
      (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)) b = 0 := fun b hb ↦ by
    by_contra h
    have hne : planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a) b ≠ 0 := fun h0 ↦ h (by
      unfold intShift
      rw [h0]
      simp)
    obtain ⟨hin, hh, hdir⟩ := hκs a b hne
    exact hb ⟨by omega, by push_cast; omega, fun h' ↦ absurd (h'.symm.trans hh) (by omega),
      hin.mono (by omega)⟩
  have hκ2 (a : Fin m) : ∀ b, planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a) b ≠ 0 →
        IsInnerIn B 2 b.site := fun b hb ↦ (hκs a b hb).1.mono (by omega)
  -- 4. the outer polynomials
  refine ⟨∑ a, boxOuter γ w ρ τ₀ r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D) (k a)
      (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)) (hkκ a) (hκΛ a) (Ψ a),
    Subalgebra.sum_mem _ fun a _ ↦ boxFields_mono (fun q hq ↦ ?_)
      (boxOuter_mem γ w ρ τ₀ _ _ (hkκ a) (hκΛ a) (hΨ a)),
    List.ofFn fun a ↦ (mapRingHom (BoxLinks n r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)).subtype
      (boxOuter γ w ρ τ₀ r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D) (k a)
        (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
          (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)) (hkκ a) (hκΛ a) (Ψ a)),
      planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)), ?_⟩
  · rcases hq with hq | hq
    · exact ⟨hq.1, hq.2.1, hq.2.2.mono (by omega)⟩
    · have hne : planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
          (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)
            (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1) ≠ 0 := fun h0 ↦ hq (by
        unfold intShift
        rw [h0]
        simp)
      obtain ⟨hin, hh, hdir⟩ := hκs a _ hne
      have hsite := bondLink_site_apply_of_ne μ (BoxSpinor.incl (ofLex q).1).1 hdir
      have hx : (ofLex q).1.1.1.1 μ = lo + 1 := hsite.symm.trans hh
      have hin' : IsInnerIn B (D + 1) (ofLex q).1.1.1.1 := by
        have e : (ofLex q).1.1.1.1 = (bondLink (AddMonoidHom.id _)
            (BoxSpinor.incl (ofLex q).1).1).site + ((ofLex q).1.1.1.1 -
              (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1).site) := by abel
        rw [e]
        exact IsInnerIn.add (d := D + 1) (k := 1) hin fun ν ↦ by
          rw [Pi.sub_apply, abs_sub_comm]
          exact abs_bondLink_site_sub_le (BoxSpinor.incl (ofLex q).1).1 ν
      exact ⟨by omega, by push_cast; omega, hin'.mono (by omega)⟩
  -- 5. on every torus
  intro X _ _ _ _ p τ hp hτ hr cV t ht Bd hB
  have hread (a : Fin m) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      boxIntegrand p (mapRingHom (BoxLinks n r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)).subtype
        (boxOuter γ w ρ τ₀ r (boxSlabLinks B μ (lo + 1) (ℓ + 1) D) (k a)
          (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
            (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)) (hkκ a) (hκΛ a) (Ψ a))) c =
        outerPolynomial p γ w ρ τ (boxPush B p (k a))
          (map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a))
          (intShift r (boxPush B p (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)))) c :=
    boxIntegrand_boxOuter γ w ρ hr.ne' hp hτ (k a) _ (hkκ a) (hκΛ a) (hκ2 a) (Ψ a) c
  have hΦm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c) :=
    (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
      cV)).continuous.measurable.comp measurable_fieldStrength
  have hΦb : ∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ‖NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c)‖ ≤ C :=
    ⟨_, fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _⟩
  have h1 := hy₁.2 X p τ hp hτ hr _ hΦm hΦb
  have h2 := hsel X p τ hp hr (fun F ↦ NormedSpace.exp ((t : ℂ) •
    AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) F) hΦm hΦb
  -- the electric plaquettes of the shifted links
  have hS : ∀ b ∈ ((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image linkEquiv).filter
      (fun b ↦ b.site μ = lo + 1 ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site),
      (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site :=
    fun b hb ↦ ⟨(Finset.mem_filter.1 hb).2.2.1, (Finset.mem_filter.1 hb).2.2.2⟩
  have hS' : ∀ b ∈ ((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image linkEquiv).filter
      (fun b ↦ b.site μ = lo + 1 ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site),
      ∀ b' ∈ ((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image linkEquiv).filter
        (fun b ↦ b.site μ = lo + 1 ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site),
        b'.site ≠ b.site + Pi.single μ 1 := fun b hb b' hb' h ↦ by
    have h1 := (Finset.mem_filter.1 hb).2.1
    have h2 := (Finset.mem_filter.1 hb').2.1
    have h3 := congrFun h μ
    simp only [Pi.add_apply, Pi.single_eq_same] at h3
    omega
  refine (exists_plaquette_boxLinks (p := p) hp hn μ _ hS hS').elim fun σS h' ↦
    h'.elim fun sS hσS ↦ ?_
  have hu (a : Fin m) : ∀ b ∉ (((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image
      linkEquiv).filter (fun b ↦ b.site μ = lo + 1 ∧ (linkEquiv.symm b).2 ≠ μ ∧
        IsInnerIn B 1 b.site)).image (fun b ↦ (⟨p b.site, b.dirs⟩ : CubicalCell X (Fin (n + 1)) 1)),
      intShift r (boxPush B p (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))) b = 0 := by
    intro b hb
    by_contra h
    have hne : boxPush B p (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)) b ≠ 0 := fun h0 ↦ h (by
      unfold intShift
      rw [h0]
      simp)
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hxB, hxb⟩ := Finset.mem_filter.1 hx
    obtain ⟨hin, hh, hdir⟩ := hκs a _ hxne
    refine hb (Finset.mem_image.2 ⟨⟨x, b.dirs⟩, Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨linkEquiv.symm ⟨x, b.dirs⟩, Finset.mem_product.2 ⟨hxB, Finset.mem_univ _⟩,
        linkEquiv.apply_symm_apply _⟩, hh, hdir, hin.mono (by omega)⟩, ?_⟩)
    exact CubicalCell.ext hxb rfl
  have key := norm_tilted_sub_sum_outer_le p γ w ρ M τ hr (fun a ↦ boxPush B p (k a))
    (fun a ↦ map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a)) (fun _ ↦ σS)
    (fun _ ↦ sS) (fun _ ↦ hσS.1) (fun _ ↦ hσS.2)
    (fun a ↦ intShift r (boxPush B p (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)))) hu cV ht
    (fun a ↦ Bd (boxIntegrand p (mapRingHom (BoxLinks n r
      (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)).subtype (boxOuter γ w ρ τ₀ r
        (boxSlabLinks B μ (lo + 1) (ℓ + 1) D) (k a) (planeShift (fun ν ↦ (AddMonoidHom.id
          (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))
            (hkκ a) (hκΛ a) (Ψ a))))) fun a β hβ ↦ by
      have := hB _ (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨a, rfl⟩, rfl⟩) β hβ
      simpa only [pushOuter, hread a] using this
  have hR : boxIntegrand p (mapRingHom (BoxLinks n r
      (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)).subtype (∑ a, boxOuter γ w ρ τ₀ r
        (boxSlabLinks B μ (lo + 1) (ℓ + 1) D) (k a) (planeShift (fun ν ↦ (AddMonoidHom.id
          (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))
            (hkκ a) (hκΛ a) (Ψ a))) = fun c ↦ ∑ a, outerPolynomial p γ w ρ τ (boxPush B p (k a))
          (map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a))
          (intShift r (boxPush B p (planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a)))) c := by
    funext c
    rw [map_sum]
    simp only [boxIntegrand, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hread a c
  have e1 : tiltedValue p γ w ρ M τ r cV t (boxIntegrand p
      (mapRingHom (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3))).subtype y)) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) (fieldStrength _ r 1 c) •
          ∑ a, linkChar p r (boxPush B p (k a)) c •
            map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a)) /
      chamberFunctional p γ w ρ M τ r (fun c ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) (fieldStrength _ r 1 c) • 1) :=
    congrArg (· / _) (h1.trans h2)
  have e2 := (congrArg (tiltedValue p γ w ρ M τ r cV t) hR).trans
    (tiltedValue_sum_outerPolynomial p γ w ρ M τ r hr cV t _ _ _)
  have e3 := outerError_ofFn_pushOuter p cV t Bd fun a ↦ (mapRingHom (BoxLinks n r
    (boxSlabLinks B μ (lo + 1) (ℓ + 1) D)).subtype (boxOuter γ w ρ τ₀ r
      (boxSlabLinks B μ (lo + 1) (ℓ + 1) D) (k a) (planeShift (fun ν ↦ (AddMonoidHom.id
        (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))
          (hkκ a) (hκΛ a) (Ψ a)), planeShift (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ lo (k a))
  exact ((congrArg (fun z ↦ ‖z‖) (congrArg₂ (· - ·) e1 e2)).trans_le key).trans
    (le_of_eq e3.symm)

end Lowest

/-! ### The elimination of the highest plane of a slab -/

section Highest

variable [LinearOrder (BoxSpinor B s)]

/-- **The elimination of the highest plane of a slab in the box** ([LP1, §8.3]), chosen once on
`ℤ^{n+1}` and valid on every torus injective on the box: a box integrand of the slab
`lo, …, lo + ℓ + 2`, with coefficient links at depth `D + 3` and fields at depth `D + 4n + 7`,
reduces, up to the outer errors of finitely many box outer polynomials, to a box integrand of the
slab `lo, …, lo + ℓ + 1` at depth `D`. -/
theorem exists_boxReducesTo_highestPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) (μ : Fin (n + 1)) (lo : ℤ) (ℓ D : ℕ)
    {y : ExteriorAlgebra (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3)))
      (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3)))}
    (hy : y ∈ boxFields B s (boxSlabLinks B μ lo (ℓ + 2) (D + 3))
      (boxSlabFields B s μ lo (ℓ + 2) (D + 4 * n + 7))) :
    ∃ y' : ExteriorAlgebra (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 1) D))
        (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r (boxSlabLinks B μ lo (ℓ + 1) D)),
      y' ∈ boxFields B s (boxSlabLinks B μ lo (ℓ + 1) D)
        (boxSlabFields B s μ lo (ℓ + 1) D) ∧
      ∃ L, BoxReducesTo γ w ρ M τ₀
        (mapRingHom (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3))).subtype y)
        (mapRingHom (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 1) D)).subtype y') L := by
  classical
  have hH0 : (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) μ) = 1 := by simp
  have hHs : ∀ ν, ν ≠ μ → (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)
      ((fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) ν) = 0 := fun ν hν ↦ by
    simp [Ne.symm hν]
  -- 1. the downward maps of the thick layer of the plane `lo + ℓ + 2`
  have hy₀ : y ∈ boxFields B s (boxSlabLinks B μ lo (ℓ + 2) (D + 3))
      (boxSlabFields B s μ lo (ℓ + 1 + 1) (D + 2 + 4 * n + 5)) :=
    boxFields_mono (fun q hq ↦ by exact ⟨hq.1, by have := hq.2.1; push_cast at this ⊢; omega,
      hq.2.2.mono (by omega)⟩) hy
  have hΛa : ∀ x ν, x μ = lo + ((ℓ + 1 + 1 : ℕ) : ℤ) → ν ≠ μ → IsInnerIn B (D + 3) x →
      linkEquiv (x, ν) ∈ boxSlabLinks B μ lo (ℓ + 2) (D + 3) := fun x ν hx hν hx' ↦ by
    refine ⟨?_, ?_, fun _ ↦ ?_, hx'⟩
    · change lo ≤ x μ
      push_cast at hx
      omega
    · change x μ ≤ lo + ((ℓ + 2 : ℕ) : ℤ)
      push_cast at hx ⊢
      omega
    · rw [Equiv.symm_apply_apply]
      exact hν
  have hΛb : ∀ x, x μ = lo + ((ℓ + 1 : ℕ) : ℤ) → IsInnerIn B (D + 3) x →
      linkEquiv (x, μ) ∈ boxSlabLinks B μ lo (ℓ + 2) (D + 3) := fun x hx hx' ↦ by
    refine ⟨?_, ?_, fun h ↦ ?_, hx'⟩
    · change lo ≤ x μ
      push_cast at hx
      omega
    · change x μ ≤ lo + ((ℓ + 2 : ℕ) : ℤ)
      push_cast at hx ⊢
      omega
    · change x μ = lo + ((ℓ + 2 : ℕ) : ℤ) at h
      push_cast at h hx
      omega
  refine (exists_boxEquiv_planeDown (M := M) (τ₀ := τ₀) hγ hw hρ μ lo (ℓ + 1) _ (D + 3) hΛa hΛb
    (D + 2) le_rfl hy₀).elim fun y₁ hy₁ ↦ ?_
  -- 2. the selected expansion
  refine (exists_boxSelected γ w ρ M (fun b hb ↦ hb.2.2.2.mono (by omega)) hy₁.1).elim
    fun m h ↦ h.elim fun k h ↦ h.elim fun Ψ h ↦ ?_
  have hk := h.1
  have hΨ := h.2.1
  have hdiv := h.2.2.1
  have hsel := h.2.2.2
  -- 3. the plane shifts
  have hk1 (a : Fin m) : ∀ b, k a b ≠ 0 → IsInnerIn B (D + 2 + 1) b.site := fun b hb ↦ by
    by_contra h'
    exact hb (hk a b fun hm ↦ h' hm.2.2.2)
  have hκs (a : Fin m) := planeShiftDown_ne_zero μ (hk1 a) (lo + ((ℓ + 2 : ℕ) : ℤ))
  have hdd (a : Fin m) := isInnerIn_of_codiff_coboundary_ne_zero (E := D + 1)
    (κ := planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
      (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k
          a)) fun b hb ↦ (hκs a b hb).1
  have hcancel (a : Fin m) (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1))
      (hx : x μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) ∨ x μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 ∧ ν = μ) :
      k a (linkEquiv (x, ν)) + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) 1 (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single ν 1)) 1 (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a)))
              (linkEquiv (x, ν)) = 0 := by
    refine add_codiff_coboundary_planeShiftDown_eq_zero (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1)
        → ℤ)) (Pi.single ν 1)) (μ₀ := μ)
      (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs two_ne_zero
      (fun x' hx' ↦ ?_) (fun x' hx' ↦ hdiv a x' fun q hq hqx ↦ ?_) ν (by simpa using hx)
    · refine hk a _ fun hm ↦ ?_
      have h2 : x' μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) := by simpa using hx'
      refine hm.2.2.1 h2 ?_
      rw [Equiv.symm_apply_apply]
    · have h1 := hq.2.1
      have h2 : x' μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) := by simpa using hx'
      rw [hqx] at h1
      push_cast at h1 h2
      omega
  have hfar (a : Fin m) (x : Fin (n + 1) → ℤ) (ν : Fin (n + 1)) (h0 : x μ ≠ (lo + ((ℓ + 2 : ℕ) :
      ℤ)))
      (h1 : x μ ≠ (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1) (h2 : x μ ≠ (lo + ((ℓ + 2 : ℕ) : ℤ)) - 2) :
      codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
        (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1)) 1
          (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
            (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k
                a))) (linkEquiv (x, ν)) = 0 :=
    codiff_coboundary_planeShiftDown_eq_zero (e := fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) (μ₀ := μ)
      (H := Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) hH0 hHs (by simpa using h0)
      (by simpa using h1) (by simpa using h2) ν
  -- the supports of the outer data
  have hkκ (a : Fin m) : k a + codiff (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single ν 1)) 1 (coboundary (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) 1 (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a))) ∈
            supportedIn (boxSlabLinks B μ lo (ℓ + 1) D) := by
    intro b hb
    obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    rw [Pi.add_apply]
    by_cases hx : x μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) ∨ x μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 ∧ ν = μ
    · exact hcancel a x ν hx
    push Not at hx
    have hk0 : k a (linkEquiv (x, ν)) = 0 := hk a _ fun hm ↦ hb ⟨hm.1, by
      have := hm.2.1; change x μ ≤ lo + ((ℓ + 2 : ℕ) : ℤ) at this
      change x μ ≤ lo + ((ℓ + 1 : ℕ) : ℤ)
      have h' := hx.1
      push_cast at this h' ⊢
      omega, fun h ↦ by
        change x μ = lo + ((ℓ + 1 : ℕ) : ℤ) at h
        have hν : ν ≠ μ := hx.2 (by push_cast at h ⊢; omega)
        rw [Equiv.symm_apply_apply]
        exact hν, hm.2.2.2.mono (by omega)⟩
    rw [hk0, zero_add]
    by_contra hd
    have hin := hdd a _ hd
    have h12 : x μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 ∨ x μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 2 := by
      by_contra h'
      push Not at h'
      exact hd (hfar a x ν hx.1 h'.1 h'.2)
    refine hb ⟨?_, ?_, fun h ↦ ?_, hin.mono (by omega)⟩
    · change lo ≤ x μ
      push_cast at h12
      omega
    · change x μ ≤ lo + ((ℓ + 1 : ℕ) : ℤ)
      push_cast at h12 ⊢
      omega
    · change x μ = lo + ((ℓ + 1 : ℕ) : ℤ) at h
      have hν : ν ≠ μ := hx.2 (by push_cast at h ⊢; omega)
      rw [Equiv.symm_apply_apply]
      exact hν
  have hκΛ (a : Fin m) : ∀ b ∉ boxSlabLinks B μ lo (ℓ + 1) D, intShift r
      (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a)) b = 0 := fun b hb ↦ by
    by_contra h
    have hne : planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a) b ≠ 0 := fun h0 ↦ h (by
      unfold intShift
      rw [h0]
      simp)
    obtain ⟨hin, hh, hdir⟩ := hκs a b hne
    push_cast at hh
    exact hb ⟨by omega, by push_cast; omega, fun _ ↦ hdir, hin.mono (by omega)⟩
  have hκ2 (a : Fin m) : ∀ b, planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a) b ≠ 0 →
        IsInnerIn B 2 b.site := fun b hb ↦ (hκs a b hb).1.mono (by omega)
  -- 4. the outer polynomials
  refine ⟨∑ a, boxOuter γ w ρ τ₀ r (boxSlabLinks B μ lo (ℓ + 1) D) (k a)
      (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a)) (hkκ a) (hκΛ a) (Ψ a),
    Subalgebra.sum_mem _ fun a _ ↦ boxFields_mono (fun q hq ↦ ?_)
      (boxOuter_mem γ w ρ τ₀ _ _ (hkκ a) (hκΛ a) (hΨ a)),
    List.ofFn fun a ↦ (mapRingHom (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 1) D)).subtype
      (boxOuter γ w ρ τ₀ r (boxSlabLinks B μ lo (ℓ + 1) D) (k a)
        (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
          (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k
              a)) (hkκ a) (hκΛ a) (Ψ a)),
      planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
        (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a)), ?_⟩
  · rcases hq with hq | hq
    · exact ⟨hq.1, hq.2.1, hq.2.2.mono (by omega)⟩
    · have hne : planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
          (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a)
            (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1) ≠ 0 := fun h0 ↦ hq (by
        unfold intShift
        rw [h0]
        simp)
      obtain ⟨hin, hh, hdir⟩ := hκs a _ hne
      have hsite := bondLink_site_apply_of_ne μ (BoxSpinor.incl (ofLex q).1).1 hdir
      have hx : (ofLex q).1.1.1.1 μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 := hsite.symm.trans hh
      have hin' : IsInnerIn B (D + 1) (ofLex q).1.1.1.1 := by
        have e : (ofLex q).1.1.1.1 = (bondLink (AddMonoidHom.id _)
            (BoxSpinor.incl (ofLex q).1).1).site + ((ofLex q).1.1.1.1 -
              (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q).1).1).site) := by abel
        rw [e]
        exact IsInnerIn.add (d := D + 1) (k := 1) hin fun ν ↦ by
          rw [Pi.sub_apply, abs_sub_comm]
          exact abs_bondLink_site_sub_le (BoxSpinor.incl (ofLex q).1).1 ν
      push_cast at hx
      exact ⟨by omega, by push_cast; omega, hin'.mono (by omega)⟩
  -- 5. on every torus
  intro X _ _ _ _ p τ hp hτ hr cV t ht Bd hB
  have hread (a : Fin m) (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      boxIntegrand p (mapRingHom (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 1) D)).subtype
        (boxOuter γ w ρ τ₀ r (boxSlabLinks B μ lo (ℓ + 1) D) (k a)
          (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1))
            (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k
                a)) (hkκ a) (hκΛ a) (Ψ a))) c =
        outerPolynomial p γ w ρ τ (boxPush B p (k a))
          (map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a))
          (intShift r (boxPush B p (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) :
                ℤ)) (k a)))) c :=
    boxIntegrand_boxOuter γ w ρ hr.ne' hp hτ (k a) _ (hkκ a) (hκΛ a) (hκ2 a) (Ψ a) c
  have hΦm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c) :=
    (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
      cV)).continuous.measurable.comp measurable_fieldStrength
  have hΦb : ∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      ‖NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c)‖ ≤ C :=
    ⟨_, fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _⟩
  have h1 := hy₁.2 X p τ hp hτ hr _ hΦm hΦb
  have h2 := hsel X p τ hp hr (fun F ↦ NormedSpace.exp ((t : ℂ) •
    AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) F) hΦm hΦb
  -- the electric plaquettes of the shifted links
  have hS : ∀ b ∈ ((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image linkEquiv).filter
      (fun b ↦ b.site μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1
          b.site),
      (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site :=
    fun b hb ↦ ⟨(Finset.mem_filter.1 hb).2.2.1, (Finset.mem_filter.1 hb).2.2.2⟩
  have hS' : ∀ b ∈ ((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image linkEquiv).filter
      (fun b ↦ b.site μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1
          b.site),
      ∀ b' ∈ ((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image linkEquiv).filter
        (fun b ↦ b.site μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 ∧ (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1
            b.site),
        b'.site ≠ b.site + Pi.single μ 1 := fun b hb b' hb' h ↦ by
    have h1 := (Finset.mem_filter.1 hb).2.1
    have h2 := (Finset.mem_filter.1 hb').2.1
    have h3 := congrFun h μ
    simp only [Pi.add_apply, Pi.single_eq_same] at h3
    omega
  refine (exists_plaquette_boxLinks (p := p) hp hn μ _ hS hS').elim fun σS h' ↦
    h'.elim fun sS hσS ↦ ?_
  have hu (a : Fin m) : ∀ b ∉ (((B ×ˢ (Finset.univ : Finset (Fin (n + 1)))).image
      linkEquiv).filter (fun b ↦ b.site μ = (lo + ((ℓ + 2 : ℕ) : ℤ)) - 1 ∧ (linkEquiv.symm
          b).2 ≠ μ ∧
        IsInnerIn B 1 b.site)).image (fun b ↦ (⟨p b.site, b.dirs⟩ : CubicalCell X (Fin (n + 1)) 1)),
      intShift r (boxPush B p (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) :
            ℤ)) (k a))) b = 0 := by
    intro b hb
    by_contra h
    have hne : boxPush B p (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) :
            ℤ)) (k a)) b ≠ 0 := fun h0 ↦ h (by
      unfold intShift
      rw [h0]
      simp)
    obtain ⟨x, hx, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hxB, hxb⟩ := Finset.mem_filter.1 hx
    obtain ⟨hin, hh, hdir⟩ := hκs a _ hxne
    refine hb (Finset.mem_image.2 ⟨⟨x, b.dirs⟩, Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨linkEquiv.symm ⟨x, b.dirs⟩, Finset.mem_product.2 ⟨hxB, Finset.mem_univ _⟩,
        linkEquiv.apply_symm_apply _⟩, hh, hdir, hin.mono (by omega)⟩, ?_⟩)
    exact CubicalCell.ext hxb rfl
  have key := norm_tilted_sub_sum_outer_le p γ w ρ M τ hr (fun a ↦ boxPush B p (k a))
    (fun a ↦ map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a)) (fun _ ↦ σS)
    (fun _ ↦ sS) (fun _ ↦ hσS.1) (fun _ ↦ hσS.2)
    (fun a ↦ intShift r (boxPush B p (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) :
          ℤ)) (k a)))) hu cV ht
    (fun a ↦ Bd (boxIntegrand p (mapRingHom (BoxLinks n r
      (boxSlabLinks B μ lo (ℓ + 1) D)).subtype (boxOuter γ w ρ τ₀ r
        (boxSlabLinks B μ lo (ℓ + 1) D) (k a) (planeShiftDown (fun ν ↦ (AddMonoidHom.id
          (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 :
              ℕ) : ℤ)) (k a))
            (hkκ a) (hκΛ a) (Ψ a))))) fun a β hβ ↦ by
      have := hB _ (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨a, rfl⟩, rfl⟩) β hβ
      simpa only [pushOuter, hread a] using this
  have hR : boxIntegrand p (mapRingHom (BoxLinks n r
      (boxSlabLinks B μ lo (ℓ + 1) D)).subtype (∑ a, boxOuter γ w ρ τ₀ r
        (boxSlabLinks B μ lo (ℓ + 1) D) (k a) (planeShiftDown (fun ν ↦ (AddMonoidHom.id
          (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 :
              ℕ) : ℤ)) (k a))
            (hkκ a) (hκΛ a) (Ψ a))) = fun c ↦ ∑ a, outerPolynomial p γ w ρ τ (boxPush B p (k a))
          (map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a))
          (intShift r (boxPush B p (planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) :
                ℤ)) (k a)))) c := by
    funext c
    rw [map_sum]
    simp only [boxIntegrand, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ hread a c
  have e1 : tiltedValue p γ w ρ M τ r cV t (boxIntegrand p
      (mapRingHom (BoxLinks n r (boxSlabLinks B μ lo (ℓ + 2) (D + 3))).subtype y)) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) (fieldStrength _ r 1 c) •
          ∑ a, linkChar p r (boxPush B p (k a)) c •
            map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (Ψ a)) /
      chamberFunctional p γ w ρ M τ r (fun c ↦ NormedSpace.exp ((t : ℂ) •
        AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV) (fieldStrength _ r 1 c) • 1) :=
    congrArg (· / _) (h1.trans h2)
  have e2 := (congrArg (tiltedValue p γ w ρ M τ r cV t) hR).trans
    (tiltedValue_sum_outerPolynomial p γ w ρ M τ r hr cV t _ _ _)
  have e3 := outerError_ofFn_pushOuter p cV t Bd fun a ↦ (mapRingHom (BoxLinks n r
    (boxSlabLinks B μ lo (ℓ + 1) D)).subtype (boxOuter γ w ρ τ₀ r
      (boxSlabLinks B μ lo (ℓ + 1) D) (k a) (planeShiftDown (fun ν ↦ (AddMonoidHom.id
        (Fin (n + 1) → ℤ)) (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 :
            ℕ) : ℤ)) (k a))
          (hkκ a) (hκΛ a) (Ψ a)), planeShiftDown (fun ν ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
            (Pi.single ν 1)) (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ) μ (lo + ((ℓ + 2 : ℕ) : ℤ)) (k a))
  exact ((congrArg (fun z ↦ ‖z‖) (congrArg₂ (· - ·) e1 e2)).trans_le key).trans
    (le_of_eq e3.symm)

end Highest

end AbelianGauge
