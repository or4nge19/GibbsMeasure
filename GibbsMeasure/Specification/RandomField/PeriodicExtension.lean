/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.CochainSymmetry
public import GibbsMeasure.Specification.RandomField.GaussianDomination
public import GibbsMeasure.Specification.RandomField.ReflectionPositivity

/-!
# The periodic extension of a torus field law

Let `p : X → Y` send the unit steps of a lattice `X` to those of a torus `Y`,
`p (x + e i) = p x + e' i` (the quotient map `ℤᵈ → ℤᵈ ⧸ Γ`). A torus `k`-cochain `u` extends
periodically to `X`, `ũ c = u (p c)` with `p c = ⟨p c.site, c.dirs⟩` (`periodicExtension`), and a
law `ρ` of torus fields gives the law `ρ.map (periodicExtension p k)` of a random field on the
cells of `X`. Everything here is generic in the torus law; the torus laws of a lattice model are
pushed to the infinite lattice this way.

## Main results

* `coboundary_periodicExtension`: periodic extension commutes with `d`, so closed torus fields
  extend to closed fields (`isClosed_setOf_coboundary_eq_zero` for the closed support).
* `pullback_periodicExtension`: a lattice map `g` covering a torus map `g_T` with the same
  directions and signs (`p ∘ g = g_T ∘ p`) intertwines the field maps, `g* ũ = (g_T* u)~`.
* `MeasurePreserving.map_periodicExtension`: invariance of the torus law under `g_T*` gives
  invariance of the extended law under `g*` (translations, lattice reflections, the cubic group).
* `IsReflectionPositiveOn.map_periodicExtension`: reflection positivity of the torus law on the
  observables of the torus cells under `Λ` gives reflection positivity of the extended law on `Λ`.
* `lintegral_exp_pairing_map_periodicExtension`, `normSq_mapDomain_of_injOn`: Gaussian
  domination of the extended law at a cochain `β` is that of the torus law at its image
  `β.mapDomain p`, with the same norm when the support of `β` embeds in the torus.
-/

@[expose] public section

open MeasureTheory Set Finset

open scoped ENNReal

namespace RandomField

variable {X Y ι : Type*} {e : ι → X} {e' : ι → Y}

/-- The torus cell under a lattice cell. -/
def torusCell (p : X → Y) (k : ℕ) (c : CubicalCell X ι k) : CubicalCell Y ι k :=
  ⟨p c.site, c.dirs⟩

/-- **The periodic extension** of a torus `k`-cochain: `ũ c = u ⟨p c.site, c.dirs⟩`. -/
def periodicExtension (p : X → Y) (k : ℕ) (u : CubicalCell Y ι k → ℝ) :
    CubicalCell X ι k → ℝ :=
  fun c ↦ u (torusCell p k c)

theorem periodicExtension_apply (p : X → Y) (k : ℕ) (u : CubicalCell Y ι k → ℝ)
    (c : CubicalCell X ι k) : periodicExtension p k u c = u ⟨p c.site, c.dirs⟩ :=
  rfl

theorem continuous_periodicExtension (p : X → Y) (k : ℕ) :
    Continuous (periodicExtension (ι := ι) p k) :=
  continuous_pi fun c ↦ continuous_apply (torusCell p k c)

theorem measurable_periodicExtension (p : X → Y) (k : ℕ) :
    Measurable (periodicExtension (ι := ι) p k) :=
  measurable_pi_iff.2 fun c ↦ measurable_pi_apply (torusCell p k c)

/-- The periodic extension reads the observables of `Λ` from the torus cells under `Λ`. -/
theorem measurable_periodicExtension_cylinderEvents (p : X → Y) (k : ℕ)
    (Λ : Set (CubicalCell X ι k)) :
    Measurable[cylinderEvents (torusCell p k '' Λ), cylinderEvents Λ]
      (periodicExtension (ι := ι) p k) :=
  measurable_cylinderEvents_iff.2 fun _ hc ↦
    measurable_cylinderEvent_apply (X := fun _ ↦ ℝ) (mem_image_of_mem _ hc)

/-- An extension coefficient of a cochain is a coordinate or zero, hence continuous. -/
theorem continuous_extend_apply (k : ℕ) (x : X) (I : Finset ι) :
    Continuous fun u : CubicalCell X ι k → ℝ ↦ CubicalCochain.extend k u x I := by
  simp only [CubicalCochain.extend_apply]
  split
  · exact continuous_apply _
  · exact continuous_const

/-- The periodic extension is the pullback along `p`. -/
theorem periodicExtension_eq_pullback [AddCommGroup Y] [LinearOrder ι] (p : X → Y) (k : ℕ)
    (u : CubicalCell Y ι k → ℝ) :
    periodicExtension p k u = CubicalCochain.pullback p (Equiv.refl ι) (fun _ ↦ 1) e' k u :=
  funext fun c ↦ (CubicalCochain.pullback_refl_one_apply u c).symm

variable [AddCommGroup X] [AddCommGroup Y] [LinearOrder ι]

/-- **Periodic extension commutes with `d`.** -/
theorem coboundary_periodicExtension [Fintype ι] {p : X → Y}
    (hp : ∀ x i, p (x + e i) = p x + e' i) {k : ℕ} (u : CubicalCell Y ι k → ℝ) :
    CubicalCochain.coboundary e k (periodicExtension p k u) =
      periodicExtension p (k + 1) (CubicalCochain.coboundary e' k u) :=
  CubicalCochain.coboundary_comp hp u

/-- **Intertwining with lattice maps**: if `g` on `X` covers `g_T` on the torus, `p ∘ g = g_T ∘ p`,
along the same directions and signs, then `g* ũ = (g_T* u)~`. -/
theorem pullback_periodicExtension {p : X → Y} (hp : ∀ x i, p (x + e i) = p x + e' i)
    {g : X → X} {gT : Y → Y} {σ : ι ≃ ι} {s : ι → ℤˣ} (hpg : ∀ x, p (g x) = gT (p x)) {k : ℕ}
    (u : CubicalCell Y ι k → ℝ) :
    CubicalCochain.pullback g σ s e k (periodicExtension p k u) =
      periodicExtension p k (CubicalCochain.pullback gT σ s e' k u) := by
  funext c
  rw [CubicalCochain.pullback_apply, periodicExtension_apply, periodicExtension_apply,
    CubicalCochain.pullback_apply]
  congr 2
  have hp' : ∀ x i, p (x + e i) = p x + ((1 : ℤˣ) : ℤ) • e' ((Equiv.refl ι) i) := fun x i ↦ by
    simp [hp]
  have := CubicalCochain.map_sub_sum_steps hp' (g c.site)
    ((c.dirs : Finset ι).filter fun i ↦ s i = -1) σ
  simp only [Units.val_one, one_smul, Equiv.refl_apply] at this
  rw [this, hpg]

/-- **Invariance passes to the extended law**: if `g_T*` preserves the torus law, `g*` preserves
its periodic extension. -/
theorem MeasurePreserving.map_periodicExtension {p : X → Y}
    (hp : ∀ x i, p (x + e i) = p x + e' i) {g : X → X} {gT : Y → Y} {σ : ι ≃ ι} {s : ι → ℤˣ}
    (hpg : ∀ x, p (g x) = gT (p x)) {k : ℕ} {ρ : Measure (CubicalCell Y ι k → ℝ)}
    (hmg : Measurable (CubicalCochain.pullback (R := ℝ) g σ s e k))
    (h : MeasurePreserving (CubicalCochain.pullback (R := ℝ) gT σ s e' k) ρ ρ) :
    MeasurePreserving (CubicalCochain.pullback (R := ℝ) g σ s e k)
      (ρ.map (periodicExtension p k)) (ρ.map (periodicExtension p k)) := by
  refine ⟨hmg, ?_⟩
  have hext := measurable_periodicExtension (ι := ι) p k
  rw [Measure.map_map hmg hext]
  have : ⇑(CubicalCochain.pullback (R := ℝ) g σ s e k) ∘ periodicExtension p k =
      periodicExtension p k ∘ CubicalCochain.pullback (R := ℝ) gT σ s e' k :=
    funext fun u ↦ pullback_periodicExtension hp hpg u
  rw [this, ← Measure.map_map hext h.measurable, h.map_eq]

/-- **Reflection positivity passes to the extended law**: if a lattice mirror `θ` covers a torus
mirror `θ_T` (`p ∘ θ = θ_T ∘ p`, same directions and signs) and the torus law is reflection
positive for `θ_T*` on the observables of the torus cells under `Λ`, its periodic extension is
reflection positive for `θ*` on the observables of `Λ`. -/
theorem IsReflectionPositiveOn.map_periodicExtension {p : X → Y}
    (hp : ∀ x i, p (x + e i) = p x + e' i) {θ : X → X} {θT : Y → Y} {σ : ι ≃ ι} {s : ι → ℤˣ}
    (hpθ : ∀ x, p (θ x) = θT (p x)) {k : ℕ} {ρ : Measure (CubicalCell Y ι k → ℝ)}
    (hθ : Measurable (CubicalCochain.pullback (R := ℝ) θ σ s e k)) {Λ : Set (CubicalCell X ι k)}
    (h : IsReflectionPositiveOn ρ (CubicalCochain.pullback (R := ℝ) θT σ s e' k)
      (torusCell p k '' Λ)) :
    IsReflectionPositiveOn (ρ.map (periodicExtension p k))
      (CubicalCochain.pullback (R := ℝ) θ σ s e k) Λ := by
  refine IsReflectionPositiveOn.of_map (measurable_periodicExtension p k) hθ
    (θX := CubicalCochain.pullback (R := ℝ) θT σ s e' k)
    (fun u ↦ pullback_periodicExtension hp hpθ u) fun G hG hb ↦ ?_
  obtain ⟨C, hC⟩ := hb
  exact h (G ∘ periodicExtension p k) (hG.comp (measurable_periodicExtension_cylinderEvents p k Λ))
    ⟨C, fun u ↦ hC _⟩

/-! ### Gaussian domination of the extension -/

omit [LinearOrder ι] [AddCommGroup X] [AddCommGroup Y] in
/-- The pairing with an extended field is the pairing of the image cochain with the torus field. -/
theorem pairing_periodicExtension (p : X → Y) (k : ℕ) (β : CubicalCell X ι k →₀ ℝ)
    (u : CubicalCell Y ι k → ℝ) :
    pairing β (periodicExtension p k u) = pairing (β.mapDomain (torusCell p k)) u := by
  simp only [pairing]
  rw [Finsupp.sum_mapDomain_index (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _]
  rfl

omit [LinearOrder ι] [AddCommGroup X] [AddCommGroup Y] in
/-- If the support of `β` embeds in the torus, its image cochain has the same norm. -/
theorem normSq_mapDomain_of_injOn {p : X → Y} {k : ℕ} {β : CubicalCell X ι k →₀ ℝ}
    (hβ : Set.InjOn (torusCell p k) (β.support : Set (CubicalCell X ι k))) :
    normSq (β.mapDomain (torusCell p k)) = normSq β := by
  classical
  simp only [normSq, Finsupp.sum]
  rw [Finsupp.mapDomain_support_of_injOn β hβ, Finset.sum_image hβ]
  exact Finset.sum_congr rfl fun c hc ↦ by
    rw [Finsupp.mapDomain_apply' (β.support : Set _) β subset_rfl hβ hc]

omit [LinearOrder ι] [AddCommGroup X] [AddCommGroup Y] in
/-- **Exponential moments of the extended law** are those of the torus law at the image
cochain. -/
theorem lintegral_exp_pairing_map_periodicExtension (p : X → Y) (k : ℕ)
    (ρ : Measure (CubicalCell Y ι k → ℝ)) (β : CubicalCell X ι k →₀ ℝ) :
    ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂(ρ.map (periodicExtension p k)) =
      ∫⁻ u, ENNReal.ofReal (Real.exp (pairing (β.mapDomain (torusCell p k)) u)) ∂ρ := by
  rw [lintegral_map (f := fun F ↦ ENNReal.ofReal (Real.exp (pairing β F)))
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_pairing β)))
    (measurable_periodicExtension p k)]
  simp only [pairing_periodicExtension]

omit [LinearOrder ι] [AddCommGroup X] [AddCommGroup Y] in
/-- **Gaussian domination passes to the extended law** at every cochain whose support embeds in
the torus. -/
theorem lintegral_exp_pairing_map_periodicExtension_le {p : X → Y} {k : ℕ}
    {ρ : Measure (CubicalCell Y ι k → ℝ)} {C : NNReal} (hρ : IsGaussianDominated C ρ)
    {β : CubicalCell X ι k →₀ ℝ}
    (hβ : Set.InjOn (torusCell p k) (β.support : Set (CubicalCell X ι k))) :
    ∫⁻ F, ENNReal.ofReal (Real.exp (pairing β F)) ∂(ρ.map (periodicExtension p k)) ≤
      ENNReal.ofReal (Real.exp (C * normSq β)) := by
  rw [lintegral_exp_pairing_map_periodicExtension, ← normSq_mapDomain_of_injOn hβ]
  exact hρ _

/-! ### Closed supports -/

/-- The closed `k`-cochains form a closed set of fields, `X` with finitely many directions. -/
theorem isClosed_setOf_coboundary_eq_zero [Fintype ι] (k : ℕ) :
    IsClosed {F : CubicalCell X ι k → ℝ | CubicalCochain.coboundary e k F = 0} := by
  have h : Continuous (CubicalCochain.coboundary (R := ℝ) e k) := by
    refine continuous_pi fun c ↦ ?_
    simp only [CubicalCochain.coboundary_apply]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul
      ((continuous_extend_apply k _ _).sub (continuous_extend_apply k _ _))
  exact isClosed_eq h continuous_const

/-- **Closed torus fields extend to closed fields.** -/
theorem coboundary_periodicExtension_eq_zero [Fintype ι] {p : X → Y}
    (hp : ∀ x i, p (x + e i) = p x + e' i) {k : ℕ} {u : CubicalCell Y ι k → ℝ}
    (hu : CubicalCochain.coboundary e' k u = 0) :
    CubicalCochain.coboundary e k (periodicExtension p k u) = 0 := by
  rw [coboundary_periodicExtension hp, hu]
  rfl

end RandomField
