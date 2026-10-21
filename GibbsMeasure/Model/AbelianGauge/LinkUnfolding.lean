/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Measure
public import GibbsMeasure.Mathlib.Analysis.Complex.ContourShift

/-!
# Unfolding the links of a finite set, and the imaginary contour shift

Let `S` be a finite set of `k`-cells on which the integer shifts act freely on the fluxes: an
integer `k`-cochain `u` supported in `S` with `d u = 0` vanishes (`IsFreeOn`). In [LP1, §8.3],
`S` is a set of links in one coordinate site plane and each `b ∈ S` has a distinguished plaquette
`σ(b)` leaving the plane with `(d u)_{σ(b)} = -u_b` (`isFreeOn_of_coboundary_apply`).

Choose one representative of each orbit of the fluxes under `z ↦ z - d u`, `u` supported in `S`
(`fluxRep S`). Then the cochains `A` with `A(b) ∈ [0, r)` off `S` and arbitrary on `S`, with a
representative flux, form a fundamental domain of the integer shifts
(`isAddFundamentalDomain_unfold`), and the configuration integral unfolds the links of `S` to
`ℝ^S` ([LP1, §8.3], the unfolding in the proof of eq:diag-contour-identity):

  `∫ Φ = ∑_{z₀} ∫_{[0, r)^{cells ∖ S}} dA' ∫_{ℝ^S} dξ Φ((A', ξ), z₀)`

(`integral_eq_integral_fluxRep`, `integral_unfoldBox_eq`). Consequently two integrable
configuration functions with the same `ℝ^S`-integrals at every `(A', z)` have the same integral
(`integral_eq_of_forall_integral_glue_eq`), and with the contour shift
`Complex.integral_add_I_smul_eq`:

* `integral_eq_integral_shift` ([LP1, eq:diag-contour-identity], bosonic part; [M] Prop 12.5): if
  `Φ(A, z) = H(A, z)` and
  `Ψ(A, z) = H(A - iδ, z)` for a function `H` entire in the complex potential, with an integrable
  majorant in the `S`-coordinates on the strip between `ℝ^S` and `ℝ^S - iδ` for each `(A', z)`,
  then `∫ Φ = ∫ Ψ`. In [LP1] `H` is the Berezin coefficient times the Maxwell weight and the entire
  factor, and the majorant is the Gaussian of the distinguished plaquettes
  ([LP1, eq:diag-contour-strip]).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3; [M] the earlier QED₃ manuscript (Prop 12.5).
-/

@[expose] public section

open MeasureTheory CubicalCochain Set

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] {e : ι → X}
  {r : ℝ} {k : ℕ}

/-! ### Free actions on the fluxes -/

variable (e) in
/-- The integer shifts supported in `S` act freely on the fluxes: an integer cochain supported in
`S` with zero coboundary vanishes. -/
def IsFreeOn (S : Finset (CubicalCell X ι k)) : Prop :=
  ∀ u : CubicalCell X ι k → ℤ, (∀ b ∉ S, u b = 0) → coboundary e k u = 0 → u = 0

omit [Fintype X] in
/-- **Distinguished cells give freeness** ([LP1, §8.3]): if each `b ∈ S` has a
`(k + 1)`-cell `σ b` with `(d u)(σ b) = s b * u b` for every `u` supported in `S`, `s b ≠ 0`,
the shifts supported in `S` act freely. -/
theorem isFreeOn_of_coboundary_apply {S : Finset (CubicalCell X ι k)}
    (σ : CubicalCell X ι k → CubicalCell X ι (k + 1)) (s : CubicalCell X ι k → ℤ)
    (hs : ∀ b ∈ S, s b ≠ 0)
    (hσ : ∀ u : CubicalCell X ι k → ℤ, (∀ b ∉ S, u b = 0) → ∀ b ∈ S,
      coboundary e k u (σ b) = s b * u b) : IsFreeOn e S := by
  intro u hu hdu
  funext b
  by_cases hb : b ∈ S
  · have h := hσ u hu b hb
    rw [hdu, Pi.zero_apply] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hs b hb)
  · exact hu b hb

/-! ### Orbit representatives of the fluxes -/

variable (e) in
/-- The orbits of the fluxes under `z ↦ z - d u`, `u` an integer cochain supported in `S`. -/
def fluxSetoid (S : Finset (CubicalCell X ι k)) : Setoid (cocycles ℤ e (k + 1)) where
  r z z' := ∃ u : CubicalCell X ι k → ℤ, (∀ b ∉ S, u b = 0) ∧
    (z' : CubicalCell X ι (k + 1) → ℤ) = z - coboundary e k u
  iseqv := by
    refine ⟨fun z ↦ ⟨0, fun _ _ ↦ rfl, by simp⟩, fun ⟨u, hu, h⟩ ↦ ⟨-u, ?_, ?_⟩,
      fun ⟨u, hu, h⟩ ⟨v, hv, h'⟩ ↦ ⟨u + v, ?_, ?_⟩⟩
    · intro b hb
      simp [hu b hb]
    · rw [h, map_neg]
      abel
    · intro b hb
      simp [hu b hb, hv b hb]
    · rw [h', h, map_add]
      abel

variable (e) in
/-- One representative of each orbit of the fluxes under the integer shifts supported in `S`. -/
noncomputable def fluxRep (S : Finset (CubicalCell X ι k)) : Set (cocycles ℤ e (k + 1)) :=
  Set.range fun q : Quotient (fluxSetoid e S) ↦ q.out

omit [Fintype X] in
theorem eq_of_mem_fluxRep {S : Finset (CubicalCell X ι k)} {z z' : cocycles ℤ e (k + 1)}
    (hz : z ∈ fluxRep e S) (hz' : z' ∈ fluxRep e S) (h : fluxSetoid e S z z') : z = z' := by
  obtain ⟨q, rfl⟩ := hz
  obtain ⟨q', rfl⟩ := hz'
  have : q = q' := by
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound h
  rw [this]

omit [Fintype X] in
theorem exists_sub_mem_fluxRep (S : Finset (CubicalCell X ι k)) (z : cocycles ℤ e (k + 1)) :
    ∃ u : CubicalCell X ι k → ℤ, (∀ b ∉ S, u b = 0) ∧ ∃ z₀ ∈ fluxRep e S,
      (z₀ : CubicalCell X ι (k + 1) → ℤ) = z - coboundary e k u := by
  obtain ⟨u, hu, h⟩ := Quotient.mk_out (s := fluxSetoid e S) z
  refine ⟨-u, fun b hb ↦ by simp [hu b hb], _, ⟨⟦z⟧, rfl⟩, ?_⟩
  rw [map_neg, sub_neg_eq_add, h]
  abel

/-! ### The unfolded fundamental domain -/

/-- The potentials with `A(b) ∈ [0, r)` off `S`, arbitrary on `S`. -/
def unfoldBox (r : ℝ) (S : Finset (CubicalCell X ι k)) : Set (CubicalCell X ι k → ℝ) :=
  Set.pi ((S : Set (CubicalCell X ι k))ᶜ) fun _ ↦ Ico 0 r

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
theorem mem_unfoldBox {S : Finset (CubicalCell X ι k)} {A : CubicalCell X ι k → ℝ} :
    A ∈ unfoldBox r S ↔ ∀ b ∉ S, A b ∈ Ico 0 r := by
  simp [unfoldBox, Set.mem_pi]

omit [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι] in
theorem measurableSet_unfoldBox [Finite (CubicalCell X ι k)] (S : Finset (CubicalCell X ι k)) :
    MeasurableSet (unfoldBox r S) :=
  MeasurableSet.pi (Set.to_countable _) fun _ _ ↦ measurableSet_Ico

omit [Fintype X] [LinearOrder ι] [Fintype ι] in
theorem int_eq_of_add_mul_mem_Ico (hr : 0 < r) {a : ℝ} {m n : ℤ} (hm : a + r * m ∈ Ico 0 r)
    (hn : a + r * n ∈ Ico 0 r) : m = n := by
  obtain ⟨hm0, hm1⟩ := hm
  obtain ⟨hn0, hn1⟩ := hn
  have h1 : r * ((m : ℝ) - n) < r := by nlinarith
  have h2 : -r < r * ((m : ℝ) - n) := by nlinarith
  have h3 : (m : ℝ) - n < 1 := by
    by_contra hc
    push Not at hc
    nlinarith
  have h4 : -1 < (m : ℝ) - n := by
    by_contra hc
    push Not at hc
    nlinarith
  have h5 : ((m - n : ℤ) : ℝ) < 1 := by push_cast; exact h3
  have h6 : (-1 : ℝ) < ((m - n : ℤ) : ℝ) := by push_cast; exact h4
  have h7 : m - n < 1 := by exact_mod_cast h5
  have h8 : -1 < m - n := by exact_mod_cast h6
  omega

/-- **The unfolded fundamental domain** ([LP1, §8.3]): potentials in `[0, r)` off `S` and
arbitrary on `S`, with a representative flux, form a fundamental domain of the integer shifts. -/
theorem isAddFundamentalDomain_unfold (hr : 0 < r) {S : Finset (CubicalCell X ι k)}
    (hS : IsFreeOn e S) :
    IsAddFundamentalDomain (integerShift e r k).range.op (unfoldBox r S ×ˢ fluxRep e S)
      ((volume : Measure (CubicalCell X ι k → ℝ)).prod
        (Measure.count : Measure (cocycles ℤ e (k + 1)))) := by
  classical
  refine .mk' ((measurableSet_unfoldBox S).prod (MeasurableSet.of_discrete)).nullMeasurableSet
    fun p ↦ ?_
  have hvadd : ∀ g : (integerShift e r k).range.op, g +ᵥ p = p + AddOpposite.unop (g : _) :=
    fun _ ↦ rfl
  obtain ⟨n₀, hn₀, -⟩ := existsUnique_add_mul_mem_Ico hr p.1
  set n₁ : CubicalCell X ι k → ℤ := fun b ↦ if b ∈ S then 0 else n₀ b with hn₁
  obtain ⟨u, hu, z₀, hz₀, hz₀eq⟩ := exists_sub_mem_fluxRep S (p + integerShift e r k n₁).2
  set n := n₁ + u with hn
  have hflux : ∀ m : CubicalCell X ι k → ℤ, ((p + integerShift e r k m).2 :
      CubicalCell X ι (k + 1) → ℤ) = p.2 - coboundary e k m := by
    intro m
    simp [sub_eq_add_neg]
  have hmem : p + integerShift e r k n ∈ unfoldBox r S ×ˢ fluxRep e S := by
    refine ⟨mem_unfoldBox.2 fun b hb ↦ ?_, ?_⟩
    · simpa [hn, hn₁, hb, hu b hb] using hn₀ b
    · convert hz₀ using 1
      refine Subtype.ext ?_
      rw [hz₀eq, hflux, hflux, hn, map_add]
      abel
  refine ⟨⟨AddOpposite.op (integerShift e r k n), op_integerShift_mem n⟩, hmem, fun g hg ↦ ?_⟩
  obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_op.1 g.2)
  have hg' : p + integerShift e r k m ∈ unfoldBox r S ×ˢ fluxRep e S := by
    rw [hm, ← hvadd]
    exact hg
  have hoff : ∀ b ∉ S, (m - n) b = 0 := by
    intro b hb
    have h1 := mem_unfoldBox.1 hg'.1 b hb
    have h2 := mem_unfoldBox.1 hmem.1 b hb
    simp only [Prod.fst_add, Pi.add_apply, integerShift_apply] at h1 h2
    rw [Pi.sub_apply, sub_eq_zero]
    exact int_eq_of_add_mul_mem_Ico hr h1 h2
  have hrel : fluxSetoid e S (p + integerShift e r k m).2 (p + integerShift e r k n).2 :=
    ⟨n - m, fun b hb ↦ by
      have h := hoff b hb
      simp only [Pi.sub_apply] at h ⊢
      linarith, by rw [hflux, hflux, map_sub]; abel⟩
  have heq := eq_of_mem_fluxRep hg'.2 hmem.2 hrel
  have hd : coboundary e k (m - n) = 0 := by
    have := congrArg (fun z : cocycles ℤ e (k + 1) ↦ (z : CubicalCell X ι (k + 1) → ℤ)) heq
    simp only [hflux] at this
    rw [map_sub]
    exact sub_eq_zero.2 (sub_right_injective this)
  have hmn : m = n := sub_eq_zero.1 (hS _ hoff hd)
  refine Subtype.ext ?_
  change (g : _) = AddOpposite.op (integerShift e r k n)
  rw [← hmn, hm, AddOpposite.op_unop]

/-! ### The unfolded integral -/

section Integral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem integrable_unfold (hr : 0 < r) {S : Finset (CubicalCell X ι k)} (hS : IsFreeOn e S)
    {Φ : Configuration e r k → E} (hΦ : Integrable Φ) :
    Integrable (fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      Φ (p : Configuration e r k))
      (((volume : Measure (CubicalCell X ι k → ℝ)).restrict (unfoldBox r S)).prod
        ((Measure.count : Measure (cocycles ℤ e (k + 1))).restrict (fluxRep e S))) := by
  rw [Measure.prod_restrict]
  rw [volume_eq_map_restrict hr (isAddFundamentalDomain_unfold hr hS)] at hΦ
  exact (integrable_map_measure hΦ.aestronglyMeasurable measurable_mk.aemeasurable).1 hΦ

omit [CompleteSpace E] in
/-- **Unfolding the links of `S`** ([LP1, §8.3]): the configuration integral is the sum over
the representative fluxes of the integral over the potentials in `[0, r)` off `S`. -/
theorem integral_eq_integral_fluxRep (hr : 0 < r) {S : Finset (CubicalCell X ι k)}
    (hS : IsFreeOn e S) {Φ : Configuration e r k → E} (hΦ : Integrable Φ) :
    ∫ c, Φ c = ∫ z in fluxRep e S, ∫ A in unfoldBox r S,
      Φ ((A, z) : Configuration e r k) ∂volume ∂Measure.count := by
  have hint := integrable_unfold hr hS hΦ
  rw [volume_eq_map_restrict hr (isAddFundamentalDomain_unfold hr hS)] at hΦ ⊢
  rw [integral_map measurable_mk.aemeasurable hΦ.aestronglyMeasurable, ← Measure.prod_restrict,
    integral_prod_symm _ hint]

open scoped Classical in
/-- Gluing a potential on `S` to a potential off `S`. -/
noncomputable def glue (S : Finset (CubicalCell X ι k)) (ξ : {b // b ∈ S} → ℝ)
    (a : {b // b ∉ S} → ℝ) : CubicalCell X ι k → ℝ :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : CubicalCell X ι k ↦ ℝ) (· ∈ S)).symm (ξ, a)

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
theorem glue_apply_of_mem {S : Finset (CubicalCell X ι k)} (ξ : {b // b ∈ S} → ℝ)
    (a : {b // b ∉ S} → ℝ) {b : CubicalCell X ι k} (hb : b ∈ S) :
    glue S ξ a b = ξ ⟨b, hb⟩ := by
  simp [glue, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hb]

omit [AddCommGroup X] [Fintype X] [Fintype ι] in
theorem glue_apply_of_notMem {S : Finset (CubicalCell X ι k)} (ξ : {b // b ∈ S} → ℝ)
    (a : {b // b ∉ S} → ℝ) {b : CubicalCell X ι k} (hb : b ∉ S) :
    glue S ξ a b = a ⟨b, hb⟩ := by
  simp [glue, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, hb]

open scoped Classical in
omit [AddCommGroup X] [CompleteSpace E] in
/-- **Fubini over the links of `S`**: an integral over the potentials in `[0, r)` off `S` is an
integral over `[0, r)^{cells ∖ S}` of an integral over `ℝ^S`. -/
theorem integral_unfoldBox_eq (S : Finset (CubicalCell X ι k))
    {f : (CubicalCell X ι k → ℝ) → E} (hf : IntegrableOn f (unfoldBox r S)) :
    ∫ A in unfoldBox r S, f A = ∫ a in Set.pi univ (fun _ : {b // b ∉ S} ↦ Ico 0 r),
      ∫ ξ : {b // b ∈ S} → ℝ, f (glue S ξ a) := by
  set eS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : CubicalCell X ι k ↦ ℝ) (· ∈ S)
  have he : MeasurePreserving eS volume (volume.prod volume) := by
    have h := volume_preserving_piEquivPiSubtypeProd (fun _ : CubicalCell X ι k ↦ ℝ) (· ∈ S)
    convert h using 1
    convert (Measure.volume_eq_prod ({b // b ∈ S} → ℝ) ({b // b ∉ S} → ℝ)).symm
  set box : Set ({b // b ∉ S} → ℝ) := Set.pi univ fun _ ↦ Ico 0 r
  have hpre : unfoldBox r S = eS ⁻¹' (univ ×ˢ box) := by
    ext A
    simp only [mem_unfoldBox, mem_preimage, mem_prod, mem_univ, true_and, box, mem_univ_pi]
    exact ⟨fun h b ↦ h b b.2, fun h b hb ↦ h ⟨b, hb⟩⟩
  have hsymm : ∀ A, glue S (eS A).1 (eS A).2 = A := fun A ↦ eS.symm_apply_apply A
  set g : ({b // b ∈ S} → ℝ) × ({b // b ∉ S} → ℝ) → E := fun p ↦ f (glue S p.1 p.2)
  have hgf : g ∘ eS = f := funext fun A ↦ congrArg f (hsymm A)
  have hint : IntegrableOn g (univ ×ˢ box) (volume.prod volume) := by
    rw [← he.integrableOn_comp_preimage eS.measurableEmbedding, hgf, ← hpre]
    exact hf
  have h1 : ∫ A in unfoldBox r S, f A = ∫ p in univ ×ˢ box, g p ∂(volume.prod volume) := by
    rw [hpre, ← he.setIntegral_preimage_emb eS.measurableEmbedding]
    simp_rw [g, hsymm]
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at hint
  rw [h1, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hint]

open scoped Classical in
omit [CompleteSpace E] in
/-- **Comparison by unfolding** ([LP1, §8.3]): two integrable configuration functions whose
integrals over `ℝ^S` agree at every potential off `S` and every flux have the same integral. -/
theorem integral_eq_of_forall_integral_glue_eq (hr : 0 < r) {S : Finset (CubicalCell X ι k)}
    (hS : IsFreeOn e S) {Φ Ψ : Configuration e r k → E} (hΦ : Integrable Φ)
    (hΨ : Integrable Ψ)
    (h : ∀ (a : {b // b ∉ S} → ℝ) (z : cocycles ℤ e (k + 1)),
      ∫ ξ : {b // b ∈ S} → ℝ, Φ ((glue S ξ a, z) : Configuration e r k) =
        ∫ ξ : {b // b ∈ S} → ℝ, Ψ ((glue S ξ a, z) : Configuration e r k)) :
    ∫ c, Φ c = ∫ c, Ψ c := by
  rw [integral_eq_integral_fluxRep hr hS hΦ, integral_eq_integral_fluxRep hr hS hΨ]
  refine integral_congr_ae ?_
  filter_upwards [(integrable_unfold hr hS hΦ).prod_left_ae,
    (integrable_unfold hr hS hΨ).prod_left_ae] with z hzΦ hzΨ
  rw [integral_unfoldBox_eq S hzΦ, integral_unfoldBox_eq S hzΨ]
  exact integral_congr_ae (ae_of_all _ fun a ↦ h a z)


end Integral

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

open scoped Classical in
/-- **The imaginary contour shift on the links of `S`** ([LP1, eq:diag-contour-identity],
bosonic part). Let
`H (A, z)` be entire in the complex potential `A`, with, for every potential `a` off `S` and
every flux `z`, an integrable majorant `G` in the `S`-coordinates on the strip between `ℝ^S` and
`ℝ^S - iδ`. If `Φ (A, z) = H (A, z)` and `Ψ (A, z) = H (A - iδ, z)` for real `A`, `δ` supported
in `S`, then `∫ Φ = ∫ Ψ`. -/
theorem integral_eq_integral_shift (hr : 0 < r) {S : Finset (CubicalCell X ι k)}
    (hS : IsFreeOn e S) (δ : CubicalCell X ι k → ℝ)
    {H : (CubicalCell X ι k → ℂ) → cocycles ℤ e (k + 1) → E}
    (hH : ∀ z, Differentiable ℂ fun A ↦ H A z)
    (hmaj : ∀ (a : {b // b ∉ S} → ℝ) (z : cocycles ℤ e (k + 1)),
      ∃ G : ({b // b ∈ S} → ℝ) → ℝ, Integrable G ∧ ∀ ξ y : {b // b ∈ S} → ℝ,
        (∀ b : {b // b ∈ S}, y b ∈ uIcc 0 (-δ b)) →
          ‖H (fun c ↦ (glue S ξ a c : ℂ) + (glue S y 0 c : ℂ) * Complex.I) z‖ ≤ G ξ)
    {Φ Ψ : Configuration e r k → E} (hΦ : Integrable Φ) (hΨ : Integrable Ψ)
    (hΦH : ∀ (A : CubicalCell X ι k → ℝ) (z : cocycles ℤ e (k + 1)),
      Φ ((A, z) : Configuration e r k) = H (fun b ↦ (A b : ℂ)) z)
    (hΨH : ∀ (A : CubicalCell X ι k → ℝ) (z : cocycles ℤ e (k + 1)),
      Ψ ((A, z) : Configuration e r k) =
      H (fun b ↦ (A b : ℂ) - (δ b : ℂ) * Complex.I) z)
    (hδ : ∀ b ∉ S, δ b = 0) :
    ∫ c, Φ c = ∫ c, Ψ c := by
  refine integral_eq_of_forall_integral_glue_eq hr hS hΦ hΨ fun a z ↦ ?_
  obtain ⟨G, hG, hb⟩ := hmaj a z
  set F : ({b // b ∈ S} → ℂ) → E := fun ζ ↦
    H (fun c ↦ if h : c ∈ S then ζ ⟨c, h⟩ else (a ⟨c, h⟩ : ℂ)) z with hF
  have hFd : Differentiable ℂ F := (hH z).comp (differentiable_pi.2 fun c ↦ by
    by_cases h : c ∈ S
    · simp only [h, dite_true]
      exact differentiable_apply _
    · simp only [h, dite_false]
      exact differentiable_const _)
  have hglue : ∀ (ξ y : {b // b ∈ S} → ℝ),
      (fun c ↦ (glue S ξ a c : ℂ) + (glue S y 0 c : ℂ) * Complex.I) =
        fun c ↦ if h : c ∈ S then (ξ ⟨c, h⟩ : ℂ) + (y ⟨c, h⟩ : ℂ) * Complex.I
          else (a ⟨c, h⟩ : ℂ) := by
    intro ξ y
    ext c
    by_cases h : c ∈ S
    · simp [h, glue_apply_of_mem]
    · simp [h, glue_apply_of_notMem]
  have h0 : ∀ ξ : {b // b ∈ S} → ℝ, Φ ((glue S ξ a, z) : Configuration e r k) =
      F fun b ↦ (ξ b : ℂ) := by
    intro ξ
    rw [hΦH, hF]
    congr 1
    ext c
    by_cases h : c ∈ S
    · simp [h, glue_apply_of_mem]
    · simp [h, glue_apply_of_notMem]
  have h1 : ∀ ξ : {b // b ∈ S} → ℝ, Ψ ((glue S ξ a, z) : Configuration e r k) =
      F fun b ↦ (ξ b : ℂ) + ((-δ b : ℝ) : ℂ) * Complex.I := by
    intro ξ
    rw [hΨH, hF]
    congr 1
    ext c
    by_cases h : c ∈ S
    · simp [h, glue_apply_of_mem, sub_eq_add_neg]
    · simp [h, glue_apply_of_notMem, hδ c h]
  simp_rw [h0, h1]
  refine (Complex.integral_add_I_smul_eq hFd (fun b ↦ -δ b) hG fun ξ y hy ↦ ?_).symm
  have h := hb ξ y hy
  rw [hglue] at h
  convert h using 2

end Shift

end AbelianGauge
