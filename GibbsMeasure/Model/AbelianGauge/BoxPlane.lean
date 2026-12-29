/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxOuter

/-!
# The elimination of the outer planes in a box, on every torus

The outer-plane steps of [LP1, §8.3] on the integrands of a box `B` of `ℤ^{n+1}`, chosen once on
`ℤ^{n+1}` and valid on every torus injective on the box (with background agreeing with `τ₀` on
the links based in the box):

* `BoxReducesTo y y' L`: in every tilted law of every such torus, `y` and `y'` differ by at most
  the outer error of the torus readings of the box outer polynomials `L`, whenever the a priori
  bounds hold for them (`BoxReducesTo.refl`, `BoxReducesTo.trans`, `BoxReducesTo.of_boxEquiv`);
* `exists_boxSelected` ([LP1, §8.2, eq:diag-lowest-plane-charge]): the character expansion of a
  box integrand and its gauge selection, on `ℤ^{n+1}`: on every torus only the selected terms
  contribute, and their photon exponents have the divergence of their fermion charge;
* `boxLayerHeight`, `boxPeriod`, `eq_of_layerHeight_eq`: the layer heights of `ℤ^{n+1}` modulo a
  period larger than the box do not wrap;
* `exists_plaquette_boxLinks`: the electric plaquettes of the torus image of spatial box links;
* `boxSlabFields`, `boxSlabLinks`: the fields and the coefficient links of a slab of planes at a
  depth; `exists_boxFields_of_subset`: enlarging the coefficient links;
* `exists_boxEquiv_thinLayers_down` (the downward maps of a whole plane), and
  `exists_boxEquiv_planeUp`, `exists_boxEquiv_planeDown`: the thick layer of the lowest (highest)
  plane of a slab removed in the box, with the same functional on every torus.

The eliminations of the outer planes are `exists_boxReducesTo_lowestPlane` and
`exists_boxReducesTo_highestPlane` (`Model/AbelianGauge/BoxPlaneStep`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.2–§8.3 and the proof of thm:diag-polynomial-reduction (the fixed support boxes of the
  volume transport).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-! ### Reductions on every torus -/

section Reduce

variable (r) in
/-- **The torus data of a box outer polynomial**: the torus reading of the polynomial and the
torus reading of its real shift `(2π/r) κ`. -/
def pushOuter {X : Type*} [AddCommGroup X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X)
    (x : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)) :
    (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) ×
      (CubicalCell X (Fin (n + 1)) 1 → ℝ) :=
  (boxIntegrand p x.1, intShift r (boxPush B p x.2))

/-- **A box integrand reduces to another up to the outer errors of box outer polynomials `L`**, on
every torus injective on the box whose background agrees with `τ₀` on the links based in the box:
in every tilted law, `|μ^t(y) - μ^t(y')| ≤ ∑ (e^{t Cₓ} - 1) B(Pₓ)` whenever `B` satisfies the
a priori bounds ([LP1, eq:diag-polynomial-apriori]) on the torus readings `Pₓ` of `L`. -/
def BoxReducesTo [LinearOrder (BoxSpinor B s)]
    (y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B →
    (∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b) → 0 < r →
    ∀ (cV : AddMonoidAlgebra ℂ (CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)) (t : ℝ), 0 ≤ t →
      ∀ Bd, AprioriBound p γ w ρ M τ r cV t Bd (L.map (pushOuter r p)) →
        ‖tiltedValue p γ w ρ M τ r cV t (boxIntegrand p y) -
          tiltedValue p γ w ρ M τ r cV t (boxIntegrand p y')‖ ≤
          outerError p r cV t Bd (L.map (pushOuter r p))

variable [LinearOrder (BoxSpinor B s)]

theorem BoxReducesTo.refl
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    BoxReducesTo γ w ρ M τ₀ y y [] :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by simp [outerError]

variable {γ w ρ M τ₀} in
theorem BoxReducesTo.trans
    {y y' y'' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    {L L' : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))}
    (h : BoxReducesTo γ w ρ M τ₀ y y' L) (h' : BoxReducesTo γ w ρ M τ₀ y' y'' L') :
    BoxReducesTo γ w ρ M τ₀ y y'' (L ++ L') := by
  intro X _ _ _ _ p τ hp hτ hr cV t ht Bd hB
  rw [List.map_append] at hB ⊢
  rw [outerError_append]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (h X p τ hp hτ hr cV t ht Bd fun x hx ↦ hB x (List.mem_append_left _ hx))
    (h' X p τ hp hτ hr cV t ht Bd fun x hx ↦ hB x (List.mem_append_right _ hx)))

variable {γ w ρ M τ₀} in
/-- **An exact identity on every torus is a reduction** with no outer polynomial. -/
theorem BoxReducesTo.of_boxEquiv
    {y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (h : BoxEquiv γ w ρ M τ₀ y y') : BoxReducesTo γ w ρ M τ₀ y y' [] := by
  intro X _ _ _ _ p τ hp hτ hr cV t _ _ _
  have hΦm : Measurable fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom cV)
        (fieldStrength _ r 1 c) :=
    (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
      cV)).continuous.measurable.comp measurable_fieldStrength
  rw [tiltedValue, tiltedValue, h X p τ hp hτ hr _ hΦm
    ⟨_, fun c ↦ BoundedContinuousFunction.norm_coe_le_norm _ _⟩, sub_self, norm_zero]
  simp [outerError]

end Reduce

/-! ### The selected expansion of a box integrand -/

section Selected

variable {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}

omit [Fintype s] [DecidableEq s] in
/-- A link cochain supported at depth `1` of the box has no divergence off the box. -/
theorem codiff_eq_zero_of_notMem {k : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ}
    (hk : ∀ b, k b ≠ 0 → IsInnerIn B 1 b.site) {x : Fin (n + 1) → ℤ} (hx : x ∉ B) :
    codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 k (vertexEquiv x) =
      0 := by
  rw [codiff_zero_apply]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  have h0 : k (linkEquiv (x, ν)) = 0 := by
    by_contra h
    exact hx (hk _ h).mem
  have h1 : k (linkEquiv (x - (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single ν 1), ν)) = 0 := by
    by_contra h
    refine hx ?_
    have := (hk _ h).add (d := 0) (k := 1) (v := Pi.single ν 1) fun μ ↦ abs_single_le ν μ
    simpa using this.mem
  rw [h0, h1, sub_zero]

variable [LinearOrder (BoxSpinor B s)]

/-- **The selected expansion of a box integrand in basis monomials** ([LP1, §8.2,
eq:diag-lowest-plane-charge]; the gauge selection of [QED3] QED3.tex 31a47c5:3420–3428 and
:3731–3733), on `ℤ^{n+1}`: a box integrand generated by the fields `Q` with coefficients in the
links of `Λ` (based at depth `1`) has finitely many terms `aₐ χ_{kₐ} e_{Sₐ}`, `kₐ` supported in `Λ`
and `Sₐ ⊆ Q`, each with the divergence of its photon exponent equal to the charge of its monomial
at every photon site (`d*kₐ = 𝔮(Sₐ)`), such that on every torus injective on the box, against
every bounded measurable function of the field strength, the box integrand has the functional of
`∑ₐ aₐ χ_{kₐ} e_{Sₐ}` read on the torus. -/
theorem exists_boxSelected_basis (hΛ : ∀ b ∈ Λ, IsInnerIn B 1 b.site)
    {Q : Set (BoxSpinor B s ×ₗ Fin 2)}
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ Q) :
    ∃ (m : ℕ) (k : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
      (S : Fin m → Finset (BoxSpinor B s ×ₗ Fin 2)) (a : Fin m → ℂ),
      (∀ i, k i ∈ supportedIn Λ) ∧ (∀ i, ∀ q ∈ S i, q ∈ Q) ∧
      (∀ i v, codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 (k i)
          (vertexEquiv v) = boxCharge B (S i) v) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c) =
            chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              ∑ i, linkChar p r (boxPush B p (k i)) c •
                map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
                  (a i • (Pi.basisFun ℂ _).ExteriorAlgebra (S i))) := by
  classical
  have hK : ∀ f : BoxLinks n r Λ, (fun c ↦ ((coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
      c).comp (BoxLinks n r Λ).subtype) f) ∈
        Submodule.span ℂ (boxChar B '' (supportedIn Λ : Set _)) := fun f ↦
    mem_span_boxChar (fun b hb ↦ (hΛ b hb).mem) ((mem_linkSubring _ r).1 f.2)
  have hexp := exists_mapRingHom_eq_sum_char (I := BoxSpinor B s ×ₗ Fin 2)
    (R₀ := BoxLinks n r Λ) (boxChar (r := r) B) boxChar_zero boxChar_add
    (fun c ↦ (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c).comp
      (BoxLinks n r Λ).subtype) (supportedIn Λ) hK (Q := Q) (y := y) hy
  refine hexp.elim fun N h ↦ h.elim fun k h ↦ h.elim fun Ψ h ↦ ?_
  have hk := h.1
  have hΨ := h.2.1
  have hy' := h.2.2
  have hk1 (i : Fin N) : ∀ b, k i b ≠ 0 → IsInnerIn B 1 b.site := fun b hb ↦
    hΛ b (by by_contra h; exact hb (hk i b h))
  have hselx : ∃ sel : Finset (Fin N × Finset (BoxSpinor B s ×ₗ Fin 2)), ∀ x,
      x ∈ sel ↔ (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ x.1) x.2 ≠ 0 ∧
        ∀ v, codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 (k x.1)
          (vertexEquiv v) = boxCharge B x.2 v :=
    ⟨Finset.univ.filter fun x ↦
      (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ x.1) x.2 ≠ 0 ∧
        ∀ v, codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 (k x.1)
          (vertexEquiv v) = boxCharge B x.2 v,
      fun x ↦ by rw [Finset.mem_filter, and_iff_right (Finset.mem_univ x)]⟩
  refine hselx.elim fun sel hsel ↦ ?_
  refine ⟨sel.card, fun i ↦ k (sel.equivFin.symm i).1.1, fun i ↦ (sel.equivFin.symm i).1.2,
    fun i ↦ (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.repr
      (Ψ (sel.equivFin.symm i).1.1) (sel.equivFin.symm i).1.2,
    fun i ↦ hk _, fun i q hq ↦ ?_, fun i v ↦ ((hsel _).1 (sel.equivFin.symm i).2).2 v,
    fun X _ _ _ _ p τ hp hr Φ hΦm hΦb ↦ ?_⟩
  · have hm := (hsel _).1 (sel.equivFin.symm i).2
    exact (mem_adjoin_iff_forall_repr (b := Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2))).1 (hΨ _) _
      hm.1 hq
  -- the torus
  refine hΦb.elim fun C hC ↦ ?_
  have htermx : ∃ term : Fin N × Finset (BoxSpinor B s ×ₗ Fin 2) →
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ), ∀ x c,
      term x c = Φ (fieldStrength _ r 1 c) • (linkChar p r (boxPush B p (k x.1)) c •
        map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
          ((Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ x.1) x.2 •
            (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra x.2)) :=
    ⟨_, fun _ _ ↦ rfl⟩
  refine htermx.elim fun term hterm ↦ ?_
  have hint (x : Fin N × Finset (BoxSpinor B s ×ₗ Fin 2)) :
      Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
        (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) * term x c))
          (maxwellMeasure p r) := by
    have h' : term x = fun c ↦ (Φ (fieldStrength _ r 1 c) *
        linkChar p r (boxPush B p (k x.1)) c) •
          map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
            ((Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ x.1) x.2 •
              (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra x.2) := by
      funext c
      rw [hterm, smul_smul]
    rw [h']
    refine integrable_berezin_smul p γ w ρ M τ hr (hΦm.mul (measurable_linkChar p r _))
      (C := C * 1) (fun c ↦ ?_) _
    rw [Pi.mul_apply, norm_mul, norm_linkChar]
    exact mul_le_mul_of_nonneg_right (hC c) zero_le_one
  have hzero (x : Fin N × Finset (BoxSpinor B s ×ₗ Fin 2)) (hx : x ∉ sel) :
      chamberFunctional p γ w ρ M τ r (term x) = 0 := by
    refine (map_extendByZero_basis (R := ℂ) (boxGen_injective p hp) x.2).elim fun u hu ↦ ?_
    have hsplit : term x =
        ((Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ x.1) x.2 * u) •
          fun c ↦ Φ (fieldStrength _ r 1 c) • (linkChar p r (boxPush B p (k x.1)) c •
            (Pi.basisFun ℂ _).ExteriorAlgebra (x.2.map ⟨boxGen p, boxGen_injective p hp⟩)) := by
      funext c
      rw [hterm, Pi.smul_apply, map_smul, hu]
      simp only [smul_smul]
      congr 1
      ring
    rw [hsplit, chamberFunctional_smul]
    rw [hsel] at hx
    simp only [not_and_or, not_not, not_forall] at hx
    rcases hx with h0 | ⟨v, hv⟩
    · rw [h0, zero_mul, zero_mul]
    · have hvB : v ∈ B := by
        by_contra hvB
        exact hv (by rw [codiff_eq_zero_of_notMem (hk1 x.1) hvB,
          boxCharge_eq_zero_of_notMem _ hvB])
      refine mul_eq_zero_of_right _ (chamberFunctional_basis_eq_zero p γ w ρ M τ hr Φ _ _
        (x₀ := p v) ?_)
      rw [codiff_boxPush hp (hk1 x.1), boxPush_apply_of_mem hp _ hvB _ rfl,
        fieldCharge_map_boxGen p hp _ hvB]
      exact hv
  have hexp : (fun c ↦ Φ (fieldStrength _ r 1 c) •
      boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c) =
      fun c ↦ ∑ x : Fin N × Finset (BoxSpinor B s ×ₗ Fin 2), term x c := by
    funext c
    rw [boxIntegrand, mapRingHom_mapRingHom, hy' (torusComap p c), map_sum, Finset.smul_sum,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← linkChar_boxPush p hp,
      ← (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.sum_repr (Ψ i), map_sum,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [hterm]
  have hsum : (fun c ↦ Φ (fieldStrength _ r 1 c) • ∑ i, linkChar p r
      (boxPush B p (k (sel.equivFin.symm i).1.1)) c •
        map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
          ((Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra.repr
            (Ψ (sel.equivFin.symm i).1.1) (sel.equivFin.symm i).1.2 •
              (Pi.basisFun ℂ (BoxSpinor B s ×ₗ Fin 2)).ExteriorAlgebra
                (sel.equivFin.symm i).1.2)) =
      fun c ↦ ∑ x ∈ sel, term x c := by
    funext c
    rw [Finset.smul_sum, ← Finset.sum_coe_sort sel,
      ← Equiv.sum_comp sel.equivFin.symm (fun x : sel ↦ term x.1 c)]
    exact Finset.sum_congr rfl fun i _ ↦ (hterm _ _).symm
  rw [hexp, chamberFunctional_sum p γ w ρ M τ r Finset.univ _ fun x _ ↦ hint x, hsum,
    chamberFunctional_sum p γ w ρ M τ r sel _ fun x _ ↦ hint x]
  exact (Finset.sum_subset (Finset.subset_univ sel) fun x _ hx ↦ hzero x hx).symm

/-- **The selected expansion of a box integrand** ([LP1, §8.2, eq:diag-lowest-plane-charge]), on
`ℤ^{n+1}`: a box integrand generated by the fields `Q` with coefficients in the links of `Λ`
(based at depth `1`) has finitely many terms `χ_{kₐ} Ψₐ`, `kₐ` supported in `Λ` and `Ψₐ`
generated by `Q`, whose photon exponents have no divergence at the photon sites without fields of
`Q`, such that on every torus injective on the box, against every bounded measurable function of
the field strength, the box integrand has the functional of `∑ₐ χ_{kₐ} Ψₐ` read on the torus
(`exists_boxSelected_basis` with `Ψₐ = aₐ e_{Sₐ}`). -/
theorem exists_boxSelected (hΛ : ∀ b ∈ Λ, IsInnerIn B 1 b.site)
    {Q : Set (BoxSpinor B s ×ₗ Fin 2)}
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ Q) :
    ∃ (m : ℕ) (k : Fin m → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin m → ExteriorAlgebra ℂ (BoxSpinor B s ×ₗ Fin 2 → ℂ)),
      (∀ a, k a ∈ supportedIn Λ) ∧
      (∀ a, Ψ a ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)) '' Q)) ∧
      (∀ a x, (∀ q ∈ Q, (ofLex q).1.1.1.1 ≠ x) →
        codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 (k a)
          (vertexEquiv x) = 0) ∧
      ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
        [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
        (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B → 0 < r →
        ∀ Φ : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ,
          Measurable (fun c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 ↦
            Φ (fieldStrength _ r 1 c)) →
          (∃ C, ∀ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
            ‖Φ (fieldStrength _ r 1 c)‖ ≤ C) →
          chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c) =
            chamberFunctional p γ w ρ M τ r (fun c ↦ Φ (fieldStrength _ r 1 c) •
              ∑ a, linkChar p r (boxPush B p (k a)) c •
                map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ a)) := by
  refine (exists_boxSelected_basis γ w ρ M hΛ hy).elim fun m h ↦ h.elim fun k h ↦
    h.elim fun S h ↦ h.elim fun a h ↦ ⟨m, k, fun i ↦ a i • (Pi.basisFun ℂ _).ExteriorAlgebra (S i),
      h.1, fun i ↦ Subalgebra.smul_mem _ (basis_mem_adjoin _ fun q hq ↦ h.2.1 i q hq) _,
      fun i x hx ↦ ?_, h.2.2.2⟩
  rw [h.2.2.1 i x]
  exact Finset.sum_eq_zero fun q hq ↦
    absurd (Finset.mem_filter.1 hq).2 (hx q (h.2.1 i q (Finset.mem_filter.1 hq).1))

end Selected

/-! ### Heights in a box -/

section Heights

variable (n) in
/-- **The layer heights of `ℤ^{n+1}` modulo `N`**: `v ↦ (2n + 2) v_μ`. -/
def boxLayerHeight (N : ℕ) (μ : Fin (n + 1)) : (Fin (n + 1) → ℤ) →+ ZMod N :=
  (Int.castAddHom (ZMod N)).comp ((2 * n + 2 : ℤ) • Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ)

theorem boxLayerHeight_apply (N : ℕ) (μ : Fin (n + 1)) (v : Fin (n + 1) → ℤ) :
    boxLayerHeight n N μ v = (((2 * n + 2) * v μ : ℤ) : ZMod N) := by
  simp [boxLayerHeight]

/-- **Layer heights do not wrap** modulo `(2n + 2) M` between planes closer than `M`. -/
theorem eq_of_layerHeight_eq {M : ℕ} {a b : ℤ} (h : |b - a| < M)
    (hab : (((2 * n + 2) * a : ℤ) : ZMod ((2 * n + 2) * M)) =
      (((2 * n + 2) * b : ℤ) : ZMod ((2 * n + 2) * M))) : a = b := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hab
  have h' : ((2 * n + 2 : ℤ)) * M ∣ (2 * n + 2) * (b - a) := by
    rw [mul_sub]
    exact_mod_cast hab
  have hM := (mul_dvd_mul_iff_left (by positivity : (2 * n + 2 : ℤ) ≠ 0)).1 h'
  have := Int.eq_zero_of_abs_lt_dvd hM h
  linarith

variable (B) in
/-- **A period for the planes of a box**: larger than every distance between the photon sites of
`B` and the planes `lo, …, lo + ℓ`. -/
def boxPeriod (μ : Fin (n + 1)) (lo : ℤ) (ℓ : ℕ) : ℕ :=
  2 * (B.sup fun x ↦ (x μ).natAbs) + lo.natAbs + ℓ + 3

theorem abs_sub_lt_boxPeriod (μ : Fin (n + 1)) (lo : ℤ) (ℓ : ℕ) {x : Fin (n + 1) → ℤ}
    (hx : x ∈ B) {i : ℤ} (hi : lo ≤ i) (hi' : i ≤ lo + ℓ) :
    |x μ - i| < (boxPeriod B μ lo ℓ : ℤ) := by
  have hx' : (x μ).natAbs ≤ B.sup fun x ↦ (x μ).natAbs :=
    Finset.le_sup (f := fun x ↦ (x μ).natAbs) hx
  have h1 : |x μ| ≤ ((B.sup fun x ↦ (x μ).natAbs : ℕ) : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hx'
  have h2 : |lo| = (lo.natAbs : ℤ) := Int.abs_eq_natAbs lo
  rw [boxPeriod]
  push_cast
  rw [abs_lt]
  constructor <;> cases abs_le.1 h1 <;> cases abs_le.1 (le_of_eq h2) <;> linarith [abs_nonneg lo,
    le_abs_self lo, neg_abs_le lo]

theorem two_le_boxPeriod (μ : Fin (n + 1)) (lo : ℤ) (ℓ : ℕ) : 2 ≤ boxPeriod B μ lo ℓ := by
  rw [boxPeriod]
  omega

end Heights

/-! ### Distinguished plaquettes of the torus image of box links -/

section Plaquettes

variable {X : Type*} [AddCommGroup X] [DecidableEq X] {p : (Fin (n + 1) → ℤ) →+ X}

/-- **The electric plaquettes of the torus image of spatial box links** ([LP1, §8.3]): for a set
`S` of links of `ℤ^{n+1}` transverse to `μ`, based at depth `1` in the box, none of them the
parallel of another one step along `μ`, each torus image `b` of a link of `S` spans with `μ` a
plaquette on which an integer cochain supported on the image of `S` has the coboundary `± u_b`. -/
theorem exists_plaquette_boxLinks (hp : Set.InjOn p B) (hn : 0 < n) (μ : Fin (n + 1))
    (S : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hS : ∀ b ∈ S, (linkEquiv.symm b).2 ≠ μ ∧ IsInnerIn B 1 b.site)
    (hS' : ∀ b ∈ S, ∀ b' ∈ S, b'.site ≠ b.site + Pi.single μ 1) :
    ∃ (σS : CubicalCell X (Fin (n + 1)) 1 → CubicalCell X (Fin (n + 1)) 2)
      (sS : CubicalCell X (Fin (n + 1)) 1 → ℤ),
      (∀ b ∈ S.image (fun b ↦ (⟨p b.site, b.dirs⟩ : CubicalCell X (Fin (n + 1)) 1)),
        sS b ≠ 0) ∧
      ∀ u : CubicalCell X (Fin (n + 1)) 1 → ℤ,
        (∀ b ∉ S.image (fun b ↦ (⟨p b.site, b.dirs⟩ : CubicalCell X (Fin (n + 1)) 1)),
          u b = 0) →
        ∀ b ∈ S.image (fun b ↦ (⟨p b.site, b.dirs⟩ : CubicalCell X (Fin (n + 1)) 1)),
          coboundary (fun ν ↦ p (Pi.single ν 1)) 1 u (σS b) = sS b * u b := by
  classical
  have h01 : (⟨0, by omega⟩ : Fin (n + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.2 zero_lt_one
  refine ⟨fun b ↦ if h : (linkEquiv.symm b).2 < μ then
      plaquetteEquiv ((linkEquiv.symm b).1, ⟨((linkEquiv.symm b).2, μ), h⟩)
    else if h' : μ < (linkEquiv.symm b).2 then
      plaquetteEquiv ((linkEquiv.symm b).1, ⟨(μ, (linkEquiv.symm b).2), h'⟩)
    else plaquetteEquiv ((linkEquiv.symm b).1, ⟨(_, _), h01⟩),
    fun b ↦ if (linkEquiv.symm b).2 < μ then 1 else -1, fun b _ ↦ by
      dsimp only
      split_ifs <;> decide, fun u hu b hb ↦ ?_⟩
  obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.1 hb
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b₀
  have hν : ν ≠ μ := by
    have h := (hS _ hb₀).1
    rwa [Equiv.symm_apply_apply] at h
  have hx1 : IsInnerIn B 1 x := (hS _ hb₀).2
  have himg : (⟨p (linkEquiv (x, ν)).site, (linkEquiv (x, ν)).dirs⟩ :
      CubicalCell X (Fin (n + 1)) 1) = linkEquiv (p x, ν) := rfl
  rw [himg]
  simp only [Equiv.symm_apply_apply]
  have htemp (y : X) : u (linkEquiv (y, μ)) = 0 := hu _ fun h ↦ by
    obtain ⟨b₁, hb₁, he⟩ := Finset.mem_image.1 h
    obtain ⟨⟨x₁, ν₁⟩, rfl⟩ := linkEquiv.surjective b₁
    have hd := congrArg (fun c : CubicalCell X (Fin (n + 1)) 1 ↦ (linkEquiv.symm c).2) he
    rw [show (⟨p (linkEquiv (x₁, ν₁)).site, (linkEquiv (x₁, ν₁)).dirs⟩ :
      CubicalCell X (Fin (n + 1)) 1) = linkEquiv (p x₁, ν₁) from rfl] at hd
    simp only [Equiv.symm_apply_apply] at hd
    have h1 := (hS _ hb₁).1
    rw [Equiv.symm_apply_apply] at h1
    exact h1 hd
  have hpar : u (linkEquiv (p x + p (Pi.single μ 1), ν)) = 0 := hu _ fun h ↦ by
    obtain ⟨b₁, hb₁, he⟩ := Finset.mem_image.1 h
    have hs := congrArg CubicalCell.site he
    simp only [linkEquiv_apply] at hs
    have hmem : x + Pi.single μ 1 ∈ B := hx1 _ fun μ' ↦ abs_single_le μ μ'
    rw [← map_add] at hs
    exact hS' _ hb₀ _ hb₁ (hp (hS _ hb₁).2.mem hmem hs)
  rcases lt_or_gt_of_ne hν with hlt | hgt
  · rw [dite_eq_left hlt, ite_eq_left hlt, coboundary_one_apply, htemp, hpar, htemp]
    ring
  · rw [dite_eq_right (not_lt.2 hgt.le), dite_eq_left hgt, ite_eq_right (not_lt.2 hgt.le),
      coboundary_one_apply, htemp, htemp, hpar]
    ring

end Plaquettes

/-! ### Slabs of a box -/

section Slab

variable (B s) in
/-- **The box fields of the slab `lo, …, lo + ℓ`** at depth `D`. -/
def boxSlabFields (μ : Fin (n + 1)) (lo : ℤ) (ℓ D : ℕ) : Set (BoxSpinor B s ×ₗ Fin 2) :=
  {q | lo ≤ (ofLex q).1.1.1.1 μ ∧ (ofLex q).1.1.1.1 μ ≤ lo + ℓ ∧
    IsInnerIn B D (ofLex q).1.1.1.1}

variable (B) in
/-- **The box links of the slab `lo, …, lo + ℓ`** at depth `D`: the links based at depth `D` in
the planes of the slab, except the temporal links leaving its top plane. -/
def boxSlabLinks (μ : Fin (n + 1)) (lo : ℤ) (ℓ D : ℕ) :
    Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) :=
  {b | lo ≤ b.site μ ∧ b.site μ ≤ lo + ℓ ∧ (b.site μ = lo + ℓ → (linkEquiv.symm b).2 ≠ μ) ∧
    IsInnerIn B D b.site}

omit [Fintype s] [DecidableEq s] in
theorem boxSlabLinks_mono {μ : Fin (n + 1)} {lo : ℤ} {ℓ D D' : ℕ} (h : D' ≤ D) :
    boxSlabLinks B μ lo ℓ D ⊆ boxSlabLinks B μ lo ℓ D' :=
  fun _ hb ↦ ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.mono h⟩

omit [Fintype s] [DecidableEq s] in
theorem boxLinks_mono {Λ Λ' : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    (h : Λ ⊆ Λ') : BoxLinks n r Λ ≤ BoxLinks n r Λ' :=
  fun _ hf ↦ linkPolynomialsOn_mono _ r h hf

omit [DecidableEq s] in
/-- **Relaxing the coefficient links** of a box integrand to a larger set of links. -/
theorem exists_boxFields_of_subset {Λ Λ' : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    (h : Λ ⊆ Λ') {Q : Set (BoxSpinor B s ×ₗ Fin 2)}
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ Q) :
    ∃ y' ∈ boxFields B s Λ' Q, mapRingHom (BoxLinks n r Λ').subtype y' =
      mapRingHom (BoxLinks n r Λ).subtype y := by
  have hc : (BoxLinks n r Λ').subtype.comp (Subring.inclusion (boxLinks_mono (r := r) h)) =
      (BoxLinks n r Λ).subtype :=
    RingHom.ext fun x ↦ Subring.coe_inclusion (boxLinks_mono (r := r) h) x
  exact ⟨mapRingHom (Subring.inclusion (boxLinks_mono (r := r) h)) y,
    mapRingHom_mem_adjoin _ hy, (mapRingHom_mapRingHom _ _ y).trans
      (congrArg (fun σ ↦ mapRingHom σ y) hc)⟩

variable [LinearOrder (BoxSpinor B s)] {M} {τ₀} {γ w ρ}

/-- **The upward maps of the thick layer of the lowest plane of a slab in the box**, on every
torus at once ([LP1, §8.3], step 1 of the lowest-plane elimination): a box integrand of the slab
`lo, …, lo + ℓ + 1` at depth `d + 4n + 5` whose coefficient links contain those of the plane `lo`
at depth `D ≤ d + 1` has a box integrand of the slab `lo + 1, …, lo + ℓ + 1` at depth `d + 1`
with the same coefficient links and the same functional on every torus. -/
theorem exists_boxEquiv_planeUp
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (μ : Fin (n + 1)) (lo : ℤ) (ℓ : ℕ)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)) (D : ℕ)
    (hΛ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site μ = lo →
      IsInnerIn B D b.site → b ∈ Λ) (d : ℕ) (hD : D ≤ d + 1)
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ (boxSlabFields B s μ lo (ℓ + 1) (d + 4 * n + 5))) :
    ∃ y' ∈ boxFields B s Λ (boxSlabFields B s μ (lo + 1) ℓ (d + 1)),
      BoxEquiv γ w ρ M τ₀ (mapRingHom (BoxLinks n r Λ).subtype y)
        (mapRingHom (BoxLinks n r Λ).subtype y') := by
  have hP := two_le_boxPeriod (B := B) μ lo (ℓ + 1)
  have hN : 3 ≤ (2 * n + 2) * boxPeriod B μ lo (ℓ + 1) := by nlinarith
  have hnw : ∀ x ∈ B, ∀ i : ℤ, lo ≤ i → i ≤ lo + (ℓ + 1 : ℕ) →
      boxLayerHeight n ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)) μ x =
        (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) → x μ = i := by
    intro x hx i hi hi' he
    rw [boxLayerHeight_apply] at he
    exact eq_of_layerHeight_eq (by
      rw [abs_sub_comm]
      exact abs_sub_lt_boxPeriod μ lo (ℓ + 1) hx hi hi') he
  have hW : (((2 * n + 2) * lo : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) ∈
      {w | ∃ i : ℤ, lo ≤ i ∧ i ≤ lo + (ℓ + 1 : ℕ) ∧
        w = (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)))} :=
    ⟨lo, le_rfl, by omega, rfl⟩
  have hW' : (((2 * n + 2) * lo : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) +
      ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) ∈
      {w | ∃ i : ℤ, lo ≤ i ∧ i ≤ lo + (ℓ + 1 : ℕ) ∧
        w = (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)))} :=
    ⟨lo + 1, by omega, by omega, by push_cast; ring⟩
  have hy' : y ∈ boxFields B s Λ {q | boxLayerHeight n ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)) μ
      (ofLex q).1.1.1.1 ∈ {w | ∃ i : ℤ, lo ≤ i ∧ i ≤ lo + (ℓ + 1 : ℕ) ∧
        w = (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)))} ∧
      IsInnerIn B (d + 2 * (2 * n + 2) + 1) (ofLex q).1.1.1.1} :=
    boxFields_mono (fun q hq ↦ by exact ⟨⟨_, hq.1, hq.2.1, boxLayerHeight_apply _ μ _⟩,
      hq.2.2.mono (by omega)⟩) hy
  refine (exists_boxEquiv_thinLayers_up M τ₀ hγ hw hρ hN _ μ (boxLayerHeight_apply _ μ)
    (natCast_ne_zero_of_two_le hP) _ _ hW hW' Λ D (fun b hb hb' ↦ hΛ b
      (hnw _ hb'.mem lo le_rfl (by omega) hb) hb') (2 * n + 2) d hD hy').elim fun y' hy'' ↦
    ⟨y', boxFields_mono (fun q hq ↦ ?_) hy''.1, hy''.2⟩
  obtain ⟨⟨i, hi, hi', he⟩, hthin, hin⟩ := hq
  have hxi := hnw _ hin.mem i hi hi' he
  have hne : (ofLex q).1.1.1.1 μ ≠ lo := fun h ↦ by
    have := hthin (by rw [boxLayerHeight_apply, h])
    have := (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2)).isLt
    omega
  exact ⟨by omega, by push_cast at hi' ⊢; omega, hin⟩

/-- **The first `k` downward thin-layer maps of the plane `h` in the box**, on every torus at
once: a box integrand over the planes `W ∋ h, h - 1` at depth `d + 2k + 1` has a box integrand
over `W` whose fields in the plane `h` lie in the thin layers `< 2n + 2 - k`, at depth `d + 1`,
with the same functional on every torus. -/
theorem exists_boxEquiv_thinLayers_down
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {N : ℕ} (hN : 3 ≤ N) (H : (Fin (n + 1) → ℤ) →+ ZMod N) (μ : Fin (n + 1))
    (hH : ∀ v, H v = (((2 * n + 2) * v μ : ℤ) : ZMod N))
    (hN' : ((2 * n + 2 : ℕ) : ZMod N) ≠ 0) (W : Set (ZMod N)) (h : ZMod N) (hW : h ∈ W)
    (hW' : h - ((2 * n + 2 : ℕ) : ZMod N) ∈ W)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)) (D : ℕ)
    (hΛ : ∀ x ν, H x = h → ν ≠ μ → IsInnerIn B D x → linkEquiv (x, ν) ∈ Λ)
    (hΛ' : ∀ x, H x = h - ((2 * n + 2 : ℕ) : ZMod N) → IsInnerIn B D x → linkEquiv (x, μ) ∈ Λ)
    (k : ℕ) : k ≤ 2 * n + 2 → ∀ (d : ℕ), D ≤ d + 1 →
      ∀ {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)},
      y ∈ boxFields B s Λ {q | H (ofLex q).1.1.1.1 ∈ W ∧
        IsInnerIn B (d + 2 * k + 1) (ofLex q).1.1.1.1} →
      ∃ y' ∈ boxFields B s Λ {q | H (ofLex q).1.1.1.1 ∈ W ∧
          (H (ofLex q).1.1.1.1 = h →
            (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) + k < 2 * n + 2) ∧
          IsInnerIn B (d + 1) (ofLex q).1.1.1.1},
        BoxEquiv γ w ρ M τ₀ (mapRingHom (BoxLinks n r Λ).subtype y)
          (mapRingHom (BoxLinks n r Λ).subtype y') := by
  induction k with
  | zero =>
    intro _ d _ y hy
    refine ⟨y, boxFields_mono (fun q hq ↦ ?_) hy, BoxEquiv.refl γ w ρ M τ₀ _⟩
    refine ⟨hq.1, fun _ ↦ ?_, hq.2.mono (by omega)⟩
    have := (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2)).isLt
    omega
  | succ k ih =>
    intro hk d hD y hy
    have hy' : y ∈ boxFields B s Λ {q | H (ofLex q).1.1.1.1 ∈ W ∧
        IsInnerIn B (d + 2 + 2 * k + 1) (ofLex q).1.1.1.1} :=
      boxFields_mono (fun q hq ↦ by exact ⟨hq.1, hq.2.mono (by omega)⟩) hy
    refine (ih (by omega) (d + 2) (by omega) hy').elim fun y₁ hy₁ ↦ ?_
    have hy₁' : y₁ ∈ boxFields B s Λ {q | H (ofLex q).1.1.1.1 ∈ W ∧
        (H (ofLex q).1.1.1.1 = h →
          (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) < (2 * n + 1 - k) + 1) ∧
        IsInnerIn B (d + 3) (ofLex q).1.1.1.1} :=
      boxFields_mono (fun q hq ↦ by
        exact ⟨hq.1, fun h' ↦ by have := hq.2.1 h'; omega, hq.2.2.mono (by omega)⟩) hy₁.1
    have key := exists_boxEquiv_thinLayer_down M τ₀ hγ hw hρ hN H μ hH hN' W h hW hW' Λ d
      (fun x ν hx hν hx' ↦ hΛ x ν hx hν (hx'.mono hD))
      (fun x hx hx' ↦ hΛ' x hx (hx'.mono hD)) (2 * n + 1 - k) hy₁'
    exact key.elim fun y₂ hy₂ ↦ ⟨y₂, boxFields_mono (fun q hq ↦ by
      exact ⟨hq.1, fun h' ↦ by have := hq.2.1 h'; omega, hq.2.2⟩) hy₂.1,
        BoxEquiv.trans γ w ρ M τ₀ hy₁.2 hy₂.2⟩

/-- **The downward maps of the thick layer of the highest plane of a slab in the box**, on every
torus at once ([LP1, §8.3], step 1 of the highest-plane elimination): a box integrand of the slab
`lo, …, lo + ℓ + 1` at depth `d + 4n + 5` whose coefficient links contain the spatial links of the
plane `lo + ℓ + 1` and the temporal links entering it at depth `D ≤ d + 1` has a box integrand of
the slab `lo, …, lo + ℓ` at depth `d + 1` with the same coefficient links and the same functional
on every torus. -/
theorem exists_boxEquiv_planeDown
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (μ : Fin (n + 1)) (lo : ℤ) (ℓ : ℕ)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)) (D : ℕ)
    (hΛ : ∀ x ν, x μ = lo + (ℓ + 1 : ℕ) → ν ≠ μ → IsInnerIn B D x → linkEquiv (x, ν) ∈ Λ)
    (hΛ' : ∀ x, x μ = lo + ℓ → IsInnerIn B D x → linkEquiv (x, μ) ∈ Λ) (d : ℕ) (hD : D ≤ d + 1)
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ (boxSlabFields B s μ lo (ℓ + 1) (d + 4 * n + 5))) :
    ∃ y' ∈ boxFields B s Λ (boxSlabFields B s μ lo ℓ (d + 1)),
      BoxEquiv γ w ρ M τ₀ (mapRingHom (BoxLinks n r Λ).subtype y)
        (mapRingHom (BoxLinks n r Λ).subtype y') := by
  have hP := two_le_boxPeriod (B := B) μ lo (ℓ + 1)
  have hN : 3 ≤ (2 * n + 2) * boxPeriod B μ lo (ℓ + 1) := by nlinarith
  have hnw : ∀ x ∈ B, ∀ i : ℤ, lo ≤ i → i ≤ lo + (ℓ + 1 : ℕ) →
      boxLayerHeight n ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)) μ x =
        (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) → x μ = i := by
    intro x hx i hi hi' he
    rw [boxLayerHeight_apply] at he
    exact eq_of_layerHeight_eq (by
      rw [abs_sub_comm]
      exact abs_sub_lt_boxPeriod μ lo (ℓ + 1) hx hi hi') he
  have hW : (((2 * n + 2) * (lo + (ℓ + 1 : ℕ)) : ℤ) :
      ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) ∈
      {w | ∃ i : ℤ, lo ≤ i ∧ i ≤ lo + (ℓ + 1 : ℕ) ∧
        w = (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)))} :=
    ⟨lo + (ℓ + 1 : ℕ), by omega, le_rfl, rfl⟩
  have hW' : (((2 * n + 2) * (lo + (ℓ + 1 : ℕ)) : ℤ) :
      ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) -
      ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) ∈
      {w | ∃ i : ℤ, lo ≤ i ∧ i ≤ lo + (ℓ + 1 : ℕ) ∧
        w = (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)))} :=
    ⟨lo + ℓ, by omega, by omega, by push_cast; ring⟩
  have hy' : y ∈ boxFields B s Λ {q | boxLayerHeight n ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)) μ
      (ofLex q).1.1.1.1 ∈ {w | ∃ i : ℤ, lo ≤ i ∧ i ≤ lo + (ℓ + 1 : ℕ) ∧
        w = (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)))} ∧
      IsInnerIn B (d + 2 * (2 * n + 2) + 1) (ofLex q).1.1.1.1} :=
    boxFields_mono (fun q hq ↦ by exact ⟨⟨_, hq.1, hq.2.1, boxLayerHeight_apply _ μ _⟩,
      hq.2.2.mono (by omega)⟩) hy
  have hΛ₂ : ∀ x, boxLayerHeight n ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1)) μ x =
      (((2 * n + 2) * (lo + (ℓ + 1 : ℕ)) : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) -
        ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * boxPeriod B μ lo (ℓ + 1))) →
      IsInnerIn B D x → linkEquiv (x, μ) ∈ Λ := by
    intro x hx hx'
    refine hΛ' x (hnw _ hx'.mem (lo + ℓ) (by omega) (by omega) ?_) hx'
    rw [hx]
    push_cast
    ring
  refine (exists_boxEquiv_thinLayers_down hγ hw hρ hN _ μ (boxLayerHeight_apply _ μ)
    (natCast_ne_zero_of_two_le hP) _ _ hW hW' Λ D (fun x ν hx hν hx' ↦ hΛ x ν
      (hnw _ hx'.mem _ (by omega) le_rfl (by rw [hx])) hν hx')
    hΛ₂ (2 * n + 2) le_rfl d hD hy').elim fun y' hy'' ↦
    ⟨y', boxFields_mono (fun q hq ↦ ?_) hy''.1, hy''.2⟩
  obtain ⟨⟨i, hi, hi', he⟩, hthin, hin⟩ := hq
  have hxi := hnw _ hin.mem i hi hi' he
  have hne : (ofLex q).1.1.1.1 μ ≠ lo + (ℓ + 1 : ℕ) := fun h ↦ by
    have := hthin (by rw [boxLayerHeight_apply, h])
    omega
  exact ⟨by omega, by push_cast at hi' hne ⊢; omega, hin⟩

end Slab

end AbelianGauge
