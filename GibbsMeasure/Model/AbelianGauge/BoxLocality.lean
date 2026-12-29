/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxArrayTilt
public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusPlacement

/-!
# Box integrands are local insertions

A box integrand of [LP1, §8.3] (`boxIntegrand`, the integrands `read i P` of `BoxApriori`) with
coefficients in the link polynomials of a set `Λ` of links of `ℤ^{n+1}` (`BoxLinks n r Λ`) reads,
on a torus `p`, only the link phases of the torus image of `Λ` and the fields over the image of
the box. An even one is therefore a local even insertion (`IsLocalIns`), and with a curvature
character `φ_β` it is the integrand of the a priori bounds [LP1, eq:diag-polynomial-apriori].

* `AbelianGauge.phaseConfig`: a torus configuration with given link phases (zero fluxes).
* `AbelianGauge.eq_of_mem_linkPolynomialsOn`: a polynomial in the links of `Λ` is determined by the
  link field on `Λ`.
* `AbelianGauge.boxIntegrand_congr`: a box integrand with coefficients in `BoxLinks n r Λ` is
  determined by the link field on the torus image of `Λ`.
* `AbelianGauge.boxIns`: an even box integrand as an even insertion;
  `AbelianGauge.isLocalIns_boxIns_of_congr`: if it reads only the link field on `R₁`, it is local
  in `R₁`; `AbelianGauge.isLocalIns_boxIns`: with coefficients in `BoxLinks n r Λ` it is local in
  the torus image of `Λ`, no plaquette, and the chamber sites over the image of the box.
* `AbelianGauge.isLocalIns_bosonIns_char`: a curvature character is local in the plaquettes of its
  support.
* `AbelianGauge.isLocalIns_char_mul_boxIns_boxCells` (**the box integrands of the a priori bounds
  are local in the box**): for a box `B`, links `Λ` and an exponent `β` inside the box `(lo, hi)` of
  a frame, `φ_β · y` is local in the torus images of the cells of the box;
  `AbelianGauge.char_mul_boxIns_apply`: its value is `φ_β(F) • boxIntegrand p y`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3, eq:diag-polynomial-apriori, eq:diag-coarse-center.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm RandomField

namespace AbelianGauge

/-! ### Configurations with given phases -/

section Phase

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ}

/-- **A configuration with the given link phases**: the representative `(θ̃, 0)`, `θ̃` a lift of
`θ` to `ℝ`, with zero integer fluxes. -/
def phaseConfig (θ : CubicalCell X (Fin (n + 1)) 1 → AddCircle r) :
    Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 :=
  ((fun b ↦ (θ b).out, 0) : (CubicalCell X (Fin (n + 1)) 1 → ℝ) ×
    cocycles ℤ (fun μ ↦ p (Pi.single μ 1)) (1 + 1))

theorem phase_phaseConfig (θ : CubicalCell X (Fin (n + 1)) 1 → AddCircle r) :
    phase _ r 1 (phaseConfig p θ) = θ := by
  funext b
  rw [phaseConfig, phase_mk]
  exact QuotientAddGroup.out_eq' (θ b)

theorem linkField_phaseConfig (θ : CubicalCell X (Fin (n + 1)) 1 → AddCircle r) :
    linkField (phaseConfig p θ) = fun b ↦ (θ b).toCircle := by
  funext b
  rw [linkField, phase_phaseConfig]

/-- **A polynomial in the links of `Λ` is determined by the link field on `Λ`.** -/
theorem eq_of_mem_linkPolynomialsOn {Λ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {f : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hf : f ∈ linkPolynomialsOn p r Λ)
    {c c' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    (h : ∀ b ∈ Λ, linkField c b = linkField c' b) : f c = f c' := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨z, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · rfl
    · simp only [h b hb]
    · simp only [h b hb]
  | algebraMap q => rfl
  | add f g _ _ hf hg => simp only [Pi.add_apply, hf, hg]
  | mul f g _ _ hf hg => simp only [Pi.mul_apply, hf, hg]

end Phase

/-! ### Box integrands as local insertions -/

section Box

variable {n : ℕ} {X : Type*} [AddCommGroup X] {B : Finset (Fin (n + 1) → ℤ)} {s : Type*}
  (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ}

/-- **A box integrand with coefficients in the links of `Λ` is determined by the link field on
the torus image of `Λ`.** -/
theorem boxIntegrand_congr {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    (y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ))
    {c c' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    (h : ∀ b ∈ Λ, linkField c ⟨p b.site, b.dirs⟩ = linkField c' ⟨p b.site, b.dirs⟩) :
    boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c =
      boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype y) c' := by
  have key : (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)).comp
        (BoxLinks n r Λ).subtype =
      (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c')).comp
        (BoxLinks n r Λ).subtype := RingHom.ext fun f ↦
    eq_of_mem_linkPolynomialsOn _ ((mem_linkSubring _ _).1 f.2) fun b hb ↦ by
      rw [linkField_comapConfig, linkField_comapConfig]
      exact h b hb
  simp only [boxIntegrand, mapRingHom_mapRingHom, key]

/-- **The torus reading of an even box integrand is even.** -/
theorem boxIntegrand_mem_even
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : Y ∈ CliffordAlgebra.even (0 : QuadraticForm (BoxCoeff n r) _))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p Y c ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 →
        ℂ)) :=
  map_mem_even _ (mapSemilinear_mem_even _ hY)

variable (s r) in
/-- **An even box integrand as an even insertion** of the torus. -/
def boxIns (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (hY : Y ∈ CliffordAlgebra.even (0 : QuadraticForm (BoxCoeff n r) _)) : ConfigEven s p r :=
  fun c ↦ ⟨boxIntegrand p Y c, boxIntegrand_mem_even p hY c⟩

theorem boxIns_apply (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (hY : Y ∈ CliffordAlgebra.even (0 : QuadraticForm (BoxCoeff n r) _))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (boxIns s p r Y hY c : ExteriorAlgebra ℂ _) = boxIntegrand p Y c :=
  rfl

variable [Fintype X] [DecidableEq X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

omit [DecidableEq X] [DecidableEq s] in
/-- **An even box integrand reading only the link field on `R₁` is a local insertion**: local in
`R₁`, in no plaquette, and in the chamber sites over the image of the box. -/
theorem isLocalIns_boxIns_of_congr
    (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (hY : Y ∈ CliffordAlgebra.even (0 : QuadraticForm (BoxCoeff n r) _))
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    (hloc : ∀ c c' : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
      (∀ b ∈ R₁, linkField c b = linkField c' b) → boxIntegrand p Y c = boxIntegrand p Y c') :
    IsLocalIns R₁ ∅ {x | ∃ b ∈ B, x.1 = p b} (boxIns s p r Y hY) := by
  classical
  obtain ⟨N, k, Ψ, hΨ⟩ := boxIntegrand_eq_sum p Y
  -- the coefficients through the phases
  have hΦ (q : CellData n X r) : boxIntegrand p Y (phaseConfig p q.1) =
      ∑ i, (∏ b, ((q.1 b).toCircle : ℂ) ^ k i b) • Ψ i := by
    rw [hΨ]
    simp only [linkChar, linkField_phaseConfig]
  have hrepr (q : CellData n X r) (S) :
      (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (boxIntegrand p Y (phaseConfig p q.1)) S =
        ∑ i, (∏ b, ((q.1 b).toCircle : ℂ) ^ k i b) *
          (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Ψ i) S := by
    rw [hΦ, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hnorm (q : CellData n X r) (i : Fin N) : ‖∏ b, ((q.1 b).toCircle : ℂ) ^ k i b‖ = 1 := by
    simp [norm_zpow, Circle.norm_coe]
  refine ⟨fun q ↦ boxIntegrand p Y (phaseConfig p q.1), fun c ↦ ?_, fun q q' h ↦ ?_,
    fun q ↦ ?_, fun q ↦ boxIntegrand_mem_even p hY _, fun S ↦ ?_,
    ∑ S, ∑ i, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Ψ i) S‖, fun q S ↦ ?_⟩
  · -- the value at a configuration
    refine hloc _ _ fun b _ ↦ ?_
    rw [linkField_phaseConfig]
    rfl
  · -- locality in the links
    refine hloc _ _ fun b hb ↦ ?_
    simp only [linkField_phaseConfig, h.1 b hb]
  · -- the fields lie over the box
    have hrange : ∀ v, Function.ExtendByZero.linearMap ℂ ℂ (boxGen (B := B) (s := s) p) v ∈
        supportSpan ℂ (siteComps (s := s) {x | ∃ b ∈ B, x.1 = p b}) := fun v ↦
      mem_supportSpan.2 fun q' hq' ↦ by
        rw [Function.ExtendByZero.linearMap_apply]
        refine Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ hq' ?_
        rw [← ha]
        exact ⟨(ofLex a).1.1.1.1, (ofLex a).1.1.1.2, rfl⟩
    dsimp only
    rw [boxIntegrand]
    generalize mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
      (torusComap p (phaseConfig p q.1))) Y = x
    induction x using ExteriorAlgebra.induction with
    | algebraMap a => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ _
    | ι v => rw [map_apply_ι]; exact ι_mem_supportAlg (hrange v)
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  · -- measurable coefficients
    have hc (i : Fin N) : Measurable fun q : CellData n X r ↦
        ∏ b, ((q.1 b).toCircle : ℂ) ^ k i b := by
      refine Finset.measurable_prod _ fun b _ ↦ ?_
      have hcont : Continuous fun x : AddCircle r ↦ ((x.toCircle : Circle) : ℂ) ^ k i b :=
        Continuous.zpow₀ (continuous_subtype_val.comp AddCircle.continuous_toCircle) _
          fun x ↦ Or.inl (Circle.coe_ne_zero _)
      exact hcont.measurable.comp ((measurable_pi_apply b).comp measurable_fst)
    simp only [hrepr]
    exact Finset.measurable_sum _ fun i _ ↦ (hc i).mul measurable_const
  · -- bounded coefficients
    dsimp only
    rw [hrepr]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_mul, hnorm, one_mul]
    exact Finset.single_le_sum (f := fun S ↦ ∑ i, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (Ψ i) S‖) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ S)

omit [DecidableEq X] [DecidableEq s] in
/-- **An even box integrand with coefficients in the links of `Λ` is a local insertion**: local in
the torus image of `Λ`, in no plaquette, and in the chamber sites over the image of the box. -/
theorem isLocalIns_boxIns {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    (y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ))
    (hy : mapRingHom (BoxLinks n r Λ).subtype y ∈
      CliffordAlgebra.even (0 : QuadraticForm (BoxCoeff n r) _)) :
    IsLocalIns (torusCell p 1 '' Λ) ∅ {x | ∃ b ∈ B, x.1 = p b}
      (boxIns s p r (mapRingHom (BoxLinks n r Λ).subtype y) hy) :=
  isLocalIns_boxIns_of_congr p _ hy fun _ _ h ↦ boxIntegrand_congr p y fun b hb ↦
    h _ ⟨b, hb, rfl⟩

end Box

/-! ### The integrands of the a priori bounds on a box of a frame -/

section Frame

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s]
  [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

omit [DecidableEq X] [DecidableEq s] in
/-- **A curvature character is local in the plaquettes of its support.** -/
theorem isLocalIns_bosonIns_char (β : CubicalCell X (Fin (n + 1)) 2 →₀ ℝ) :
    IsLocalIns ∅ (β.support : Set (CubicalCell X (Fin (n + 1)) 2)) ∅
      (bosonIns s p r fun F ↦ char β F) :=
  isLocalIns_bosonIns (char β).continuous.measurable (K := 1)
    (fun F ↦ (norm_char_apply β F).le) fun F F' h ↦ by
      rw [char_apply, char_apply, pairing_apply, pairing_apply,
        Finset.sum_congr rfl fun σ hσ ↦ by rw [h σ hσ]]

omit [Fintype X] [DecidableEq X] [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The integrand of the a priori bounds** `φ_β(F) • y`, as an even insertion. -/
theorem char_mul_boxIns_apply (β : CubicalCell X (Fin (n + 1)) 2 →₀ ℝ)
    (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (hY : Y ∈ CliffordAlgebra.even (0 : QuadraticForm (BoxCoeff n r) _))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ((bosonIns s p r (fun F ↦ char β F) * boxIns s p r Y hY) c : ExteriorAlgebra ℂ _) =
      char β (fieldStrength _ r 1 c) • boxIntegrand p Y c := by
  rw [Pi.mul_apply, Subalgebra.coe_mul, bosonIns_apply, ← Algebra.smul_def]
  rfl

omit [DecidableEq X] [DecidableEq s] in
/-- **The integrands of the a priori bounds are local in their box**: for a box `B` of photon
sites, links `Λ` and an exponent `β` inside the box `(lo, hi)` of a frame, the even insertion
`φ_β · y` is local in the torus images of the links and the plaquettes of the box and in the
chamber sites over its points. -/
theorem isLocalIns_char_mul_boxIns_boxCells {α : Type*} {nf : α → Fin (n + 1) → ℤ}
    {lo hi : α → ℤ} {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    (hΛ : Λ ⊆ boxCells nf lo hi 1) (hB : ∀ b ∈ B, vertexEquiv b ∈ boxCells nf lo hi 0)
    {β : CubicalCell X (Fin (n + 1)) 2 →₀ ℝ}
    (hβ : (β.support : Set (CubicalCell X (Fin (n + 1)) 2)) ⊆ torusCell p 2 '' boxCells nf lo hi 2)
    (y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ))
    (hy : mapRingHom (BoxLinks n r Λ).subtype y ∈
      CliffordAlgebra.even (0 : QuadraticForm (BoxCoeff n r) _)) :
    IsLocalIns (torusCell p 1 '' boxCells nf lo hi 1) (torusCell p 2 '' boxCells nf lo hi 2)
      {x | ∃ c ∈ boxCells nf lo hi 0, x.1 = p c.site}
      (bosonIns s p r (fun F ↦ char β F) * boxIns s p r (mapRingHom (BoxLinks n r Λ).subtype y)
        hy) := by
  refine ((isLocalIns_bosonIns_char p β).mul (isLocalIns_boxIns p y hy)).mono ?_ ?_ ?_
  · rintro _ (h | ⟨b, hb, rfl⟩)
    · exact absurd h (Set.notMem_empty _)
    · exact ⟨b, hΛ hb, rfl⟩
  · rintro σ (h | h)
    · exact hβ h
    · exact absurd h (Set.notMem_empty _)
  · rintro x (h | ⟨b, hb, hx⟩)
    · exact absurd h (Set.notMem_empty _)
    · exact ⟨vertexEquiv b, hB b hb, hx⟩

end Frame

end AbelianGauge
