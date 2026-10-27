/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxIsometry

/-!
# The shifted differences of the whole-torus array tilt on the box shifts

On the volume sequence of rectangular tori `ℤ^{n+1} ⧸ Γᵢ` carrying a cell structure, with the
whole-torus array tilt `Vᵢ = arrayTilt … cO` of [LP1, eq:slab-two-arrays], the hypothesis `hC`
([LP1, eq:diag-array-shift-size]) of the volume reductions holds for every box shift, untransported
and transported by every lattice isometry `g`:

* `boxShiftCells B`, `coboundary_intShift_boxPush_ne_zero`: the curl of the torus reading of a box
  shift vanishes off the torus image of a fixed finite set of plaquettes of `ℤ^{n+1}`;
* `exists_l1Norm_shift_arrayTilt_sub_le`, `exists_l1Norm_shift_arrayTilt_sub_le_isometry`: the
  shifted differences of the array tilt are bounded uniformly in `i`, by
  `|boxShiftCells B| |SignedPerm| (∑_β |a_β| |supp β|) (e^{L b} - 1)`
  (`AffineSignedPerm.l1Norm_shift_arrayTilt_sub_le`);
* `IsBoxSlab.exists_twoLayer_norm_sub_le_mul_arrayTilt`,
  `IsBoxSlab.exists_twoLayer_forall_isometry_arrayTilt`: [LP1, thm:diag-polynomial-reduction] for
  the array tilt on the volume sequence, with the a priori bounds `hap`
  ([LP1, eq:diag-polynomial-apriori]) as the one remaining hypothesis on the laws.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.1 (eq:slab-two-arrays), §8.3 (eq:diag-array-shift-size,
  thm:diag-polynomial-reduction).
-/

@[expose] public section

noncomputable section

open Finset CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)}

variable (B) in
/-- **The plaquettes of `ℤ^{n+1}` near the box**: `x + v + [0,1]^I`, `x ∈ B`, `v = 0` or `-e_j`.
The curl of the torus reading of a box shift vanishes off their torus images
(`coboundary_intShift_boxPush_ne_zero`). -/
def boxShiftCells : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2) :=
  (B ×ˢ (univ : Finset (Option (Fin (n + 1)))) ×ˢ
    (univ : Finset (Set.powersetCard (Fin (n + 1)) 2))).image
      fun z ↦ ⟨z.1 + z.2.1.elim 0 (fun j ↦ -Pi.single j 1), z.2.2⟩

theorem mem_boxShiftCells {x : Fin (n + 1) → ℤ} (hx : x ∈ B) (o : Option (Fin (n + 1)))
    (I : Set.powersetCard (Fin (n + 1)) 2) :
    (⟨x + o.elim 0 (fun j ↦ -Pi.single j 1), I⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2) ∈
      boxShiftCells B :=
  mem_image.2 ⟨(x, o, I), mem_product.2 ⟨hx, mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩, rfl⟩

variable {X : Type*} [AddCommGroup X] [DecidableEq X]

/-- **The curl of the torus reading of a box shift lives near the box.** -/
theorem coboundary_intShift_boxPush_ne_zero (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (intShift r (boxPush B p κ)) σ ≠ 0) :
    σ ∈ (boxShiftCells B).image (RandomField.torusCell p 2) := by
  have key : ∀ (z : X) (μ : Fin (n + 1)),
      intShift r (boxPush B p κ) (linkEquiv (z, μ)) ≠ 0 → ∃ x ∈ B, p x = z := fun z μ hz ↦ by
    have h : boxPush B p κ (linkEquiv (z, μ)) ≠ 0 := fun h0 ↦ hz (by
      rw [intShift, h0, Int.cast_zero, mul_zero])
    obtain ⟨x, hx, -⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2⟩
  obtain ⟨⟨y, ⟨μ, ν⟩, h⟩, rfl⟩ := plaquetteEquiv.surjective σ
  rw [coboundary_one_apply _ _ h] at hσ
  have hmem : ∀ x ∈ B, ∀ o : Option (Fin (n + 1)),
      p (x + o.elim 0 (fun j ↦ -Pi.single j 1)) = y →
        plaquetteEquiv (y, ⟨(μ, ν), h⟩) ∈ (boxShiftCells B).image (RandomField.torusCell p 2) :=
    fun x hx o hxo ↦ mem_image.2 ⟨_, mem_boxShiftCells hx o _,
      CubicalCell.ext hxo rfl⟩
  by_cases h1 : intShift r (boxPush B p κ) (linkEquiv (y, μ)) = 0
  · by_cases h2 : intShift r (boxPush B p κ) (linkEquiv (y + p (Pi.single μ 1), ν)) = 0
    · by_cases h3 : intShift r (boxPush B p κ) (linkEquiv (y + p (Pi.single ν 1), μ)) = 0
      · by_cases h4 : intShift r (boxPush B p κ) (linkEquiv (y, ν)) = 0
        · exact absurd (by rw [h1, h2, h3, h4]; ring) hσ
        · obtain ⟨x, hx, hxy⟩ := key y ν h4
          exact hmem x hx none (by simpa using hxy)
      · obtain ⟨x, hx, hxy⟩ := key _ μ h3
        exact hmem x hx (some ν) (by simp [map_add, map_neg, hxy])
    · obtain ⟨x, hx, hxy⟩ := key _ ν h2
      exact hmem x hx (some μ) (by simp [map_add, map_neg, hxy])
  · obtain ⟨x, hx, hxy⟩ := key y μ h1
    exact hmem x hx none (by simpa using hxy)

/-- The torus reading of a box shift is bounded by `|2π/r|` times the mass of the shift on the
box. -/
theorem abs_intShift_boxPush_le (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) (b : CubicalCell X (Fin (n + 1)) 1) :
    |intShift r (boxPush B p κ) b| ≤ |2 * Real.pi / r| * ∑ x ∈ B, ∑ I, |(κ ⟨x, I⟩ : ℝ)| := by
  rw [intShift, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_boxPush_le p κ b) (abs_nonneg _)

/-- The pushed-forward reading of a box shift on the reflected torus is bounded like the shift. -/
theorem abs_isometryShift_le [Fintype X] (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (r : ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) (b : CubicalCell X (Fin (n + 1)) 1) :
    |isometryShift B r p g κ b| ≤ |2 * Real.pi / r| * ∑ x ∈ B, ∑ I, |(κ ⟨x, I⟩ : ℝ)| := by
  rw [isometryShift, LatticeIsometry.pullbackEquiv_symm_apply, abs_mul, abs_orientation, one_mul]
  exact abs_intShift_boxPush_le _ r κ _

/-- **The curl of a transported box shift lives near the transported box.** -/
theorem coboundary_isometryShift_ne_zero [Fintype X] (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (r : ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) {σ : CubicalCell X (Fin (n + 1)) 2}
    (hσ : coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (isometryShift B r p g κ) σ ≠ 0) :
    σ ∈ ((boxShiftCells B).image (RandomField.torusCell (reflectedTorus p g) 2)).image
      (torusIsometry p g).cellMap := by
  rw [isometryShift, LatticeIsometry.coboundary_pullbackEquiv_symm,
    LatticeIsometry.pullbackEquiv_symm_apply] at hσ
  refine mem_image.2 ⟨_, coboundary_intShift_boxPush_ne_zero _ r κ (right_ne_zero_of_mul hσ),
    LatticeIsometry.cellMap_cellInv _ σ⟩

section ArrayTilt

variable {α : Type*} {nf : α → Fin (n + 1) → ℤ} {A : α → ℤ} {W : ℤ}

/-- **The shifted differences of the array tilt for a shift living near the image of a finite set
of plaquettes** ([LP1, eq:diag-array-shift-size]):
`‖V^{[ξ]} - V‖₁ ≤ |T| |SignedPerm| (∑_β |a_β| |supp β|) (e^{L b} - 1)`, `L = ∑_β ‖β‖₁`. -/
theorem l1Norm_shift_arrayTilt_sub_le_of_image {per : α → ℤ}
    [Fintype (torusWallGroup nf A W per)]
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ))
    (ξ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 2 → ℝ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ σ, |ξ σ| ≤ b) {Z : Type*} [DecidableEq
      (CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 2)] (T : Finset Z)
    (q : Z → CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf per) (Fin (n + 1)) 2)
    (hT : ∀ σ, ξ σ ≠ 0 → σ ∈ T.image q) :
    AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β ξ)
        (arrayTilt nf A W per 2 cO) - arrayTilt nf A W per 2 cO) ≤
      T.card * Fintype.card (SignedPerm (Fin (n + 1))) *
        (∑ β ∈ cO.coeff.support, ‖cO.coeff β‖ * β.support.card) *
          (Real.exp ((∑ β ∈ cO.coeff.support, β.sum fun _ x ↦ |x|) * b) - 1) := by
  have hL : ∀ β ∈ cO.coeff.support,
      (β.sum fun _ x ↦ |x|) ≤ ∑ β ∈ cO.coeff.support, β.sum fun _ x ↦ |x| := fun β hβ ↦
    single_le_sum (f := fun β : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ ↦
      β.sum fun _ x ↦ |x|) (fun β _ ↦ Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _) hβ
  have hL0 : 0 ≤ ∑ β ∈ cO.coeff.support, β.sum fun _ x ↦ |x| :=
    sum_nonneg fun β _ ↦ Finsupp.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine (l1Norm_shift_arrayTilt_sub_le 2 cO ξ hb0 hb hL (T.image q) hT).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 card_image_le) (Nat.cast_nonneg _))
      (sum_nonneg fun β _ ↦ mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)))
        (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hL0 hb0)))

/-- **`hC` for the whole-torus array tilt** ([LP1, eq:diag-array-shift-size]): on rectangular tori
`ℤ^{n+1} ⧸ Γᵢ` carrying a cell structure, the shifted differences of the array tilt by the torus
reading of every box shift are bounded uniformly in `i`. -/
theorem exists_l1Norm_shift_arrayTilt_sub_le {per : ℕ → α → ℤ}
    [∀ i, Fintype (torusWallGroup nf A W (per i))]
    [∀ i, DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)) (r : ℝ)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    ∃ C : ℝ, ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
      (fun β ↦ RandomField.pairing β (coboundary
        (fun μ ↦ QuotientAddGroup.mk' (frameLattice nf (per i)) (Pi.single μ 1)) 1
        (intShift r (boxPush B (QuotientAddGroup.mk' (frameLattice nf (per i))) κ))))
      (arrayTilt nf A W (per i) 2 cO) - arrayTilt nf A W (per i) 2 cO) ≤ C :=
  ⟨_, Filter.Eventually.of_forall fun i ↦ l1Norm_shift_arrayTilt_sub_le_of_image cO _
    (by positivity) (fun σ ↦ abs_coboundary_one_le _ (abs_intShift_boxPush_le _ r κ) σ)
    (boxShiftCells B) (RandomField.torusCell (QuotientAddGroup.mk' _) 2)
    fun _ hσ ↦ coboundary_intShift_boxPush_ne_zero _ r κ hσ⟩

/-- **`hC` for the whole-torus array tilt, transported by a lattice isometry `g`**: the shifted
differences of the array tilt by the transported box shifts are bounded uniformly in `i`. -/
theorem exists_l1Norm_shift_arrayTilt_sub_le_isometry {per : ℕ → α → ℤ}
    [∀ i, Fintype (torusWallGroup nf A W (per i))]
    [∀ i, Fintype ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    [∀ i, DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ)) (r : ℝ)
    (g : AffineSignedPerm (Fin (n + 1))) (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    ∃ C : ℝ, ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
      (fun β ↦ RandomField.pairing β (coboundary
        (fun μ ↦ QuotientAddGroup.mk' (frameLattice nf (per i)) (Pi.single μ 1)) 1
        (isometryShift B r (QuotientAddGroup.mk' (frameLattice nf (per i))) g κ)))
      (arrayTilt nf A W (per i) 2 cO) - arrayTilt nf A W (per i) 2 cO) ≤ C :=
  ⟨_, Filter.Eventually.of_forall fun i ↦ l1Norm_shift_arrayTilt_sub_le_of_image cO _
    (by positivity) (fun σ ↦ abs_coboundary_one_le _ (abs_isometryShift_le _ g r κ) σ)
    (boxShiftCells B) ((torusIsometry (QuotientAddGroup.mk' _) g).cellMap ∘
      RandomField.torusCell (reflectedTorus (QuotientAddGroup.mk' _) g) 2)
    fun _ hσ ↦ by
      rw [← image_image]
      exact coboundary_isometryShift_ne_zero _ g r κ hσ⟩

end ArrayTilt

/-! ### The reduction on the volume sequence of the array tilt -/

section Reduction

variable {s : Type*} [Fintype s] [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle)
  {r : ℝ} [LinearOrder (BoxSpinor B s)] {α : Type*} {nf : α → Fin (n + 1) → ℤ} {A : α → ℤ} {W : ℤ}

/-- **[LP1, thm:diag-polynomial-reduction] for the whole-torus array tilt**: on rectangular tori
`ℤ^{n+1} ⧸ Γᵢ` carrying a cell structure, eventually injective on the box, with backgrounds
eventually agreeing with `τ₀` near it and the tilts `Vᵢ = arrayTilt … cO`, the a priori bounds
`hap` ([LP1, eq:diag-polynomial-apriori]) give the two-layer reduction `|μᵢᵗ(Y) - μᵢᵗ(Y_P)| ≤ C' t`.
The shifted-difference bounds are `exists_l1Norm_shift_arrayTilt_sub_le`. -/
theorem IsBoxSlab.exists_twoLayer_norm_sub_le_mul_arrayTilt
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {per : ℕ → α → ℤ}
    [∀ i, Fintype ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    [∀ i, DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    [∀ i, LinearOrder ((((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) ×
      SignedPerm (Fin (n + 1))) × s)]
    [∀ i, Fintype (torusWallGroup nf A W (per i))]
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ))
    (τ : ∀ i, CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) (Fin (n + 1)) 1 → Circle)
    (hr : 0 < r)
    (hp : ∀ᶠ i in Filter.atTop, Set.InjOn (QuotientAddGroup.mk' (frameLattice nf (per i))) B)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
      b.site ∈ B → τ i ⟨QuotientAddGroup.mk' (frameLattice nf (per i)) b.site, b.dirs⟩ = τ₀ b)
    (hap : ∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
      (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
      ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
          (coboundary (fun μ ↦ QuotientAddGroup.mk' (frameLattice nf (per i)) (Pi.single μ 1))
            1 (intShift r (boxPush B (QuotientAddGroup.mk' (frameLattice nf (per i))) κ))))
            (arrayTilt nf A W (per i) 2 cO) - arrayTilt nf A W (per i) 2 cO).coeff.support :
              Set _),
        ‖chamberFunctional (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (fun c ↦ (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
              RandomField.charMonoidHom (arrayTilt nf A W (per i) 2 cO)) *
                RandomField.char β : BoundedContinuousFunction (CubicalCell
                  ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) (Fin (n + 1)) 2 → ℝ) ℂ)
                  (fieldStrength _ r 1 c) •
              boxIntegrand (QuotientAddGroup.mk' (frameLattice nf (per i))) P c) /
          chamberFunctional (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (fun c ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
              RandomField.charMonoidHom (arrayTilt nf A W (per i) 2 cO))
                (fieldStrength _ r 1 c) • 1)‖ ≤ K)
    {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ) (hd : d + 1 ≤ ℓ)
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + 8 * n + 5 + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ Y', IsBoxTwoLayer B s μ (lo + d) D Y' ∧ ∃ C' : ℝ, ∀ᶠ i in Filter.atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (arrayTilt nf A W (per i) 2 cO) t
            (boxIntegrand (QuotientAddGroup.mk' (frameLattice nf (per i))) Y) -
          tiltedValue (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (arrayTilt nf A W (per i) 2 cO) t
            (boxIntegrand (QuotientAddGroup.mk' (frameLattice nf (per i))) Y')‖ ≤ C' * t :=
  hY.exists_twoLayer_norm_sub_le_mul γ w ρ M τ₀ hγ hw hρ hn
    (X := fun i ↦ (Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))
    (fun i ↦ QuotientAddGroup.mk' (frameLattice nf (per i))) τ
    (fun i ↦ arrayTilt nf A W (per i) 2 cO) hr hp hτ
    (fun κ ↦ exists_l1Norm_shift_arrayTilt_sub_le cO r κ) hap D d hd

/-- **[LP1, thm:diag-polynomial-reduction] for the whole-torus array tilt, for every lattice
isometry `g`**: the two-layer reduction `Y_P` of a slab integrand, chosen once, satisfies
`|μᵢᵗ(Y^g) - μᵢᵗ(Y_P^g)| ≤ C' t` on the rectangular tori with the array tilt, for every `g` with a
linear spin intertwiner, given the transported injectivity, backgrounds and a priori bounds `hap`
on the original tori. The transported shifted-difference bounds are
`exists_l1Norm_shift_arrayTilt_sub_le_isometry`. -/
theorem IsBoxSlab.exists_twoLayer_forall_isometry_arrayTilt
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {per : ℕ → α → ℤ}
    [∀ i, Fintype ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    [∀ i, DecidableEq ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))]
    [∀ i, LinearOrder ((((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) ×
      SignedPerm (Fin (n + 1))) × s)]
    [∀ i, Fintype (torusWallGroup nf A W (per i))]
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 2 →₀ ℝ))
    (τ : ∀ i, CubicalCell ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) (Fin (n + 1)) 1 → Circle)
    (hr : 0 < r) {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ) (hd : d + 1 ≤ ℓ)
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + 8 * n + 5 + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ Y', IsBoxTwoLayer B s μ (lo + d) D Y' ∧ ∀ (g : AffineSignedPerm (Fin (n + 1)))
      {S S' : Matrix s s ℂ}, S * S' = 1 →
      (∀ v, S * spinMatrix γ v * S' = spinMatrix γ (g.right • v)) →
      (∀ᶠ i in Filter.atTop, Set.InjOn (QuotientAddGroup.mk' (frameLattice nf (per i)))
        ((g • ·) '' (B : Set (Fin (n + 1) → ℤ)))) →
      (∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
        b.site ∈ B → τ i ⟨QuotientAddGroup.mk' (frameLattice nf (per i)) (cellEquiv g 1 b).site,
          (cellEquiv g 1 b).dirs⟩ ^ orientation (R := ℤ) (AffineSignedPerm.dirs g)
            (AffineSignedPerm.signs g) (b.dirs : Finset (Fin (n + 1))) = τ₀ b) →
      (∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
        (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
        ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
            (coboundary (fun μ ↦ QuotientAddGroup.mk' (frameLattice nf (per i)) (Pi.single μ 1))
              1 (isometryShift B r (QuotientAddGroup.mk' (frameLattice nf (per i))) g κ)))
              (arrayTilt nf A W (per i) 2 cO) - arrayTilt nf A W (per i) 2 cO).coeff.support :
                Set _),
          ‖chamberFunctional (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
              (fun c ↦ (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
                RandomField.charMonoidHom (arrayTilt nf A W (per i) 2 cO)) *
                  RandomField.char β : BoundedContinuousFunction (CubicalCell
                    ((Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i)) (Fin (n + 1)) 2 → ℝ) ℂ)
                    (fieldStrength _ r 1 c) •
                isometryReading r (QuotientAddGroup.mk' (frameLattice nf (per i))) g S S' P c) /
            chamberFunctional (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
              (fun c ↦ NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _
                RandomField.charMonoidHom (arrayTilt nf A W (per i) 2 cO))
                  (fieldStrength _ r 1 c) • 1)‖ ≤ K) →
      ∃ C' : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (arrayTilt nf A W (per i) 2 cO) t
            (isometryReading r (QuotientAddGroup.mk' (frameLattice nf (per i))) g S S' Y) -
          tiltedValue (QuotientAddGroup.mk' (frameLattice nf (per i))) γ w ρ M (τ i) r
            (arrayTilt nf A W (per i) 2 cO) t
            (isometryReading r (QuotientAddGroup.mk' (frameLattice nf (per i))) g S S' Y')‖ ≤
          C' * t :=
  (hY.exists_twoLayer_forall_isometry γ w ρ M τ₀ hγ hw hρ hn D d hd).imp fun _ h ↦
    ⟨h.1, fun g _ _ hSS' hS hp hτ hap ↦ h.2 g hSS' hS
      (X := fun i ↦ (Fin (n + 1) → ℤ) ⧸ frameLattice nf (per i))
      (fun i ↦ QuotientAddGroup.mk' (frameLattice nf (per i))) τ
      (fun i ↦ arrayTilt nf A W (per i) 2 cO) hr hp hτ
      (fun κ ↦ exists_l1Norm_shift_arrayTilt_sub_le_isometry cO r g κ) hap⟩

end Reduction

end AbelianGauge
