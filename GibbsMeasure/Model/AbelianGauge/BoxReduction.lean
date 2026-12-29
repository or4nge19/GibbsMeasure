/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxPlaneStep
public import GibbsMeasure.Specification.PolynomialReduction

/-!
# The reduction of a polynomial to two layers on a volume sequence

[LP1, thm:diag-polynomial-reduction] with the reduction chosen once on `ℤ^{n+1}` (in a box `B`)
and valid on every torus injective on the box:

* `IsBoxSlab`, `IsBoxSlab.exists_lowestPlane`, `IsBoxSlab.exists_highestPlane` and
  `IsBoxSlab.exists_reducesTo_twoPlane` (the outer phase): a box integrand of a slab of planes
  reduces, up to the outer errors of finitely many box outer polynomials, to a box integrand of two
  adjacent planes;
* `IsBoxTwoLayer` (the class `𝒫₁(c)` on `ℤ^{n+1}`) and `IsBoxSlab.exists_twoLayer` (the final
  thin-layer recursions, exact); `IsBoxSlab.exists_reducesTo_twoLayer`: a box integrand of a slab
  reduces to a two-layer box integrand;
* `BoxReducesTo.eventually_norm_sub_le_mul`: on a volume sequence of tori eventually injective on
  the box, with tilts whose shifted differences are eventually bounded (`hC`,
  [LP1, eq:diag-array-shift-size]) and with the a priori bounds (`hap`,
  [LP1, eq:diag-polynomial-apriori]), a box reduction is `O(t)` uniformly for large volumes;
* `exists_l1Norm_shift_sub_le`: a tilt family of bounded mass and bounded exponent sizes has
  eventually bounded shifted differences for every box shift (the hypothesis `hC` for a fixed tilt);
* `IsBoxSlab.exists_twoLayer_norm_sub_le_mul` ([LP1, thm:diag-polynomial-reduction] on the volume
  sequence): `|μᵢᵗ(Y) - μᵢᵗ(Y_P)| ≤ C' t`.

The transport by the lattice isometries `g` of [LP1, thm:diag-polynomial-reduction] is
`BoxReducesTo.eventually_norm_sub_le_mul_isometry` and `IsBoxSlab.exists_twoLayer_forall_isometry`
(`AbelianGauge/BoxIsometry`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3 (eq:diag-outer-error, eq:diag-array-shift-size, eq:diag-polynomial-apriori,
  thm:diag-polynomial-reduction).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

/-! ### The reduction of a box slab integrand to two planes -/

section Chain

variable [LinearOrder (BoxSpinor B s)]

variable (B s) in
/-- **A box integrand of the slab `lo, …, lo + ℓ` at depth `D`**: the reading of an element
with coefficients in the links of the slab and fields over its planes, both at depth `D`. -/
def IsBoxSlab (μ : Fin (n + 1)) (lo : ℤ) (ℓ D : ℕ)
    (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) : Prop :=
  ∃ y : ExteriorAlgebra (BoxLinks n r (boxSlabLinks B μ lo ℓ D))
      (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r (boxSlabLinks B μ lo ℓ D)),
    y ∈ boxFields B s (boxSlabLinks B μ lo ℓ D) (boxSlabFields B s μ lo ℓ D) ∧
      Y = mapRingHom (BoxLinks n r (boxSlabLinks B μ lo ℓ D)).subtype y

/-- **One lowest-plane elimination** on box slab integrands. -/
theorem IsBoxSlab.exists_lowestPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ D : ℕ}
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo (ℓ + 2) (D + (4 * n + 7)) Y) :
    ∃ Y', IsBoxSlab B s μ (lo + 1) (ℓ + 1) D Y' ∧ ∃ L, BoxReducesTo γ w ρ M τ₀ Y Y' L :=
  hY.elim fun y hy ↦ (exists_boxFields_of_subset (boxSlabLinks_mono (by omega :
    D + 3 ≤ D + (4 * n + 7))) hy.1).elim fun y₀ hy₀ ↦
      (exists_boxReducesTo_lowestPlane γ w ρ M τ₀ hγ hw hρ hn μ lo ℓ D (y := y₀)
        (boxFields_mono (fun q hq ↦ by exact ⟨hq.1, hq.2.1, hq.2.2.mono (by omega)⟩)
          hy₀.1)).elim
          fun y' hy' ↦ ⟨_, ⟨y', hy'.1, rfl⟩, hy'.2.elim fun L hL ↦ ⟨L,
            (congrArg (fun Z ↦ BoxReducesTo γ w ρ M τ₀ Z _ L)
              (hy.2.trans hy₀.2.symm)).mpr hL⟩⟩

/-- **One highest-plane elimination** on box slab integrands. -/
theorem IsBoxSlab.exists_highestPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ D : ℕ}
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo (ℓ + 2) (D + (4 * n + 7)) Y) :
    ∃ Y', IsBoxSlab B s μ lo (ℓ + 1) D Y' ∧ ∃ L, BoxReducesTo γ w ρ M τ₀ Y Y' L :=
  hY.elim fun y hy ↦ (exists_boxFields_of_subset (boxSlabLinks_mono (by omega :
    D + 3 ≤ D + (4 * n + 7))) hy.1).elim fun y₀ hy₀ ↦
      (exists_boxReducesTo_highestPlane γ w ρ M τ₀ hγ hw hρ hn μ lo ℓ D (y := y₀)
        (boxFields_mono (fun q hq ↦ by exact ⟨hq.1, hq.2.1, hq.2.2.mono (by omega)⟩)
          hy₀.1)).elim
          fun y' hy' ↦ ⟨_, ⟨y', hy'.1, rfl⟩, hy'.2.elim fun L hL ↦ ⟨L,
            (congrArg (fun Z ↦ BoxReducesTo γ w ρ M τ₀ Z _ L)
              (hy.2.trans hy₀.2.symm)).mpr hL⟩⟩

/-- **The reduction of a box slab integrand to two planes** (the outer phase of
[LP1, thm:diag-polynomial-reduction], chosen once on `ℤ^{n+1}`): an integrand of the slab
`lo, …, lo + ℓ` at depth `D + (ℓ - 1)(4n + 7)` reduces, on every torus injective on the box and
up to the outer errors of finitely many box outer polynomials, to an integrand of the two planes
`lo + d, lo + d + 1` at depth `D`, for every `d + 1 ≤ ℓ`. -/
theorem IsBoxSlab.exists_reducesTo_twoPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ)
    (hd : d + 1 ≤ ℓ) {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ Y', IsBoxSlab B s μ (lo + d) 1 D Y' ∧ ∃ L, BoxReducesTo γ w ρ M τ₀ Y Y' L := by
  have hlow : ∀ (e : ℕ) (lo : ℤ) (E k : ℕ)
      (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)), 1 ≤ k →
      IsBoxSlab B s μ lo (k + e) (E + e * (4 * n + 7)) Y →
        ∃ Y', IsBoxSlab B s μ (lo + e) k E Y' ∧ ∃ L, BoxReducesTo γ w ρ M τ₀ Y Y' L := by
    intro e
    induction e with
    | zero =>
      intro lo E k Y _ hY
      exact ⟨Y, by simpa using hY, [], BoxReducesTo.refl γ w ρ M τ₀ Y⟩
    | succ e ih =>
      intro lo E k Y hk hY
      have hY' : IsBoxSlab B s μ lo (k + e - 1 + 2) (E + e * (4 * n + 7) + (4 * n + 7)) Y := by
        rw [show k + e - 1 + 2 = k + (e + 1) by omega,
          show E + e * (4 * n + 7) + (4 * n + 7) = E + (e + 1) * (4 * n + 7) by ring]
        exact hY
      refine (hY'.exists_lowestPlane γ w ρ M τ₀ hγ hw hρ hn).elim fun Y₁ h₁ ↦ ?_
      have hY₁ : IsBoxSlab B s μ (lo + 1) (k + e) (E + e * (4 * n + 7)) Y₁ := by
        rw [show k + e = k + e - 1 + 1 by omega]
        exact h₁.1
      refine (ih (lo + 1) E k Y₁ hk hY₁).elim fun Y₂ h₂ ↦ ⟨Y₂, ?_, ?_⟩
      · rw [show lo + ((e + 1 : ℕ) : ℤ) = lo + 1 + (e : ℤ) by push_cast; ring]
        exact h₂.1
      · exact h₁.2.elim fun L hL ↦ h₂.2.elim fun L' hL' ↦ ⟨L ++ L', hL.trans hL'⟩
  have hhigh : ∀ (e : ℕ) (E k : ℕ)
      (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)), 1 ≤ k →
      IsBoxSlab B s μ (lo + d) (k + e) (E + e * (4 * n + 7)) Y →
        ∃ Y', IsBoxSlab B s μ (lo + d) k E Y' ∧ ∃ L, BoxReducesTo γ w ρ M τ₀ Y Y' L := by
    intro e
    induction e with
    | zero =>
      intro E k Y _ hY
      exact ⟨Y, by simpa using hY, [], BoxReducesTo.refl γ w ρ M τ₀ Y⟩
    | succ e ih =>
      intro E k Y hk hY
      have hY' : IsBoxSlab B s μ (lo + d) (k + e - 1 + 2)
          (E + e * (4 * n + 7) + (4 * n + 7)) Y := by
        rw [show k + e - 1 + 2 = k + (e + 1) by omega,
          show E + e * (4 * n + 7) + (4 * n + 7) = E + (e + 1) * (4 * n + 7) by ring]
        exact hY
      refine (hY'.exists_highestPlane γ w ρ M τ₀ hγ hw hρ hn).elim fun Y₁ h₁ ↦ ?_
      have hY₁ : IsBoxSlab B s μ (lo + d) (k + e) (E + e * (4 * n + 7)) Y₁ := by
        rw [show k + e = k + e - 1 + 1 by omega]
        exact h₁.1
      refine (ih E k Y₁ hk hY₁).elim fun Y₂ h₂ ↦ ⟨Y₂, h₂.1, ?_⟩
      exact h₁.2.elim fun L hL ↦ h₂.2.elim fun L' hL' ↦ ⟨L ++ L', hL.trans hL'⟩
  have hY' : IsBoxSlab B s μ lo ((ℓ - d) + d)
      ((D + (ℓ - d - 1) * (4 * n + 7)) + d * (4 * n + 7)) Y := by
    rw [show ℓ - d + d = ℓ by omega, show D + (ℓ - d - 1) * (4 * n + 7) + d * (4 * n + 7) =
      D + (ℓ - 1) * (4 * n + 7) by
        rw [add_assoc, ← add_mul, show ℓ - d - 1 + d = ℓ - 1 by omega]]
    exact hY
  refine (hlow d lo _ (ℓ - d) Y (by omega) hY').elim fun Y₁ h₁ ↦ ?_
  have hY₁ : IsBoxSlab B s μ (lo + d) (1 + (ℓ - d - 1)) (D + (ℓ - d - 1) * (4 * n + 7)) Y₁ := by
    rw [show 1 + (ℓ - d - 1) = ℓ - d by omega]
    exact h₁.1
  refine (hhigh (ℓ - d - 1) D 1 Y₁ le_rfl hY₁).elim fun Y₂ h₂ ↦ ⟨Y₂, h₂.1, ?_⟩
  exact h₁.2.elim fun L hL ↦ h₂.2.elim fun L' hL' ↦ ⟨L ++ L', hL.trans hL'⟩

end Chain

/-! ### The two-layer box integrands -/

section TwoLayer

variable [LinearOrder (BoxSpinor B s)]

variable (B s) in
/-- **A two-layer box integrand at the link plane between `h` and `h + 1`** ([LP1,
subsec:diag-two-layers], the class `𝒫₁(c)` on `ℤ^{n+1}`): coefficients polynomials in the links
of the slab `h, h + 1` at depth `D`, fields only at depth `D` in the last thin layer of the plane
`h` and the first thin layer of the plane `h + 1`. -/
def IsBoxTwoLayer (μ : Fin (n + 1)) (h : ℤ) (D : ℕ)
    (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) : Prop :=
  ∃ y : ExteriorAlgebra (BoxLinks n r (boxSlabLinks B μ h 1 D))
      (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r (boxSlabLinks B μ h 1 D)),
    y ∈ boxFields B s (boxSlabLinks B μ h 1 D) {q | (((ofLex q).1.1.1.1 μ = h ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1) ∨
      ((ofLex q).1.1.1.1 μ = h + 1 ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 0)) ∧
      IsInnerIn B D (ofLex q).1.1.1.1} ∧
    Y = mapRingHom (BoxLinks n r (boxSlabLinks B μ h 1 D)).subtype y

/-- **The final thin-layer recursions on a box integrand of two planes** ([LP1, proof of
thm:diag-polynomial-reduction]), exact on every torus injective on the box. -/
theorem IsBoxSlab.exists_twoLayer
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) {μ : Fin (n + 1)} {h : ℤ} {D : ℕ}
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ h 1 (D + 8 * n + 5) Y) :
    ∃ Y', IsBoxTwoLayer B s μ h D Y' ∧ BoxEquiv γ w ρ M τ₀ Y Y' := by
  have hP := two_le_boxPeriod (B := B) μ h 1
  have hN : 3 ≤ (2 * n + 2) * boxPeriod B μ h 1 := by nlinarith
  have hnw : ∀ x ∈ B, ∀ i : ℤ, h ≤ i → i ≤ h + (1 : ℕ) →
      boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ x =
        (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) → x μ = i := by
    intro x hx i hi hi' he
    rw [boxLayerHeight_apply] at he
    exact eq_of_layerHeight_eq (by
      rw [abs_sub_comm]
      exact abs_sub_lt_boxPeriod μ h 1 hx hi hi') he
  refine hY.elim fun y hy ↦ (exists_boxFields_of_subset (boxSlabLinks_mono (by omega :
    D ≤ D + 8 * n + 5)) hy.1).elim fun y₀ hy₀ ↦ ?_
  have hy₁ : y₀ ∈ boxFields B s (boxSlabLinks B μ h 1 D) {q |
      (boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ (ofLex q).1.1.1.1 =
        (((2 * n + 2) * h : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) ∨
      boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ (ofLex q).1.1.1.1 =
        (((2 * n + 2) * h : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) +
          ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1))) ∧
      IsInnerIn B (D + 4 * (2 * n + 1) + 1) (ofLex q).1.1.1.1} := by
    refine boxFields_mono (fun q hq ↦ ?_) hy₀.1
    refine ⟨?_, hq.2.2.mono (by omega)⟩
    rw [boxLayerHeight_apply]
    have h1 := hq.1
    have h2 := hq.2.1
    push_cast at h2
    rcases (show (ofLex q).1.1.1.1 μ = h ∨ (ofLex q).1.1.1.1 μ = h + 1 by omega) with e | e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e]; push_cast; ring)
  refine (exists_boxEquiv_twoLayer M τ₀ hγ hw hρ hN _ μ (boxLayerHeight_apply _ μ)
    (natCast_ne_zero_of_two_le hP) _ (boxSlabLinks B μ h 1 D) D (fun b hb hb' ↦ ?_)
    (fun x ν hx hν hx' ↦ ?_) hy₁).elim fun y' hy' ↦ ⟨_, ⟨y', boxFields_mono (fun q hq ↦ ?_)
      hy'.1, rfl⟩, (congrArg (fun Z ↦ BoxEquiv γ w ρ M τ₀ Z _)
        (hy.2.trans hy₀.2.symm)).mpr hy'.2⟩
  · have e := hnw _ hb'.mem h le_rfl (by omega) hb
    exact ⟨e.ge, by push_cast; omega, fun h' ↦ absurd (h'.symm.trans e) (by push_cast; omega),
      hb'.mono (by omega)⟩
  · have hx₁ : boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ x =
        (((2 * n + 2) * (h + 1) : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) := by
      rw [hx]
      push_cast
      ring
    have e := hnw _ hx'.mem (h + 1) (by omega) (by push_cast; omega) hx₁
    exact ⟨by change h ≤ x μ; omega, by change x μ ≤ h + ((1 : ℕ) : ℤ); push_cast; omega,
      fun _ ↦ by rw [Equiv.symm_apply_apply]; exact hν, hx'.mono (by omega)⟩
  · obtain ⟨h1 | h1, hin⟩ := hq
    · refine ⟨.inl ⟨hnw _ hin.mem h le_rfl (by omega) h1.1, h1.2⟩, hin.mono (by omega)⟩
    · have hq₁ : boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ (ofLex q).1.1.1.1 =
          (((2 * n + 2) * (h + 1) : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) := by
        rw [h1.1]
        push_cast
        ring
      refine ⟨.inr ⟨hnw _ hin.mem (h + 1) (by omega) (by push_cast; omega) hq₁, h1.2⟩,
        hin.mono (by omega)⟩

end TwoLayer

/-! ### The field recursion through all the planes of a slab -/

section Fields

variable [LinearOrder (BoxSpinor B s)]

/-- **The upward thick-layer maps of the `e` lowest planes of a slab in the box**, on every torus
at once: when the coefficient links contain the links based at depth `1`, a box integrand of the
slab `lo, …, lo + L` at depth `D`, `L = ℓ + e`, `D = d + 1 + e (4n + 4)`, has a box integrand of
the slab `lo + e, …, lo + e + ℓ` at depth `d + 1` with the same functional on every torus
(`exists_boxEquiv_planeUp`, iterated). -/
theorem exists_boxEquiv_planesUp
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (μ : Fin (n + 1)) (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, IsInnerIn B 1 b.site → b ∈ Λ)
    (ℓ d : ℕ) : ∀ (e : ℕ) (lo lo' : ℤ) (L D : ℕ), lo' = lo + e → L = ℓ + e →
      D = d + 1 + e * (4 * n + 4) →
      ∀ {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)},
      y ∈ boxFields B s Λ (boxSlabFields B s μ lo L D) →
      ∃ y' ∈ boxFields B s Λ (boxSlabFields B s μ lo' ℓ (d + 1)),
        BoxEquiv γ w ρ M τ₀ (mapRingHom (BoxLinks n r Λ).subtype y)
          (mapRingHom (BoxLinks n r Λ).subtype y') := by
  intro e
  induction e with
  | zero =>
    intro lo lo' L D hlo hL hD y hy
    refine ⟨y, boxFields_mono (fun q hq ↦ ?_) hy, BoxEquiv.refl γ w ρ M τ₀ _⟩
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨by push_cast at hlo; omega, by push_cast at hlo h2 ⊢; omega, h3.mono (by omega)⟩
  | succ e ih =>
    intro lo lo' L D hlo hL hD y hy
    have hD' : d + e * (4 * n + 4) + 4 * n + 5 ≤ D := le_of_eq (by rw [hD]; ring)
    have hy' : y ∈ boxFields B s Λ (boxSlabFields B s μ lo (ℓ + e + 1)
        (d + e * (4 * n + 4) + 4 * n + 5)) := boxFields_mono (fun q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := hq
      exact ⟨h1, by push_cast at h2 ⊢; omega, h3.mono hD'⟩) hy
    have hlo' : lo' = lo + 1 + (e : ℤ) := by rw [hlo]; push_cast; ring
    have hD₁ : d + e * (4 * n + 4) + 1 = d + 1 + e * (4 * n + 4) := by ring
    exact (exists_boxEquiv_planeUp (M := M) (τ₀ := τ₀) hγ hw hρ μ lo (ℓ + e) Λ 1
      (fun b _ hb ↦ hΛ b hb) (d + e * (4 * n + 4)) (Nat.le_add_left 1 _) hy').elim
      fun y₁ hy₁ ↦ (ih (lo + 1) lo' (ℓ + e) (d + e * (4 * n + 4) + 1) hlo' rfl hD₁ hy₁.1).elim
        fun y₂ hy₂ ↦ ⟨y₂, hy₂.1, BoxEquiv.trans γ w ρ M τ₀ hy₁.2 hy₂.2⟩

/-- **The downward thick-layer maps of the `e` highest planes of a slab in the box**, on every
torus at once: when the coefficient links contain the links based at depth `1`, a box integrand of
the slab `lo, …, lo + L` at depth `D`, `L = ℓ + e`, `D = d + 1 + e (4n + 4)`, has a box integrand
of the slab `lo, …, lo + ℓ` at depth `d + 1` with the same functional on every torus
(`exists_boxEquiv_planeDown`, iterated). -/
theorem exists_boxEquiv_planesDown
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (μ : Fin (n + 1)) (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, IsInnerIn B 1 b.site → b ∈ Λ)
    (lo : ℤ) (ℓ d : ℕ) : ∀ (e : ℕ) (L D : ℕ), L = ℓ + e → D = d + 1 + e * (4 * n + 4) →
      ∀ {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)},
      y ∈ boxFields B s Λ (boxSlabFields B s μ lo L D) →
      ∃ y' ∈ boxFields B s Λ (boxSlabFields B s μ lo ℓ (d + 1)),
        BoxEquiv γ w ρ M τ₀ (mapRingHom (BoxLinks n r Λ).subtype y)
          (mapRingHom (BoxLinks n r Λ).subtype y') := by
  intro e
  induction e with
  | zero =>
    intro L D hL hD y hy
    refine ⟨y, boxFields_mono (fun q hq ↦ ?_) hy, BoxEquiv.refl γ w ρ M τ₀ _⟩
    obtain ⟨h1, h2, h3⟩ := hq
    exact ⟨h1, by omega, h3.mono (by omega)⟩
  | succ e ih =>
    intro L D hL hD y hy
    have hD' : d + e * (4 * n + 4) + 4 * n + 5 ≤ D := le_of_eq (by rw [hD]; ring)
    have hy' : y ∈ boxFields B s Λ (boxSlabFields B s μ lo (ℓ + e + 1)
        (d + e * (4 * n + 4) + 4 * n + 5)) := boxFields_mono (fun q hq ↦ by
      obtain ⟨h1, h2, h3⟩ := hq
      exact ⟨h1, by push_cast at h2 ⊢; omega, h3.mono hD'⟩) hy
    have hD₁ : d + e * (4 * n + 4) + 1 = d + 1 + e * (4 * n + 4) := by ring
    exact (exists_boxEquiv_planeDown (M := M) (τ₀ := τ₀) hγ hw hρ μ lo (ℓ + e) Λ 1
      (fun x ν _ _ hx ↦ hΛ _ hx) (fun x _ hx ↦ hΛ _ hx) (d + e * (4 * n + 4))
      (Nat.le_add_left 1 _) hy').elim
      fun y₁ hy₁ ↦ (ih (ℓ + e) (d + e * (4 * n + 4) + 1) rfl hD₁ hy₁.1).elim
        fun y₂ hy₂ ↦ ⟨y₂, hy₂.1, BoxEquiv.trans γ w ρ M τ₀ hy₁.2 hy₂.2⟩

/-- **The final thin-layer recursions on the fields of two planes, with any coefficient links**
([QED3] QED3.tex 31a47c5:3721–3725, the last upward and downward replacements; the box form of
`IsBoxSlab.exists_twoLayer` with the coefficient links kept): when the coefficient links contain
the links based at depth `1`, a box integrand whose fields lie over the planes `h, h + 1` at a
depth `D ≥ d + 8n + 5` has a box integrand with the same coefficient links whose fields lie only in
the last thin layer of the plane `h` and the first thin layer of the plane `h + 1`, at depth `d`,
with the same functional on every torus. -/
theorem exists_boxEquiv_twoLayer_of_twoPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (μ : Fin (n + 1)) (h : ℤ) (d : ℕ)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, IsInnerIn B 1 b.site → b ∈ Λ)
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    {D : ℕ} (hD : d + 8 * n + 5 ≤ D) (hy : y ∈ boxFields B s Λ (boxSlabFields B s μ h 1 D)) :
    ∃ y' ∈ boxFields B s Λ {q | (((ofLex q).1.1.1.1 μ = h ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1) ∨
      ((ofLex q).1.1.1.1 μ = h + 1 ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 0)) ∧
      IsInnerIn B d (ofLex q).1.1.1.1},
      BoxEquiv γ w ρ M τ₀ (mapRingHom (BoxLinks n r Λ).subtype y)
        (mapRingHom (BoxLinks n r Λ).subtype y') := by
  have hP := two_le_boxPeriod (B := B) μ h 1
  have hN : 3 ≤ (2 * n + 2) * boxPeriod B μ h 1 := by nlinarith
  have hnw : ∀ x ∈ B, ∀ i : ℤ, h ≤ i → i ≤ h + (1 : ℕ) →
      boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ x =
        (((2 * n + 2) * i : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) → x μ = i := by
    intro x hx i hi hi' he
    rw [boxLayerHeight_apply] at he
    exact eq_of_layerHeight_eq (by
      rw [abs_sub_comm]
      exact abs_sub_lt_boxPeriod μ h 1 hx hi hi') he
  have hy₁ : y ∈ boxFields B s Λ {q |
      (boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ (ofLex q).1.1.1.1 =
        (((2 * n + 2) * h : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) ∨
      boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ (ofLex q).1.1.1.1 =
        (((2 * n + 2) * h : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) +
          ((2 * n + 2 : ℕ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1))) ∧
      IsInnerIn B (d + 4 * (2 * n + 1) + 1) (ofLex q).1.1.1.1} := by
    refine boxFields_mono (fun q hq ↦ ?_) hy
    refine ⟨?_, hq.2.2.mono (by omega)⟩
    rw [boxLayerHeight_apply]
    have h1 := hq.1
    have h2 := hq.2.1
    push_cast at h2
    rcases (show (ofLex q).1.1.1.1 μ = h ∨ (ofLex q).1.1.1.1 μ = h + 1 by omega) with e | e
    · exact .inl (by rw [e])
    · exact .inr (by rw [e]; push_cast; ring)
  refine (exists_boxEquiv_twoLayer M τ₀ hγ hw hρ hN _ μ (boxLayerHeight_apply _ μ)
    (natCast_ne_zero_of_two_le hP) _ Λ d (fun b _ hb' ↦ hΛ b (hb'.mono (by omega)))
    (fun x ν _ _ hx' ↦ hΛ _ (hx'.mono (by omega))) hy₁).elim fun y' hy' ↦
      ⟨y', boxFields_mono (fun q hq ↦ ?_) hy'.1, hy'.2⟩
  obtain ⟨h1 | h1, hin⟩ := hq
  · exact ⟨.inl ⟨hnw _ hin.mem h le_rfl (by omega) h1.1, h1.2⟩, hin.mono (by omega)⟩
  · have hq₁ : boxLayerHeight n ((2 * n + 2) * boxPeriod B μ h 1) μ (ofLex q).1.1.1.1 =
        (((2 * n + 2) * (h + 1) : ℤ) : ZMod ((2 * n + 2) * boxPeriod B μ h 1)) := by
      rw [h1.1]
      push_cast
      ring
    exact ⟨.inr ⟨hnw _ hin.mem (h + 1) (by omega) (by push_cast; omega) hq₁, h1.2⟩,
      hin.mono (by omega)⟩

/-- **The field recursion through all the planes of a slab** ([QED3] QED3.tex 31a47c5:3720–3726:
"move its fields upwards through all thin layers below `𝒳_{j,6}` and downwards through those
above `𝒳_{j+1,1}`", the photon links not reduced), chosen once on `ℤ^{n+1}` and exact on every
torus injective on the box: when the coefficient links contain the links based at depth `1`, a
box integrand of the slab `lo, …, lo + e₁ + 1 + e₂` at depth `d + 8n + 5 + (e₁ + e₂)(4n + 4)` has
a box integrand with the same coefficient links whose fields lie only in the last thin layer of
the plane `j = lo + e₁` and the first thin layer of the plane `j + 1`, at depth `d`, with the same
functional on every torus (`exists_boxEquiv_planesUp`, `exists_boxEquiv_planesDown`,
`exists_boxEquiv_twoLayer_of_twoPlane`). -/
theorem exists_boxEquiv_twoLayer_of_slab
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (μ : Fin (n + 1)) (lo : ℤ) (e₁ e₂ d : ℕ)
    (Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1))
    (hΛ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, IsInnerIn B 1 b.site → b ∈ Λ)
    {y : ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ)}
    (hy : y ∈ boxFields B s Λ (boxSlabFields B s μ lo (e₁ + 1 + e₂)
      (d + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4)))) :
    ∃ y' ∈ boxFields B s Λ {q | (((ofLex q).1.1.1.1 μ = lo + e₁ ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 2 * n + 1) ∨
      ((ofLex q).1.1.1.1 μ = lo + e₁ + 1 ∧
        (thinLayer μ (SemidirectProduct.inr (ofLex q).1.1.2) : ℕ) = 0)) ∧
      IsInnerIn B d (ofLex q).1.1.1.1},
      BoxEquiv γ w ρ M τ₀ (mapRingHom (BoxLinks n r Λ).subtype y)
        (mapRingHom (BoxLinks n r Λ).subtype y') := by
  have hL : e₁ + 1 + e₂ = 1 + e₂ + e₁ := by omega
  have hD : d + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4) =
      d + 8 * n + 4 + e₂ * (4 * n + 4) + 1 + e₁ * (4 * n + 4) := by ring
  have hD₂ : d + 8 * n + 4 + e₂ * (4 * n + 4) + 1 = d + 8 * n + 4 + 1 + e₂ * (4 * n + 4) := by
    ring
  exact (exists_boxEquiv_planesUp γ w ρ M τ₀ hγ hw hρ μ Λ hΛ (1 + e₂)
    (d + 8 * n + 4 + e₂ * (4 * n + 4)) e₁ lo (lo + e₁) (e₁ + 1 + e₂)
    (d + 8 * n + 5 + (e₁ + e₂) * (4 * n + 4)) rfl hL hD hy).elim fun y₁ hy₁ ↦
    (exists_boxEquiv_planesDown γ w ρ M τ₀ hγ hw hρ μ Λ hΛ (lo + e₁) 1 (d + 8 * n + 4) e₂ (1 + e₂)
      (d + 8 * n + 4 + e₂ * (4 * n + 4) + 1) rfl hD₂ hy₁.1).elim fun y₂ hy₂ ↦
    (exists_boxEquiv_twoLayer_of_twoPlane γ w ρ M τ₀ hγ hw hρ μ (lo + e₁) d Λ hΛ
      (D := d + 8 * n + 4 + 1) (by omega) hy₂.1).elim fun y₃ hy₃ ↦
    ⟨y₃, hy₃.1, BoxEquiv.trans γ w ρ M τ₀ (BoxEquiv.trans γ w ρ M τ₀ hy₁.2 hy₂.2) hy₃.2⟩

end Fields


/-! ### The reduction to two layers -/

section Final

variable [LinearOrder (BoxSpinor B s)]

/-- **[LP1, thm:diag-polynomial-reduction] on `ℤ^{n+1}`**: a box integrand of the slab
`lo, …, lo + ℓ` at depth `D + 8n + 5 + (ℓ - 1)(4n + 7)` reduces, on every torus injective on the
box and up to the outer errors of finitely many box outer polynomials, to a two-layer box
integrand at the link plane between `lo + d` and `lo + d + 1`, for every `d + 1 ≤ ℓ`. -/
theorem IsBoxSlab.exists_reducesTo_twoLayer
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ)
    (hd : d + 1 ≤ ℓ) {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + 8 * n + 5 + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ Y', IsBoxTwoLayer B s μ (lo + d) D Y' ∧ ∃ L, BoxReducesTo γ w ρ M τ₀ Y Y' L :=
  (hY.exists_reducesTo_twoPlane γ w ρ M τ₀ hγ hw hρ hn (D + 8 * n + 5) d hd).elim fun _ h₁ ↦
    (h₁.1.exists_twoLayer γ w ρ M τ₀ hγ hw hρ).elim fun Y₂ h₂ ↦ ⟨Y₂, h₂.1,
      h₁.2.elim fun L hL ↦ ⟨L ++ [], hL.trans (BoxReducesTo.of_boxEquiv h₂.2)⟩⟩

end Final

/-! ### The reduction on a volume sequence -/

section Volume

variable [LinearOrder (BoxSpinor B s)]

/-- **A box reduction is `O(t)` on a volume sequence** ([LP1, thm:diag-polynomial-reduction] with
eq:diag-outer-error): for tori `Xᵢ` eventually injective on the box, with backgrounds eventually
agreeing with `τ₀` on the links based in it, tilts `cVᵢ` whose differences shifted by the torus
reading of each box shift are eventually bounded (`hC`, [LP1, eq:diag-array-shift-size]), and laws
with eventual a priori bounds on the torus reading of each box integrand (`hap`,
[LP1, eq:diag-polynomial-apriori]), a box reduction `Y ⇝ Y'` gives `|μᵢᵗ(Y) - μᵢᵗ(Y')| ≤ C' t`
for `0 ≤ t ≤ 1` and all large `i`. -/
theorem BoxReducesTo.eventually_norm_sub_le_mul
    {X : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, LinearOrder ((X i × SignedPerm (Fin (n + 1))) × s)]
    (p : ∀ i, (Fin (n + 1) → ℤ) →+ X i) (τ : ∀ i, CubicalCell (X i) (Fin (n + 1)) 1 → Circle)
    (cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)) (hr : 0 < r)
    (hp : ∀ᶠ i in Filter.atTop, Set.InjOn (p i) B)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
      b.site ∈ B → τ i ⟨p i b.site, b.dirs⟩ = τ₀ b)
    (hC : ∀ κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ, ∃ C : ℝ,
      ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
        (fun β ↦ RandomField.pairing β (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1
          (intShift r (boxPush B (p i) κ)))) (cV i) - cV i) ≤ C)
    (hap : ∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
      (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
      ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
          (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1 (intShift r (boxPush B (p i) κ))))
            (cV i) - cV i).coeff.support : Set _),
        ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
            (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
              (cV i)) * RandomField.char β : BoundedContinuousFunction
                (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) •
              boxIntegrand (p i) P c) /
          chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
            NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
              (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ K)
    {Y Y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    {L : List (ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) ×
      (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ))}
    (h : BoxReducesTo γ w ρ M τ₀ Y Y' L) :
    ∃ C' : ℝ, ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (boxIntegrand (p i) Y) -
        tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (boxIntegrand (p i) Y')‖ ≤ C' * t := by
  choose Cκ hCκ using hC
  choose Kp hKp using hap
  have hCle : ∀ x ∈ L, Cκ x.2 ≤ (L.map fun x ↦ max (Cκ x.2) 0).sum := fun x hx ↦
    (le_max_left _ _).trans (List.single_le_sum (fun _ h ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      exact le_max_right _ _) _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  have hKle : ∀ x ∈ L, Kp x.1 x.2 ≤ (L.map fun x ↦ max (Kp x.1 x.2) 0).sum := fun x hx ↦
    (le_max_left _ _).trans (List.single_le_sum (fun _ h ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      exact le_max_right _ _) _ (List.mem_map.2 ⟨x, hx, rfl⟩))
  have hK0 : 0 ≤ (L.map fun x ↦ max (Kp x.1 x.2) 0).sum :=
    List.sum_nonneg fun _ h ↦ by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 h
      exact le_max_right _ _
  refine ⟨L.length * (L.map fun x ↦ max (Kp x.1 x.2) 0).sum *
    (Real.exp (L.map fun x ↦ max (Cκ x.2) 0).sum - 1), ?_⟩
  have hev : ∀ᶠ i in Filter.atTop, ∀ x ∈ L, (AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
      (fun β ↦ RandomField.pairing β (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1
        (intShift r (boxPush B (p i) x.2)))) (cV i) - cV i) ≤ Cκ x.2) ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
            (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1 (intShift r (boxPush B (p i) x.2))))
              (cV i) - cV i).coeff.support : Set _),
          ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) * RandomField.char β : BoundedContinuousFunction
                  (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) •
                boxIntegrand (p i) x.1 c) /
            chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
              NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
                (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ Kp x.1 x.2 :=
    (Filter.eventually_all_finite L.finite_toSet).2 fun x _ ↦
      (hCκ x.2).and (hKp x.1 x.2)
  filter_upwards [hp, hτ, hev] with i hpi hτi hevi t ht
  have hB : AprioriBound (p i) γ w ρ M (τ i) r (cV i) t
      (fun _ ↦ (L.map fun x ↦ max (Kp x.1 x.2) 0).sum) (L.map (pushOuter r (p i))) := by
    intro x hx β hβ
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact ((hevi x₀ hx₀).2 t ht β hβ).trans (hKle x₀ hx₀)
  refine (h (X i) (p i) (τ i) hpi hτi hr (cV i) t ht.1 _ hB).trans ?_
  rw [outerError, List.map_map]
  refine (List.sum_le_length_nsmul _ ((Real.exp (L.map fun x ↦ max (Cκ x.2) 0).sum - 1) * t *
    (L.map fun x ↦ max (Kp x.1 x.2) 0).sum) fun z hz ↦ ?_).trans (le_of_eq ?_)
  · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hz
    refine mul_le_mul_of_nonneg_right ?_ hK0
    refine le_trans ?_ (RandomField.exp_mul_sub_one_le ht.1 ht.2)
    refine sub_le_sub_right (Real.exp_le_exp.2 ?_) 1
    exact (mul_le_mul_of_nonneg_left (((hevi x₀ hx₀).1).trans (hCle x₀ hx₀)) ht.1).trans_eq
      (mul_comm _ _)
  · rw [List.length_map, nsmul_eq_mul]
    ring

end Volume

/-! ### Tilts with bounded shifted differences -/

section Tilt

omit [Fintype s] [DecidableEq s] in
/-- `|⟨β, F⟩| ≤ ‖β‖₁ sup |F|`. -/
theorem abs_pairing_le {S : Type*} (β : S →₀ ℝ) (F : S → ℝ) {K : ℝ} (hF : ∀ x, |F x| ≤ K) :
    |RandomField.pairing β F| ≤ (β.sum fun _ b ↦ |b|) * K := by
  rw [RandomField.pairing_apply, Finsupp.sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hF x) (abs_nonneg _)

omit [Fintype s] [DecidableEq s] in
/-- The curl of a link cochain bounded by `K` is bounded by `4K`. -/
theorem abs_coboundary_one_le {X : Type*} [AddCommGroup X] {e : Fin (n + 1) → X}
    (u : CubicalCell X (Fin (n + 1)) 1 → ℝ) {K : ℝ} (hu : ∀ b, |u b| ≤ K)
    (σ : CubicalCell X (Fin (n + 1)) 2) : |coboundary e 1 u σ| ≤ 4 * K := by
  obtain ⟨⟨y, ⟨μ, ν⟩, h⟩, rfl⟩ := plaquetteEquiv.surjective σ
  rw [coboundary_one_apply _ _ h]
  have h1 := abs_le.1 (hu (linkEquiv (y, μ)))
  have h2 := abs_le.1 (hu (linkEquiv (y + e μ, ν)))
  have h3 := abs_le.1 (hu (linkEquiv (y + e ν, μ)))
  have h4 := abs_le.1 (hu (linkEquiv (y, ν)))
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

omit [Fintype s] [DecidableEq s] in
/-- **The torus reading of a box cochain is bounded by its `ℓ¹` mass over the box.** -/
theorem abs_boxPush_le {X : Type*} [AddCommGroup X] [DecidableEq X]
    (p : (Fin (n + 1) → ℤ) →+ X) (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (b : CubicalCell X (Fin (n + 1)) 1) :
    |((boxPush B p κ b : ℤ) : ℝ)| ≤ ∑ x ∈ B, ∑ I, |(κ ⟨x, I⟩ : ℝ)| := by
  rw [boxPush]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun _ _ _ ↦ abs_nonneg _).trans (Finset.sum_le_sum fun x _ ↦ ?_))
  exact Finset.single_le_sum (f := fun I ↦ |(κ ⟨x, I⟩ : ℝ)|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_univ b.dirs)

omit [Fintype s] [DecidableEq s] in
/-- **The shifted differences of a tilt of bounded mass and bounded exponent sizes are bounded**
([LP1, eq:diag-array-shift-size] for a fixed tilt): if the tilts `cVᵢ` eventually have mass at most
`A` and exponents of `ℓ¹` size at most `b`, then for every box shift `κ` the shifted differences
`cVᵢ^{[d u]} - cVᵢ`, `u` the torus reading of `(2π/r) κ`, are eventually bounded. -/
theorem exists_l1Norm_shift_sub_le {X : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (p : ∀ i, (Fin (n + 1) → ℤ) →+ X i)
    (cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)) {A b : ℝ}
    (hA : ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (cV i) ≤ A)
    (hb : ∀ᶠ i in Filter.atTop, ∀ β ∈ (cV i).coeff.support, (β.sum fun _ c ↦ |c|) ≤ b)
    (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    ∃ C : ℝ, ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
      (fun β ↦ RandomField.pairing β (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1
        (intShift r (boxPush B (p i) κ)))) (cV i) - cV i) ≤ C := by
  set S := ∑ x ∈ B, ∑ I, |(κ ⟨x, I⟩ : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine ⟨max A 0 * (Real.exp (max b 0 * (4 * (|2 * Real.pi / r| * S))) - 1), ?_⟩
  filter_upwards [hA, hb] with i hAi hbi
  have hu : ∀ c, |intShift r (boxPush B (p i) κ) c| ≤ |2 * Real.pi / r| * S := fun c ↦ by
    rw [intShift, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_boxPush_le (p i) κ c) (abs_nonneg _)
  have hK : ∀ β ∈ (cV i).coeff.support, |RandomField.pairing β
      (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1 (intShift r (boxPush B (p i) κ)))| ≤
        max b 0 * (4 * (|2 * Real.pi / r| * S)) := fun β hβ ↦
    (abs_pairing_le β _ (abs_coboundary_one_le _ hu)).trans (mul_le_mul_of_nonneg_right
      ((hbi β hβ).trans (le_max_left _ _)) (by positivity))
  refine (AddMonoidAlgebra.l1Norm_shift_sub_le _ _ hK).trans
    (mul_le_mul ?_ le_rfl ?_ (le_max_right _ _))
  · refine le_trans ?_ (hAi.trans (le_max_left _ _))
    rw [AddMonoidAlgebra.l1Norm, Finsupp.sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ norm_nonneg _
  · exact sub_nonneg.2 (Real.one_le_exp (by positivity))

end Tilt

/-! ### The reduction to two layers on a volume sequence -/

section VolumeFinal

variable [LinearOrder (BoxSpinor B s)]

/-- **[LP1, thm:diag-polynomial-reduction] on a volume sequence**: a box integrand `Y` of the slab
`lo, …, lo + ℓ` at depth `D + 8n + 5 + (ℓ - 1)(4n + 7)` has a two-layer box integrand `Y_P` at the
link plane between `lo + d` and `lo + d + 1`, chosen once on `ℤ^{n+1}`, with
`|μᵢᵗ(Y) - μᵢᵗ(Y_P)| ≤ C' t` for `0 ≤ t ≤ 1` and all large `i`, on tori eventually injective on the
box with backgrounds eventually agreeing with `τ₀` on the links based in it, for tilts with
eventually bounded shifted differences (`hC`) and laws with eventual a priori bounds (`hap`). -/
theorem IsBoxSlab.exists_twoLayer_norm_sub_le_mul
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n)
    {X : ℕ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, LinearOrder ((X i × SignedPerm (Fin (n + 1))) × s)]
    (p : ∀ i, (Fin (n + 1) → ℤ) →+ X i) (τ : ∀ i, CubicalCell (X i) (Fin (n + 1)) 1 → Circle)
    (cV : ∀ i, AddMonoidAlgebra ℂ (CubicalCell (X i) (Fin (n + 1)) 2 →₀ ℝ)) (hr : 0 < r)
    (hp : ∀ᶠ i in Filter.atTop, Set.InjOn (p i) B)
    (hτ : ∀ᶠ i in Filter.atTop, ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1,
      b.site ∈ B → τ i ⟨p i b.site, b.dirs⟩ = τ₀ b)
    (hC : ∀ κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ, ∃ C : ℝ,
      ∀ᶠ i in Filter.atTop, AddMonoidAlgebra.l1Norm (AddMonoidAlgebra.shift
        (fun β ↦ RandomField.pairing β (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1
          (intShift r (boxPush B (p i) κ)))) (cV i) - cV i) ≤ C)
    (hap : ∀ (P : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
      (κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ), ∃ K : ℝ,
      ∀ᶠ i in Filter.atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ∀ β ∈ AddSubmonoid.closure ((AddMonoidAlgebra.shift (fun β ↦ RandomField.pairing β
          (coboundary (fun μ ↦ p i (Pi.single μ 1)) 1 (intShift r (boxPush B (p i) κ))))
            (cV i) - cV i).coeff.support : Set _),
        ‖chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
            (NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
              (cV i)) * RandomField.char β : BoundedContinuousFunction
                (CubicalCell (X i) (Fin (n + 1)) 2 → ℝ) ℂ) (fieldStrength _ r 1 c) •
              boxIntegrand (p i) P c) /
          chamberFunctional (p i) γ w ρ M (τ i) r (fun c ↦
            NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ RandomField.charMonoidHom
              (cV i)) (fieldStrength _ r 1 c) • 1)‖ ≤ K)
    {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ) (hd : d + 1 ≤ ℓ)
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + 8 * n + 5 + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ Y', IsBoxTwoLayer B s μ (lo + d) D Y' ∧ ∃ C' : ℝ, ∀ᶠ i in Filter.atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (boxIntegrand (p i) Y) -
          tiltedValue (p i) γ w ρ M (τ i) r (cV i) t (boxIntegrand (p i) Y')‖ ≤ C' * t :=
  (hY.exists_reducesTo_twoLayer γ w ρ M τ₀ hγ hw hρ hn D d hd).elim fun Y' h ↦ ⟨Y', h.1,
    h.2.elim fun _ hL ↦ BoxReducesTo.eventually_norm_sub_le_mul γ w ρ M τ₀ p τ cV hr hp hτ hC
      hap hL⟩

end VolumeFinal

end AbelianGauge
