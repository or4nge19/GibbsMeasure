/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxPush
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero

/-!
# The outer polynomials of a box on the tori

The outer polynomial of [LP1, eq:diag-outer-polynomial] of a term `χ_k Ψ` and an integer shift
`κ` of `ℤ^{n+1}` supported deep in a box `B` is one box integrand (`boxOuter`), and on every
torus injective on the box, with background agreeing on the links based in the box, it reads as
the torus outer polynomial of the torus readings of `k`, `Ψ` and `κ`
(`boxIntegrand_boxOuter`):

* `bondPhaseC_map`, `shiftMatrix_map_apply`, `shiftMatrix_congr`: the fermion shift `Q_η` is
  natural in the lattice and local in the bonds;
* `boxShiftMatrix`: the fermion shift of the box, a matrix over the link polynomials of `ℤ^{n+1}`;
  `shiftMatrix_toTorus` and `shiftMatrix_eq_zero_of_notMem_range`: on the torus, the shift of
  the torus reading of `η` is the box shift on the images of the box spinors and vanishes
  elsewhere;
* `boxShiftExp`, `boxIntegrand_boxShiftExp`: `V_η = exp(-ψ̄ Q_η ψ)` of the box reads as that of
  the torus;
* `boxOuterScalar`, `boxOuter`, `boxOuter_mem`, `mapRingHom_boxOuter`: the outer polynomial of
  the box, its fields and its value at a configuration; `boxOuterScalar_eq` and
  `boxIntegrand_boxOuter`: its reading on the torus.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3 (eq:diag-shift-fermion-polynomial, eq:diag-outer-polynomial) and the proof of
  thm:diag-polynomial-reduction (the fixed support boxes of the volume transport).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra MeasureTheory

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The complex bond phases are natural in the lattice.** -/
theorem bondPhaseC_map (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhaseC p z (p x.1, x.2) i =
      bondPhaseC (AddMonoidHom.id _) (fun b ↦ z ⟨p b.site, b.dirs⟩) x i := by
  unfold bondPhaseC
  split_ifs <;> simp [linkEquiv_apply, map_sub]

/-- **The link under a bond is natural in the lattice.** -/
theorem bondLink_map (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) :
    bondLink p (p x.1, x.2) =
      ⟨p (bondLink (AddMonoidHom.id _) x).site, (bondLink (AddMonoidHom.id _) x).dirs⟩ := by
  unfold bondLink
  split_ifs <;> simp [linkEquiv_apply, map_sub]

/-- **A complex bond phase depends only on the link under the bond.** -/
theorem bondPhaseC_congr {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (x : X × SignedPerm (Fin (n + 1))) (h : z (bondLink p x) = z' (bondLink p x))
    (i : Fin (n + 2)) : bondPhaseC p z x i = bondPhaseC p z' x i := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [bondPhaseC_last, bondPhaseC_last, h]
  · simp [bondPhaseC, hi]

variable [DecidableEq X] {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The fermion shift is natural in the lattice**: between the images of two chamber spinors of
`ℤ^{n+1}` whose neighbours `p` separates from the row, the entry over `X` is the entry over
`ℤ^{n+1}` of the pulled-back fields. -/
theorem shiftMatrix_map_apply (z e : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (a b : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)
    (hnb : ∀ i, p (chamberNeighbor (AddMonoidHom.id _) a.1 i).1 = p b.1.1 →
      (chamberNeighbor (AddMonoidHom.id _) a.1 i).2 = b.1.2 →
        (chamberNeighbor (AddMonoidHom.id _) a.1 i).1 = b.1.1) :
    shiftMatrix p γ w ρ z e ((p a.1.1, a.1.2), a.2) ((p b.1.1, b.1.2), b.2) =
      shiftMatrix (AddMonoidHom.id _) γ w ρ (fun c ↦ z ⟨p c.site, c.dirs⟩)
        (fun c ↦ e ⟨p c.site, c.dirs⟩) a b := by
  simp only [shiftMatrix, Matrix.sum_apply, Matrix.hoppingMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [chamberNeighbor_map, bondPhaseC_map, bondPhaseC_map]
  refine if_congr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩ rfl rfl
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (hnb i h.1 h.2) h.2

/-- **The fermion shift is local**: its rows depend only on the fields at the link under the
bond of type `n + 1` of the row. -/
theorem shiftMatrix_congr {z z' e e' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (a b : (X × SignedPerm (Fin (n + 1))) × s) (hz : z (bondLink p a.1) = z' (bondLink p a.1))
    (he : e (bondLink p a.1) = e' (bondLink p a.1)) :
    shiftMatrix p γ w ρ z e a b = shiftMatrix p γ w ρ z' e' a b := by
  simp only [shiftMatrix, Matrix.sum_apply, Matrix.hoppingMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bondPhaseC_congr p a.1 hz, bondPhaseC_congr p a.1 he]

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)}

/-! ### Bonds near the box -/

section Bonds

variable {X : Type*} [AddCommGroup X] [DecidableEq X] {p : (Fin (n + 1) → ℤ) →+ X}

/-- The link under a bond is based within one step of the photon site of the bond. -/
theorem abs_bondLink_site_sub_le (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (μ : Fin (n + 1)) : |(bondLink (AddMonoidHom.id _) x).site μ - x.1 μ| ≤ 1 := by
  unfold bondLink
  split_ifs
  · simp
  · simp only [linkEquiv_apply, AddMonoidHom.id_apply, Pi.sub_apply, sub_sub_cancel_left,
      abs_neg]
    exact abs_single_le _ μ

/-- **A torus bond over a link where the torus reading of a deep box cochain is nonzero** lies
over the image of a box site: the photon site of the bond is the image of a site at depth `d`
of the box. -/
theorem exists_isInnerIn_of_boxPush_bondLink_ne_zero {R : Type*} [AddCommMonoid R]
    {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R} {d : ℕ}
    (hη : ∀ b, η b ≠ 0 → IsInnerIn B (d + 1) b.site) {y : X × SignedPerm (Fin (n + 1))}
    (h : boxPush B p η (bondLink p y) ≠ 0) : ∃ x, IsInnerIn B d x ∧ p x = y.1 := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, hxs⟩ := Finset.mem_filter.1 hx
  have hin := hη _ hne
  unfold bondLink at hxs
  split_ifs at hxs
  · exact ⟨x, hin.mono (by omega), hxs⟩
  · refine ⟨x + Pi.single (y.2.right 0) 1, hin.add fun μ ↦ abs_single_le _ μ, ?_⟩
    rw [map_add, hxs]
    simp

end Bonds

/-! ### The fermion shift of the box -/

section Shift

variable {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle)
  {r : ℝ} {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}

variable (r) in
/-- **The fermion shift of the box** ([LP1, eq:diag-shift-fermion-polynomial]): `Q_η` of
`ℤ^{n+1}` between the box spinors, in the background `τ₀`, as a matrix over the link polynomials
of `Λ ⊇ supp η`. -/
def boxShiftMatrix (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hη : ∀ b ∉ Λ, η b = 0) : Matrix (BoxSpinor B s) (BoxSpinor B s) (BoxLinks n r Λ) :=
  Matrix.of fun a b ↦ shiftMatrixCoeff (AddMonoidHom.id _) γ w ρ τ₀ (le_refl (BoxCoeff n r)) Λ q
    hη a.incl b.incl

theorem boxShiftMatrix_map (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hη : ∀ b ∉ Λ, η b = 0)
    (c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1) :
    (boxShiftMatrix γ w ρ τ₀ r (B := B) (s := s) q hη).map
        ((coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c).comp (BoxLinks n r Λ).subtype) =
      Matrix.of fun a b ↦ shiftMatrix (AddMonoidHom.id _) γ w ρ
        (fun b ↦ (((τ₀ * linkField c) b : Circle) : ℂ)) (shiftField q η) a.incl b.incl := by
  ext a b
  rfl

variable {X : Type*} [AddCommGroup X] [DecidableEq X] {p : (Fin (n + 1) → ℤ) →+ X} {τ₀}
  {τ : CubicalCell X (Fin (n + 1)) 1 → Circle}

/-- **On the images of the box spinors the torus shift is the box shift**, for a torus injective
on the box whose background agrees with `τ₀` on the links based in the box, and a shift supported
at depth `2`. -/
theorem shiftMatrix_toTorus (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hη : ∀ b, η b ≠ 0 → IsInnerIn B 2 b.site) (a b : BoxSpinor B s)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    shiftMatrix p γ w ρ (fun b ↦ (((τ * linkField c) b : Circle) : ℂ))
        (shiftField q (boxPush B p η)) (a.toTorus p) (b.toTorus p) =
      shiftMatrix (AddMonoidHom.id _) γ w ρ
        (fun b ↦ (((τ₀ * linkField (torusComap p c)) b : Circle) : ℂ)) (shiftField q η)
          a.incl b.incl := by
  by_cases ha : IsInnerIn B 1 a.1.1.1
  · have hnb : ∀ i, p (chamberNeighbor (AddMonoidHom.id _) a.incl.1 i).1 = p b.incl.1.1 →
        (chamberNeighbor (AddMonoidHom.id _) a.incl.1 i).2 = b.incl.1.2 →
          (chamberNeighbor (AddMonoidHom.id _) a.incl.1 i).1 = b.incl.1.1 :=
      fun i h1 _ ↦ hp (IsInnerIn.chamberNeighbor (d := 0) (x := a.incl.1) ha i).mem b.1.1.2 h1
    rw [show a.toTorus p = ((p a.incl.1.1, a.incl.1.2), a.incl.2) from rfl,
      show b.toTorus p = ((p b.incl.1.1, b.incl.1.2), b.incl.2) from rfl,
      shiftMatrix_map_apply p γ w ρ _ _ a.incl b.incl hnb]
    have hmem : (bondLink (AddMonoidHom.id _) a.incl.1).site ∈ B :=
      (IsInnerIn.bondLink_site (d := 0) (x := a.incl.1) ha).mem
    refine shiftMatrix_congr _ γ w ρ a.incl b.incl ?_ ?_
    · simp only [Pi.mul_apply, linkField_comapConfig]
      rw [hτ _ hmem]
    · simp only [shiftField]
      rw [boxPush_apply_of_eq hp (d := 1) (fun c hc ↦ (hη c hc).mono (by norm_num)) a.1.1.2
        (fun μ ↦ abs_bondLink_site_sub_le a.incl.1 μ) _ rfl]
  · have hR : shiftMatrix (AddMonoidHom.id _) γ w ρ
        (fun b ↦ (((τ₀ * linkField (torusComap p c)) b : Circle) : ℂ)) (shiftField q η)
          a.incl b.incl = 0 := by
      by_contra h
      have hin := hη _ (shiftMatrix_apply_ne_zero (AddMonoidHom.id _) γ w ρ _ q η h).1
      refine ha ?_
      have e : a.incl.1.1 = (bondLink (AddMonoidHom.id _) a.incl.1).site +
          (a.incl.1.1 - (bondLink (AddMonoidHom.id _) a.incl.1).site) := by abel
      rw [show a.1.1.1 = a.incl.1.1 from rfl, e]
      exact IsInnerIn.add (d := 1) (k := 1) hin fun μ ↦ by
        rw [Pi.sub_apply, abs_sub_comm]
        exact abs_bondLink_site_sub_le a.incl.1 μ
    have hL : shiftMatrix p γ w ρ (fun b ↦ (((τ * linkField c) b : Circle) : ℂ))
        (shiftField q (boxPush B p η)) (a.toTorus p) (b.toTorus p) = 0 := by
      by_contra h
      obtain ⟨x, hx, hxa⟩ := exists_isInnerIn_of_boxPush_bondLink_ne_zero (d := 1) hη
        (shiftMatrix_apply_ne_zero p γ w ρ _ q _ h).1
      exact ha (hp hx.mem a.1.1.2 hxa ▸ hx)
    rw [hR, hL]

/-- **Off the images of the box spinors the torus shift vanishes**, for a shift supported at
depth `1`. -/
theorem shiftMatrix_eq_zero_of_notMem_range (q : ℝ)
    {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hη : ∀ b, η b ≠ 0 → IsInnerIn B 1 b.site) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    {a' b' : (X × SignedPerm (Fin (n + 1))) × s}
    (h : ¬(a' ∈ Set.range (BoxSpinor.toTorus (B := B) (s := s) p) ∧
      b' ∈ Set.range (BoxSpinor.toTorus (B := B) (s := s) p))) :
    shiftMatrix p γ w ρ z (shiftField q (boxPush B p η)) a' b' = 0 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := shiftMatrix_apply_ne_zero p γ w ρ z q _ hne
  obtain ⟨x, hx, hxa⟩ := exists_isInnerIn_of_boxPush_bondLink_ne_zero (d := 0) hη h1
  obtain ⟨x', hx', hxb⟩ := exists_isInnerIn_of_boxPush_bondLink_ne_zero (d := 0) hη h2
  exact h ⟨⟨((⟨x, hx.mem⟩, a'.1.2), a'.2), Prod.ext (Prod.ext hxa rfl) rfl⟩,
    ⟨((⟨x', hx'.mem⟩, b'.1.2), b'.2), Prod.ext (Prod.ext hxb rfl) rfl⟩⟩

variable [Fintype s] [LinearOrder (BoxSpinor B s)]

/-- **The Gaussian form of the box shift read on the torus** is that of the torus shift. -/
theorem map_gaussianForm_boxShift [Fintype X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ} (hηΛ : ∀ b ∉ Λ, η b = 0)
    (hη : ∀ b, η b ≠ 0 → IsInnerIn B 2 b.site)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (gaussianForm
        ((boxShiftMatrix γ w ρ τ₀ r (B := B) q hηΛ).map ((coeffEval (AddMonoidHom.id _) r
          (BoxCoeff n r) (torusComap p c)).comp (BoxLinks n r Λ).subtype))) =
      gaussianForm (shiftMatrix p γ w ρ (fun b ↦ (((τ * linkField c) b : Circle) : ℂ))
        (shiftField q (boxPush B p η))) := by
  rw [boxShiftMatrix_map]
  exact map_extendByZero_gaussianForm (g := BoxSpinor.toTorus p) (BoxSpinor.toTorus_injective p hp)
    _ _ (fun a b ↦ shiftMatrix_toTorus γ w ρ hp hτ q hη a b c)
    fun a' b' h ↦ by_contra fun h' ↦ h (shiftMatrix_eq_zero_of_notMem_range γ w ρ q
      (fun b hb ↦ (hη b hb).mono (by norm_num)) _ h')

variable (τ₀) (r) in
/-- **The fermion shift factor of the box** `V_η = exp(-ψ̄ Q_η ψ)` ([LP1,
eq:diag-shift-fermion-polynomial]), as a finite exponential series of the nilpotent Gaussian form
of the box shift. -/
@[irreducible] def boxShiftExp (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hη : ∀ b ∉ Λ, η b = 0) :
    ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ) :=
  ∑ i ∈ Finset.range
      (isNilpotent_gaussianForm (boxShiftMatrix γ w ρ τ₀ r (B := B) q hη)).neg.choose,
    linkConst (AddMonoidHom.id _) (le_refl (BoxCoeff n r)) Λ ((i.factorial : ℂ)⁻¹) •
      (-gaussianForm (boxShiftMatrix γ w ρ τ₀ r (B := B) q hη)) ^ i

/-- **The fermion shift factor of the box is generated by the fields over the box spinors whose
bond of type `n + 1` lies over the support of the shift.** -/
theorem boxShiftExp_mem (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hη : ∀ b ∉ Λ, η b = 0) :
    boxShiftExp γ w ρ τ₀ r (B := B) q hη ∈ boxFields B s Λ
      {q' | η (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q').1).1) ≠ 0} := by
  unfold boxShiftExp
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.smul_mem _ (pow_mem (neg_mem
    (gaussianForm_mem_adjoin fun _ _ hab ↦ shiftMatrixCoeff_ne_zero (AddMonoidHom.id _) γ w ρ τ₀
      (le_refl (BoxCoeff n r)) Λ q hη hab)) i) _

/-- **The fermion shift factor of the box at a configuration** is the exponential of the Gaussian
form of the box shift there. -/
theorem mapRingHom_boxShiftExp (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hη : ∀ b ∉ Λ, η b = 0)
    (c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1) :
    mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c)
        (mapRingHom (BoxLinks n r Λ).subtype (boxShiftExp γ w ρ τ₀ r (B := B) q hη)) =
      IsNilpotent.exp (-gaussianForm ((boxShiftMatrix γ w ρ τ₀ r (B := B) q hη).map
        ((coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c).comp (BoxLinks n r Λ).subtype))) := by
  unfold boxShiftExp
  exact (mapRingHom_mapRingHom _ _ _).trans (mapRingHom_sum_smul_pow_gaussianForm _ _
    (coeffEval_linkConst (AddMonoidHom.id _) (le_refl (BoxCoeff n r)) Λ c) _
    (isNilpotent_gaussianForm (boxShiftMatrix γ w ρ τ₀ r (B := B) q hη)).neg.choose_spec)

/-- **The exponential of the evaluated box shift, read on the torus**, is that of the torus
shift. -/
theorem map_exp_gaussianForm_boxShift [Fintype X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ} (hηΛ : ∀ b ∉ Λ, η b = 0)
    (hη : ∀ b, η b ≠ 0 → IsInnerIn B 2 b.site)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    map (Function.ExtendByZero.linearMap ℂ (boxGen p)) (IsNilpotent.exp (-gaussianForm
        ((boxShiftMatrix γ w ρ τ₀ r (B := B) q hηΛ).map ((coeffEval (AddMonoidHom.id _) r
          (BoxCoeff n r) (torusComap p c)).comp (BoxLinks n r Λ).subtype)))) =
      IsNilpotent.exp (-gaussianForm (shiftMatrix p γ w ρ
        (fun b ↦ (((τ * linkField c) b : Circle) : ℂ)) (shiftField q (boxPush B p η)))) := by
  rw [IsNilpotent.map_exp (isNilpotent_gaussianForm _).neg, map_neg,
    map_gaussianForm_boxShift γ w ρ hp hτ q hηΛ hη c]

/-- **The fermion shift factor of the box read on the torus** is that of the torus, for a torus
injective on the box whose background agrees with `τ₀` on the links based in the box. -/
theorem boxIntegrand_boxShiftExp [Fintype X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    (q : ℝ) {η : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ} (hηΛ : ∀ b ∉ Λ, η b = 0)
    (hη : ∀ b, η b ≠ 0 → IsInnerIn B 2 b.site)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype (boxShiftExp γ w ρ τ₀ r (B := B) q hηΛ))
        c =
      IsNilpotent.exp (-gaussianForm (shiftMatrix p γ w ρ
        (fun b ↦ (((τ * linkField c) b : Circle) : ℂ)) (shiftField q (boxPush B p η)))) := by
  rw [boxIntegrand, mapRingHom_boxShiftExp, map_exp_gaussianForm_boxShift γ w ρ hp hτ q hηΛ hη c]

end Shift

/-! ### The outer polynomials of the box -/

section Outer

variable {s : Type*} [Fintype s] [DecidableEq s] [LinearOrder (BoxSpinor B s)]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}
  {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}

variable (B) in
/-- **The scalar of the outer polynomial of the box**: `e^{‖du‖²/2 + (2π/r)⟨k, u⟩}`,
`u = (2π/r) κ`, the sums over the plaquettes and the links based in the box. -/
def boxOuterScalar (r : ℝ) (k κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) : ℝ :=
  Real.exp ((∑ x ∈ B, ∑ I, coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single μ 1)) 1 (intShift r κ) ⟨x, I⟩ ^ 2) / 2 +
    2 * Real.pi / r * ∑ x ∈ B, ∑ I, (k ⟨x, I⟩ : ℝ) * intShift r κ ⟨x, I⟩)

variable (r Λ) in
/-- **The outer polynomial of the box** ([LP1, eq:diag-outer-polynomial]) of a term `χ_k Ψ` and an
integer shift `κ` (`u = (2π/r) κ`): `e^{‖du‖²/2 + (2π/r)⟨k, u⟩} V_u χ_{k + d*dκ} Ψ`, with
coefficients in the links of `Λ`. -/
@[irreducible] def boxOuter (k κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (hkκ : k + codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
      (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 κ) ∈
        supportedIn Λ)
    (hκ : ∀ b ∉ Λ, intShift r κ b = 0) (Ψ : ExteriorAlgebra ℂ (BoxSpinor B s ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra (BoxLinks n r Λ) (BoxSpinor B s ×ₗ Fin 2 → BoxLinks n r Λ) :=
  linkConst (AddMonoidHom.id _) (le_refl (BoxCoeff n r)) Λ (boxOuterScalar B r k κ : ℂ) •
    (boxShiftExp γ w ρ τ₀ r (2 * Real.pi / r) hκ *
      (linkElem (AddMonoidHom.id _) (le_refl (BoxCoeff n r)) Λ
          (boxChar_mem_linkPolynomialsOn (B := B) hkκ) •
        mapRingHom (linkConst (AddMonoidHom.id _) (le_refl (BoxCoeff n r)) Λ) Ψ))

/-- **The outer polynomial of the box is generated by the fields of `Ψ` and those over the box
spinors whose bond of type `n + 1` lies over the support of the shift.** -/
theorem boxOuter_mem (k κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (hkκ : k + codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
      (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 κ) ∈
        supportedIn Λ)
    (hκ : ∀ b ∉ Λ, intShift r κ b = 0) {Q : Set (BoxSpinor B s ×ₗ Fin 2)}
    {Ψ : ExteriorAlgebra ℂ (BoxSpinor B s ×ₗ Fin 2 → ℂ)}
    (hΨ : Ψ ∈ Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ _ q)) '' Q)) :
    boxOuter γ w ρ τ₀ r Λ k κ hkκ hκ Ψ ∈ boxFields B s Λ
      (Q ∪ {q' | intShift r κ (bondLink (AddMonoidHom.id _) (BoxSpinor.incl (ofLex q').1).1) ≠
        0}) := by
  unfold boxOuter
  refine Subalgebra.smul_mem _ (mul_mem ?_ (Subalgebra.smul_mem _ ?_ _)) _
  · exact boxFields_mono (fun _ h ↦ Or.inr h) (boxShiftExp_mem γ w ρ (τ₀ := τ₀) _ hκ)
  · exact boxFields_mono (fun _ h ↦ Or.inl h) (mapRingHom_mem_adjoin _ hΨ)

/-- **The outer polynomial of the box at a configuration.** -/
theorem mapRingHom_boxOuter (k κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (hkκ : k + codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
      (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 κ) ∈
        supportedIn Λ)
    (hκ : ∀ b ∉ Λ, intShift r κ b = 0) (Ψ : ExteriorAlgebra ℂ (BoxSpinor B s ×ₗ Fin 2 → ℂ))
    (c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1) :
    mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c)
        (mapRingHom (BoxLinks n r Λ).subtype (boxOuter γ w ρ τ₀ r Λ k κ hkκ hκ Ψ)) =
      (boxOuterScalar B r k κ : ℂ) • (IsNilpotent.exp (-gaussianForm
        ((boxShiftMatrix γ w ρ τ₀ r (B := B) (2 * Real.pi / r) hκ).map
          ((coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c).comp (BoxLinks n r Λ).subtype))) *
        (boxChar B (k + codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
          (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 κ)) c •
            Ψ)) := by
  have hL := coeffEval_linkConst (AddMonoidHom.id (Fin (n + 1) → ℤ)) (le_refl (BoxCoeff n r)) Λ c
  have hΨ : mapRingHom ((coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c).comp
      (BoxLinks n r Λ).subtype)
        (mapRingHom (linkConst (AddMonoidHom.id _) (le_refl (BoxCoeff n r)) Λ) Ψ) = Ψ := by
    rw [mapRingHom_mapRingHom, hL, mapRingHom_id]
  have hs (a : ℂ) : ((coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c).comp
      (BoxLinks n r Λ).subtype) (linkConst (AddMonoidHom.id _) (le_refl (BoxCoeff n r)) Λ a) =
        a := by
    rw [← RingHom.comp_apply, hL, RingHom.id_apply]
  unfold boxOuter
  rw [mapRingHom_smul, map_mul, mapRingHom_smul, map_mul]
  refine congrArg₂ (· • ·) (hs _) (congrArg₂ (· * ·)
    (mapRingHom_boxShiftExp γ w ρ (B := B) (τ₀ := τ₀) (2 * Real.pi / r) hκ c) ?_)
  exact (congrArg _ (mapRingHom_smul _ _ _)).trans ((mapRingHom_smul _ _ _).trans
    (congrArg₂ (· • ·) rfl ((mapRingHom_mapRingHom _ _ _).trans hΨ)))

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X}
  {τ : CubicalCell X (Fin (n + 1)) 1 → Circle} {τ₀}

omit [Fintype s] [DecidableEq s] [LinearOrder (BoxSpinor B s)]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The scalar of the outer polynomial of the box is that of the torus.** -/
theorem boxOuterScalar_eq (hp : Set.InjOn p B)
    (k κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (hκ : ∀ b, κ b ≠ 0 → IsInnerIn B 1 b.site) :
    Real.exp ((∑ σ, coboundary (fun μ ↦ p (Pi.single μ 1)) 1
        (fun b ↦ 2 * Real.pi / r * ((boxPush B p κ b : ℤ) : ℝ)) σ ^ 2) / 2 +
      2 * Real.pi / r * ∑ b, ((boxPush B p k b : ℤ) : ℝ) *
        (2 * Real.pi / r * ((boxPush B p κ b : ℤ) : ℝ))) =
      boxOuterScalar B r k κ := by
  have hu : (fun b ↦ 2 * Real.pi / r * ((boxPush B p κ b : ℤ) : ℝ)) = boxPush B p (intShift r κ) :=
    funext fun b ↦ (boxPush_comp hp (g := fun a : ℤ ↦ 2 * Real.pi / r * (a : ℝ)) (by simp) κ b).symm
  have hu1 : ∀ b, intShift r κ b ≠ 0 → IsInnerIn B 1 b.site := fun b hb ↦
    hκ b fun h ↦ hb (by simp [intShift, h])
  have hd : coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (boxPush B p (intShift r κ)) =
      boxPush B p (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
        (intShift r κ)) :=
    funext (coboundary_boxPush hp hu1)
  have hin : ∑ x ∈ B, ∑ I, (k ⟨x, I⟩ : ℝ) * (2 * Real.pi / r *
      ((boxPush B p κ ⟨p x, I⟩ : ℤ) : ℝ)) = ∑ x ∈ B, ∑ I, (k ⟨x, I⟩ : ℝ) * intShift r κ ⟨x, I⟩ :=
    Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun I _ ↦ by
      rw [boxPush_apply_of_mem hp _ hx _ rfl]
      rfl
  rw [boxOuterScalar, hu, hd, sum_boxPush hp _ (fun _ a ↦ a ^ 2) fun _ ↦ by simp,
    sum_boxPush hp k (fun b a ↦ (a : ℝ) * (2 * Real.pi / r * ((boxPush B p κ b : ℤ) : ℝ)))
      fun _ ↦ by simp, hin]

/-- **The outer polynomial of the box read on the torus** ([LP1, eq:diag-outer-polynomial]): on
every torus injective on the box whose background agrees with `τ₀` on the links based in the
box, the box outer polynomial of `k`, `κ`, `Ψ` reads as the torus outer polynomial of the torus
readings of `k`, `Ψ` and `κ`, for `κ` supported at depth `2`. -/
theorem boxIntegrand_boxOuter (hr : r ≠ 0) (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    (k κ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (hkκ : k + codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
      (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 κ) ∈
        supportedIn Λ)
    (hκ : ∀ b ∉ Λ, intShift r κ b = 0) (hκ2 : ∀ b, κ b ≠ 0 → IsInnerIn B 2 b.site)
    (Ψ : ExteriorAlgebra ℂ (BoxSpinor B s ×ₗ Fin 2 → ℂ))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (mapRingHom (BoxLinks n r Λ).subtype (boxOuter γ w ρ τ₀ r Λ k κ hkκ hκ Ψ)) c =
      outerPolynomial p γ w ρ τ (boxPush B p k)
        (map (Function.ExtendByZero.linearMap ℂ (boxGen p)) Ψ) (intShift r (boxPush B p κ)) c := by
  have hκ1 : ∀ b, κ b ≠ 0 → IsInnerIn B 1 b.site := fun b hb ↦ (hκ2 b hb).mono (by norm_num)
  have hu : (fun b ↦ 2 * Real.pi / r * ((boxPush B p κ b : ℤ) : ℝ)) = boxPush B p (intShift r κ) :=
    funext fun b ↦ (boxPush_comp hp (g := fun a : ℤ ↦ 2 * Real.pi / r * (a : ℝ)) (by simp) κ b).symm
  have hu2 : ∀ b, intShift r κ b ≠ 0 → IsInnerIn B 2 b.site := fun b hb ↦
    hκ2 b fun h ↦ hb (by simp [intShift, h])
  have hchar : linkChar p r (boxPush B p k + codiff (fun μ ↦ p (Pi.single μ 1)) 1
      (coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (boxPush B p κ))) c =
      boxChar B (k + codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
        (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 κ))
          (torusComap p c) := by
    rw [show codiff (fun μ ↦ p (Pi.single μ 1)) 1 (coboundary (fun μ ↦ p (Pi.single μ 1)) 1
      (boxPush B p κ)) = boxPush B p (codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single μ 1)) 1 (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single μ 1)) 1 κ)) from funext (codiff_coboundary_boxPush hp hκ1),
      ← boxPush_add, linkChar_boxPush p hp]
  have h1 := mapRingHom_boxOuter γ w ρ τ₀ k κ hkκ hκ Ψ (torusComap p c)
  have h2 := map_exp_gaussianForm_boxShift γ w ρ hp hτ (2 * Real.pi / r) hκ hu2 c
  rw [← hu] at h2
  have h3 := outerPolynomial_intCast p γ w ρ τ hr (boxPush B p k) (boxPush B p κ)
    (map (Function.ExtendByZero.linearMap ℂ (boxGen p)) Ψ) c
  rw [hchar, boxOuterScalar_eq hp k κ hκ1] at h3
  refine Eq.trans ?_ h3.symm
  rw [boxIntegrand, h1, map_smul, map_mul, map_smul, h2]

end Outer

end AbelianGauge
