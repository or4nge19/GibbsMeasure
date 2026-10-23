/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Periodize
public import GibbsMeasure.Mathlib.Data.Int.CoordinateBox
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WeightedNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianExpectation
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.Basic
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Model.LatticeGauge.Abelian.Fourier
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChainAdjustment
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Scaling
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Local renormalization data on finite covers

This file owns the cover-independent algebra behind [CV1, Propositions 4.1, 4.2, 5.1, 5.2 and
Theorem B] (`CVM1.tex`, lines 1074--1935).

The torus projections are `OddCover.siteProj` and `OddCover.linkProj`. Photon fields pull back
periodically, while chamber fermions acquire `OddCover.fermionSign`; `photonProjection_mulVec`
and `fermionProjection_mulVec` prove the two exact intertwining identities from the signed image
kernel. The two torus-local Grassmann algebras are represented by their common covering
generators, so their canonical local isomorphism is literally the identity (`commonLiftEquiv`).
This avoids a second carrier for the same free algebra. `projectedRow_eq_of_supported` says that
a signed image kernel has only its identity image on a common nonwrapping lift.
`PrimitiveSystem.project_isPrimitive` specializes finite-fibre periodization to the factor `64`
in [CV1, equation
`eq:rgcov-exponential-image-sum`].  Finally, `renormalizationStep_agree_of_agree` packages the
one-step comparison: equality of the two scalar extractions, box normalization and local output
implies equality of the outgoing couplings and preservation of local agreement.
-/

@[expose] public section

open ExteriorAlgebra
open Matrix
open scoped Matrix

namespace AbelianGauge

/-! ### Periodic and antiperiodic fields on a finite cover -/

namespace OddCover

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J N : ℕ) [NeZero J] [NeZero N]

/-- The quotient from the torus of side `J * N` to the torus of side `N`, coordinatewise.
This is the carrier projection `p : T₂ → T₁` of [CV1, §4.1] (`CVM1.tex`, lines 997--1008). -/
def siteProj (x : ι → ZMod (J * N)) : ι → ZMod N :=
  fun μ ↦ ZMod.castHom (Dvd.intro_left J rfl) (ZMod N) (x μ)

/-- The canonical representative lift is a section of the finite-cover projection. -/
@[simp]
theorem siteProj_minimalLift (x : ι → ZMod N) :
    siteProj J N (LatticeGauge.minimalLift J N x) = x := by
  funext μ
  exact LatticeGauge.castHom_minimalLift x μ

/-- The finite-cover projection is onto. -/
theorem siteProj_surjective : Function.Surjective (siteProj (ι := ι) J N) := by
  intro x
  exact ⟨LatticeGauge.minimalLift J N x, siteProj_minimalLift J N x⟩

/-- The projection of directed lattice links; directions are unchanged by the cover. -/
def linkProj (l : LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι) :
    LatticeGauge.LatticeLink (ι → ZMod N) ι :=
  ⟨siteProj J N l.site, l.dir⟩

/-- The canonical lift of a directed lattice link. -/
def linkLift (l : LatticeGauge.LatticeLink (ι → ZMod N) ι) :
    LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι :=
  ⟨LatticeGauge.minimalLift J N l.site, l.dir⟩

@[simp]
theorem linkProj_linkLift (l : LatticeGauge.LatticeLink (ι → ZMod N) ι) :
    linkProj J N (linkLift J N l) = l := by
  cases l
  simp [linkProj, linkLift]

/-- Periodic pullback of a photon link field. -/
def photonPullback {R : Type*}
    (A : LatticeGauge.LatticeLink (ι → ZMod N) ι → R) :
    LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι → R :=
  fun l ↦ A (linkProj J N l)

@[simp]
theorem photonPullback_apply {R : Type*}
    (A : LatticeGauge.LatticeLink (ι → ZMod N) ι → R)
    (l : LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι) :
    photonPullback J N A l = A (linkProj J N l) :=
  rfl

/-- The sign of the antiperiodic lift, read from the deck cell of each coordinate. For odd `J`,
the antiperiodic character at side `N` agrees with the one at side `J * N`. -/
def fermionSign (x : ι → ZMod (J * N)) : ℂ :=
  (-1 : ℂ) ^ ∑ μ, (x μ).val / N

/-- Oddness is exactly the compatibility of the antiperiodic characters at side `N` and side
`J * N`: crossing `J` small periods has sign `-1`. -/
theorem fermionCharacter_odd (hJ : Odd J) : (-1 : ℂ) ^ J = -1 :=
  hJ.neg_one_pow

@[simp]
theorem norm_fermionSign (x : ι → ZMod (J * N)) : ‖fermionSign J N x‖ = 1 := by
  simp [fermionSign]

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The chamber index projection preserves the chamber label and spin component. -/
def chamberProj
    (a : ((ι → ZMod (J * N)) × SignedPerm ι) × s) :
    ((ι → ZMod N) × SignedPerm ι) × s :=
  ((siteProj J N a.1.1, a.1.2), a.2)

/-- The canonical lift of a chamber index. -/
def chamberLift
    (a : ((ι → ZMod N) × SignedPerm ι) × s) :
    ((ι → ZMod (J * N)) × SignedPerm ι) × s :=
  ((LatticeGauge.minimalLift J N a.1.1, a.1.2), a.2)

@[simp]
theorem chamberProj_chamberLift (a : ((ι → ZMod N) × SignedPerm ι) × s) :
    chamberProj J N (chamberLift J N a) = a := by
  rcases a with ⟨⟨x, g⟩, a⟩
  simp [chamberProj, chamberLift]

/-- Antiperiodic pullback of a chamber spinor. -/
def fermionPullback
    (ψ : ((ι → ZMod N) × SignedPerm ι) × s → ℂ) :
    ((ι → ZMod (J * N)) × SignedPerm ι) × s → ℂ :=
  fun a ↦ fermionSign J N a.1.1 * ψ (chamberProj J N a)

@[simp]
theorem fermionPullback_apply
    (ψ : ((ι → ZMod N) × SignedPerm ι) × s → ℂ)
    (a : ((ι → ZMod (J * N)) × SignedPerm ι) × s) :
    fermionPullback J N ψ a = fermionSign J N a.1.1 * ψ (chamberProj J N a) :=
  rfl

/-- The photon operator on the smaller torus obtained from the periodic image kernel. -/
def photonProjection
    (A : Matrix (LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι)
      (LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι) ℂ) :
    Matrix (LatticeGauge.LatticeLink (ι → ZMod N) ι)
      (LatticeGauge.LatticeLink (ι → ZMod N) ι) ℂ :=
  Matrix.periodize (linkLift J N) (linkProj J N) (fun _ ↦ 1) A

/-- **Exact photon intertwining** under a finite cover ([CV1, §4.1], lines 1019--1061): the
periodic image kernel acts on a photon field exactly by restricting the covering operator. -/
theorem photonProjection_mulVec
    (A : Matrix (LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι)
      (LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι) ℂ)
    (v : LatticeGauge.LatticeLink (ι → ZMod N) ι → ℂ) :
    photonProjection J N A *ᵥ v =
      fun l ↦ (A *ᵥ photonPullback J N v) (linkLift J N l) := by
  rw [photonProjection,
    Matrix.periodize_mulVec (linkLift J N) (linkProj J N) (fun _ ↦ (1 : ℂ)) A v]
  funext l
  simp only [mulVec, dotProduct, one_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [photonPullback_apply]

/-- The chamber-fermion operator on the smaller torus obtained from the signed image kernel. -/
def fermionProjection
    (A : Matrix (((ι → ZMod (J * N)) × SignedPerm ι) × s)
      (((ι → ZMod (J * N)) × SignedPerm ι) × s) ℂ) :
    Matrix (((ι → ZMod N) × SignedPerm ι) × s)
      (((ι → ZMod N) × SignedPerm ι) × s) ℂ :=
  Matrix.periodize (chamberLift J N) (chamberProj J N)
    (fun a ↦ fermionSign J N a.1.1) A

/-- **Exact fermion intertwining** under an odd cover ([CV1,
`eq:rgcov-exact-fermion-intertwining`], lines 1043--1061): the signed image kernel acts on a
spinor exactly by restricting the covering operator applied to its antiperiodic pullback. -/
theorem fermionProjection_mulVec
    (A : Matrix (((ι → ZMod (J * N)) × SignedPerm ι) × s)
      (((ι → ZMod (J * N)) × SignedPerm ι) × s) ℂ)
    (v : ((ι → ZMod N) × SignedPerm ι) × s → ℂ) :
    fermionProjection J N A *ᵥ v =
      fun a ↦ (A *ᵥ fermionPullback J N v) (chamberLift J N a) := by
  rw [fermionProjection,
    Matrix.periodize_mulVec (chamberLift J N) (chamberProj J N)
      (fun a ↦ fermionSign J N a.1.1) A v]
  funext a
  simp only [mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro t _
  rw [fermionPullback_apply]

end OddCover

section CommonLift

variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical algebra isomorphism on a common lift.  Both local algebras use the same covering
generators, hence no relabelled or quotient Grassmann carrier is needed. -/
def commonLiftEquiv : ExteriorAlgebra R M ≃ₐ[R] ExteriorAlgebra R M :=
  AlgEquiv.refl

@[simp]
theorem commonLiftEquiv_apply (x : ExteriorAlgebra R M) : commonLiftEquiv R M x = x :=
  rfl

@[simp]
theorem commonLiftEquiv_symm : (commonLiftEquiv R M).symm = commonLiftEquiv R M :=
  rfl

end CommonLift

section CommonLiftOperations

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The common-lift equivalence identifies the concrete local subalgebras generated by a set of
covering generators ([CV1, Proposition 5.1], lines 1469--1482). -/
@[simp]
theorem commonLiftEquiv_mem_adjoin (legs : Set M) (x : ExteriorAlgebra R M) :
    commonLiftEquiv R M x ∈ Algebra.adjoin R (ExteriorAlgebra.ι R '' legs) ↔
      x ∈ Algebra.adjoin R (ExteriorAlgebra.ι R '' legs) :=
  Iff.rfl

/-- Coefficient extraction and restriction commute with the common lift. -/
@[simp]
theorem commonLiftEquiv_coeffRestrict {I : Type*} [Fintype I] [LinearOrder I]
    (b : Module.Basis I R M) (p : Finset I → Prop) [DecidablePred p]
    (x : ExteriorAlgebra R M) :
    commonLiftEquiv R M (coeffRestrict b p x) =
      coeffRestrict b p (commonLiftEquiv R M x) :=
  rfl

/-- Every linear local operation on the common covering algebra, including a box marginal, is
intertwined by the common lift. -/
@[simp]
theorem commonLiftEquiv_linearMap
    (T : ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M) (x : ExteriorAlgebra R M) :
    commonLiftEquiv R M (T x) = T (commonLiftEquiv R M x) :=
  rfl

/-- Exterior-algebra scaling by a linear generator map commutes with the common lift. -/
@[simp]
theorem commonLiftEquiv_map (f : M →ₗ[R] M) (x : ExteriorAlgebra R M) :
    commonLiftEquiv R M (ExteriorAlgebra.map f x) =
      ExteriorAlgebra.map f (commonLiftEquiv R M x) :=
  rfl

end CommonLiftOperations

section CommonLiftAdjustment

variable {G : Type*} [Fintype G] [LinearOrder G]

/-- The shortest-chain adjustment of `ChainAdjustment` commutes with the common lift, because
both torus-local algebras use the same covering generators ([CV1, §5.4], lines 1820--1832). -/
@[simp]
theorem commonLiftEquiv_adjust (img : G → G → ℂ) (p : Finset G → Prop) [DecidablePred p]
    (x : ExteriorAlgebra ℂ (G → ℂ)) :
    commonLiftEquiv ℂ (G → ℂ) (Extraction.adjust img p x) =
      Extraction.adjust img p (commonLiftEquiv ℂ (G → ℂ) x) :=
  rfl

end CommonLiftAdjustment

section CommonLiftGaussianIntegral

variable {κ N : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]

/-- The normalized Gaussian box marginal, including its Wick exponential, commutes with the
common lift ([CV1, §5.4], lines 1804--1819). -/
@[simp]
theorem commonLiftEquiv_gaussianPartialIntegral (ν : κ → ℂˣ)
    (x : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × N)) :
    commonLiftEquiv ℂ N (gaussianPartialIntegral ν x) =
      gaussianPartialIntegral ν (commonLiftEquiv ℂ ((κ ×ₗ Fin 2 → ℂ) × N) x) :=
  rfl

end CommonLiftGaussianIntegral

section CommonLiftNorm

variable {R M : Type*} [NormedCommRing R] [AddCommGroup M] [Module R M]

/-- The common-lift isomorphism preserves every weighted coefficient norm because the covering
basis and its weights are literally the same on both sides. -/
theorem weightedCoeffNorm_commonLiftEquiv {I : Type*} [Fintype I] [LinearOrder I]
    {b : Module.Basis I R M} (w : I → ℝ) (x : ExteriorAlgebra R M) :
    weightedCoeffNorm b w (commonLiftEquiv R M x) = weightedCoeffNorm b w x :=
  rfl

end CommonLiftNorm

section UniqueLift

variable {α β : Type*}

/-- A point in the image of a set on which the covering projection is injective has exactly one
lift in that set.  This is the set-theoretic content of [CV1, Proposition 5.1]. -/
theorem existsUnique_lift_of_injOn (p : α → β) (s : Set α) (hinj : Set.InjOn p s)
    {y : β} (hy : y ∈ p '' s) : ∃! x, x ∈ s ∧ p x = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact ⟨x, ⟨hx, rfl⟩, fun z hz ↦ hinj hz.1 hx hz.2⟩

variable {ι : Type*}

/-- Projection from an integer covering lattice to a torus is injective on every set whose
coordinate span is strictly smaller than the side.  Applied to `N(X)`, the span estimate in
[CV1, Proposition 5.1] is the nonwrapping/admissibility criterion (`CVM1.tex`, lines 1431--1442).
-/
theorem intCast_injOn_of_coordSpan_lt (N : ℕ) (s : Set (ι → ℤ))
    (hspan : ∀ x ∈ s, ∀ y ∈ s, ∀ μ, |x μ - y μ| < N) :
    Set.InjOn (fun x μ ↦ (x μ : ZMod N)) s := by
  intro x hx y hy hxy
  funext μ
  have hcast : (x μ : ZMod N) = y μ := congrFun hxy μ
  have hdvd : (N : ℤ) ∣ y μ - x μ :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x μ) (y μ) N).mp hcast
  have hlt : |y μ - x μ| < (N : ℤ) := by
    simpa [abs_sub_comm] using hspan x hx y hy μ
  have hzero : y μ - x μ = 0 := Int.eq_zero_of_abs_lt_dvd hdvd hlt
  omega

end UniqueLift

section ComparisonNeighborhood

variable {ι : Type*}

/-- The comparison neighborhood `N(X)` of [CV1, Proposition 5.1]
(`CVM1.tex`, lines 1418--1467), expressed through the lower and upper corners of the smallest
rectangular union of covering cubes.  The box is thickened by `6 d_U M` lattice units. -/
def comparisonNeighborhood (a b : ι → ℤ) (dU M : ℕ) : Set (ι → ℤ) :=
  Int.thickenedCoordinateBox a b (6 * dU * M)

/-- Admissibility of the rectangular covering box: every side is at most
`ℓ - 14 d_U M`, exactly as in [CV1, Proposition 5.1]. -/
def IsAdmissibleComparisonBox (ℓ dU M : ℕ) (a b : ι → ℤ) : Prop :=
  ∀ μ, b μ - a μ ≤ (ℓ : ℤ) - 14 * dU * M

/-- **The strict span of the actual comparison neighborhood.**  Admissibility leaves
`14 d_U M` of room; thickening both faces by `6 d_U M` uses twelve of those units, leaving the
strict margin `2 d_U M`. -/
theorem abs_sub_lt_side_of_mem_comparisonNeighborhood {ℓ dU M : ℕ} {a b x y : ι → ℤ}
    (hdU : 0 < dU) (hM : 0 < M) (hadm : IsAdmissibleComparisonBox ℓ dU M a b)
    (hx : x ∈ comparisonNeighborhood a b dU M)
    (hy : y ∈ comparisonNeighborhood a b dU M) (μ : ι) :
    |x μ - y μ| < ℓ := by
  have hspan := Int.abs_sub_lt_width_add_two_mul_of_mem_thickenedCoordinateBox
    (r := (6 * dU * M : ℕ)) hx hy μ
  have hwidth := hadm μ
  have hradius : (2 : ℤ) * (6 * dU * M : ℕ) = 12 * (dU : ℤ) * M := by
    push_cast
    ring
  have hbound :
      b μ - a μ + (2 : ℤ) * (6 * dU * M : ℕ) ≤ (ℓ : ℤ) - 2 * dU * M := by
    rw [hradius]
    nlinarith
  have hmargin : (ℓ : ℤ) - 2 * dU * M < ℓ := by
    have hdU' : (0 : ℤ) < dU := by exact_mod_cast hdU
    have hM' : (0 : ℤ) < M := by exact_mod_cast hM
    have hprod : (0 : ℤ) < (dU : ℤ) * M := mul_pos hdU' hM'
    nlinarith
  exact (hspan.trans_le hbound).trans hmargin

/-- Projection to the torus of side `ℓ` is injective on the manuscript neighborhood `N(X)` of
every admissible rectangular covering box. -/
theorem intCast_injOn_comparisonNeighborhood {ℓ dU M : ℕ} {a b : ι → ℤ}
    (hdU : 0 < dU) (hM : 0 < M) (hadm : IsAdmissibleComparisonBox ℓ dU M a b) :
    Set.InjOn (fun x μ ↦ (x μ : ZMod ℓ)) (comparisonNeighborhood a b dU M) := by
  apply intCast_injOn_of_coordSpan_lt
  intro x hx y hy μ
  exact abs_sub_lt_side_of_mem_comparisonNeighborhood hdU hM hadm hx hy μ

/-- Every projected point of the manuscript neighborhood `N(X)` has a unique lift in that
neighborhood. -/
theorem existsUnique_lift_comparisonNeighborhood {ℓ dU M : ℕ} {a b : ι → ℤ}
    (hdU : 0 < dU) (hM : 0 < M) (hadm : IsAdmissibleComparisonBox ℓ dU M a b)
    {y : ι → ZMod ℓ}
    (hy : y ∈ (fun x μ ↦ (x μ : ZMod ℓ)) '' comparisonNeighborhood a b dU M) :
    ∃! x, x ∈ comparisonNeighborhood a b dU M ∧ (fun μ ↦ (x μ : ZMod ℓ)) = y := by
  exact existsUnique_lift_of_injOn _ _
    (intCast_injOn_comparisonNeighborhood hdU hM hadm) hy

end ComparisonNeighborhood

section SupportedRows

variable {R ι ι' κ κ' : Type*} [Fintype κ'] [DecidableEq κ] [Semiring R]

/-- On a common nonwrapping lift, a local row of the signed image kernel equals the covering row:
all nonidentity images vanish and the identity character is one. -/
theorem projectedRow_eq_of_supported (rowLift : ι → ι') (colProj : κ' → κ)
    (weight : κ' → R) (A : Matrix ι' κ' R) (i : ι) (j : κ) (t : κ')
    (ht : colProj t = j) (hweight : weight t = 1)
    (hsupp : ∀ u, colProj u = j → u ≠ t → A (rowLift i) u = 0) :
    Matrix.periodize rowLift colProj weight A i j = A (rowLift i) t := by
  rw [Matrix.periodize_eq_single_of_support rowLift colProj weight A i j t ht hsupp, hweight,
    one_mul]

end SupportedRows

namespace PrimitiveSystem

variable {R ι ι' κ κ' : Type*} [Fintype κ'] [DecidableEq κ] [NormedRing R]

/-- The deck-image exponential sum in three dimensions is at most `64` once the dimensionless
decay between neighboring images is at least one. -/
theorem deckImageSum_le_sixtyFour {J : ℕ} [NeZero J] (x : Fin 3 → ZMod J) {δ : ℝ}
    (hδ : 1 ≤ δ) :
    ∑ y, Real.exp (-(δ * LatticeGauge.torusDist x y)) ≤ 64 := by
  have hδ0 : 0 < δ := lt_of_lt_of_le zero_lt_one hδ
  have he : Real.exp (-δ) ≤ 1 / 2 := by
    have h1 : Real.exp (-δ) ≤ Real.exp (-1) := Real.exp_le_exp.2 (neg_le_neg hδ)
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_lt_one_div_of_lt (by norm_num) Real.exp_one_gt_two
    exact h1.trans h2.le
  have hden : 0 < 1 - Real.exp (-δ) := by
    have := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ0)
    linarith
  have hfrac : 2 / (1 - Real.exp (-δ)) ≤ 4 := by
    rw [div_le_iff₀ hden]
    nlinarith
  calc
    ∑ y, Real.exp (-(δ * LatticeGauge.torusDist x y)) ≤
        (2 / (1 - Real.exp (-δ))) ^ Fintype.card (Fin 3) :=
      LatticeGauge.sum_exp_neg_mul_torusDist_le x hδ0
    _ = (2 / (1 - Real.exp (-δ))) ^ 3 := by norm_num
    _ ≤ 4 ^ 3 := pow_le_pow_left₀ (by positivity) hfrac 3
    _ = 64 := by norm_num

/-- An additive-distance corollary of the deck-image sum.  If one deck step costs `M` and
`γ M ≥ 1`, summing `exp (-γ (d + M distance))` over the three-dimensional deck torus costs at
most the factor `64`, uniformly in its side. -/
theorem deckImageSum_add_torusDist_le_sixtyFour {J : ℕ} [NeZero J]
    (x : Fin 3 → ZMod J) {γ M d : ℝ} (hγM : 1 ≤ γ * M) :
    ∑ y, Real.exp (-γ * (d + M * LatticeGauge.torusDist x y)) ≤
      64 * Real.exp (-γ * d) := by
  have hsum := deckImageSum_le_sixtyFour x hγM
  calc
    ∑ y, Real.exp (-γ * (d + M * LatticeGauge.torusDist x y)) =
        Real.exp (-γ * d) *
          ∑ y, Real.exp (-(γ * M * LatticeGauge.torusDist x y)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-γ * d) * 64 :=
      mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    _ = 64 * Real.exp (-γ * d) := by ring

/-- The uniform projection estimate of [CV1, Proposition 4.2]: if the covering kernel has
constant `C` and the exponential image sum costs at most `64`, the projected kernel has constant
`64 C`.  Polymer summation can subsequently multiply this by its independent factor `K₀`. -/
theorem project_isPrimitive (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Matrix ι' κ' R) (d₂ : ι → κ' → ℝ) (d₁ : ι → κ → ℝ) (C γ : ℝ)
    (hweight : ∀ t, ‖weight t‖ ≤ 1)
    (hA : ∀ i t, ‖A (rowLift i) t‖ ≤ C * Real.exp (-γ * d₂ i t))
    (himage : ∀ i j, ∑ t with colProj t = j, Real.exp (-γ * d₂ i t) ≤
      64 * Real.exp (-γ * d₁ i j)) (hC : 0 ≤ C) (i : ι) (j : κ) :
    ‖Matrix.periodize rowLift colProj weight A i j‖ ≤
      (64 * C) * Real.exp (-γ * d₁ i j) := by
  have h := Matrix.norm_periodize_apply_le_exp rowLift colProj weight A d₂ d₁ C γ 64
    hweight hA himage hC i j
  nlinarith

/-- Adding the polymer-image factor `K₀` gives the common primitive constant
`C_w = 64 K₀ C_w⁽¹⁾` of [CV1, equation `eq:rgcov-common-constant`]. -/
theorem project_isPrimitive_polymer {C K₀ a : ℝ} (hK₀ : 0 ≤ K₀)
    (h : a ≤ 64 * C) : K₀ * a ≤ 64 * K₀ * C := by
  calc
    K₀ * a ≤ K₀ * (64 * C) := mul_le_mul_of_nonneg_left h hK₀
    _ = 64 * K₀ * C := by ring

/-- **The projected polymer-family sum** ([CV1,
`eq:rgcov-polymer-image-sum`], lines 1163--1178). M20's wall-connected polymer count pays for
the extra top-system decay, while the signed kernel projection contributes the factor `64`.
Thus the family has the common constant `64 K₀ C`, with `K₀ = Polymer.count₀`. -/
theorem project_isPrimitive_polymerFamily {N : ℕ}
    (q : Fin 3 → ZMod N) (𝒮 : Finset (Finset (Fin 3 → ZMod N)))
    (h𝒮 : ∀ X ∈ 𝒮, q ∈ X ∧
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod N)).induce
        (X : Set (Fin 3 → ZMod N))).Connected)
    {R ι ι' κ κ' : Type*} [Fintype κ'] [DecidableEq κ] [NormedRing R]
    (rowLift : ι → ι') (colProj : κ' → κ) (weight : κ' → R)
    (A : Finset (Fin 3 → ZMod N) → Matrix ι' κ' R) (i : ι) (j : κ)
    {C decay : ℝ} (hC : 0 ≤ C) (hdecay : Polymer.decay₀ ≤ decay)
    (hA : ∀ X ∈ 𝒮,
      ‖Matrix.periodize rowLift colProj weight (A X) i j‖ ≤
        64 * C * Real.exp (-decay * Polymer.size N X)) :
    ∑ X ∈ 𝒮, ‖Matrix.periodize rowLift colProj weight (A X) i j‖ ≤
      64 * Polymer.count₀ * C := by
  calc
    ∑ X ∈ 𝒮, ‖Matrix.periodize rowLift colProj weight (A X) i j‖ ≤
        ∑ X ∈ 𝒮, 64 * C * Real.exp (-decay * Polymer.size N X) :=
      Finset.sum_le_sum fun X hX ↦ hA X hX
    _ = (64 * C) * ∑ X ∈ 𝒮, Real.exp (-decay * Polymer.size N X) := by
      rw [Finset.mul_sum]
    _ ≤ (64 * C) * Polymer.count₀ :=
      mul_le_mul_of_nonneg_left (Polymer.sum_exp_neg_mul_size_le q 𝒮 h𝒮 hdecay)
        (mul_nonneg (by norm_num) hC)
    _ = 64 * Polymer.count₀ * C := by ring

end PrimitiveSystem

namespace OddCover

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (J N : ℕ) [NeZero J] [NeZero N]

/-- The periodic photon projection instantiates the primitive-system estimate with the exact
factor `64` of [CV1, Proposition 4.2]. -/
theorem photonProjection_isPrimitive
    (A : Matrix (LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι)
      (LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι) ℂ)
    (d₂ : LatticeGauge.LatticeLink (ι → ZMod N) ι →
      LatticeGauge.LatticeLink (ι → ZMod (J * N)) ι → ℝ)
    (d₁ : LatticeGauge.LatticeLink (ι → ZMod N) ι →
      LatticeGauge.LatticeLink (ι → ZMod N) ι → ℝ)
    {C γ : ℝ}
    (hA : ∀ i t, ‖A (linkLift J N i) t‖ ≤ C * Real.exp (-γ * d₂ i t))
    (himage : ∀ i j, ∑ t with linkProj J N t = j, Real.exp (-γ * d₂ i t) ≤
      64 * Real.exp (-γ * d₁ i j)) (hC : 0 ≤ C) (i j) :
    ‖photonProjection J N A i j‖ ≤ (64 * C) * Real.exp (-γ * d₁ i j) := by
  exact PrimitiveSystem.project_isPrimitive (linkLift J N) (linkProj J N) (fun _ ↦ 1)
    A d₂ d₁ C γ (by simp) hA himage hC i j

variable {s : Type*} [Fintype s] [DecidableEq s]

/-- The signed fermion projection instantiates the primitive-system estimate with the same
factor `64`; the antiperiodic character has norm one. -/
theorem fermionProjection_isPrimitive
    (A : Matrix (((ι → ZMod (J * N)) × SignedPerm ι) × s)
      (((ι → ZMod (J * N)) × SignedPerm ι) × s) ℂ)
    (d₂ : (((ι → ZMod N) × SignedPerm ι) × s) →
      (((ι → ZMod (J * N)) × SignedPerm ι) × s) → ℝ)
    (d₁ : (((ι → ZMod N) × SignedPerm ι) × s) →
      (((ι → ZMod N) × SignedPerm ι) × s) → ℝ)
    {C γ : ℝ}
    (hA : ∀ i t, ‖A (chamberLift J N i) t‖ ≤ C * Real.exp (-γ * d₂ i t))
    (himage : ∀ i j, ∑ t with chamberProj J N t = j, Real.exp (-γ * d₂ i t) ≤
      64 * Real.exp (-γ * d₁ i j)) (hC : 0 ≤ C) (i j) :
    ‖fermionProjection J N A i j‖ ≤ (64 * C) * Real.exp (-γ * d₁ i j) := by
  exact PrimitiveSystem.project_isPrimitive (chamberLift J N) (chamberProj J N)
    (fun a ↦ fermionSign J N a.1.1) A d₂ d₁ C γ (fun t ↦ by simp) hA himage hC i j

end OddCover

section StepAgreement

variable {A₁ A₂ : Type*}

/-- **One-step cover comparison** ([CV1, Theorem B], algebraic form).  The hypotheses are the
three genuinely local inputs furnished by common lifts: the mass and vacuum extractions agree,
the box normalization is common, and the outgoing activity maps preserve local agreement.
The displayed RG scalar recursions and outgoing local agreement then agree exactly. -/
theorem renormalizationStep_agree_of_agree (Agree : A₁ → A₂ → Prop)
    (mass₁ : A₁ → ℝ) (mass₂ : A₂ → ℝ) (vacuum₁ : A₁ → ℝ)
    (vacuum₂ : A₂ → ℝ)
    (step₁ : ℝ → A₁ → A₁) (step₂ : ℝ → A₂ → A₂)
    {E₁ : A₁} {E₂ : A₂} {m₁ m₂ ε₁ ε₂ δε₁ δε₂ L : ℝ}
    (hE : Agree E₁ E₂) (hm : m₁ = m₂) (hε : ε₁ = ε₂) (hδε : δε₁ = δε₂)
    (hmass : ∀ {F₁ F₂}, Agree F₁ F₂ → mass₁ F₁ = mass₂ F₂)
    (hvacuum : ∀ {F₁ F₂}, Agree F₁ F₂ → vacuum₁ F₁ = vacuum₂ F₂)
    (hstep : ∀ {F₁ F₂ m}, Agree F₁ F₂ → Agree (step₁ m F₁) (step₂ m F₂)) :
    L * (m₁ + mass₁ E₁) = L * (m₂ + mass₂ E₂) ∧
      L ^ 3 * (ε₁ + vacuum₁ E₁ + δε₁) =
        L ^ 3 * (ε₂ + vacuum₂ E₂ + δε₂) ∧
      Agree (step₁ m₁ E₁) (step₂ m₂ E₂) := by
  subst m₂
  subst ε₂
  subst δε₂
  rw [hmass hE, hvacuum hE]
  exact ⟨rfl, rfl, hstep hE⟩

end StepAgreement

end AbelianGauge
