/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSum
public import GibbsMeasure.Model.LatticeGauge.Path
public import GibbsMeasure.Model.ChamberDirac
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# The generators of the local Grassmann algebra

NLM1 §2.2 (`subsec:rg-activity-spaces`) fixes the generators of the activities at level `k`: on the
chamber sites `x = (c, g)` of the fine torus the ordinary legs `ψ(x, β)`, `ψ̄(x, β)`, and on the
ordered pairs `(x, x')` of distinct chamber sites with `d_X(x, x') ≤ M` the Hölder legs
`χ(x, x', β)`, `χ̄(x, x', β)`. The first localization of §5.2 adjoins the unit-lattice labels
`Ψ(b, β)`, `Ψ̄(b, β)` of the fluctuation field (`G₁ = C_{r₁} ⟨Ψ̄, M_k(X, B + t Z) Ψ⟩`,
`G₂ = C_{r₂} 𝓔^r(X; …, ψ^# + t J_k^# Ψ)`), which the reconstruction substitution `sub_{Y,B}` removes
again. This file fixes these index types and the admissibility of legs; the activity space is
`Extraction.activitySpace` on the generators `ActivityLeg ×ₗ Fin 2` (the bar is the `Fin 2`),
with the legs `activityLegs`, and on `FirstLeg ×ₗ Fin 2` with `firstLegs`.

* `ChamberSite`, `HolderPair` (pairs at sup distance at most the cube side `s_c` of their photon
  sites, NLM1's `d_X ≤ M`), `ActivityLeg` (ordinary ⊕ Hölder, with the spin), `FirstLeg` (unit
  labels ⊕ activity legs).
* `HolderPair.IsAdmissible` (NLM1: a pair is admissible for `X` when its photon sites and the
  links of the six coordinate-order paths between them lie over `X` — the paths of the pair
  transport `pairTransport` — or when it is `(x, x^{(3)})` with one photon site over `X`).
* `IsActivityLeg X`, `activityLegs X`: ordinary legs over `X` and admissible Hölder legs, both
  bars (monotone in `X`); `firstLegs X` adds the unit labels over `X`.
* `activityLegWeight`: `h_{k,1}` on the ordinary and `h_{k,2}` on the Hölder legs; `legWeight`
  adds `w₃` on the unit labels.
* The gauge data of [RN1, §2.2]: `legSite` (the photon site of the leg, of the first point of a
  pair) and `barSign` (`±1` by the bar).
* `HolderPair.ofSites x x'`: the pair `(x, x')` of two distinct chamber sites at sup distance at
  most `s_c` (the pair generators of the chain images), completed to all pairs of sites with first
  point `x`.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex`), §2.2 (eq:rg-activity-kernels,
  eq:rg-activity-coefficient-norm) and §5.2–5.4 (the weights of the first localization).
-/

@[expose] public section

noncomputable section

open Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge.Extraction

/-- **The chamber sites** `x = (c, g)` over the fine torus `(ℤ/N)³`. -/
abbrev ChamberSite (N : ℕ) : Type := (Fin 3 → ZMod N) × SignedPerm (Fin 3)

/-- **The Hölder pairs** at cube side `s_c` (NLM1 §2.2): ordered pairs of distinct chamber sites
whose photon sites are at sup distance at most `s_c` (`d_X(x, x') ≤ M`; the pairs inside a cluster
share their photon site). -/
def HolderPair (N sc : ℕ) : Type :=
  {q : ChamberSite N × ChamberSite N // q.1 ≠ q.2 ∧ ZMod.torusSupDist q.1.1 q.2.1 ≤ sc}

instance (N sc : ℕ) : DecidableEq (HolderPair N sc) := by
  unfold HolderPair; infer_instance

instance (N sc : ℕ) [NeZero N] : Fintype (HolderPair N sc) := by
  unfold HolderPair; infer_instance

/-- **The legs of an activity**: the ordinary legs `(x, β)` and the Hölder legs `(x, x', β)`. -/
abbrev ActivityLeg (N sc : ℕ) (s : Type*) : Type _ := (ChamberSite N × s) ⊕ (HolderPair N sc × s)

/-- **The legs of the first localization**: the unit labels `(b, β)` of `Ψ` and the activity
legs. -/
abbrev FirstLeg (N sc : ℕ) (s B₁ : Type*) : Type _ := (B₁ × s) ⊕ ActivityLeg N sc s

variable {N sc K : ℕ} {s B₁ : Type*}

/-- **An admissible Hölder pair** for the polymer `X` of cubes of side `s_c` (NLM1 §2.2): its
photon sites and the links of the six coordinate-order paths between them lie over `X`, or it is
`(x, x^{(3)})` (a bond of type `3`) with one photon site over `X`. -/
def HolderPair.IsAdmissible (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (sc K : ℕ)
    (X : Finset (Fin 3 → ZMod K)) (q : HolderPair N sc) : Prop :=
  (cubeIndex sc K q.1.1.1 ∈ X ∧ cubeIndex sc K q.1.2.1 ∈ X ∧
    ∀ w ∈ contourFamily (torusOffset q.1.1.1 q.1.2.1),
      ∀ l ∈ pathLinks (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) q.1.1.1 w,
        cubeIndex sc K l.site ∈ X ∧ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X) ∨
  (q.1.2 = chamberNeighbor p q.1.1 (Fin.last 3) ∧
    (cubeIndex sc K q.1.1.1 ∈ X ∨ cubeIndex sc K q.1.2.1 ∈ X))

/-- Admissibility is monotone in the polymer. -/
theorem HolderPair.IsAdmissible.mono {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)}
    {X Y : Finset (Fin 3 → ZMod K)} (hXY : X ⊆ Y) {q : HolderPair N sc}
    (h : q.IsAdmissible p sc K X) : q.IsAdmissible p sc K Y := by
  rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂ | h₂⟩
  · exact Or.inl ⟨hXY h₁, hXY h₂, fun w hw l hl ↦ ⟨hXY (h₃ w hw l hl).1, hXY (h₃ w hw l hl).2⟩⟩
  · exact Or.inr ⟨h₁, Or.inl (hXY h₂)⟩
  · exact Or.inr ⟨h₁, Or.inr (hXY h₂)⟩

/-- **The legs admissible for `X`** (NLM1 §2.2): the ordinary legs over `X` and the admissible
Hölder legs. -/
def IsActivityLeg (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (sc K : ℕ)
    (X : Finset (Fin 3 → ZMod K)) : ActivityLeg N sc s → Prop :=
  Sum.elim (fun ξ ↦ cubeIndex sc K ξ.1.1 ∈ X) fun ζ ↦ ζ.1.IsAdmissible p sc K X

/-- **The generators admissible for `X`**, both bars: the `legs` of `Extraction.activitySpace` on
the generators `ActivityLeg ×ₗ Fin 2`. -/
def activityLegs (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (sc K : ℕ)
    (X : Finset (Fin 3 → ZMod K)) : Set (ActivityLeg N sc s ×ₗ Fin 2) :=
  {g | IsActivityLeg p sc K X (ofLex g).1}

/-- **The generators of the first localization over `X`**: the unit labels of the blocks over `X`
(`cube` the cube of a unit block) and the activity legs admissible for `X`. -/
def firstLegs (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (sc K : ℕ) (cube : B₁ → Fin 3 → ZMod K)
    (X : Finset (Fin 3 → ZMod K)) : Set (FirstLeg N sc s B₁ ×ₗ Fin 2) :=
  {g | Sum.elim (fun b ↦ cube b.1 ∈ X) (IsActivityLeg p sc K X) (ofLex g).1}

theorem IsActivityLeg.mono {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)}
    {X Y : Finset (Fin 3 → ZMod K)} (hXY : X ⊆ Y) {ξ : ActivityLeg N sc s}
    (h : IsActivityLeg p sc K X ξ) : IsActivityLeg p sc K Y ξ := by
  rcases ξ with ξ | ζ
  · exact hXY h
  · exact HolderPair.IsAdmissible.mono hXY h

theorem activityLegs_mono {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)}
    {X Y : Finset (Fin 3 → ZMod K)} (hXY : X ⊆ Y) :
    activityLegs (s := s) p sc K X ⊆ activityLegs p sc K Y :=
  fun _ hg ↦ IsActivityLeg.mono hXY hg

/-- The activity legs of the first localization are the activity legs. -/
theorem toLex_inr_mem_firstLegs_iff (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (cube : B₁ → Fin 3 → ZMod K) (X : Finset (Fin 3 → ZMod K)) (ξ : ActivityLeg N sc s)
    (b : Fin 2) :
    toLex (Sum.inr ξ, b) ∈ firstLegs (B₁ := B₁) p sc K cube X ↔
      toLex (ξ, b) ∈ activityLegs p sc K X :=
  Iff.rfl

/-- **The generator weights of the activity legs** (NLM1 eq:rg-activity-coefficient-norm):
`h_{k,1}` on the ordinary and `h_{k,2}` on the Hölder legs. -/
def activityLegWeight (h₁ h₂ : ℝ) : ActivityLeg N sc s → ℝ :=
  Sum.elim (fun _ ↦ h₁) fun _ ↦ h₂

/-- **The generator weights of the first localization** (NLM1 §5.4): `w₃` on the unit labels and
the activity leg weights, both bars. -/
def legWeight (w₃ h₁ h₂ : ℝ) : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℝ :=
  fun g ↦ Sum.elim (fun _ ↦ w₃) (activityLegWeight h₁ h₂) (ofLex g).1

theorem activityLegWeight_nonneg {h₁ h₂ : ℝ} (h₁0 : 0 ≤ h₁) (h₂0 : 0 ≤ h₂)
    (ξ : ActivityLeg N sc s) : 0 ≤ activityLegWeight h₁ h₂ ξ := by
  rcases ξ with ξ | ζ
  · exact h₁0
  · exact h₂0

theorem legWeight_nonneg {w₃ h₁ h₂ : ℝ} (h₃ : 0 ≤ w₃) (h₁0 : 0 ≤ h₁) (h₂0 : 0 ≤ h₂) :
    0 ≤ legWeight (N := N) (sc := sc) (s := s) (B₁ := B₁) w₃ h₁ h₂ := by
  intro g
  simp only [legWeight, Pi.zero_apply]
  rcases (ofLex g).1 with b | ξ
  · exact h₃
  · exact activityLegWeight_nonneg h₁0 h₂0 ξ

/-! ### The gauge data and the pair generators -/

/-- **The photon site of a leg** ([RN1, §2.2]: the gauge phase of a pair uses the photon site of
its first point): the photon site of an ordinary leg, of the first point of a Hölder leg. -/
def legSite : ActivityLeg N sc s → Fin 3 → ZMod N :=
  Sum.elim (fun ξ ↦ ξ.1.1) fun ζ ↦ ζ.1.1.1.1

/-- **The bar sign**: `1` on the unbarred, `-1` on the barred generators. -/
def barSign (b : Fin 2) : ℤˣ :=
  if b = 0 then 1 else -1

@[simp] theorem barSign_zero : barSign 0 = 1 := rfl

@[simp] theorem barSign_one : barSign 1 = -1 := rfl

/-- The relabelling of a chamber site by the sign reversal of all coordinates moves it. -/
theorem ne_mul_inl_neg_one (x : ChamberSite N) :
    x ≠ (x.1, x.2 * SemidirectProduct.inl fun _ ↦ -1) := by
  intro h
  have h2 := congrArg Prod.snd h
  rw [left_eq_mul, ← map_one SemidirectProduct.inl] at h2
  exact absurd (congrFun (SemidirectProduct.inl_injective h2) 0) (by decide)

/-- **The Hölder pair of two chamber sites**: `(x, x')` when the sites are distinct at sup distance
at most `s_c`; otherwise the pair of `x` with its relabelling by the sign reversal. Its first
point is always `x`; chain images only use the first case. -/
def HolderPair.ofSites (x x' : ChamberSite N) : HolderPair N sc :=
  ⟨if x ≠ x' ∧ ZMod.torusSupDist x.1 x'.1 ≤ sc then (x, x')
    else (x, (x.1, x.2 * SemidirectProduct.inl fun _ ↦ -1)), by
    split_ifs with h
    · exact h
    · exact ⟨ne_mul_inl_neg_one x, by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _⟩⟩

theorem HolderPair.ofSites_fst (x x' : ChamberSite N) :
    (HolderPair.ofSites (sc := sc) x x').1.1 = x := by
  simp only [HolderPair.ofSites]
  split_ifs <;> rfl

theorem HolderPair.ofSites_of_ne {x x' : ChamberSite N} (h : x ≠ x')
    (hd : ZMod.torusSupDist x.1 x'.1 ≤ sc) : (HolderPair.ofSites (sc := sc) x x').1 = (x, x') := by
  simp [HolderPair.ofSites, h, hd]

end AbelianGauge.Extraction
