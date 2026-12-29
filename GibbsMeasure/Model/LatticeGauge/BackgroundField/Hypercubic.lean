/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SecondRealForm
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Minimum
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Translation
public import GibbsMeasure.Model.LatticeGauge.InductiveClass

/-!
# Hypercubic covariance of the background field

The rotations and reflections of the lattice, the signed permutations `r : SignedPerm ι`, act on
the coarse torus `(ℤ/N)^ι` about `0` and on the fine torus `(ℤ/LN)^ι` about the centre
`⌊L/2⌋ (1, …, 1)` of the block `0` (`blockSignedPerm`). They map block centres to block centres
(`blockSignedPerm_smul_torusBlockCenter`) and, for odd `L` or a permutation of the axes, block
offsets to block offsets (`cubicalOffset_mem_blockOffsets`; this is why `Odd L ∨ ∀ i, r.left i = 1`
is assumed: the offsets of a centred block of even side, `[-L/2, L/2)`, are not symmetric). This
file proves T. Bałaban, CMP 109 (1987), (1.21), second line, for them: the covariance of the
background field up to gauge and of the vacuum polarisation tensor.

**Cubical bijections.** A bijection `φ` of a lattice, cubical along `(σ, s)` (`IsCubical`), acts on
words of steps (`cubicalWord`: a step along `i` goes along `σ i`, reversed when `s i = -1`), on
block offsets (`cubicalOffset`), on gauge fields (the carrier's `cubicalFieldMap`) and on the
logarithmic fields `Z` of `exp (i Z)` (`cubicalFieldCLM`, `-Z` on the reversed links,
`expField_cubicalFieldCLM`); `latticeIsometryCLM` is the action of the affine signed permutations
on the logarithmic fields, as `latticeIsometry` on gauge fields. Transports are covariant
(`pathHolonomy_cubicalFieldMap`), axial words go to axial words (`cubicalWord_axialWord`), contour
families to contour families of the same size (`contourFamily_cubicalOffset`), and the
holomorphic Wilson action is invariant for a trace (`wilsonActionC_cubicalFieldCLM`).

**The averaging is covariant.** The double-contour average (0.4) runs over all orderings of the
directions with uniform weights, and the loop of `(n, Γ, Γ')` goes to the loop of the images. On a
coarse link of kept direction (`s μ = 1`) the analytic average of the transformed field on the
image link is the average (`blockAverageC_cubicalFieldCLM_of_eq_one`). On a reversed link
(`s μ = -1`) the image link runs backwards, from `φ (y + L e μ)`; its loop on the image contours,
exchanged, carries `P⁻¹ U(loop)⁻¹ P`, `P` the straight path
(`pathHolonomy_blockLoopWord_cubicalFieldMap_of_eq_neg_one`). Near the flat field
`log g⁻¹ = -log g` and `log (u g u⁻¹) = u (log g) u⁻¹`
(`NormedSpace.eventually_localLog_units_conj_of_tendsto`), so the image average is `M(Z)⁻¹`
(`eventually_blockAverageC_cubicalFieldCLM_of_eq_neg_one`) and the constraint is covariant,
`-i log M(r Z) = r (-i log M(Z))` (`eventually_coarseLogC_cubicalFieldCLM`,
`eventually_coarseLogC_latticeIsometryCLM`). The principal logarithm of the carrier's unitary map
`torusBlockAverageMap` does not invert at the eigenvalue `-1`, so the reflection covariance is
proved near the flat field, which is all the chart uses.

**The chart up to gauge.** The axial gauge of a chart depends on the ordering of the directions,
so a chart is not covariant; its orbit is. A symmetry `(Tf, Tc)` of the variational problem
(Hermitian fields kept, real action kept, constraint covariant) maps the background field to a
competitor for the transformed data, with the same action
(`IsBackgroundFieldChart.eventually_wilsonActionC_le_of_symmetry`, from the unique critical orbit
`IsBackgroundFieldChart.eventually_isMinOn_gaugeTransform`). With `r` and `r⁻¹`:
`r U(b) = u U(r b)`, `u = 1` at the block centres
(`IsBackgroundFieldChart.eventually_exists_gaugeTransform_latticeIsometry`,
`IsBackgroundFieldChart.eventually_cubicalFieldMap_eq_gaugeTransform`). With the identity and two
charts: the background fields of two axial gauges lie on one orbit
(`IsBackgroundFieldChart.eventually_exists_gaugeTransform`).

**The polarisation tensor** (`IsBackgroundFieldChart.polarization_latticeIsometry`). For `E`
analytic at `0`, `r`-invariant and gauge invariant (transformations `1` at the block centres) on
the Hermitian fields near `0`, `b ↦ E (Z b)` is `r`-invariant on the Hermitian data near `0`. These
are a real form, which determines second derivatives
(`fderiv_fderiv_apply_map_eq_of_eventually_fieldStar`), so
`Π(r c, ± a; r c′, ± a′) = Π(c, a; c′, a′)`, with `-` on the reversed links. The tensor does not
depend on the axial gauge of the chart (`IsBackgroundFieldChart.polarization_eq`).

**Owed.** The `ℤ^d` limit and the second moment (1.22) that define `β`, which need the localised
representation (1.7) of the effective action (CMP 109 Theorem 3). The translations are
`IsBackgroundFieldChart.polarization_shift`; their composites with `r`, and the hypercubic
covariance of the colour form `π_{μν}`, are
`GibbsMeasure.Model.LatticeGauge.BackgroundField.Euclidean`.
-/

@[expose] public section

open Filter Topology Complex NormedSpace

namespace LatticeGauge

variable {X ι : Type*}

/-! ### Steps, words and offsets under a signed permutation of the directions -/

section Word

/-- The image of the step `(i, b)` under the signed permutation `(σ, s)` of the directions: the
step along `σ i`, in the same sense if `s i = 1` and reversed if `s i = -1`. -/
def cubicalStep (σ : Equiv.Perm ι) (s : ι → ℤˣ) (st : ι × Bool) : ι × Bool :=
  (σ st.1, if s st.1 = 1 then st.2 else !st.2)

/-- The image of a word of steps under the signed permutation `(σ, s)` of the directions. -/
def cubicalWord (σ : Equiv.Perm ι) (s : ι → ℤˣ) (w : List (ι × Bool)) : List (ι × Bool) :=
  w.map (cubicalStep σ s)

/-- The image `n' (σ i) = s i n i` of an offset under the signed permutation `(σ, s)`. -/
def cubicalOffset (σ : Equiv.Perm ι) (s : ι → ℤˣ) (n : ι → ℤ) : ι → ℤ :=
  fun j ↦ (s (σ.symm j) : ℤ) * n (σ.symm j)

variable (σ : Equiv.Perm ι) (s : ι → ℤˣ)

theorem cubicalStep_injective : Function.Injective (cubicalStep σ s) := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  simp only [cubicalStep, Prod.mk.injEq, σ.injective.eq_iff] at h
  obtain ⟨rfl, h⟩ := h
  split_ifs at h <;> simp_all

theorem cubicalWord_injective : Function.Injective (cubicalWord σ s) :=
  List.map_injective_iff.2 (cubicalStep_injective σ s)

@[simp]
theorem cubicalWord_append (w w' : List (ι × Bool)) :
    cubicalWord σ s (w ++ w') = cubicalWord σ s w ++ cubicalWord σ s w' :=
  List.map_append ..

theorem cubicalWord_invRev (w : List (ι × Bool)) :
    cubicalWord σ s (FreeGroup.invRev w) = FreeGroup.invRev (cubicalWord σ s w) := by
  simp only [cubicalWord, FreeGroup.invRev, List.map_reverse, List.map_map]
  congr 1
  refine List.map_congr_left fun st _ ↦ ?_
  simp only [Function.comp_apply, cubicalStep]
  split_ifs <;> rfl

theorem cubicalWord_replicate (k : ℕ) (i : ι) (b : Bool) :
    cubicalWord σ s (List.replicate k (i, b)) =
      List.replicate k (σ i, if s i = 1 then b else !b) := by
  simp [cubicalWord, cubicalStep, List.map_replicate]

theorem cubicalOffset_injective : Function.Injective (cubicalOffset σ s) := by
  intro n n' h
  funext i
  have h' := congrFun h (σ i)
  simp only [cubicalOffset, Equiv.symm_apply_apply] at h'
  rcases Int.units_eq_one_or (s i) with hs | hs <;> simp_all

theorem cubicalOffset_apply (n : ι → ℤ) (i : ι) : cubicalOffset σ s n (σ i) = s i * n i := by
  simp [cubicalOffset]

/-- **The axial words go to axial words**: the image of the axial word with offset `n` in the
order `o` is the axial word with offset `cubicalOffset σ s n` in the order `o.map σ`. -/
theorem cubicalWord_axialWord (o : List ι) (n : ι → ℤ) :
    cubicalWord σ s (axialWord o n) = axialWord (o.map σ) (cubicalOffset σ s n) := by
  simp only [cubicalWord, axialWord, List.map_flatMap, List.flatMap_map]
  congr 1
  funext i
  rw [List.map_replicate, cubicalOffset_apply]
  rcases Int.units_eq_one_or (s i) with hs | hs
  · simp [cubicalStep, hs]
  · have h1 : (-1 : ℤˣ) ≠ 1 := by decide
    rcases eq_or_ne (n i) 0 with hn | hn
    · simp [hn]
    · simp only [cubicalStep, hs, h1, ↓reduceIte, Units.val_neg, Units.val_one, neg_mul, one_mul,
        Int.natAbs_neg]
      congr 2
      by_cases h : 0 ≤ n i <;> simp [h] <;> omega

variable [Fintype ι] [DecidableEq ι]

/-- **The contour families go to contour families.** -/
theorem contourFamily_cubicalOffset (n : ι → ℤ) :
    contourFamily (cubicalOffset σ s n) =
      (contourFamily n).map ⟨cubicalWord σ s, cubicalWord_injective σ s⟩ := by
  ext w
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_contourFamily]
  constructor
  · rintro ⟨o, ho, ho', rfl⟩
    refine ⟨axialWord (o.map σ.symm) n, ⟨o.map σ.symm, ho.map σ.symm.injective,
      fun i ↦ List.mem_map.2 ⟨σ i, ho' _, σ.symm_apply_apply i⟩, rfl⟩, ?_⟩
    rw [cubicalWord_axialWord, List.map_map, Equiv.self_comp_symm, List.map_id]
  · rintro ⟨_, ⟨o, ho, ho', rfl⟩, rfl⟩
    exact ⟨o.map σ, ho.map σ.injective,
      fun i ↦ List.mem_map.2 ⟨σ.symm i, ho' _, σ.apply_symm_apply i⟩,
      (cubicalWord_axialWord σ s o n).symm⟩

theorem cubicalWord_mem_contourFamily {n : ι → ℤ} {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily n) : cubicalWord σ s Γ ∈ contourFamily (cubicalOffset σ s n) := by
  rw [contourFamily_cubicalOffset]
  exact Finset.mem_map_of_mem _ hΓ

theorem card_contourFamily_cubicalOffset (n : ι → ℤ) :
    (contourFamily (cubicalOffset σ s n)).card = (contourFamily n).card := by
  rw [contourFamily_cubicalOffset, Finset.card_map]

end Word

/-! ### Gauge fields under a cubical bijection -/

section Field

variable [AddCommGroup X] (e : ι → X) (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ)
  {G : Type*} [Group G]

theorem cubicalFieldMap_linkMap (U : LatticeLink X ι → G) (l : LatticeLink X ι) :
    cubicalFieldMap e φ σ s U (linkMap e φ σ s l) = if s l.dir = 1 then U l else (U l)⁻¹ := by
  simp only [cubicalFieldMap, dir_linkMap, Equiv.symm_apply_apply]

/-- The transport of the transformed field along the image of the edge `x → x + e i` is the
transport of the field along the edge. -/
theorem edgeTransport_cubicalFieldMap (U : LatticeLink X ι → G) (x : X) (i : ι) :
    edgeTransport e (cubicalFieldMap e φ σ s U) (φ x) (σ i) (s i) = U ⟨x, i⟩ := by
  by_cases h : s i = 1
  · simp [edgeTransport, cubicalFieldMap, linkMap, h]
  · simp [edgeTransport, cubicalFieldMap, linkMap, h]

variable {e φ σ s}

theorem cubical_sub (hφ : IsCubical e φ σ s) (x : X) (i : ι) :
    φ (x - e i) = φ x - (s i : ℤ) • e (σ i) := by
  rw [eq_sub_iff_add_eq, ← hφ, sub_add_cancel]

/-- The image of a step from `x` ends at the image of its end. -/
theorem stepTarget_cubicalStep (hφ : IsCubical e φ σ s) (x : X)
    (st : ι × Bool) : stepTarget e (φ x) (cubicalStep σ s st) = φ (stepTarget e x st) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have hφ' : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i) := hφ
  obtain ⟨i, _ | _⟩ := st <;> rcases Int.units_eq_one_or (s i) with hs | hs <;>
    simp only [stepTarget, cubicalStep, hs, h1, ↓reduceIte, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, cubical_sub hφ, hφ', Units.val_one, Units.val_neg, one_smul, neg_smul,
      sub_neg_eq_add, ← sub_eq_add_neg]

/-- **The image of a path ends at the image of its end.** -/
theorem pathEnd_cubicalWord (hφ : IsCubical e φ σ s) (x : X)
    (w : List (ι × Bool)) : pathEnd e (φ x) (cubicalWord σ s w) = φ (pathEnd e x w) := by
  induction w generalizing x with
  | nil => rfl
  | cons st w ih =>
    simp only [cubicalWord, List.map_cons, pathEnd_cons] at ih ⊢
    rw [stepTarget_cubicalStep hφ, ih]

theorem stepTransport_cubicalFieldMap (hφ : IsCubical e φ σ s)
    (U : LatticeLink X ι → G) (x : X) (st : ι × Bool) :
    stepTransport e (cubicalFieldMap e φ σ s U) (φ x) (cubicalStep σ s st) =
      stepTransport e U x st := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨i, _ | _⟩ := st <;> rcases Int.units_eq_one_or (s i) with hs | hs
  · have h := cubicalFieldMap_linkMap e φ σ s U ⟨x - e i, i⟩
    simp only [linkMap_apply, edgeLink, hs, ↓reduceIte, cubical_sub hφ, Units.val_one,
      one_smul] at h
    simp [stepTransport, cubicalStep, hs, h]
  · have h := cubicalFieldMap_linkMap e φ σ s U ⟨x - e i, i⟩
    simp only [linkMap_apply, edgeLink, hs, h1, ↓reduceIte, cubical_sub hφ, Units.val_neg,
      Units.val_one, neg_smul, one_smul, sub_neg_eq_add, add_sub_cancel_right] at h
    simp [stepTransport, cubicalStep, hs, h1, h]
  · have h := edgeTransport_cubicalFieldMap e φ σ s U x i
    simp only [edgeTransport, hs, ↓reduceIte] at h
    simp [stepTransport, cubicalStep, hs, h]
  · have h := edgeTransport_cubicalFieldMap e φ σ s U x i
    simp only [edgeTransport, hs, h1, ↓reduceIte] at h
    simp [stepTransport, cubicalStep, hs, h1, h]

/-- **The transport of the transformed field along the image of a path** is the transport of the
field along the path. -/
theorem pathHolonomy_cubicalFieldMap (hφ : IsCubical e φ σ s)
    (U : LatticeLink X ι → G) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (cubicalFieldMap e φ σ s U) (φ x) (cubicalWord σ s w) =
      pathHolonomy e U x w := by
  induction w generalizing x with
  | nil => rfl
  | cons st w ih =>
    simp only [cubicalWord, List.map_cons, pathHolonomy_cons] at ih ⊢
    rw [stepTransport_cubicalFieldMap hφ, stepTarget_cubicalStep hφ, ih]

theorem loopHolonomy_cubicalFieldMap (hφ : IsCubical e φ σ s)
    (U : LatticeLink X ι → G) (x : X) (i j : ι) :
    loopHolonomy e (cubicalFieldMap e φ σ s U) (φ x) (σ i) (s i) (σ j) (s j) =
      squareHolonomy e U x i j := by
  have hφ' : ∀ x i, φ (x + e i) = φ x + (s i : ℤ) • e (σ i) := hφ
  simp only [loopHolonomy, ← hφ', edgeTransport_cubicalFieldMap, squareHolonomy]

variable [LinearOrder ι]

/-- **A class function invariant under inversion of the image plaquette in the transformed field
is that of the plaquette**, for a cubical bijection: the holonomy of the image plaquette is
conjugate to the old one or to its inverse (`exists_loopHolonomy_eq`). -/
theorem apply_plaquetteHolonomy_plaquetteMap_cubicalFieldMap
    (hφ : IsCubical e φ σ s) {M : Type*} {f : G → M}
    (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (U : LatticeLink X ι → G) (p : LatticePlaquette X ι) :
    f (plaquetteHolonomy e (cubicalFieldMap e φ σ s U) (plaquetteMap e φ σ s p)) =
      f (plaquetteHolonomy e U p) := by
  have hpow (g : G) (t : ℤˣ) : f (g ^ (t : ℤ)) = f g := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp [hinv]
  set V := cubicalFieldMap e φ σ s U
  rw [plaquetteMap_apply]
  rcases lt_or_gt_of_ne (σ.injective.ne p.dir1_lt_dir2.ne) with h | h
  · rw [LatticePlaquette.ofNe_eq_of_lt _ h rfl rfl rfl]
    obtain ⟨c, hc⟩ := exists_loopHolonomy_eq e V (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2)
      (s p.dir2)
    rw [loopHolonomy_cubicalFieldMap hφ] at hc
    have key : f (plaquetteHolonomy e U p) = f (squareHolonomy e V
        (loopCorner e (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2)) (σ p.dir1)
          (σ p.dir2)) := by
      rw [show plaquetteHolonomy e U p = squareHolonomy e U p.site p.dir1 p.dir2 from rfl, hc,
        hconj, hpow]
    exact key.symm
  · rw [LatticePlaquette.ofNe_eq_of_gt _ h rfl rfl rfl]
    obtain ⟨c, hc⟩ := exists_loopHolonomy_eq e V (φ p.site) (σ p.dir2) (s p.dir2) (σ p.dir1)
      (s p.dir1)
    rw [loopHolonomy_swap, loopHolonomy_cubicalFieldMap hφ, loopCorner_swap] at hc
    have key : f (plaquetteHolonomy e U p) = f (squareHolonomy e V
        (loopCorner e (φ p.site) (σ p.dir1) (s p.dir1) (σ p.dir2) (s p.dir2)) (σ p.dir2)
          (σ p.dir1)) := by
      rw [← hinv, show plaquetteHolonomy e U p = squareHolonomy e U p.site p.dir1 p.dir2 from rfl,
        hc, hconj, hpow]
    exact key.symm

/-- **The action is invariant under a cubical bijection**: on a finite lattice,
`∑ₚ f (U_p)` for a class function `f` invariant under inversion, with values in any additive
monoid. -/
theorem sum_apply_plaquetteHolonomy_cubicalFieldMap [Fintype (LatticePlaquette X ι)]
    (hφ : IsCubical e φ σ s) {M : Type*} [AddCommMonoid M]
    {f : G → M} (hconj : ∀ c g, f (c * g * c⁻¹) = f g) (hinv : ∀ g, f g⁻¹ = f g)
    (U : LatticeLink X ι → G) :
    ∑ p, f (plaquetteHolonomy e (cubicalFieldMap e φ σ s U) p) =
      ∑ p, f (plaquetteHolonomy e U p) := by
  rw [← (plaquetteMap e φ σ s).sum_comp]
  exact Finset.sum_congr rfl fun p _ ↦
    apply_plaquetteHolonomy_plaquetteMap_cubicalFieldMap hφ hconj hinv U p

end Field

/-! ### Lie-algebra-valued fields under a cubical bijection -/

section FieldCLM

variable [AddCommGroup X] (e : ι → X) (φ : X ≃ X) (σ : Equiv.Perm ι) (s : ι → ℤˣ)

section Normed

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- **A cubical bijection acting on the logarithmic fields** `Z` of the complexified
configurations `exp (i Z)`: the links move by `linkMap`, and `Z` changes sign on the links of
reversed direction (`s i = -1`). It is a complex continuous linear map, and
`exp (i (φ Z)) = φ (exp (i Z))` (`expField_cubicalFieldCLM`). -/
noncomputable def cubicalFieldCLM : (LatticeLink X ι → A) →L[ℂ] (LatticeLink X ι → A) where
  toFun Z l := if s (σ.symm l.dir) = 1 then Z ((linkMap e φ σ s).symm l)
    else -Z ((linkMap e φ σ s).symm l)
  map_add' Z W := by
    funext l
    simp only [Pi.add_apply]
    split_ifs
    · rfl
    · abel
  map_smul' c Z := by
    funext l
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rfl
    · rw [smul_neg]
  cont := continuous_pi fun l ↦ by
    split_ifs
    · exact continuous_apply _
    · exact (continuous_apply _).neg

theorem cubicalFieldCLM_apply (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    cubicalFieldCLM e φ σ s Z l = if s (σ.symm l.dir) = 1 then Z ((linkMap e φ σ s).symm l)
      else -Z ((linkMap e φ σ s).symm l) :=
  rfl

theorem cubicalFieldCLM_linkMap (Z : LatticeLink X ι → A) (l : LatticeLink X ι) :
    cubicalFieldCLM e φ σ s Z (linkMap e φ σ s l) = if s l.dir = 1 then Z l else -Z l := by
  simp only [cubicalFieldCLM_apply, dir_linkMap, Equiv.symm_apply_apply]

/-- **The image of a field concentrated on one link** is concentrated on the image link, with the
orientation sign: `φ (δ_c a) = δ_{linkMap c} (± a)`. -/
theorem cubicalFieldCLM_single [DecidableEq X] [DecidableEq ι] (c : LatticeLink X ι) (a : A) :
    cubicalFieldCLM e φ σ s (Pi.single c a) =
      Pi.single (linkMap e φ σ s c) (if s c.dir = 1 then a else -a) := by
  funext l
  obtain ⟨l, rfl⟩ := (linkMap e φ σ s).surjective l
  rw [cubicalFieldCLM_linkMap]
  rcases eq_or_ne l c with rfl | h
  · simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne ((linkMap e φ σ s).injective.ne h)]
    split_ifs <;> simp

variable {e φ σ s}

/-- **Cubical bijections compose** on the logarithmic fields, as on the gauge fields
(`cubicalTransformation_mul`). -/
theorem cubicalFieldCLM_cubicalFieldCLM (hφ : IsCubical e φ σ s)
    (φ' : X ≃ X) (σ' : Equiv.Perm ι) (s' : ι → ℤˣ) (Z : LatticeLink X ι → A) :
    cubicalFieldCLM e φ σ s (cubicalFieldCLM e φ' σ' s' Z) =
      cubicalFieldCLM e (φ'.trans φ) (σ * σ') (fun i ↦ s (σ' i) * s' i) Z := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  funext l
  obtain ⟨l, rfl⟩ := ((linkMap e φ' σ' s').trans (linkMap e φ σ s)).surjective l
  have hl : linkMap e φ σ s (linkMap e φ' σ' s' l) =
      linkMap e (φ'.trans φ) (σ * σ') (fun i ↦ s (σ' i) * s' i) l := by
    rw [linkMap_apply e φ' σ' s', linkMap_edgeLink hφ, linkMap_apply]
    rfl
  simp only [Equiv.trans_apply]
  rw [cubicalFieldCLM_linkMap, hl, cubicalFieldCLM_linkMap, dir_linkMap, cubicalFieldCLM_linkMap]
  rcases Int.units_eq_one_or (s (σ' l.dir)) with h | h <;>
    rcases Int.units_eq_one_or (s' l.dir) with h' | h' <;> simp [h, h', h1]

variable (e) in
theorem cubicalFieldCLM_one (Z : LatticeLink X ι → A) :
    cubicalFieldCLM e (Equiv.refl X) 1 1 Z = Z := by
  funext l
  simp only [cubicalFieldCLM_apply, Pi.one_apply, ↓reduceIte]
  rfl

end Normed

variable {A : Type*} [CStarAlgebra A]

/-- **The exponential field of the transformed field** is the transformed exponential field. -/
theorem expField_cubicalFieldCLM (Z : LatticeLink X ι → A) :
    expField (cubicalFieldCLM e φ σ s Z) = cubicalFieldMap e φ σ s (expField Z) := by
  funext l
  ext
  rw [coe_expField, cubicalFieldCLM_apply]
  simp only [cubicalFieldMap]
  split_ifs
  · rw [coe_expField]
  · rw [coe_expField_inv, smul_neg]

theorem fieldStar_cubicalFieldCLM (Z : LatticeLink X ι → A) :
    fieldStar (cubicalFieldCLM e φ σ s Z) = cubicalFieldCLM e φ σ s (fieldStar Z) := by
  funext l
  simp only [fieldStar_apply, cubicalFieldCLM_apply]
  split_ifs
  · rfl
  · rw [star_neg]

/-- **The unitary field of the transformed Hermitian field** is the transformed unitary field. -/
theorem unitaryField_cubicalFieldCLM (Z : LatticeLink X ι → A) (hZ : fieldStar Z = Z)
    (hZ' : fieldStar (cubicalFieldCLM e φ σ s Z) = cubicalFieldCLM e φ σ s Z) :
    unitaryField (cubicalFieldCLM e φ σ s Z) hZ' = cubicalFieldMap e φ σ s (unitaryField Z hZ) := by
  funext l
  apply Unitary.toUnits_injective
  have h₁ := congrFun (toUnits_comp_unitaryField (cubicalFieldCLM e φ σ s Z) hZ') l
  have h₂ := congrFun (toUnits_comp_unitaryField Z hZ) ((linkMap e φ σ s).symm l)
  simp only [Function.comp_apply] at h₁ h₂
  rw [h₁, expField_cubicalFieldCLM]
  simp only [cubicalFieldMap]
  split_ifs
  · exact h₂.symm
  · rw [map_inv, h₂]

variable {e φ σ s} in
/-- **The holomorphic Wilson action is invariant under every cubical bijection** of a finite
lattice, for a trace: the image plaquettes carry conjugates of the holonomies or of their inverses,
and `τ 1 - (τ u + τ u⁻¹) / 2` is a class function invariant under inversion. -/
theorem wilsonActionC_cubicalFieldCLM [Fintype X] [Fintype ι] [LinearOrder ι]
    (hφ : IsCubical e φ σ s) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (Z : LatticeLink X ι → A) :
    wilsonActionC e τ (1 : LatticeLink X ι → unitary A) (cubicalFieldCLM e φ σ s Z) =
        wilsonActionC e τ (1 : LatticeLink X ι → unitary A) Z := by
  have hc (c g : Aˣ) : τ ((c * g * c⁻¹ : Aˣ) : A) = τ (g : A) := by
    rw [Units.val_mul, hτ, ← Units.val_mul, inv_mul_cancel_left]
  rw [wilsonActionC_one, wilsonActionC_one, expField_cubicalFieldCLM]
  refine sum_apply_plaquetteHolonomy_cubicalFieldMap hφ
    (f := fun g : Aˣ ↦ τ 1 - (τ (g : A) + τ ((g⁻¹ : Aˣ) : A)) / 2) (fun c g ↦ ?_)
    (fun g ↦ by simp only [inv_inv, add_comm]) (expField Z)
  simp only [mul_inv_rev, inv_inv, ← mul_assoc, hc]

end FieldCLM

/-! ### The loops of the double-contour average under a cubical bijection -/

section Loop

variable [AddCommGroup X] {e : ι → X} {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
  {G : Type*} [Group G]

/-- The image of the straight path of a coarse link of positive direction. -/
theorem cubicalWord_replicate_of_eq_one {μ : ι} (hμ : s μ = 1) (L : ℕ) :
    cubicalWord σ s (List.replicate L (μ, true)) = List.replicate L (σ μ, true) := by
  simp [cubicalWord_replicate, hμ]

/-- The image of the straight path of a coarse link of reversed direction is the straight path
of the image direction, reversed. -/
theorem cubicalWord_replicate_of_eq_neg_one {μ : ι} (hμ : s μ = -1) (L : ℕ) :
    cubicalWord σ s (List.replicate L (μ, true)) =
      FreeGroup.invRev (List.replicate L (σ μ, true)) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  simp [cubicalWord_replicate, hμ, h1, invRev_replicate]

/-- **The loops of a coarse link of positive direction go to the loops of the image link.** -/
theorem cubicalWord_blockLoopWord_of_eq_one {μ : ι} (hμ : s μ = 1) (L : ℕ)
    (Γ Γ' : List (ι × Bool)) :
    cubicalWord σ s (blockLoopWord L μ Γ Γ') =
      blockLoopWord L (σ μ) (cubicalWord σ s Γ) (cubicalWord σ s Γ') := by
  simp only [blockLoopWord, cubicalWord_append, cubicalWord_invRev,
    cubicalWord_replicate_of_eq_one hμ]

theorem pathEnd_invRev_invRev (x : X) (w : List (ι × Bool)) :
    pathEnd e (pathEnd e x (FreeGroup.invRev w)) w = x := by
  simpa [FreeGroup.invRev_invRev] using pathEnd_invRev (e := e) x (FreeGroup.invRev w)

/-- **The straight path of a coarse link of reversed direction**: for `s μ = -1`, the transport of
the transformed field along the straight path from `φ (y + L e μ)` along `σ μ` is the inverse of
the transport along the straight path from `y` along `μ`. -/
theorem pathHolonomy_replicate_cubicalFieldMap_of_eq_neg_one
    (hφ : IsCubical e φ σ s) {μ : ι} (hμ : s μ = -1) (L : ℕ)
    (U : LatticeLink X ι → G) (y : X) :
    pathHolonomy e (cubicalFieldMap e φ σ s U) (φ (y + L • e μ)) (List.replicate L (σ μ, true)) =
      (pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ := by
  have hy : φ (y + L • e μ) =
      pathEnd e (φ y) (FreeGroup.invRev (List.replicate L (σ μ, true))) := by
    rw [← cubicalWord_replicate_of_eq_neg_one hμ, pathEnd_cubicalWord hφ, pathEnd_replicate]
  have hR : pathEnd e (φ (y + L • e μ)) (List.replicate L (σ μ, true)) = φ y := by
    rw [hy, pathEnd_invRev_invRev]
  rw [← pathHolonomy_cubicalFieldMap hφ U y (List.replicate L (μ, true)),
    cubicalWord_replicate_of_eq_neg_one hμ, ← hR, pathHolonomy_invRev, inv_inv]

variable [Fintype ι] [DecidableEq ι]

/-- **The loops of a coarse link of reversed direction.** For `s μ = -1` the coarse link from the
block centre `y` along `μ` goes to the coarse link from `y'' = φ (y + L e μ)` along `σ μ`,
traversed backwards. The loop of the image link built on the image contours `Γ'`, `Γ` (in this
order) carries `P⁻¹ U(loop)⁻¹ P`, with `U(loop)` the transport around the loop of `(Γ, Γ')` and
`P` the transport along the straight path of the coarse link. -/
theorem pathHolonomy_blockLoopWord_cubicalFieldMap_of_eq_neg_one
    (hφ : IsCubical e φ σ s) {μ : ι} (hμ : s μ = -1) (L : ℕ)
    {n : ι → ℤ} {Γ Γ' : List (ι × Bool)} (hΓ : Γ ∈ contourFamily n) (hΓ' : Γ' ∈ contourFamily n)
    (U : LatticeLink X ι → G) (y : X) :
    pathHolonomy e (cubicalFieldMap e φ σ s U) (φ (y + L • e μ))
        (blockLoopWord L (σ μ) (cubicalWord σ s Γ') (cubicalWord σ s Γ)) =
      (pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ *
        (pathHolonomy e U y (blockLoopWord L μ Γ Γ'))⁻¹ *
          pathHolonomy e U y (List.replicate L (μ, true)) := by
  set V := cubicalFieldMap e φ σ s U
  set R := List.replicate L (σ μ, true)
  set Q := cubicalWord σ s Γ ++ FreeGroup.invRev R ++ FreeGroup.invRev (cubicalWord σ s Γ')
  have hy : φ (y + L • e μ) = pathEnd e (φ y) (FreeGroup.invRev R) := by
    rw [← cubicalWord_replicate_of_eq_neg_one hμ, pathEnd_cubicalWord hφ, pathEnd_replicate]
  set y'' := φ (y + L • e μ)
  have hR : pathEnd e y'' R = φ y := by rw [hy, pathEnd_invRev_invRev]
  have hW : cubicalWord σ s (blockLoopWord L μ Γ Γ') = Q ++ R := by
    simp only [Q, R, blockLoopWord, cubicalWord_append, cubicalWord_invRev,
      cubicalWord_replicate_of_eq_neg_one hμ, FreeGroup.invRev_invRev, List.append_assoc]
  have hclosed : pathEnd e (φ y) (Q ++ R) = φ y := by
    rw [← hW, pathEnd_cubicalWord hφ, pathEnd_blockLoopWord hΓ hΓ']
  have hQ : pathEnd e (φ y) Q = y'' := by
    rw [hy, ← pathEnd_invRev (e := e) (pathEnd e (φ y) Q) R, ← pathEnd_append (e := e) (φ y) Q R,
      hclosed]
  have hP : pathHolonomy e U y (List.replicate L (μ, true)) = (pathHolonomy e V y'' R)⁻¹ := by
    rw [pathHolonomy_replicate_cubicalFieldMap_of_eq_neg_one hφ hμ L U y, inv_inv]
  have hloop : pathHolonomy e U y (blockLoopWord L μ Γ Γ') =
      pathHolonomy e V (φ y) Q * pathHolonomy e V y'' R := by
    rw [← pathHolonomy_cubicalFieldMap hφ, hW, pathHolonomy_append, hQ]
  have hinv : FreeGroup.invRev (blockLoopWord L (σ μ) (cubicalWord σ s Γ') (cubicalWord σ s Γ)) =
      R ++ Q := by
    simp only [Q, R, blockLoopWord, FreeGroup.invRev_append, FreeGroup.invRev_invRev,
      List.append_assoc]
  have h' := pathHolonomy_invRev (e := e) V y''
    (blockLoopWord L (σ μ) (cubicalWord σ s Γ') (cubicalWord σ s Γ))
  rw [pathEnd_blockLoopWord (cubicalWord_mem_contourFamily σ s hΓ')
    (cubicalWord_mem_contourFamily σ s hΓ), hinv, pathHolonomy_append, hR] at h'
  rw [hP, hloop, inv_inv, ← inv_inv (pathHolonomy e V y''
    (blockLoopWord L (σ μ) (cubicalWord σ s Γ') (cubicalWord σ s Γ))), ← h']
  group

end Loop

/-! ### The double-contour average under a cubical bijection -/

section Average

variable [AddCommGroup X] {e : ι → X} {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
  [Fintype ι] [DecidableEq ι] {L : ℕ}

/-- The offsets of a block are permuted when the signed permutation keeps them. -/
theorem map_cubicalOffset_blockOffsets
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) :
    (blockOffsets L).map ⟨cubicalOffset σ s, cubicalOffset_injective σ s⟩ = blockOffsets L := by
  refine Finset.eq_of_subset_of_card_le (fun n hn ↦ ?_) (by rw [Finset.card_map])
  obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hn
  exact hoff m hm

/-- **The loops of the double-contour average are permuted**: `(n, Γ, Γ') ↦ (n', Γ₁, Γ₁')`, the
images of the offset and of the contours. -/
theorem sum_loopIndex_cubical {M : Type*} [AddCommMonoid M]
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (f : (Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) → M) :
    ∑ t ∈ loopIndex L, f ⟨cubicalOffset σ s t.1, (cubicalWord σ s t.2.1, cubicalWord σ s t.2.2)⟩ =
      ∑ t ∈ loopIndex L, f t := by
  rw [loopIndex, Finset.sum_sigma, Finset.sum_sigma]
  conv_rhs => rw [← map_cubicalOffset_blockOffsets hoff, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_product, Finset.sum_product, Function.Embedding.coeFn_mk,
    contourFamily_cubicalOffset, Finset.sum_map]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.sum_map]
  rfl

/-- The loops of the double-contour average are permuted, with the two contours exchanged. -/
theorem sum_loopIndex_cubical_swap {M : Type*} [AddCommMonoid M]
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L)
    (f : (Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) → M) :
    ∑ t ∈ loopIndex L, f ⟨cubicalOffset σ s t.1, (cubicalWord σ s t.2.2, cubicalWord σ s t.2.1)⟩ =
      ∑ t ∈ loopIndex L, f t := by
  rw [loopIndex, Finset.sum_sigma, Finset.sum_sigma]
  conv_rhs => rw [← map_cubicalOffset_blockOffsets hoff, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_product, Finset.sum_product, Function.Embedding.coeFn_mk,
    contourFamily_cubicalOffset, Finset.sum_map, Finset.sum_comm]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.sum_map]
  rfl

theorem loopWeight_cubicalOffset (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool))
    (p : List (ι × Bool) × List (ι × Bool)) :
    loopWeight L ⟨cubicalOffset σ s t.1, p⟩ = loopWeight L t := by
  simp only [loopWeight, card_contourFamily_cubicalOffset]

variable {A : Type*} [CStarAlgebra A]

/-- **The analytic generator of a coarse link of positive direction is covariant**: for
`s μ = 1`, the generator of the transformed field on the image link from `φ y` is the generator
on the link from `y`. -/
theorem averageLogC_cubicalFieldCLM_of_eq_one
    (hφ : IsCubical e φ σ s)
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) {μ : ι} (hμ : s μ = 1)
    (Z : LatticeLink X ι → A) (y : X) :
    averageLogC e L (cubicalFieldCLM e φ σ s Z) (φ y) (σ μ) = averageLogC e L Z y μ := by
  rw [averageLogC, averageLogC, ← sum_loopIndex_cubical hoff]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [loopWeight_cubicalOffset, ← cubicalWord_blockLoopWord_of_eq_one hμ,
    expField_cubicalFieldCLM, pathHolonomy_cubicalFieldMap hφ]

/-- **The analytic average of a coarse link of positive direction is covariant.** -/
theorem blockAverageC_cubicalFieldCLM_of_eq_one
    (hφ : IsCubical e φ σ s)
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) {μ : ι} (hμ : s μ = 1)
    (Z : LatticeLink X ι → A) (y : X) :
    blockAverageC e L (cubicalFieldCLM e φ σ s Z) (φ y) (σ μ) = blockAverageC e L Z y μ := by
  rw [blockAverageC, blockAverageC, averageLogC_cubicalFieldCLM_of_eq_one hφ hoff hμ,
    ← cubicalWord_replicate_of_eq_one hμ, expField_cubicalFieldCLM, pathHolonomy_cubicalFieldMap hφ]

variable [Finite X]

/-- **The analytic generator of a coarse link of reversed direction** near the flat field: for
`s μ = -1`, on the image link from `φ (y + L e μ)` (the coarse link reversed),
`Y(φ Z) = -P⁻¹ Y(Z) P`, `P` the transport along the straight path of the coarse link. -/
theorem eventually_averageLogC_cubicalFieldCLM_of_eq_neg_one
    (hφ : IsCubical e φ σ s)
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) {μ : ι}
    (hμ : s μ = -1) (y : X) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      averageLogC e L (cubicalFieldCLM e φ σ s Z) (φ (y + L • e μ)) (σ μ) =
        -((((pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) *
          averageLogC e L Z y μ *
            ((pathHolonomy e (expField Z) y (List.replicate L (μ, true)) : Aˣ) : A)) := by
  have := Fintype.ofFinite X
  have hloop (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
        localLog ℂ A ((((pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ *
          (pathHolonomy e (expField Z) y (blockLoopWord L μ t.2.1 t.2.2))⁻¹ *
            pathHolonomy e (expField Z) y (List.replicate L (μ, true)) : Aˣ) : A)) =
          -((((pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) *
            localLog ℂ A ((pathHolonomy e (expField Z) y (blockLoopWord L μ t.2.1 t.2.2) : Aˣ) :
              A) * ((pathHolonomy e (expField Z) y (List.replicate L (μ, true)) : Aˣ) : A)) := by
    filter_upwards [eventually_localLog_units_conj_of_tendsto (𝕂 := ℂ)
        (u := fun Z : LatticeLink X ι → A ↦ (pathHolonomy e (expField Z) y
          (List.replicate L (μ, true)))⁻¹)
        (a := fun Z ↦ (((pathHolonomy e (expField Z) y (blockLoopWord L μ t.2.1 t.2.2))⁻¹ :
          Aˣ) : A))
        (tendsto_pathHolonomy_expField_inv_zero e y _)
        (by simpa using tendsto_pathHolonomy_expField_zero e y (List.replicate L (μ, true)))
        (tendsto_pathHolonomy_expField_inv_zero e y _),
      (tendsto_pathHolonomy_expField_zero e y (blockLoopWord L μ t.2.1 t.2.2)).eventually
        (eventually_localLog_inv ℂ A)] with Z h₁ h₂
    rw [Units.val_mul, Units.val_mul]
    simp only [inv_inv] at h₁
    rw [h₁, h₂ _ rfl, mul_neg, neg_mul]
  filter_upwards [(loopIndex (ι := ι) L).eventually_all.2 fun t _ ↦ hloop t] with Z h
  rw [averageLogC, averageLogC, ← sum_loopIndex_cubical_swap hoff, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  obtain ⟨hn, hΓ, hΓ'⟩ : t.1 ∈ blockOffsets L ∧ t.2.1 ∈ contourFamily t.1 ∧
      t.2.2 ∈ contourFamily t.1 := by
    simpa [loopIndex, Finset.mem_sigma, Finset.mem_product] using ht
  rw [loopWeight_cubicalOffset, expField_cubicalFieldCLM,
    pathHolonomy_blockLoopWord_cubicalFieldMap_of_eq_neg_one hφ hμ L hΓ hΓ', h t ht, mul_smul_comm,
    smul_mul_assoc, smul_neg]

/-- **The analytic average of a coarse link of reversed direction is inverted** near the flat
field: for `s μ = -1`, the analytic average of the transformed field on the image link from
`φ (y + L e μ)` is `M(Z)⁻¹ = (exp Y(Z) P)⁻¹`. -/
theorem eventually_blockAverageC_cubicalFieldCLM_of_eq_neg_one
    (hφ : IsCubical e φ σ s)
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) {μ : ι}
    (hμ : s μ = -1) (y : X) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      blockAverageC e L (cubicalFieldCLM e φ σ s Z) (φ (y + L • e μ)) (σ μ) =
        (((expUnit (averageLogC e L Z y μ) *
          pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  filter_upwards [eventually_averageLogC_cubicalFieldCLM_of_eq_neg_one hφ hoff hμ y] with Z h
  set P := pathHolonomy e (expField Z) y (List.replicate L (μ, true))
  have hneg : -((P⁻¹ : Aˣ) * averageLogC e L Z y μ * (P : A)) =
      (P⁻¹ : Aˣ) * -averageLogC e L Z y μ * (P : A) := by
    rw [mul_neg, neg_mul]
  rw [blockAverageC, h, expField_cubicalFieldCLM,
    pathHolonomy_replicate_cubicalFieldMap_of_eq_neg_one hφ hμ L, hneg, exp_units_conj',
    mul_inv_rev, Units.val_mul, coe_expUnit_inv, mul_assoc, Units.mul_inv, mul_one]

end Average

/-! ### The constraint on the torus under compatible cubical bijections -/

section TorusConstraint

variable [Fintype ι] [DecidableEq ι] {L N : ℕ} [NeZero L] [NeZero N]
  {φf : (ι → ZMod (L * N)) ≃ (ι → ZMod (L * N))} {φc : (ι → ZMod N) ≃ (ι → ZMod N)}
  {σ : Equiv.Perm ι} {s : ι → ℤˣ} {A : Type*} [CStarAlgebra A]

/-- **Covariance of the constraint** under a cubical bijection `φf` of the fine torus and a
cubical bijection `φc` of the coarse torus with the same directions and signs, mapping block
centres to block centres (`φf (centre z) = centre (φc z)`) and keeping the block offsets: near
the flat field, `-i log M(φf Z) = φc (-i log M(Z))`. On a coarse link of positive direction the
two averages agree; on a reversed one the image average is the inverse of the average
(`eventually_blockAverageC_cubicalFieldCLM_of_eq_neg_one`), and `log M⁻¹ = -log M`. -/
theorem eventually_coarseLogC_cubicalFieldCLM
    (hφf : IsCubical (Pi.single · 1) φf σ s)
    (hφc : IsCubical (Pi.single · 1) φc σ s)
    (hcen : ∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z))
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      coarseLogC L N (cubicalFieldCLM (Pi.single · 1) φf σ s Z) =
        cubicalFieldCLM (Pi.single · 1) φc σ s (coarseLogC L N Z) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  have key (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        coarseLogC L N (cubicalFieldCLM (Pi.single · 1) φf σ s Z)
            (linkMap (Pi.single · 1) φc σ s c) =
          if s c.dir = 1 then coarseLogC L N Z c else -coarseLogC L N Z c := by
    rcases Int.units_eq_one_or (s c.dir) with hμ | hμ
    · refine Eventually.of_forall fun Z ↦ ?_
      have hl : linkMap (Pi.single · 1) φc σ s c = ⟨φc c.site, σ c.dir⟩ := by
        simp [linkMap_apply, edgeLink, hμ]
      rw [hl, ite_eq_left hμ, coarseLogC, coarseLogC]
      dsimp only
      rw [← hcen, blockAverageC_cubicalFieldCLM_of_eq_one hφf hoff hμ]
    · have hl : linkMap (Pi.single · 1) φc σ s c =
          ⟨φc (c.site + Pi.single c.dir 1), σ c.dir⟩ := by
        have hφc' : ∀ z i, φc (z + Pi.single i 1) = φc z + (s i : ℤ) • Pi.single (σ i) 1 := hφc
        simp [linkMap_apply, edgeLink, hμ, h1, hφc', sub_eq_add_neg]
      have hc' : torusBlockCenter L N (φc (c.site + Pi.single c.dir 1)) =
          φf (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) := by
        rw [← torusBlockCenter_add_single, hcen]
      have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
          blockAverageC (Pi.single · 1) L Z (torusBlockCenter L N c.site) c.dir) (𝓝 0)
            (𝓝 1) := by
        simpa using (analyticAt_blockAverageC_zero (A := A) (Pi.single · 1) L
          (torusBlockCenter L N c.site) c.dir).continuousAt.tendsto
      filter_upwards [eventually_blockAverageC_cubicalFieldCLM_of_eq_neg_one hφf hoff hμ
        (torusBlockCenter L N c.site), hM.eventually (eventually_localLog_inv ℂ A)] with Z h₀ h₁
      rw [hl, ite_eq_right (by rw [hμ]; exact h1), coarseLogC, coarseLogC]
      dsimp only
      rw [hc', h₀, h₁ _ (by simp [blockAverageC]), smul_neg, neg_neg]
  filter_upwards [Filter.eventually_all.2 key] with Z hZ
  funext c
  obtain ⟨c, rfl⟩ := (linkMap (Pi.single · 1) φc σ s).surjective c
  rw [hZ c, cubicalFieldCLM_linkMap]

end TorusConstraint

/-! ### The hypercubic group on the tori -/

section Hypercubic

section Isometry

variable [DecidableEq ι] (R A : Type*) [Ring R] [NormedAddCommGroup A] [NormedSpace ℂ A]

/-- **The lattice isometries act on the logarithmic fields** of `ι → R` (`R = ℤ` or a torus
`ZMod N`): the affine signed permutation `g` acts by the cubical bijection `x ↦ g • x` with
directions `σ = g.right.right` and signs `s i = g.right.left (σ i)`
(`AffineSignedPerm.smul_add_single`), as `latticeIsometry` acts on the gauge fields; `g ↦ ·` is
a group homomorphism by `cubicalFieldCLM_cubicalFieldCLM`. -/
noncomputable def latticeIsometryCLM :
    AffineSignedPerm ι →* ((LatticeLink (ι → R) ι → A) →L[ℂ] (LatticeLink (ι → R) ι → A)) where
  toFun g := cubicalFieldCLM (fun i ↦ Pi.single i 1) (MulAction.toPerm g) g.right.right
    fun i ↦ g.right.left (g.right.right i)
  map_one' := by
    rw [show MulAction.toPerm (1 : AffineSignedPerm ι) = Equiv.refl (ι → R) from
      Equiv.ext fun x ↦ one_smul (AffineSignedPerm ι) x]
    ext1 Z
    exact cubicalFieldCLM_one _ Z
  map_mul' g h := by
    ext1 Z
    have hp : (MulAction.toPerm h).trans (MulAction.toPerm g) = MulAction.toPerm (g * h) :=
      Equiv.ext fun x : ι → R ↦ (mul_smul g h x).symm
    have hs : (fun i ↦ g.right.left (g.right.right (h.right.right i)) *
        h.right.left (h.right.right i)) = fun i ↦ (g * h).right.left ((g * h).right.right i) := by
      funext i
      simp [SignedPerm.mul_left_apply]
    rw [mul_apply_eq_comp,
      cubicalFieldCLM_cubicalFieldCLM fun x i ↦ AffineSignedPerm.smul_add_single g x i, hp, hs]
    rfl

theorem latticeIsometryCLM_apply (g : AffineSignedPerm ι) :
    latticeIsometryCLM R A g = cubicalFieldCLM (fun i ↦ Pi.single i 1) (MulAction.toPerm g)
      g.right.right fun i ↦ g.right.left (g.right.right i) :=
  rfl

end Isometry

variable (L) in
/-- **The hypercubic symmetry `r` of the fine torus about the centre of the block `0`**:
`x ↦ c₀ + r (x - c₀)`, `c₀ = ⌊L/2⌋ (1, …, 1)` the centre `torusBlockCenter L N 0`. It maps the
centre of the block `z` to the centre of the block `r z` (`blockSignedPerm_smul_torusBlockCenter`)
and, for odd `L` or a permutation of the axes, the block offsets to block offsets
(`cubicalOffset_mem_blockOffsets`). -/
def blockSignedPerm (r : SignedPerm ι) : AffineSignedPerm ι :=
  SemidirectProduct.inl (Multiplicative.ofAdd fun _ ↦ ((L / 2 : ℕ) : ℤ)) *
    SemidirectProduct.inr r *
      SemidirectProduct.inl (Multiplicative.ofAdd fun _ ↦ -((L / 2 : ℕ) : ℤ))

variable {L N : ℕ}

@[simp]
theorem blockSignedPerm_right (r : SignedPerm ι) : (blockSignedPerm L r).right = r := by
  simp [blockSignedPerm]

theorem blockSignedPerm_smul {R : Type*} [Ring R] (r : SignedPerm ι) (x : ι → R) :
    blockSignedPerm L r • x =
      (fun _ ↦ ((L / 2 : ℕ) : R)) + r • (x - fun _ ↦ ((L / 2 : ℕ) : R)) := by
  have h₁ : (fun _ : ι ↦ ((((L / 2 : ℕ) : ℤ)) : R)) = fun _ ↦ ((L / 2 : ℕ) : R) :=
    funext fun _ ↦ Int.cast_natCast _
  have h₂ : (fun _ : ι ↦ ((-((L / 2 : ℕ) : ℤ) : ℤ) : R)) + x = x - fun _ ↦ ((L / 2 : ℕ) : R) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_neg, Int.cast_natCast]
    abel
  simp only [blockSignedPerm, mul_smul, AffineSignedPerm.inl_smul, AffineSignedPerm.inr_smul,
    toAdd_ofAdd, h₁, h₂]

theorem torusBlockCenter_eq_add_fineShift (z : ι → ZMod N) :
    torusBlockCenter L N z = (fun _ ↦ ((L / 2 : ℕ) : ZMod (L * N))) + fineShift L N z := by
  funext i
  simp [torusBlockCenter, fineShift, add_comm]

theorem fineShift_smul [NeZero N] (r : SignedPerm ι) (z : ι → ZMod N) :
    fineShift L N (r • z) = r • fineShift L N z := by
  funext i
  simp only [fineShift, SignedPerm.smul_apply]
  rcases Int.units_eq_one_or (r.left i) with h | h
  · rw [h, one_smul, one_smul]
  · have hneg := congrFun (fineShift_neg_add (L := L) fun _ : ι ↦ z (r.right⁻¹ i)) i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply, fineShift] at hneg
    rw [h, Units.neg_smul, Units.neg_smul, one_smul, one_smul]
    exact eq_neg_of_add_eq_zero_left hneg

/-- **The hypercubic symmetry maps block centres to block centres**:
`r (centre z) = centre (r z)` about the centre of the block `0`. -/
theorem blockSignedPerm_smul_torusBlockCenter [NeZero N] (r : SignedPerm ι) (z : ι → ZMod N) :
    blockSignedPerm L r • torusBlockCenter L N z = torusBlockCenter L N (r • z) := by
  rw [blockSignedPerm_smul, torusBlockCenter_eq_add_fineShift, torusBlockCenter_eq_add_fineShift,
    add_sub_cancel_left, fineShift_smul]

/-- **The hypercubic symmetry keeps the block offsets**, for odd `L` (the blocks are symmetric
about their centres) or a permutation of the axes. -/
theorem cubicalOffset_mem_blockOffsets [Fintype ι] [DecidableEq ι] (r : SignedPerm ι)
    (hr : Odd L ∨ ∀ i, r.left i = 1) {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
    cubicalOffset r.right (fun i ↦ r.left (r.right i)) n ∈ blockOffsets L := by
  rw [mem_blockOffsets] at hn ⊢
  intro j
  simp only [cubicalOffset, Equiv.apply_symm_apply]
  obtain ⟨h₀, h₁⟩ := hn (r.right.symm j)
  rcases Int.units_eq_one_or (r.left j) with h | h
  · simp only [h, Units.val_one, one_mul]
    exact ⟨h₀, h₁⟩
  · rcases hr with ⟨k, rfl⟩ | hr
    · have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [h, Units.val_neg, Units.val_one, neg_mul, one_mul, h2] at h₀ h₁ ⊢
      push_cast at h₀ h₁ ⊢
      constructor <;> omega
    · exact absurd (hr j) (by rw [h]; decide)

theorem latticeIsometryCLM_blockSignedPerm {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [DecidableEq ι] (r : SignedPerm ι) :
    latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r) =
      cubicalFieldCLM (fun i ↦ (Pi.single i 1 : ι → ZMod (L * N)))
        (MulAction.toPerm (blockSignedPerm L r)) r.right fun i ↦ r.left (r.right i) := by
  rw [latticeIsometryCLM_apply]
  simp only [blockSignedPerm_right]

theorem latticeIsometryCLM_inr {R : Type*} [Ring R] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [DecidableEq ι] (r : SignedPerm ι) :
    latticeIsometryCLM R A (SemidirectProduct.inr r) =
      cubicalFieldCLM (fun i ↦ (Pi.single i 1 : ι → R))
        (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
          fun i ↦ r.left (r.right i) :=
  rfl

theorem latticeIsometryCLM_inr_inv_apply {R : Type*} [Ring R] {A : Type*} [NormedAddCommGroup A]
    [NormedSpace ℂ A] [DecidableEq ι] (r : SignedPerm ι) (b : LatticeLink (ι → R) ι → A) :
    latticeIsometryCLM R A (SemidirectProduct.inr r⁻¹)
      (latticeIsometryCLM R A (SemidirectProduct.inr r) b) = b := by
  rw [← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rfl

/-- The hypercubic symmetry of the fine torus is cubical, with the directions and signs of `r`. -/
theorem isCubical_toPerm_blockSignedPerm [DecidableEq ι] {R : Type*} [Ring R]
    (r : SignedPerm ι) : IsCubical (fun i ↦ (Pi.single i 1 : ι → R))
      (MulAction.toPerm (blockSignedPerm L r)) r.right fun i ↦ r.left (r.right i) :=
  fun x i ↦ by simpa using AffineSignedPerm.smul_add_single (blockSignedPerm L r) x i

/-- The signed permutation `r` of the coarse torus is cubical. -/
theorem isCubical_toPerm_inr [DecidableEq ι] {R : Type*} [Ring R] (r : SignedPerm ι) :
    IsCubical (fun i ↦ (Pi.single i 1 : ι → R))
      (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
        fun i ↦ r.left (r.right i) :=
  fun z i ↦ by
    simpa using AffineSignedPerm.smul_add_single (SemidirectProduct.inr r : AffineSignedPerm ι) z i

theorem toPerm_blockSignedPerm_torusBlockCenter [NeZero N] (r : SignedPerm ι)
    (z : ι → ZMod N) : MulAction.toPerm (blockSignedPerm L r) (torusBlockCenter L N z) =
      torusBlockCenter L N (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι) z) := by
  simp [blockSignedPerm_smul_torusBlockCenter]

/-- **Hypercubic covariance of the constraint** near the flat field: for a signed permutation `r`
of the axes, odd `L` or `r` a permutation,
`-i log M(r Z) = r (-i log M(Z))`, with `r` acting on the fine fields about the centre of the
block `0` and on the coarse data about `0`, reversed links carrying `-Z`. -/
theorem eventually_coarseLogC_latticeIsometryCLM [Fintype ι] [DecidableEq ι] [NeZero L]
    [NeZero N] {A : Type*} [CStarAlgebra A] (r : SignedPerm ι) (hr : Odd L ∨ ∀ i, r.left i = 1) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
      coarseLogC L N (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r) Z) =
        latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) (coarseLogC L N Z) := by
  rw [latticeIsometryCLM_blockSignedPerm, latticeIsometryCLM_inr]
  exact eventually_coarseLogC_cubicalFieldCLM (isCubical_toPerm_blockSignedPerm r)
    (isCubical_toPerm_inr r) (toPerm_blockSignedPerm_torusBlockCenter r)
    fun n hn ↦ cubicalOffset_mem_blockOffsets r hr hn

end Hypercubic

/-! ### The background field under the hypercubic group: the unique critical orbit -/

section Chart

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {A : Type*} [CStarAlgebra A] {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}

omit [Fintype ι] in
/-- The plaquettes of the exponential fields near the flat field are within `ε` of `1`. -/
theorem eventually_norm_plaquetteHolonomy_expField_sub_one_le {ε : ℝ} (hε : 0 < ε)
    [Finite ι] :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), ∀ p,
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ ε := by
  have := Fintype.ofFinite ι
  refine Filter.eventually_all.2 fun p ↦ ?_
  have h := (tendsto_pathHolonomy_expField_zero (A := A) (Pi.single · 1) p.site
    (plaquetteWord p)).sub_const 1
  rw [sub_self] at h
  filter_upwards [h.norm.eventually (ge_mem_nhds (by simpa using hε))] with Z hZ
  rw [plaquetteHolonomy_eq_pathHolonomy]
  simpa using hZ

open scoped ComplexOrder in
/-- **A symmetry of the variational problem moves the background field within its orbit, half
of it** (the unique critical orbit, `IsBackgroundFieldChart.eventually_isMinOn_gaugeTransform`).
Let `Tf`, `Tc` be complex continuous linear maps of the fine fields and of the coarse data which
keep the Hermitian fields, with `Tf` preserving the real Wilson action of the Hermitian fields and
the constraint covariant near the flat field, `-i log M(Tf Z) = Tc (-i log M(Z))` for Hermitian
`Z`. Let `ψ`, `ψ'` be charts of the background field (orderings `o`, `o'`). For Hermitian `b` near
`0`, `Tf (Z' b)` competes for the data `Tc b` with the action of `Z' b`: its plaquettes are near
`1` and its block average is `exp (i Tc b)`. Hence the action of `Z (Tc b)` is at most that of
`Z' b`, and if they are equal, `Tf (Z' b)` is a gauge transform of `Z (Tc b)` by a
transformation equal to `1` at the block centres. -/
theorem IsBackgroundFieldChart.eventually_wilsonActionC_le_of_symmetry [FiniteDimensional ℂ A]
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {o' : List ι}
    {ψ' : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o' × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ' : IsBackgroundFieldChart A L N o' τ ψ')
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    (Tf : (LatticeLink (ι → ZMod (L * N)) ι → A) →L[ℂ] (LatticeLink (ι → ZMod (L * N)) ι → A))
    (Tc : (LatticeLink (ι → ZMod N) ι → A) →L[ℂ] (LatticeLink (ι → ZMod N) ι → A))
    (hTf : ∀ Z, fieldStar Z = Z → fieldStar (Tf Z) = Tf Z)
    (hTc : ∀ b, fieldStar b = b → fieldStar (Tc b) = Tc b)
    (hW : ∀ Z, fieldStar Z = Z → (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 (Tf Z)).re =
      (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1 Z).re)
    (hC : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), fieldStar Z = Z →
      coarseLogC L N (Tf Z) = Tc (coarseLogC L N Z)) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      ∃ (hZ : fieldStar (Tf ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) =
            Tf ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A))
        (hZ' : fieldStar ((ψ (Tc b)).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ (Tc b)).1),
        (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
            ((ψ (Tc b)).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re ≤
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
            ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re ∧
        ((wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
            ((ψ (Tc b)).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re =
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
            ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re →
          ∃ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) ∧
            unitaryField (Tf ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) hZ =
              gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (unitaryField ((ψ (Tc b)).1 : LatticeLink (ι → ZMod (L * N)) ι → A) hZ')) := by
  have hτstar := map_star_of_forall_mul_star_nonneg τ hpos
  obtain ⟨ε, hε, hεL⟩ := exists_pos_mul_lt (zero_lt_one' ℝ)
    ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * 2)
  rw [mul_assoc] at hεL
  have hmin := hψ.eventually_isMinOn_gaugeTransform ho ho' hτ hpos hfaith hε hεL
  have hTc0 : Tendsto Tc (𝓝 0) (𝓝 0) := by simpa using Tc.continuous.tendsto 0
  have hZ0 : Tendsto (fun b ↦ ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0)
      (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.tendsto _).comp hψ'.tendsto_fst
  have hW0 : Tendsto (fun b ↦ Tf ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0)
      (𝓝 0) := by
    simpa [Function.comp_def] using (Tf.continuous.tendsto 0).comp hZ0
  filter_upwards [hTc0.eventually hmin, hψ'.eventually_axialStar hτstar
      analyticAt_coarseLogC_zero eventually_coarseLogC_star, hψ'.2.2.1, hZ0.eventually hC,
    hW0.eventually (eventually_norm_plaquetteHolonomy_expField_sub_one_le hε),
    hW0.eventually (eventually_torusBlockAverageMap_unitaryField (A := A) (L := L) (N := N))]
    with b hbmin hbstar hbeq hbcov hbpl hbM hb
  have hZb : fieldStar ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ' b).1 := by
    simpa using congrArg Subtype.val (hbstar hb).1
  have hWb : fieldStar (Tf ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) =
      Tf ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) := hTf _ hZb
  have hRb : fieldStar (Tc b) = Tc b := hTc b hb
  obtain ⟨hZ', hU⟩ := hbmin hRb
  have hM : torusBlockAverageMap L N (unitaryField _ hWb) = unitaryField _ hRb := by
    refine hbM hWb _ hRb ?_
    rw [hbcov hZb]
    exact congrArg Tc hbeq.1
  have hpl : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (unitaryField _ hWb) p : unitary A) :
      A) - 1‖ ≤ ε := fun p ↦ by
    rw [coe_plaquetteHolonomy_unitaryField]
    exact hbpl p
  obtain ⟨hle, hgauge⟩ := hU _ hpl hM
  have hSW : plaquetteAction (Pi.single · 1) (Complex.reCLM ∘L τ.restrictScalars ℝ) Finset.univ
      (unitaryField _ hWb) = (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
        ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re := by
    rw [plaquetteAction_unitaryField hτstar, hW _ hZb]
  have hSZ := plaquetteAction_unitaryField hτstar _ hZ'
  refine ⟨hWb, hZ', by rw [← hSW, ← hSZ]; exact hle, fun heq ↦ hgauge ?_⟩
  rw [hSW, hSZ, heq]

open scoped ComplexOrder in
/-- `IsBackgroundFieldChart.eventually_wilsonActionC_le_of_symmetry` for a hypercubic symmetry
`r` (odd `L` or `r` a permutation of the axes), acting on the fine fields about the centre of the
block `0` and on the coarse data about `0`. -/
theorem IsBackgroundFieldChart.eventually_wilsonActionC_le_latticeIsometry
    [FiniteDimensional ℂ A] (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (r : SignedPerm ι)
    (hr : Odd L ∨ ∀ i, r.left i = 1) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      ∃ (hZ : fieldStar (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)
          ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) =
            latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)
              ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A))
        (hZ' : fieldStar ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
          LatticeLink (ι → ZMod (L * N)) ι → A) =
            (ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1),
        (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
            ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
              LatticeLink (ι → ZMod (L * N)) ι → A)).re ≤
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
              ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re ∧
        ((wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
            ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
              LatticeLink (ι → ZMod (L * N)) ι → A)).re =
          (wilsonActionC (Γ := unitary A) (Pi.single · 1) τ 1
              ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)).re →
          ∃ u : (ι → ZMod (L * N)) → unitary A, (∀ z, u (torusBlockCenter L N z) = 1) ∧
            unitaryField (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)
                ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) hZ =
              gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
                (unitaryField ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
                  LatticeLink (ι → ZMod (L * N)) ι → A) hZ')) := by
  refine hψ.eventually_wilsonActionC_le_of_symmetry ho ho' hψ hτ hpos hfaith _ _
    (fun Z hZ ↦ ?_) (fun b hb ↦ ?_) (fun Z _ ↦ ?_)
    ((eventually_coarseLogC_latticeIsometryCLM r hr).mono fun _ h _ ↦ h)
  · rw [latticeIsometryCLM_blockSignedPerm, fieldStar_cubicalFieldCLM, hZ]
  · rw [latticeIsometryCLM_inr, fieldStar_cubicalFieldCLM, hb]
  · rw [latticeIsometryCLM_blockSignedPerm,
      wilsonActionC_cubicalFieldCLM (isCubical_toPerm_blockSignedPerm r) τ hτ Z]

open scoped ComplexOrder in
/-- **Hypercubic covariance of the background field up to gauge** (the unique critical orbit;
CMP 102, Theorem 1 with the symmetry of the averaging). For a signed permutation `r` of the axes
(odd `L`, or `r` a permutation) and Hermitian coarse data `b` near `0`, the field `r Z(b)` —
`Z(b)` rotated or reflected about the centre of the block `0`, with `-Z` on the reversed links —
is a gauge transform of the background field `Z(r b)` of the rotated data, by a transformation
equal to `1` at the block centres. The axial gauge of the chart is not covariant; the orbit is:
`r Z(b)` competes for the data `r b` with the action of `Z(b)`, and `r⁻¹ Z(r b)` for the data `b`
with the action of `Z(r b)`, so the two minimal actions agree and every minimiser lies on the
orbit. -/
theorem IsBackgroundFieldChart.eventually_exists_gaugeTransform_latticeIsometry
    [FiniteDimensional ℂ A] (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (r : SignedPerm ι)
    (hr : Odd L ∨ ∀ i, r.left i = 1) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      ∃ (hZ : fieldStar (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)
          ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) =
            latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)
              ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A))
        (hZ' : fieldStar ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
          LatticeLink (ι → ZMod (L * N)) ι → A) =
            (ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1)
        (u : (ι → ZMod (L * N)) → unitary A), (∀ z, u (torusBlockCenter L N z) = 1) ∧
          unitaryField (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)
              ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) hZ =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
                LatticeLink (ι → ZMod (L * N)) ι → A) hZ') := by
  have hr' : Odd L ∨ ∀ i, r⁻¹.left i = 1 := hr.imp_right fun h i ↦ by
    rw [SignedPerm.inv_left_apply, h]
  have hTc : Tendsto (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r)) (𝓝 0) (𝓝 0) := by
    simpa using (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r)).continuous.tendsto 0
  filter_upwards [hψ.eventually_wilsonActionC_le_latticeIsometry ho ho' hτ hpos hfaith r hr,
    hTc.eventually (hψ.eventually_wilsonActionC_le_latticeIsometry ho ho' hτ hpos hfaith r⁻¹ hr')]
    with b h₁ h₂ hb
  obtain ⟨hZ, hZ', hle, hgauge⟩ := h₁ hb
  have hRb : fieldStar (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b) =
      latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b := by
    rw [latticeIsometryCLM_inr, fieldStar_cubicalFieldCLM, hb]
  obtain ⟨-, -, hle', -⟩ := h₂ hRb
  rw [latticeIsometryCLM_inr_inv_apply] at hle'
  obtain ⟨u, hu, h⟩ := hgauge (le_antisymm hle hle')
  exact ⟨hZ, hZ', u, hu, h⟩

open scoped ComplexOrder in
/-- **Hypercubic covariance of the unitary background field up to gauge**:
`r U(b) = u U(r b)`, with `r` acting on the unitary fields by `cubicalFieldMap` (links moved,
reversed links inverted) about the centre of the block `0`, and `u = 1` at the block centres.
This is `IsBackgroundFieldChart.eventually_exists_gaugeTransform_latticeIsometry` read through
`unitaryField_cubicalFieldCLM`. -/
theorem IsBackgroundFieldChart.eventually_cubicalFieldMap_eq_gaugeTransform
    [FiniteDimensional ℂ A] (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (r : SignedPerm ι)
    (hr : Odd L ∨ ∀ i, r.left i = 1) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      ∃ (hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1)
        (hZ' : fieldStar ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
          LatticeLink (ι → ZMod (L * N)) ι → A) =
            (ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1)
        (u : (ι → ZMod (L * N)) → unitary A), (∀ z, u (torusBlockCenter L N z) = 1) ∧
          cubicalFieldMap (fun i ↦ (Pi.single i 1 : ι → ZMod (L * N)))
              (MulAction.toPerm (blockSignedPerm L r)) r.right (fun i ↦ r.left (r.right i))
              (unitaryField ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) hZ) =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField ((ψ (latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) b)).1 :
                LatticeLink (ι → ZMod (L * N)) ι → A) hZ') := by
  filter_upwards [hψ.eventually_exists_gaugeTransform_latticeIsometry ho ho' hτ hpos hfaith r hr,
    hψ.eventually_axialStar (map_star_of_forall_mul_star_nonneg τ hpos) analyticAt_coarseLogC_zero
      eventually_coarseLogC_star] with b h hbstar hb
  obtain ⟨hZT, hZ', u, hu, h⟩ := h hb
  have hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1 := by
    simpa using congrArg Subtype.val (hbstar hb).1
  refine ⟨hZ, hZ', u, hu, ?_⟩
  have h₁ := unitaryField_cubicalFieldCLM (fun i ↦ (Pi.single i 1 : ι → ZMod (L * N)))
    (MulAction.toPerm (blockSignedPerm L r)) (blockSignedPerm L r).right.right
    (fun i ↦ (blockSignedPerm L r).right.left ((blockSignedPerm L r).right.right i)) _ hZ hZT
  simp only [blockSignedPerm_right] at h₁
  rw [← h₁]
  exact h

open scoped ComplexOrder in
/-- **The background fields of two axial gauges lie on one orbit**: for charts `ψ`, `ψ'` of the
background field in the axial gauges of two orderings `o`, `o'` of the directions and Hermitian
data `b` near `0`, `Z'(b)` is a gauge transform of `Z(b)` by a transformation equal to `1` at
the block centres. Each is a competitor for the other's minimum
(`IsBackgroundFieldChart.eventually_wilsonActionC_le_of_symmetry` with the identity). -/
theorem IsBackgroundFieldChart.eventually_exists_gaugeTransform [FiniteDimensional ℂ A]
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {o' : List ι}
    {ψ' : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o' × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ' : IsBackgroundFieldChart A L N o' τ ψ') (ho₁ : o'.Nodup) (ho₁' : ∀ μ, μ ∈ o')
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∀ᶠ b in 𝓝 0, fieldStar b = b →
      ∃ (hZ : fieldStar ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ b).1)
        (hZ' : fieldStar ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) = (ψ' b).1)
        (u : (ι → ZMod (L * N)) → unitary A), (∀ z, u (torusBlockCenter L N z) = 1) ∧
          unitaryField ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) hZ' =
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A) hZ) := by
  have hid : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A), fieldStar Z = Z →
      coarseLogC L N (ContinuousLinearMap.id ℂ _ Z) =
        ContinuousLinearMap.id ℂ _ (coarseLogC L N Z) :=
    Eventually.of_forall fun _ _ ↦ rfl
  filter_upwards [hψ.eventually_wilsonActionC_le_of_symmetry ho ho' hψ' hτ hpos hfaith
      (.id ℂ _) (.id ℂ _) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ ↦ rfl) hid,
    hψ'.eventually_wilsonActionC_le_of_symmetry ho₁ ho₁' hψ hτ hpos hfaith
      (.id ℂ _) (.id ℂ _) (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ ↦ rfl) hid] with b h₁ h₂ hb
  obtain ⟨hZ', hZ, hle, hgauge⟩ := h₁ hb
  obtain ⟨-, -, hle', -⟩ := h₂ hb
  obtain ⟨u, hu, h⟩ := hgauge (le_antisymm hle hle')
  exact ⟨hZ, hZ', u, hu, h⟩

end Chart

/-! ### Second derivatives on the Hermitian fields -/

section Hermitian

variable {Y A : Type*} [Fintype Y] [CStarAlgebra A]

omit [Fintype Y] in
theorem fieldStar_ofReal_smul (t : ℝ) (Z : Y → A) :
    fieldStar ((t : ℂ) • Z) = (t : ℂ) • fieldStar Z := by
  rw [fieldStar_smul, Complex.conj_ofReal]

/-- **Second derivatives are determined by the Hermitian fields**: two functions analytic at `0`
which agree on the Hermitian fields near `0` have the same second derivative at `0` (the
Hermitian fields are a real form, `eq_reField_add_I_smul_imField`). -/
theorem fderiv_fderiv_eq_of_eventually_eq_fieldStar {f g : (Y → A) → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hfg : ∀ᶠ b in 𝓝 0, fieldStar b = b → f b = g b) :
    fderiv ℂ (fderiv ℂ f) 0 = fderiv ℂ (fderiv ℂ g) 0 :=
  fderiv_fderiv_eq_of_eventually_eq_real hf hg (S := {b | fieldStar b = b})
    (fun x hx t ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [fieldStar_ofReal_smul, hx])
    (fun x hx y hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_add, hx, hy])
    (fun v ↦ ⟨_, fieldStar_reField v, _, fieldStar_imField v, eq_reField_add_I_smul_imField v⟩) hfg

/-- **The second derivative of a function invariant on the Hermitian fields is invariant**: if
`f (T b) = f b` for Hermitian `b` near `0`, then `f″(0) (T u) (T v) = f″(0) u v` for all `u`,
`v`. -/
theorem fderiv_fderiv_apply_map_eq_of_eventually_fieldStar {f : (Y → A) → ℂ}
    (hf : AnalyticAt ℂ f 0) (T : (Y → A) →L[ℂ] (Y → A))
    (hT : ∀ᶠ b in 𝓝 0, fieldStar b = b → f (T b) = f b) (u v : Y → A) :
    fderiv ℂ (fderiv ℂ f) 0 (T u) (T v) = fderiv ℂ (fderiv ℂ f) 0 u v :=
  fderiv_fderiv_apply_map_eq_of_eventually_real hf T (S := {b | fieldStar b = b})
    (fun x hx t ↦ by simp only [Set.mem_ofPred_eq] at hx ⊢; rw [fieldStar_ofReal_smul, hx])
    (fun x hx y hy ↦ by simp only [Set.mem_ofPred_eq] at hx hy ⊢; rw [map_add, hx, hy])
    (fun v ↦ ⟨_, fieldStar_reField v, _, fieldStar_imField v, eq_reField_add_I_smul_imField v⟩) hT
    u v

end Hermitian

/-! ### The vacuum polarisation tensor under the hypercubic group -/

section Polarization

variable [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
  {A : Type*} [CStarAlgebra A] {τ : A →L[ℂ] ℂ}
  {ψ : (LatticeLink (ι → ZMod N) ι → A) →
    axialFields A L N o × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}

open scoped ComplexOrder in
/-- **The vacuum polarisation tensor is hypercubic covariant** (T. Bałaban, CMP 109 (1987), (1.21),
second line, for the rotations and reflections of the lattice). Let `E` be a functional of the
fine field, analytic at `0`, which on the Hermitian fields near `0` is invariant under the
hypercubic symmetry `r` (odd `L`, or `r` a permutation of the axes; `r` acting about the centre of
the block `0`, `-Z` on the reversed links) and under the gauge transformations equal to `1` at
the block centres. Then the polarisation tensor of `b ↦ E (Z b)` satisfies
`Π(r c, ± a; r c′, ± a′) = Π(c, a; c′, a′)`, the sign `-` on a link whose direction `r` reverses
(`r c` the link carrying the image of the coarse link `c`). Proof: `r Z(b)` is gauge equivalent
to `Z(r b)` (`IsBackgroundFieldChart.eventually_exists_gaugeTransform_latticeIsometry`), so
`b ↦ E (Z b)` is invariant under `r` on the Hermitian data near `0`, which determine its second
derivative (`fderiv_fderiv_apply_map_eq_of_eventually_fieldStar`). -/
theorem IsBackgroundFieldChart.polarization_latticeIsometry [FiniteDimensional ℂ A]
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (r : SignedPerm ι)
    (hr : Odd L ∨ ∀ i, r.left i = 1) {E : (LatticeLink (ι → ZMod (L * N)) ι → A) → ℂ}
    (hE : AnalyticAt ℂ E 0)
    (hEr : ∀ᶠ Z in 𝓝 0, fieldStar Z = Z →
      E (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r) Z) = E Z)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2) (u : (ι → ZMod (L * N)) → unitary A),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (c c' : LatticeLink (ι → ZMod N) ι) (a a' : A) :
    polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A))
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
          (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
            (fun i ↦ r.left (r.right i)) c)
        (if r.left (r.right c.dir) = 1 then a else -a)
        (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
          (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
            (fun i ↦ r.left (r.right i)) c')
        (if r.left (r.right c'.dir) = 1 then a' else -a') =
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c a c' a' := by
  set T := latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr r) with hTdef
  have hTc : Tendsto T (𝓝 0) (𝓝 0) := by simpa using T.continuous.tendsto 0
  have hZ0 : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.tendsto _).comp hψ.tendsto_fst
  have hW0 : Tendsto (fun b ↦ latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)
      ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      ((latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L r)).continuous.tendsto 0).comp hZ0
  have hp := (hZ0.comp hTc).prodMk_nhds hW0
  have hT : ∀ᶠ b in 𝓝 0, fieldStar b = b →
      (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (T b) =
        (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) b := by
    filter_upwards [hψ.eventually_exists_gaugeTransform_latticeIsometry ho ho' hτ hpos hfaith r hr,
      hψ.eventually_axialStar (map_star_of_forall_mul_star_nonneg τ hpos)
        analyticAt_coarseLogC_zero eventually_coarseLogC_star, hp.eventually hEg,
      hZ0.eventually hEr] with b hgauge hbstar hEg' hEr' hb
    obtain ⟨hZ, hZ', u, hu, h⟩ := hgauge hb
    exact (hEg' hZ' hZ u hu h).symm.trans (hEr' (by simpa using congrArg Subtype.val (hbstar hb).1))
  have hsingle (x : LatticeLink (ι → ZMod N) ι) (y : A) : T (Pi.single x y) =
      Pi.single (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
        (MulAction.toPerm (SemidirectProduct.inr r : AffineSignedPerm ι)) r.right
          (fun i ↦ r.left (r.right i)) x) (if r.left (r.right x.dir) = 1 then y else -y) := by
    rw [hTdef, latticeIsometryCLM_inr, cubicalFieldCLM_single]
  have key := fderiv_fderiv_apply_map_eq_of_eventually_fieldStar (hψ.analyticAt_comp hE) T hT
    (Pi.single c a) (Pi.single c' a')
  rw [hsingle, hsingle] at key
  exact key

open scoped ComplexOrder in
/-- **The polarisation tensor does not depend on the axial gauge of the chart**: for charts `ψ`,
`ψ'` of the background field in the axial gauges of two orderings of the directions and a
functional `E` of the fine field, analytic at `0` and gauge invariant on the Hermitian fields near
`0` under the transformations equal to `1` at the block centres, the polarisation tensors of
`b ↦ E (Z b)` and `b ↦ E (Z' b)` agree. -/
theorem IsBackgroundFieldChart.polarization_eq [FiniteDimensional ℂ A]
    (hψ : IsBackgroundFieldChart A L N o τ ψ) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {o' : List ι}
    {ψ' : (LatticeLink (ι → ZMod N) ι → A) →
      axialFields A L N o' × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A)}
    (hψ' : IsBackgroundFieldChart A L N o' τ ψ') (ho₁ : o'.Nodup) (ho₁' : ∀ μ, μ ∈ o')
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0)
    {E : (LatticeLink (ι → ZMod (L * N)) ι → A) → ℂ} (hE : AnalyticAt ℂ E 0)
    (hEg : ∀ᶠ p in 𝓝 ((0, 0) : (LatticeLink (ι → ZMod (L * N)) ι → A) ×
        (LatticeLink (ι → ZMod (L * N)) ι → A)),
      ∀ (h₁ : fieldStar p.1 = p.1) (h₂ : fieldStar p.2 = p.2) (u : (ι → ZMod (L * N)) → unitary A),
        (∀ z, u (torusBlockCenter L N z) = 1) →
        unitaryField p.2 h₂ = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
          (unitaryField p.1 h₁) → E p.2 = E p.1)
    (c c' : LatticeLink (ι → ZMod N) ι) (a a' : A) :
    polarization (fun b ↦ E ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c a c' a' =
      polarization (fun b ↦ E ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) c a c' a' := by
  have hZ0 : Tendsto (fun b ↦ ((ψ b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0) (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.tendsto _).comp hψ.tendsto_fst
  have hZ0' : Tendsto (fun b ↦ ((ψ' b).1 : LatticeLink (ι → ZMod (L * N)) ι → A)) (𝓝 0)
      (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_subtype_val.tendsto _).comp hψ'.tendsto_fst
  have h := fderiv_fderiv_eq_of_eventually_eq_fieldStar (hψ'.analyticAt_comp hE)
    (hψ.analyticAt_comp hE) (by
      filter_upwards [hψ.eventually_exists_gaugeTransform ho ho' hψ' ho₁ ho₁' hτ hpos hfaith,
        (hZ0.prodMk_nhds hZ0').eventually hEg] with b hgauge hEg' hb
      obtain ⟨hZ, hZ', u, hu, h⟩ := hgauge hb
      exact hEg' hZ hZ' u hu h)
  simp only [polarization, h]

end Polarization

end LatticeGauge
