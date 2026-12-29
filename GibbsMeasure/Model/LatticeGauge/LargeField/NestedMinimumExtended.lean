/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NestedMinimum
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.Faithful
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenterConst

/-!
# Nested minimal configurations at the extended block average

[CA] (`theorem_0_complete_account_raw_I.tex` @5d883a6) I:L1007–1010 reads Bałaban's background
configuration `U_k(V_k)` as the minimal configuration (CMP 109 (1.1)) of the block field `V_k` of
the iterated extended map `𝓜` of I:L808–842 (`torusSpecialUnitaryExtendedBlockAverageMap`). This
file proves, for all small tolerances of the inner mean and every positive threshold, that the
one-step maps `𝓜` of the tower have the two properties read by
`LargeField.exists_isMinimalConfiguration_levelAverage_of_flat`, so that the nesting of minimal
configurations near the flat field holds at `𝓜` on a fixed torus.

* `contourBarycenter_congr`, `barycentricBlockAverageGenerator_congr_of_mem`,
  `torusSpecialUnitaryBarycentricBlockAverageMap_apply_congr`: **the symmetrised average (0.12)
  reads only the links of the double-contour average** (`blockAverageReadLinks`): its contours
  from the two block centres and its straight paths are the segments of the loops of (0.4).
* `eventually_torusSpecialUnitaryBarycentricBlockAverageMap_of_flat`: for all small tolerances,
  uniformly in the torus, **the symmetrised average of a flat field is its straight transport**:
  the transports along the contours of an offset agree, the averaged contour variable is their
  common value (`NormedSpace.eventually_unitaryExpBarycenter_const`), every loop is `1`.
* `eventually_exists_isOpen_flat_continuousOn_torusSpecialUnitaryExtendedBlockAverageMap`: on the
  open set of the fields of every `S_c(ω)` with small plaquettes the extended map is the
  symmetrised average, continuous there; it sends flat fields to flat fields.
* `faceExtension_mem_doubleBlockSmallSet`,
  `eventually_torusSpecialUnitaryExtendedBlockAverageMap_faceExtension`: the face-constant
  extension (CMP 102b (11)) lies in every `S_c(ω)`, and, being a gauge transform of `1` on the
  links read on `c` (`faceExtension_eq_gaugeTransform_of_mem_blockAverageReadLinks`,
  FaceExtension), **the extended map sends it to the coarse field**.
* `LargeField.eventually_extendedBlockAverage_flat_lift`: the two properties at every level of
  the tower; `LargeField.eventuallyChosen_isMinimalConfiguration_levelAverage_extended`: the
  statement of the lgt leaf `exists_isMinimalConfiguration_levelAverage_extended`
  (`Challenge/LatticeGauge/Owed.lean`) as printed.
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M : ℕ}

/-! ### The symmetrised average reads the links of the double-contour average -/

section Read

omit [Fintype n] [DecidableEq n] in
/-- **The averaged contour variable reads only the links of its contours** (CMP 109 (0.11)). -/
theorem contourBarycenter_congr {X A : Type*} [AddGroup X] [CStarAlgebra A] {r ε : ℝ}
    {e : ι → X} {U U' : LatticeLink X ι → unitary A} {x : X} {q : ι → ℤ}
    (h : ∀ Γ ∈ contourFamily q, ∀ l ∈ pathLinks e x Γ, U l = U' l) :
    contourBarycenter r ε e U x q = contourBarycenter r ε e U' x q := by
  unfold contourBarycenter
  rw [pathHolonomy_congr (h _ (axialWord_mem_contourFamily q))]
  exact congrArg (fun F : contourFamily q → unitary A ↦ NormedSpace.unitaryExpBarycenter r ε F _)
    (funext fun Γ ↦ pathHolonomy_congr (h _ Γ.2))

omit [Fintype n] [DecidableEq n] in
/-- **The generator of (0.12) reads only the links of the loops of (0.4)** on the coarse link from
`y` along `μ`: the contours from `y` and from `y + L e_μ`, and the straight paths from `y` and from
the sites of the block, are the four segments of the loops `blockLoopWord`. -/
theorem barycentricBlockAverageGenerator_congr_of_mem {X A : Type*} [AddCommGroup X]
    [CStarAlgebra A] {r ε : ℝ} {e : ι → X} {U U' : LatticeLink X ι → unitary A} {y : X} {μ : ι}
    (h : ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ Γ ∈ contourFamily q, ∀ Γ' ∈ contourFamily q,
      ∀ l ∈ pathLinks e y (blockLoopWord L μ Γ Γ'), U l = U' l) :
    barycentricBlockAverageGenerator r ε e L U y μ =
      barycentricBlockAverageGenerator r ε e L U' y μ := by
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hΓ₀ := axialWord_mem_contourFamily (ι := ι) q
  have hm : ∀ (Γ Γ' : List (ι × Bool)) (l : LatticeLink X ι), (l ∈ pathLinks e y Γ ∨
      l ∈ pathLinks e (pathEnd e y Γ) (List.replicate L (μ, true)) ∨
      l ∈ pathLinks e (pathEnd e y (Γ ++ List.replicate L (μ, true))) (FreeGroup.invRev Γ') ∨
      l ∈ pathLinks e (pathEnd e y (Γ ++ List.replicate L (μ, true) ++ FreeGroup.invRev Γ'))
        (FreeGroup.invRev (List.replicate L (μ, true)))) →
        l ∈ pathLinks e y (blockLoopWord L μ Γ Γ') := by
    intro Γ Γ' l hl
    simp only [blockLoopWord, pathLinks_append, List.mem_append]
    rcases hl with hl | hl | hl | hl
    · exact Or.inl (Or.inl (Or.inl hl))
    · exact Or.inl (Or.inl (Or.inr hl))
    · exact Or.inl (Or.inr hl)
    · exact Or.inr hl
  have hend : ∀ Γ ∈ contourFamily q, pathEnd e y (Γ ++ List.replicate L (μ, true)) =
      pathEnd e (y + L • e μ) Γ := fun Γ hΓ ↦ by
    rw [pathEnd_append, pathEnd_of_mem_contourFamily hΓ, pathEnd_replicate,
      pathEnd_of_mem_contourFamily hΓ, add_right_comm]
  have hend₄ : pathEnd e y (axialWord (Finset.univ : Finset ι).toList q ++
      List.replicate L (μ, true) ++
        FreeGroup.invRev (axialWord (Finset.univ : Finset ι).toList q)) =
      pathEnd e y (List.replicate L (μ, true)) := by
    rw [pathEnd_append, hend _ hΓ₀, pathEnd_invRev, pathEnd_replicate]
  have h₀ : contourBarycenter r ε e U y q = contourBarycenter r ε e U' y q :=
    contourBarycenter_congr fun Γ hΓ l hl ↦ h q hq Γ hΓ Γ hΓ l (hm Γ Γ l (Or.inl hl))
  have h₁ : contourBarycenter r ε e U (y + L • e μ) q =
      contourBarycenter r ε e U' (y + L • e μ) q :=
    contourBarycenter_congr fun Γ hΓ l hl ↦ h q hq Γ hΓ Γ hΓ l (hm Γ Γ l (Or.inr (Or.inr (Or.inl
      (by rw [hend Γ hΓ, pathLinks_invRev]; exact List.mem_reverse.2 hl)))))
  have h₂ : pathHolonomy e U (y + ∑ ν, q ν • e ν) (List.replicate L (μ, true)) =
      pathHolonomy e U' (y + ∑ ν, q ν • e ν) (List.replicate L (μ, true)) :=
    pathHolonomy_congr fun l hl ↦ h q hq _ hΓ₀ _ hΓ₀ l (hm _ _ l (Or.inr (Or.inl
      (by rw [pathEnd_of_mem_contourFamily hΓ₀]; exact hl))))
  have h₃ : pathHolonomy e U y (List.replicate L (μ, true)) =
      pathHolonomy e U' y (List.replicate L (μ, true)) :=
    pathHolonomy_congr fun l hl ↦ h q hq _ hΓ₀ _ hΓ₀ l (hm _ _ l (Or.inr (Or.inr (Or.inr
      (by rw [hend₄, pathLinks_invRev]; exact List.mem_reverse.2 hl)))))
  rw [barycentricBlockLoop, barycentricBlockLoop, h₀, h₁, h₂, h₃]

/-- **The symmetrised average (0.12) reads only the links of the double-contour average** on `c`
(`blockAverageReadLinks`, RS11 (3.1)), at all tolerances: two fields equal on those links have the
same average on `c` (the special unitary analogue of
`torusSpecialUnitaryBlockAverageMap_apply_congr`). -/
theorem torusSpecialUnitaryBarycentricBlockAverageMap_apply_congr {r ε : ℝ}
    {U U' : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {c : LatticeLink (ι → ZMod M) ι} (h : ∀ l ∈ blockAverageReadLinks L M c, U l = U' l) :
    torusSpecialUnitaryBarycentricBlockAverageMap r ε L M U c =
      torusSpecialUnitaryBarycentricBlockAverageMap r ε L M U' c := by
  have hu : ∀ l ∈ blockAverageReadLinks L M c, toUnitaryField U l = toUnitaryField U' l :=
    fun l hl ↦ by simp only [toUnitaryField, h l hl]
  have hg : torusSpecialUnitaryBarycentricBlockGenerator r ε L M U c =
      torusSpecialUnitaryBarycentricBlockGenerator r ε L M U' c := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator,
      coe_torusSpecialUnitaryBarycentricBlockGenerator]
    exact barycentricBlockAverageGenerator_congr_of_mem fun q hq Γ hΓ Γ' hΓ' l hl ↦
      hu l (Or.inr ⟨⟨q, Γ, Γ'⟩, Finset.mem_sigma.2 ⟨hq, Finset.mem_product.2 ⟨hΓ, hΓ'⟩⟩, hl⟩)
  simp only [torusSpecialUnitaryBarycentricBlockAverageMap]
  rw [hg, pathHolonomy_congr fun l hl ↦ h l (Or.inl hl)]

end Read

/-! ### The symmetrised average of a flat field -/

section Flat

omit [Fintype n] [DecidableEq n] in
/-- **The averaged contour variable of a flat field is its transport along the axial contour**
(CMP 109 (0.11)), for all small tolerances, uniformly in the lattice, at the offsets of a finite
set: the transports of a flat field along the contours of an offset agree
(`pathHolonomy_eq_of_perm_of_flat`), and the barycenter of a constant family is its value
(`NormedSpace.eventually_unitaryExpBarycenter_const`). -/
theorem eventually_contourBarycenter_of_flat {A : Type*} [CStarAlgebra A] (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ s, ∀ (X : Type*) [AddCommGroup X]
      (e : ι → X) (U : LatticeLink X ι → unitary A), (∀ p, plaquetteHolonomy e U p = 1) →
        ∀ x : X, contourBarycenter r ε e U x q =
          pathHolonomy e U x (axialWord (Finset.univ : Finset ι).toList q) := by
  filter_upwards [eventually_eventually_all_finset s
    (p := fun q r ε ↦ ∀ u d : unitary A,
      NormedSpace.unitaryExpBarycenter r ε (fun _ : contourFamily q ↦ u) d = u)
    fun q _ ↦ NormedSpace.eventually_unitaryExpBarycenter_const] with r hr
  filter_upwards [hr] with ε hε q hq X _ e U hU x
  have hfam : (fun Γ : contourFamily q ↦ pathHolonomy e U x Γ) =
      fun _ ↦ pathHolonomy e U x (axialWord (Finset.univ : Finset ι).toList q) :=
    funext fun Γ ↦ by
      obtain ⟨o, ho, ho', hΓ⟩ := mem_contourFamily.1 Γ.2
      have hp : o.Perm (Finset.univ : Finset ι).toList :=
        (List.perm_ext_iff_of_nodup ho (Finset.nodup_toList _)).2 fun μ ↦ by simp [ho' μ]
      rw [← hΓ]
      exact pathHolonomy_eq_of_perm_of_flat hU (hp.flatMap_right _) x
  unfold contourBarycenter
  exact (congrArg (fun F : contourFamily q → unitary A ↦ NormedSpace.unitaryExpBarycenter r ε F
    (pathHolonomy e U x (axialWord (Finset.univ : Finset ι).toList q))) hfam).trans
      (hε q hq _ _)

omit [Fintype n] [DecidableEq n] in
/-- **The loops of (0.12) of a flat field are `1`**, for all small tolerances, uniformly in the
lattice: the loop through the site of offset `q` is the axial transport to it, the straight path
from it, and the inverses of the axial transport from the far centre and of the straight path from
the centre (`eventually_contourBarycenter_of_flat`), and the two halves are transports along
permuted words. -/
theorem eventually_barycentricBlockLoop_of_flat {A : Type*} [CStarAlgebra A] (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] (e : ι → X)
      (U : LatticeLink X ι → unitary A), (∀ p, plaquetteHolonomy e U p = 1) → ∀ (y : X) (μ : ι),
        ∀ q ∈ (blockOffsets L : Finset (ι → ℤ)), barycentricBlockLoop r ε e L U y μ q = 1 := by
  filter_upwards [eventually_contourBarycenter_of_flat (A := A) (ι := ι) (blockOffsets L)]
    with r hr
  filter_upwards [hr] with ε hcb X _ e U hU y μ q hq
  have hΓ₀ := axialWord_mem_contourFamily (ι := ι) q
  have h1 := pathHolonomy_append (e := e) U y (axialWord (Finset.univ : Finset ι).toList q)
    (List.replicate L (μ, true))
  have h2 := pathHolonomy_append (e := e) U y (List.replicate L (μ, true))
    (axialWord (Finset.univ : Finset ι).toList q)
  rw [pathEnd_of_mem_contourFamily hΓ₀] at h1
  rw [pathEnd_replicate] at h2
  have h3 := pathHolonomy_eq_of_perm_of_flat hU
    (List.perm_append_comm (l₁ := axialWord (Finset.univ : Finset ι).toList q)
      (l₂ := List.replicate L (μ, true))) y
  rw [barycentricBlockLoop, hcb q hq X e U hU y, hcb q hq X e U hU (y + L • e μ), ← h1, h3, h2]
  group

/-- **The symmetrised average (0.12) of a flat field is its straight transport**, for all small
tolerances, uniformly in the torus: its loops are `1` (`eventually_barycentricBlockLoop_of_flat`),
so its generator vanishes. -/
theorem eventually_torusSpecialUnitaryBarycentricBlockAverageMap_of_flat (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (M : ℕ)
      (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ),
      (∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) →
        torusSpecialUnitaryBarycentricBlockAverageMap r ε L M U = fun c ↦
          pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
            (List.replicate L (c.dir, true)) := by
  filter_upwards [eventually_barycentricBlockLoop_of_flat (A := Matrix n n ℂ) (ι := ι) L]
    with r hr
  filter_upwards [hr] with ε hloop M U hU
  have hW : ∀ p, plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p = 1 := fun p ↦ by
    have h1 : plaquetteHolonomy (Pi.single · 1) (toUnitaryField U) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p) := by
      simp only [toUnitaryField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [h1, hU p, map_one]
  funext c
  have hgen : torusSpecialUnitaryBarycentricBlockGenerator r ε L M U c = 0 := by
    refine Subtype.ext ?_
    rw [coe_torusSpecialUnitaryBarycentricBlockGenerator]
    refine (Finset.sum_eq_zero fun q hq ↦ ?_).trans (ZeroMemClass.coe_zero _).symm
    rw [hloop _ _ _ hW _ _ q hq]
    have hlog : cfc Complex.log (1 : Matrix n n ℂ) = 0 := by
      rw [← map_one (algebraMap ℂ (Matrix n n ℂ)), cfc_algebraMap, Complex.log_one, map_zero]
    simp only [OneMemClass.coe_one, hlog, smul_zero, neg_zero]
  have hexp : Matrix.specialUnitaryGroup.expTracelessPart (0 : selfAdjoint (Matrix n n ℂ)) = 1 :=
    Subtype.ext (by simp [Matrix.specialUnitaryGroup.coe_expTracelessPart])
  change Matrix.specialUnitaryGroup.expTracelessPart
      (torusSpecialUnitaryBarycentricBlockGenerator r ε L M U c) *
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site) (List.replicate L (c.dir, true)) =
      _
  rw [hgen, hexp, one_mul]

end Flat

/-! ### The face-constant extension at the extended block average -/

section FaceExtension

variable [NeZero L] [NeZero M]

/-- **A plaquette of the face-constant extension is flat unless it sits at the corner of its block**
in both of its directions (CMP 102b (11); the refinement of `plaquetteHolonomy_faceExtension`). -/
theorem plaquetteHolonomy_faceExtension_eq_one (hM : 2 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ)
    {p : LatticePlaquette (ι → ZMod (L * M)) ι}
    (hp : ¬ ((p.site p.dir1).val % L = L - 1 ∧ (p.site p.dir2).val % L = L - 1)) :
    plaquetteHolonomy (Pi.single · 1) (faceExtension L M V) p = 1 := by
  obtain ⟨s, μ, ν, hμν⟩ := p
  have hne : μ ≠ ν := hμν.ne
  have h1 : (s + Pi.single μ (1 : ZMod (L * M)) : ι → ZMod (L * M)) ν = s ν := by
    simp [Pi.single_eq_of_ne (Ne.symm hne)]
  have h2 : (s + Pi.single ν (1 : ZMod (L * M)) : ι → ZMod (L * M)) μ = s μ := by
    simp [Pi.single_eq_of_ne hne]
  simp only [plaquetteHolonomy, squareHolonomy, faceExtension_apply hM, h1, h2]
  rw [torusBlockIndex_add_single s μ, torusBlockIndex_add_single s ν]
  by_cases hμt : (s μ).val % L = L - 1 <;> by_cases hνt : (s ν).val % L = L - 1
  · exact absurd ⟨hμt, hνt⟩ hp
  all_goals simp [hμt, hνt]

/-- **The face-constant extension lies in the small-field set `S_c(ω)` of every coarse bond**, at
every threshold `ω > 0`, on tori of at least two blocks per direction: a plaquette whose corners
lie in the two blocks of `c` is not at the corner of its block in both of its directions (three of
its corners would lie in three distinct blocks), so its holonomy is `1`. -/
theorem faceExtension_mem_doubleBlockSmallSet (hM : 2 ≤ M)
    (V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ) {ω : ℝ} (hω : 0 < ω)
    (c : LatticeLink (ι → ZMod M) ι) :
    faceExtension L M V ∈ doubleBlockSmallSet n L M ω c := by
  refine fun p hp ↦ ?_
  have hflat : plaquetteHolonomy (Pi.single · 1) (faceExtension L M V) p = 1 := by
    refine plaquetteHolonomy_faceExtension_eq_one hM V fun ⟨hμt, hνt⟩ ↦ ?_
    have hc := corners_eq (e := (Pi.single · (1 : ZMod (L * M)))) p
    have m0 : p.site ∈ p.corners (Pi.single · 1) := by rw [hc]; simp
    have m1 : p.site + Pi.single p.dir1 1 ∈ p.corners (Pi.single · 1) := by rw [hc]; simp
    have m2 : p.site + Pi.single p.dir2 1 ∈ p.corners (Pi.single · 1) := by rw [hc]; simp
    have b1 := torusBlockIndex_add_single (L := L) (M := M) p.site p.dir1
    have b2 := torusBlockIndex_add_single (L := L) (M := M) p.site p.dir2
    rw [ite_eq_left hμt] at b1
    rw [ite_eq_left hνt] at b2
    have k0 := hp m0
    have k1 := hp m1
    have k2 := hp m2
    simp only [Set.mem_ofPred_eq] at k0 k1 k2
    rw [b1] at k1
    rw [b2] at k2
    have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
    set b := torusBlockIndex L M p.site
    have hb1 : b + Pi.single p.dir1 1 ≠ b := fun h ↦ pi_single_ne_zero hM _ (add_eq_left.1 h)
    have hb2 : b + Pi.single p.dir2 1 ≠ b := fun h ↦ pi_single_ne_zero hM _ (add_eq_left.1 h)
    have hb12 : b + Pi.single p.dir1 1 ≠ b + Pi.single p.dir2 1 := fun h ↦ by
      have h' := congrFun (add_left_cancel h) p.dir1
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h'
      exact zmod_one_ne_zero hM h'
    rcases k0 with k0 | k0 <;> rcases k1 with k1 | k1 <;> rcases k2 with k2 | k2 <;>
      first
        | exact hb1 (k1.trans k0.symm)
        | exact hb2 (k2.trans k0.symm)
        | exact hb12 (k1.trans k2.symm)
  rw [hflat]
  simpa using hω

end FaceExtension

/-! ### The extended block average near the flat fields and on the face-constant extension -/

section Extended

variable [NeZero L]

/-- **The extended block average sends the face-constant extension to the coarse field**, for all
small tolerances, uniformly in the torus (of at least two blocks per direction) and in the
threshold `ω > 0`: the extension lies in `S_c(ω)` (`faceExtension_mem_doubleBlockSmallSet`), where
`𝓜` is the symmetrised average (0.12); on the links that average reads the extension is the gauge
transform of `1` by a block-constant gauge
(`faceExtension_eq_gaugeTransform_of_mem_blockAverageReadLinks`,
`torusSpecialUnitaryBarycentricBlockAverageMap_apply_congr`), and (0.12) is gauge covariant and
fixes `1`. The extended-map form of CMP 102b (11) (`V̄₀ = V`). -/
theorem eventually_torusSpecialUnitaryExtendedBlockAverageMap_faceExtension :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω → ∀ (M : ℕ) [NeZero M], 2 ≤ M →
      ∀ V : LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ,
        torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M (faceExtension L M V) = V := by
  filter_upwards [eventually_torusSpecialUnitaryBarycentricBlockAverageMap_gaugeTransform_uniform
    (ι := ι) (n := n) (L := L),
    eventually_torusSpecialUnitaryBarycentricBlockAverageMap_one (ι := ι) (n := n) L] with r hr hr1
  filter_upwards [hr, hr1] with ε hg h1 ω hω M _ hM V
  funext c
  have hz : c.site + Pi.single c.dir 1 ≠ c.site := fun h ↦
    pi_single_ne_zero hM c.dir (add_eq_left.1 h)
  set v : (ι → ZMod M) → Matrix.specialUnitaryGroup n ℂ :=
    fun w ↦ if w = c.site + Pi.single c.dir 1 then (V c)⁻¹ else 1 with hv
  have hv0 : v c.site = 1 := by simp [hv, Ne.symm hz]
  have hv1 : v (c.site + Pi.single c.dir 1) = (V c)⁻¹ := by simp [hv]
  have hFG : ∀ l ∈ blockAverageReadLinks L M c, faceExtension L M V l =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (v ∘ torusBlockIndex L M) 1 l := fun l hl ↦
    faceExtension_eq_gaugeTransform_of_mem_blockAverageReadLinks hM V hl
  rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem
      (faceExtension_mem_doubleBlockSmallSet hM V hω c),
    torusSpecialUnitaryBarycentricBlockAverageMap_apply_congr hFG, hg M, h1 M, gaugeTransform_apply]
  simp only [Function.comp_apply, torusBlockIndex_torusBlockCenter, Pi.one_apply, mul_one]
  change v c.site * (v (c.site + Pi.single c.dir 1))⁻¹ = V c
  rw [hv0, hv1, inv_inv, one_mul]

/-- **The extended block average near the flat fields**, for all small tolerances, uniformly in
the torus and in the threshold `ω > 0` ([CA] I:L828–842): it is continuous on an open set `D`
containing the flat fields, and it sends flat fields to flat fields. In the proof `D` is the set of
the fields of every `S_c(ω)` whose plaquettes are within a small `δ > 0` of `1`; there the extended
map is the symmetrised average (0.12) (`D` lies in its domain,
`eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain_uniform`), continuous
there (`eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_uniform`), and it
sends a flat field to its straight transport
(`eventually_torusSpecialUnitaryBarycentricBlockAverageMap_of_flat`), a flat field. -/
theorem eventually_exists_isOpen_flat_continuousOn_torusSpecialUnitaryExtendedBlockAverageMap :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ω : ℝ, 0 < ω → ∀ (M : ℕ) [NeZero M],
      ∃ D : Set (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ), IsOpen D ∧
        (∀ U, (∀ p, plaquetteHolonomy (Pi.single · 1) U p = 1) → U ∈ D ∧
          ∀ p, plaquetteHolonomy (Pi.single · 1)
            (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M U) p = 1) ∧
        ContinuousOn (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M) D := by
  filter_upwards [eventually_continuousOn_torusSpecialUnitaryBarycentricBlockAverageMap_uniform
      (ι := ι) (n := n) (L := L),
    eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain_uniform (ι := ι)
      (A := Matrix n n ℂ) L,
    eventually_torusSpecialUnitaryBarycentricBlockAverageMap_of_flat (ι := ι) (n := n) L]
    with r hc hs hf
  filter_upwards [hc, hs, hf, self_mem_nhdsWithin] with ε hc hs hf hε ω hω M _
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_mul_lt hε (((Fintype.card ι * L : ℕ) : ℝ) ^ 2)
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_mul_lt (by norm_num : (0 : ℝ) < 1 / 2)
    ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2)
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have hsub := hs (min δ₁ δ₂) hδ.le
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)).trans_lt h₁)
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)).trans_lt h₂) M
  refine ⟨(⋂ c, doubleBlockSmallSet n L M ω c) ∩
    toUnitaryField ⁻¹' smallPlaquetteSet (Pi.single · 1) (min δ₁ δ₂), ?_, fun U hU ↦ ?_, ?_⟩
  · exact (isOpen_iInter_of_finite fun c ↦ isOpen_doubleBlockSmallSet ω c).inter
      ((isOpen_smallPlaquetteSet (X := ι → ZMod (L * M)) (A := Matrix n n ℂ)
        (Pi.single · 1) (min δ₁ δ₂)).preimage continuous_toUnitaryField)
  · have hmem : ∀ c, U ∈ doubleBlockSmallSet n L M ω c := fun c p _ ↦ by
      rw [hU p]
      simpa using hω
    have heq : torusSpecialUnitaryExtendedBlockAverageMap r ε ω L M U = fun c ↦
        pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
          (List.replicate L (c.dir, true)) := by
      funext c
      rw [torusSpecialUnitaryExtendedBlockAverageMap_of_mem (hmem c), hf M U hU]
    refine ⟨⟨Set.mem_iInter.2 hmem, fun p ↦ ?_⟩, fun p ↦ ?_⟩
    · rw [LargeField.coe_plaquetteHolonomy_toUnitary U p (Pi.single · 1), hU p]
      simpa using hδ
    · rw [heq]
      exact LargeField.plaquetteHolonomy_straightTransport_eq_one hU p
  · refine ((hc M).mono ?_).congr ?_
    · exact fun _ hU ↦ hsub hU.2
    intro U hU
    funext c
    exact torusSpecialUnitaryExtendedBlockAverageMap_of_mem (Set.mem_iInter.1 hU.1 c)

end Extended

end LatticeGauge

namespace LatticeGauge

namespace EventuallyChosen

/-- **A property of `L` and of the barycentre tolerances holding, for every `L > 0`, for all small
`rBary` and then all small `εBary`, holds far enough along the order** of choice ([CA] Notation
2.3 chooses the tolerances right after `L`). -/
theorem of_forall_pos_eventually_rBary_εBary {Q : ℕ → ℝ → ℝ → Prop}
    (hQ : ∀ L, 0 < L → ∀ᶠ rB in 𝓝[>] (0 : ℝ), ∀ᶠ εB in 𝓝[>] (0 : ℝ), Q L rB εB) :
    EventuallyChosen fun L 𝔭 _ ↦ Q L 𝔭.rBary 𝔭.εBary := by
  refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
  refine Eventually.of_forall fun _ ↦ ?_
  filter_upwards [eventually_gt_atTop 0] with L hL _
  filter_upwards [hQ L hL] with rB hrB
  filter_upwards [hrB] with εB hεB
  iterate 13 refine Eventually.of_forall fun _ ↦ ?_
  exact hεB

end EventuallyChosen

namespace LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {N : ℕ}

/-- **The extended block average along the tower has the two properties of the nesting**
(`exists_isMinimalConfiguration_levelAverage_of_flat`), for all small tolerances, every threshold
`ω > 0` and every torus of the tower over `N ≥ 2`: at every level `j` it is continuous on an open
set of fields containing the flat fields, which it sends to flat fields
(`eventually_exists_isOpen_flat_continuousOn_torusSpecialUnitaryExtendedBlockAverageMap`), and
every field of level `j` is the image of its face-constant extension
(`eventually_torusSpecialUnitaryExtendedBlockAverageMap_faceExtension`), whose Wilson action is at
most the number of its plaquettes times that of the field (`plaquetteHolonomy_faceExtension`). For
`L = 0` the statement is vacuous. -/
theorem eventually_extendedBlockAverage_flat_lift [Nonempty n] [NeZero N] (hN : 2 ≤ N) (L : ℕ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ [NeZero L], ∀ ω : ℝ, 0 < ω →
      (∀ j, ∃ D : Set (LevelField ι n L N (j + 1)), IsOpen D ∧
        (∀ U, levelWilsonAction U = 0 → U ∈ D ∧ levelWilsonAction
          (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) U) = 0) ∧
        ContinuousOn (torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j)) D) ∧
      ∀ j, ∃ C : ℝ, ∀ V : LevelField ι n L N j, ∃ W : LevelField ι n L N (j + 1),
        torusSpecialUnitaryExtendedBlockAverageMap r ε ω L (towerSize L N j) W = V ∧
          levelWilsonAction W ≤ C * levelWilsonAction V := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · refine Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ ?_
    intro h
    exact (NeZero.ne (0 : ℕ) rfl).elim
  have : NeZero L := ⟨hL.ne'⟩
  filter_upwards [
    eventually_exists_isOpen_flat_continuousOn_torusSpecialUnitaryExtendedBlockAverageMap
      (ι := ι) (n := n) (L := L),
    eventually_torusSpecialUnitaryExtendedBlockAverageMap_faceExtension (ι := ι) (n := n) (L := L)]
    with r hA hF
  filter_upwards [hA, hF] with ε hA hF _ ω hω
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · obtain ⟨D, hD, hflat, hcont⟩ := hA ω hω (towerSize L N j)
    refine ⟨D, hD, fun U hU ↦ ?_, hcont⟩
    have h := hflat U (plaquetteHolonomy_eq_one_of_levelWilsonAction_le_zero hU.le)
    exact ⟨h.1, levelWilsonAction_eq_zero_of_forall h.2⟩
  · refine ⟨Fintype.card (LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι), fun V ↦ ?_⟩
    have hM : 2 ≤ towerSize L N j := by
      rw [towerSize_eq]
      exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos hL j))
    refine ⟨faceExtension L (towerSize L N j) V, hF ω hω _ hM V, ?_⟩
    exact levelWilsonAction_le_card_mul_of_forall (m := j) (m' := j + 1)
      fun p ↦ (plaquetteHolonomy_faceExtension hM V p).imp id fun h ↦ ⟨_, h⟩

/-- **Minimal configurations near the flat field are nested, at [CA]'s extended map `𝓜`** — the
statement of the lgt leaf `exists_isMinimalConfiguration_levelAverage_extended`
(`Challenge/LatticeGauge/Owed.lean`; [CA] I:L1007–1010 @5d883a6: Bałaban's background
configuration `U_k(V_k)` is the minimal configuration of the block field `V_k` of the iterated
`𝓜` of I:L808–842; register HT-C on `k + 1` levels, J2) as printed: far enough along the order of
choice (the tolerances `rBary`, `εBary` small, the threshold `ω_M(L) = thresholdOfTolerance … εBary`
positive; `ε₀ > 0`), on every torus `(ℤ/2L^p)⁴` and at every level `k < p`, for every `δ > 0` there
is `δ' > 0` such that every block field of level `k + 1` with Wilson action below `δ'` has a minimal
configuration (CMP 109 (1.1)) of the iterated `𝓜` in the small-field set of spacing `L^{-(k+1)}`,
and each of its minimal configurations, read on the finest level, is a minimal configuration of
level `k` of its own `k`-fold `𝓜`-average, whose action is below `δ`. `δ'` depends on the torus and
on `k`: the fixed-torus statement of the leaf, NOT CMP 102b Theorem 1 (uniform constants,
uniqueness of the critical orbit; leaf `exists_minimalOrbit_and_unique_criticalOrbit`). For
`N ≥ 3` the carrier's branch (b) of `𝓜` is not [CA]'s (DEF-AVERAGE-BRANCH): the leaf is stated at
the carrier's map; its proof evaluates `𝓜` only on fields of small Wilson action, which lie in every
`S_c` (branch (a)). Proof: `forall_lt_exists_isMinimalConfiguration_levelAverage_of_flat` at `𝓜`
(`eventually_extendedBlockAverage_flat_lift`). -/
theorem eventuallyChosen_isMinimalConfiguration_levelAverage_extended (N : ℕ) (hN : 2 ≤ N) :
    EventuallyChosen fun L 𝔭 _ ↦ ∀ [NeZero L],
      let T : (j : ℕ) → LevelField (Fin 4) (Fin N) L 2 (j + 1) → LevelField (Fin 4) (Fin N) L 2 j :=
        fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
          torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
            (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L 2 j) U
      ∀ p k : ℕ, k < p → ∀ δ : ℝ, 0 < δ → ∃ δ' > 0,
      ∀ V : LevelField (Fin 4) (Fin N) L 2 (p - (k + 1)), levelWilsonAction V < δ' →
        (∃ U, IsMinimalConfiguration levelWilsonAction
          (fun U c ↦ levelAverage L 2 (p - (k + 1)) (p - (p - (k + 1))) U c T)
          ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀
            (levelSpacing L (p - (p - (k + 1))))).preimage toUnitaryLevelField) V U) ∧
        ∀ U, IsMinimalConfiguration levelWilsonAction
            (fun U c ↦ levelAverage L 2 (p - (k + 1)) (p - (p - (k + 1))) U c T)
            ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀
            (levelSpacing L (p - (p - (k + 1))))).preimage toUnitaryLevelField) V U →
          ∃ U' : LevelField (Fin 4) (Fin N) L 2 (p - k + (p - (p - k))),
            toFinest (Nat.sub_le p k) U' = toFinest (Nat.sub_le p (k + 1)) U ∧
            levelWilsonAction (fun c ↦ levelAverage L 2 (p - k) (p - (p - k)) U' c T) < δ ∧
            IsMinimalConfiguration levelWilsonAction
              (fun U c ↦ levelAverage L 2 (p - k) (p - (p - k)) U c T)
              ((smallFieldSet (Pi.single · 1) (Matrix.tracelessPartCLM (Fin N)) 𝔭.ε₀
                (levelSpacing L (p - (p - k)))).preimage toUnitaryLevelField)
              (fun c ↦ levelAverage L 2 (p - k) (p - (p - k)) U' c T) U' := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  refine (EventuallyChosen.basic.and (EventuallyChosen.of_forall_pos_eventually_rBary_εBary
    fun L _ ↦ eventually_extendedBlockAverage_flat_lift (ι := Fin 4) (n := Fin N) (N := 2)
      le_rfl L)).mono fun L 𝔭 _ h ↦ ?_
  intro _
  have hω : 0 < thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary := by
    unfold thresholdOfTolerance
    exact mul_pos (inv_pos.2 (contourToleranceFactor_pos L)) h.1.2.2.1
  obtain ⟨hA, hlift⟩ := h.2 _ hω
  exact forall_lt_exists_isMinimalConfiguration_levelAverage_of_flat (ι := Fin 4) (n := Fin N)
    (L := L) (N := 2)
    (fun j (U : LevelField (Fin 4) (Fin N) L 2 (j + 1)) ↦
      torusSpecialUnitaryExtendedBlockAverageMap 𝔭.rBary 𝔭.εBary
        (thresholdOfTolerance (Fin 4) (Fin N) L 𝔭.εBary) L (towerSize L 2 j) U)
    hA hlift h.1.2.2.2.2.2.1

end LargeField

end LatticeGauge
