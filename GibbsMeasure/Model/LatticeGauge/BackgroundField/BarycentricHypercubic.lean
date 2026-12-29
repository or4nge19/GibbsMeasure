/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricConstraint
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandauSymmetry

/-!
# The analytic block average (0.12) under the hypercubic group

T. Bałaban, CMP 109 (1987), (0.10)–(0.12) and lattice symmetry (p. 263): the constraint (0.12)
`barycentricCoarseLogC r` is covariant under the cubical bijections of the fine and coarse tori
mapping block centres to block centres and keeping the block offsets, in particular under the
hypercubic group about the centre of the block `0` (odd `L`, or a permutation of the axes). The
analogue for (0.12) of `eventually_coarseLogC_cubicalFieldCLM` (the double-contour average (0.4)).

* `contourBarycenterC_cubicalFieldCLM`: a cubical bijection `φ` (directions `σ`, signs `s`)
  carries the contours of offset `n` to those of offset `cubicalOffset σ s n`
  (`contourFamily_cubicalOffset`) and the transports along them to the transports of the
  transformed field (`pathHolonomy_cubicalFieldMap`): the averaged contour variables agree for
  every radius (`NormedSpace.expBarycenter_comp_equiv`).
* `barycentricBlockLoopC_cubicalFieldCLM_of_eq_one`,
  `barycentricBlockAverageC_cubicalFieldCLM_of_eq_one`: on a coarse link of positive direction
  the loops and the average agree, for every radius.
* `barycentricBlockLoopC_cubicalFieldCLM_of_eq_neg_one`: on a reversed link the image loop is
  `P⁻¹ loop⁻¹ P`, `P` the transport along the straight path of the coarse link; near the flat
  field the image average is the inverse of the average
  (`eventually_barycentricBlockAverageC_cubicalFieldCLM_of_eq_neg_one_uniform`, every small
  radius, every lattice).
* `eventually_barycentricCoarseLogC_cubicalFieldCLM_uniform`,
  `eventually_barycentricCoarseLogC_latticeIsometryCLM_uniform`: for every small radius, on every
  torus, near the flat field `-i log M(φf Z) = φc (-i log M(Z))`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

section Cubical

variable [AddCommGroup X] {e : ι → X} {φ : X ≃ X} {σ : Equiv.Perm ι} {s : ι → ℤˣ}
  [Fintype ι] [DecidableEq ι]

/-- **The averaged contour variable is covariant under a cubical bijection**, for every radius:
`𝐔(φ Z)(φ y, n′) = 𝐔(Z)(y, n)`, `n′ = cubicalOffset σ s n`. -/
theorem contourBarycenterC_cubicalFieldCLM (hφ : IsCubical e φ σ s) (r : ℝ)
    (Z : LatticeLink X ι → A) (y : X) (n : ι → ℤ) :
    contourBarycenterC e r (cubicalFieldCLM e φ σ s Z) (φ y) (cubicalOffset σ s n) =
      contourBarycenterC e r Z y n := by
  have hsurj (w : List (ι × Bool)) (hw : w ∈ contourFamily (cubicalOffset σ s n)) :
      ∃ Γ ∈ contourFamily n, cubicalWord σ s Γ = w := by
    rw [contourFamily_cubicalOffset] at hw
    simpa using hw
  let E : contourFamily n ≃ contourFamily (cubicalOffset σ s n) :=
    Equiv.ofBijective (fun Γ ↦ ⟨cubicalWord σ s Γ, cubicalWord_mem_contourFamily σ s Γ.2⟩)
      ⟨fun Γ Γ' h ↦ Subtype.ext (cubicalWord_injective σ s (congrArg Subtype.val h)),
        fun w ↦ by
          obtain ⟨Γ, hΓ, hw⟩ := hsurj w w.2
          exact ⟨⟨Γ, hΓ⟩, Subtype.ext hw⟩⟩
  rw [contourBarycenterC, contourBarycenterC, ← expBarycenter_comp_equiv E]
  congr 1
  funext Γ
  change ((pathHolonomy e (expField (cubicalFieldCLM e φ σ s Z)) (φ y) (cubicalWord σ s Γ) :
    Aˣ) : A) = ((pathHolonomy e (expField Z) y Γ : Aˣ) : A)
  rw [expField_cubicalFieldCLM, pathHolonomy_cubicalFieldMap hφ]

/-- **The loops of (0.12) of a coarse link of positive direction are covariant**, for every
radius: for `s μ = 1`, the loop of `φ Z` on the image link from `φ y` with offset `n′` is the
loop of `Z` on the link from `y` with offset `n`. -/
theorem barycentricBlockLoopC_cubicalFieldCLM_of_eq_one (hφ : IsCubical e φ σ s) {μ : ι}
    (hμ : s μ = 1) (r : ℝ) (L : ℕ) (Z : LatticeLink X ι → A) (y : X) (n : ι → ℤ) :
    barycentricBlockLoopC e r L (cubicalFieldCLM e φ σ s Z) (φ y) (σ μ) (cubicalOffset σ s n) =
      barycentricBlockLoopC e r L Z y μ n := by
  have hy : φ (y + L • e μ) = φ y + L • e (σ μ) := by
    rw [← pathEnd_replicate (e := e) y L μ, ← pathEnd_cubicalWord hφ,
      cubicalWord_replicate_of_eq_one hμ, pathEnd_replicate]
  rw [barycentricBlockLoopC, barycentricBlockLoopC, contourBarycenterC_cubicalFieldCLM hφ r Z y n,
    ← hy, contourBarycenterC_cubicalFieldCLM hφ r Z (y + L • e μ) n,
    ← Abelian.cubical_add_sum_zsmul hφ y n, ← cubicalWord_replicate_of_eq_one hμ L,
    expField_cubicalFieldCLM]
  simp only [pathHolonomy_cubicalFieldMap hφ]

/-- **The analytic block average (0.12) of a coarse link of positive direction is covariant**, for
every radius, when the signed permutation keeps the block offsets. -/
theorem barycentricBlockAverageC_cubicalFieldCLM_of_eq_one (hφ : IsCubical e φ σ s) {L : ℕ}
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) {μ : ι} (hμ : s μ = 1)
    (r : ℝ) (Z : LatticeLink X ι → A) (y : X) :
    barycentricBlockAverageC e r L (cubicalFieldCLM e φ σ s Z) (φ y) (σ μ) =
      barycentricBlockAverageC e r L Z y μ := by
  have hS : ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A (barycentricBlockLoopC e r L (cubicalFieldCLM e φ σ s Z) (φ y) (σ μ) n) =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A (barycentricBlockLoopC e r L Z y μ n) := by
    conv_lhs => rw [← map_cubicalOffset_blockOffsets hoff, Finset.sum_map]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Function.Embedding.coeFn_mk, barycentricBlockLoopC_cubicalFieldCLM_of_eq_one hφ hμ]
  rw [barycentricBlockAverageC, barycentricBlockAverageC, hS,
    ← cubicalWord_replicate_of_eq_one hμ L, expField_cubicalFieldCLM,
    pathHolonomy_cubicalFieldMap hφ]

/-- **The loops of (0.12) of a coarse link of reversed direction**: for `s μ = -1`, when the
averaged contour variables at the two block centres are units, the loop of `φ Z` on the image link
from `φ (y + L e μ)` with offset `n′` is `P⁻¹ loop⁻¹ P`, `loop` that of `Z` on the link from `y`
with offset `n` and `P` the transport along the straight path of the coarse link. -/
theorem barycentricBlockLoopC_cubicalFieldCLM_of_eq_neg_one (hφ : IsCubical e φ σ s) {μ : ι}
    (hμ : s μ = -1) (r : ℝ) (L : ℕ) (Z : LatticeLink X ι → A) (y : X) (n : ι → ℤ)
    (h₁ : IsUnit (contourBarycenterC e r Z y n))
    (h₂ : IsUnit (contourBarycenterC e r Z (y + L • e μ) n)) :
    barycentricBlockLoopC e r L (cubicalFieldCLM e φ σ s Z) (φ (y + L • e μ)) (σ μ)
        (cubicalOffset σ s n) =
      (((pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) *
        Ring.inverse (barycentricBlockLoopC e r L Z y μ n) *
          ((pathHolonomy e (expField Z) y (List.replicate L (μ, true)) : Aˣ) : A) := by
  obtain ⟨a, ha⟩ := h₁
  obtain ⟨b, hb⟩ := h₂
  have hy : φ (y + L • e μ) =
      pathEnd e (φ y) (FreeGroup.invRev (List.replicate L (σ μ, true))) := by
    rw [← cubicalWord_replicate_of_eq_neg_one hμ, pathEnd_cubicalWord hφ, pathEnd_replicate]
  have hR : pathEnd e (φ (y + L • e μ)) (List.replicate L (σ μ, true)) = φ y := by
    rw [hy, pathEnd_invRev_invRev]
  have hY : φ (y + L • e μ) + L • e (σ μ) = φ y := (pathEnd_replicate _ _ _).symm.trans hR
  have hx : φ (y + L • e μ) + ∑ ν, cubicalOffset σ s n ν • e ν =
      φ ((y + ∑ ν, n ν • e ν) + L • e μ) := by
    rw [← Abelian.cubical_add_sum_zsmul hφ, add_right_comm]
  rw [barycentricBlockLoopC, barycentricBlockLoopC, hY, hx,
    contourBarycenterC_cubicalFieldCLM hφ r Z (y + L • e μ) n,
    contourBarycenterC_cubicalFieldCLM hφ r Z y n, expField_cubicalFieldCLM,
    pathHolonomy_replicate_cubicalFieldMap_of_eq_neg_one hφ hμ L,
    pathHolonomy_replicate_cubicalFieldMap_of_eq_neg_one hφ hμ L, ← ha, ← hb]
  simp only [Ring.inverse_unit, ← Units.val_mul]
  exact congrArg Units.val (by group)

/-- **The analytic block average (0.12) of a coarse link of reversed direction is inverted** near
the flat field, for every small radius, uniformly in the lattice: for `s μ = -1` and a signed
permutation keeping the block offsets, the average of `φ Z` on the image link from
`φ (y + L e μ)` is `M(Z)⁻¹ = (exp Y(Z) P)⁻¹`, `Y(Z)` the averaged generator. -/
theorem eventually_barycentricBlockAverageC_cubicalFieldCLM_of_eq_neg_one_uniform (L : ℕ)
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) {μ : ι}
    (hμ : s μ = -1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (X : Type*) [AddCommGroup X] [Finite X] (e : ι → X) (φ : X ≃ X),
      IsCubical e φ σ s → ∀ y : X, ∀ᶠ Z in 𝓝 (0 : LatticeLink X ι → A),
      barycentricBlockAverageC e r L (cubicalFieldCLM e φ σ s Z) (φ (y + L • e μ)) (σ μ) =
        (((expUnit (∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
            localLog ℂ A (barycentricBlockLoopC e r L Z y μ n)) *
          pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_contourBarycenterC_star_uniform (A := A) (ι := ι) q,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_barycentricBlockLoopC_uniform (A := A) L μ q] with r hu hl X _ _ e φ hφ y
  cases nonempty_fintype X
  have hM (q : ι → ℤ) (hq : q ∈ blockOffsets L) : Tendsto
      (fun Z : LatticeLink X ι → A ↦ barycentricBlockLoopC e r L Z y μ q) (𝓝 0) (𝓝 1) := by
    simpa [(hl q hq X e y).1] using (hl q hq X e y).2.1.continuousAt.tendsto
  have hMinv (q : ι → ℤ) (hq : q ∈ blockOffsets L) : Tendsto
      (fun Z : LatticeLink X ι → A ↦ Ring.inverse (barycentricBlockLoopC e r L Z y μ q)) (𝓝 0)
        (𝓝 1) := by
    simpa [Function.comp_def] using
      (NormedRing.inverse_continuousAt (1 : Aˣ)).tendsto.comp (hM q hq)
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦ hu q hq X e y,
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦ hu q hq X e (y + L • e μ),
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      eventually_localLog_units_conj_of_tendsto (𝕂 := ℂ)
        (u := fun Z : LatticeLink X ι → A ↦
          (pathHolonomy e (expField Z) y (List.replicate L (μ, true)))⁻¹)
        (tendsto_pathHolonomy_expField_inv_zero e y _)
        (by simpa using tendsto_pathHolonomy_expField_zero e y (List.replicate L (μ, true)))
        (hMinv q hq),
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      (hM q hq).eventually (eventually_localLog_inv ℂ A),
    (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
      (hM q hq).eventually (Units.isOpen.mem_nhds isUnit_one)] with Z h₁ h₂ h₃ h₄ h₅
  set P := pathHolonomy e (expField Z) y (List.replicate L (μ, true))
  have hlog (q : ι → ℤ) (hq : q ∈ blockOffsets L) :
      localLog ℂ A (barycentricBlockLoopC e r L (cubicalFieldCLM e φ σ s Z) (φ (y + L • e μ))
        (σ μ) (cubicalOffset σ s q)) =
        (P⁻¹ : Aˣ) * -localLog ℂ A (barycentricBlockLoopC e r L Z y μ q) * (P : A) := by
    obtain ⟨v, hv⟩ := h₅ q hq
    have hinv : Ring.inverse (barycentricBlockLoopC e r L Z y μ q) = ((v⁻¹ : Aˣ) : A) := by
      rw [← hv, Ring.inverse_unit]
    have h₃' := h₃ q hq
    simp only [inv_inv] at h₃'
    rw [barycentricBlockLoopC_cubicalFieldCLM_of_eq_neg_one hφ hμ r L Z y q (h₁ q hq).2
      (h₂ q hq).2, h₃', hinv, h₄ q hq v hv]
  have hS : ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
      localLog ℂ A (barycentricBlockLoopC e r L (cubicalFieldCLM e φ σ s Z) (φ (y + L • e μ))
        (σ μ) n) =
      (P⁻¹ : Aˣ) * -(∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A (barycentricBlockLoopC e r L Z y μ n)) * (P : A) := by
    conv_lhs => rw [← map_cubicalOffset_blockOffsets hoff, Finset.sum_map]
    rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Function.Embedding.coeFn_mk, hlog q hq, ← smul_neg, mul_smul_comm, smul_mul_assoc]
  rw [barycentricBlockAverageC, hS, expField_cubicalFieldCLM,
    pathHolonomy_replicate_cubicalFieldMap_of_eq_neg_one hφ hμ L, exp_units_conj',
    mul_inv_rev, Units.val_mul, coe_expUnit_inv, mul_assoc, Units.mul_inv, mul_one]

end Cubical

/-! ### The constraint (0.12) on the torus -/

section TorusConstraint

variable [Fintype ι] [DecidableEq ι] {L : ℕ} [NeZero L] {σ : Equiv.Perm ι} {s : ι → ℤˣ}

/-- **Covariance of the constraint (0.12) under compatible cubical bijections, uniformly in the
volume**: for every small radius, on every torus `(ℤ/LN)^ι`, for cubical bijections `φf` of the
fine torus and `φc` of the coarse torus with the same directions and signs, mapping block centres
to block centres and keeping the block offsets, near the flat field
`-i log M(φf Z) = φc (-i log M(Z))`. On a reversed coarse link the image average is the inverse
(`eventually_barycentricBlockAverageC_cubicalFieldCLM_of_eq_neg_one_uniform`) and
`log M⁻¹ = -log M`. -/
theorem eventually_barycentricCoarseLogC_cubicalFieldCLM_uniform
    (hoff : ∀ n ∈ blockOffsets L, cubicalOffset σ s n ∈ blockOffsets L) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N] (φf : (ι → ZMod (L * N)) ≃ (ι → ZMod (L * N)))
      (φc : (ι → ZMod N) ≃ (ι → ZMod N)), IsCubical (Pi.single · 1) φf σ s →
      IsCubical (Pi.single · 1) φc σ s →
      (∀ z, φf (torusBlockCenter L N z) = torusBlockCenter L N (φc z)) →
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r (cubicalFieldCLM (Pi.single · 1) φf σ s Z) =
          cubicalFieldCLM (Pi.single · 1) φc σ s (barycentricCoarseLogC L N r Z) := by
  have h1 : (-1 : ℤˣ) ≠ 1 := by decide
  filter_upwards [Filter.eventually_all.2 fun μ : ι ↦ (Filter.eventually_all.2 fun hμ : s μ = -1 ↦
      eventually_barycentricBlockAverageC_cubicalFieldCLM_of_eq_neg_one_uniform (A := A) L hoff hμ),
    Filter.eventually_all.2 fun μ : ι ↦ eventually_barycentricBlockAverageC_uniform (A := A) L μ]
    with r hneg hav N _ φf φc hφf hφc hcen
  have key (c : LatticeLink (ι → ZMod N) ι) :
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r (cubicalFieldCLM (Pi.single · 1) φf σ s Z)
            (linkMap (Pi.single · 1) φc σ s c) =
          if s c.dir = 1 then barycentricCoarseLogC L N r Z c
            else -barycentricCoarseLogC L N r Z c := by
    rcases Int.units_eq_one_or (s c.dir) with hμ | hμ
    · refine Eventually.of_forall fun Z ↦ ?_
      have hl : linkMap (Pi.single · 1) φc σ s c = ⟨φc c.site, σ c.dir⟩ := by
        simp [linkMap_apply, edgeLink, hμ]
      rw [hl, ite_eq_left hμ, barycentricCoarseLogC, barycentricCoarseLogC]
      dsimp only
      rw [← hcen, barycentricBlockAverageC_cubicalFieldCLM_of_eq_one hφf hoff hμ]
    · have hl : linkMap (Pi.single · 1) φc σ s c =
          ⟨φc (c.site + Pi.single c.dir 1), σ c.dir⟩ := by
        have hφc' : ∀ z i, φc (z + Pi.single i 1) = φc z + (s i : ℤ) • Pi.single (σ i) 1 := hφc
        simp [linkMap_apply, edgeLink, hμ, h1, hφc', sub_eq_add_neg]
      have hc' : torusBlockCenter L N (φc (c.site + Pi.single c.dir 1)) =
          φf (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) := by
        rw [← torusBlockCenter_add_single, hcen]
      have hav' := hav c.dir (ι → ZMod (L * N)) (Pi.single · 1)
      have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
          barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N c.site) c.dir)
            (𝓝 0) (𝓝 1) := by
        simpa [(hav' _).1] using (hav' (torusBlockCenter L N c.site)).2.1.continuousAt.tendsto
      filter_upwards [hneg c.dir hμ (ι → ZMod (L * N)) (Pi.single · 1) φf hφf
        (torusBlockCenter L N c.site), hM.eventually (eventually_localLog_inv ℂ A)] with Z h₀ h₁
      rw [hl, ite_eq_right (by rw [hμ]; exact h1), barycentricCoarseLogC, barycentricCoarseLogC]
      dsimp only
      rw [hc', h₀, h₁ _ (by simp [barycentricBlockAverageC]), smul_neg, neg_neg]
  filter_upwards [Filter.eventually_all.2 key] with Z hZ
  funext c
  obtain ⟨c, rfl⟩ := (linkMap (Pi.single · 1) φc σ s).surjective c
  rw [hZ c, cubicalFieldCLM_linkMap]

/-- **Covariance of the constraint (0.12) under the hypercubic group, uniformly in the volume**
(lattice symmetry, CMP 109 p. 263; the (0.12) analogue of
`eventually_coarseLogC_latticeIsometryCLM`): for a signed permutation `ρ` with `L` odd or `ρ` a
permutation of the axes, for every small radius, on every torus, near the flat field the
constraint of the field moved by `ρ` about the centre of the block `0` is the constraint moved by
`ρ`. -/
theorem eventually_barycentricCoarseLogC_latticeIsometryCLM_uniform (ρ : SignedPerm ι)
    (hρ : Odd L ∨ ∀ i, ρ.left i = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → A),
        barycentricCoarseLogC L N r
            (latticeIsometryCLM (ZMod (L * N)) A (blockSignedPerm L ρ) Z) =
          latticeIsometryCLM (ZMod N) A (SemidirectProduct.inr ρ)
            (barycentricCoarseLogC L N r Z) := by
  filter_upwards [eventually_barycentricCoarseLogC_cubicalFieldCLM_uniform (A := A) (L := L)
    fun n hn ↦ cubicalOffset_mem_blockOffsets ρ hρ hn] with r h N _
  rw [latticeIsometryCLM_blockSignedPerm, latticeIsometryCLM_inr]
  exact h N _ _ (isCubical_toPerm_blockSignedPerm ρ) (isCubical_toPerm_inr ρ)
    (toPerm_blockSignedPerm_torusBlockCenter ρ)

end TorusConstraint

end LatticeGauge
