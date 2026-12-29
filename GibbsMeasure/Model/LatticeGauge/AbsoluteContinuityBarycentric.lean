/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity

/-!
# Absolute continuity of the renormalization transformation (0.12) on small fields

**Theorem** (`eventually_torusBarycentricBlockTransform_absolutelyContinuous`). With the block
average (0.12) of T. Bałaban, CMP 109 (1987), whose loops are `𝐔(c₋, x) U([x, x']) 𝐔(x', c₊) U(-c)`
with averaged contour variables `𝐔`: for blocks of side `L ≥ 2`, dimension at least `2`, and a
bi-invariant probability `μH` positive on open sets on the unitary group of a finite-dimensional
C⋆-algebra, for all small barycenter radii `r` and contour diameters `ε` and all small `δ`, the
transformation `T^𝐔ρ` of every density `ρ` vanishing off the fields with plaquette holonomies
within `δ` of `1` is absolutely continuous with respect to `μH^{coarse}`; then
`T^𝐔ρ = μH^{coarse}.withDensity (exp A_{k+1})`
(`eventually_torusBarycentricBlockTransform_eq_withDensity`).

The proof follows the one for (0.4) (`eventually_torusBlockTransform_absolutelyContinuous`), with
the same face links. The averaged contour variables depend only on the contours
(`contourBarycenter_eq_of_eq`), which traverse no face link, and the straight path of a loop
factors through its face link (`pathHolonomy_replicate_eq_mul_mul`), so a loop of the column is
the part before the face link (`baryPrefix`), the field on it, and the part after it
(`barySuffix`) (`baryLoop_eq_mul_mul`), and the coarse link is an exponential average of the face
link (`barycentricBlockAverage_eq_expAverage`,
`torusBarycentricBlockAverageMap_eq_expAverage_of_eq`). On small fields the averaged contour
variables are close to the contours: a family of unitaries of small diameter is within any `η` of
its barycenter for all small `r` and `ε` (`eventually_norm_sub_unitaryExpBarycenter_lt`,
`eventually_norm_pathHolonomy_sub_contourBarycenter_lt`). Hence the parts before and after the
face link of two loops of the column are within `2 η` (`norm_baryPrefix_sub_baryPrefix_lt`,
`norm_barySuffix_sub_barySuffix_lt`), every loop is within `2 η + ((d + 1) L)² δ` of `1`
(`norm_baryLoop_sub_one_le`), and the generator off the column is small
(`norm_baryOffColumnGenerator_le`). The one-link step and Fubini conclude.

As for (0.4), this is the case `τ = id` of the theorem for **fields with values in a subgroup**
`τ : G →* unitary A` (`eventually_barycentricBlockTransform_absolutelyContinuous_of_isEmbedding`,
`exists_subgroupExpAverage_box_of_mem_smallPlaquetteSet_bary`), whose averaged contour variables
are in `τ G`: the parts of the loops before and after the face link then lift to `G`, the loops
are in `τ G` near `1`, and the generator off the column is in the image of the Lie algebra. For
`G = SU(n)` see `AbsoluteContinuitySpecialUnitary.lean`.
-/

@[expose] public section

open MeasureTheory Function Complex Set Filter Topology NormedSpace
open scoped ENNReal

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

/-! ### The barycenter of a family of small diameter -/

omit [Fintype ι] [LinearOrder ι] in
/-- **A family of unitaries of small diameter is close to its barycenter**: for every `η > 0`,
for all small `r` and `ε`, every member of a family of unitaries within `ε` of each other is within
`η` of the unitary barycenter. -/
theorem eventually_norm_sub_unitaryExpBarycenter_lt {κ : Type*} [Fintype κ] [Nonempty κ] {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (U : κ → unitary A) (d : unitary A),
      (∀ j k, ‖(U j : A) - U k‖ < ε) →
        ∀ j, ‖(U j : A) - unitaryExpBarycenter r ε U d‖ < η := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hexp : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ Z : A, ‖Z‖ < r → ‖NormedSpace.exp Z - 1‖ < η := by
    have h : Tendsto (fun Z : A ↦ NormedSpace.exp Z) (𝓝 0) (𝓝 1) := by
      simpa using (NormedSpace.exp_continuous (𝔸 := A)).tendsto 0
    obtain ⟨r₀, hr₀, hr⟩ := Metric.eventually_nhds_iff.1
      (h.eventually (Metric.ball_mem_nhds (1 : A) hη))
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr' Z hZ
    simpa [dist_eq_norm] using hr (y := Z) (by simpa using hZ.trans hr'.2)
  filter_upwards [eventually_unitaryExpBarycenter (A := A) (ι := κ), hexp] with r hr hexp
  filter_upwards [hr] with ε hε U d hU j
  obtain ⟨X, hX, hUX, -⟩ := (hε U d hU).1
  have hj : ((U j : unitary A) : A) = NormedSpace.exp (X j) * unitaryExpBarycenter r ε U d :=
    hUX j
  rw [hj, show NormedSpace.exp (X j) * ((unitaryExpBarycenter r ε U d : unitary A) : A) -
      unitaryExpBarycenter r ε U d =
        (NormedSpace.exp (X j) - 1) * ((unitaryExpBarycenter r ε U d : unitary A) : A) by
      rw [sub_mul, one_mul], CStarRing.norm_mul_coe_unitary]
  exact hexp _ (hX j)

/-- **The averaged contour variables are close to the transports along the contours, uniformly in
the lattice**: for every `η > 0`, for all small `r` and `ε` (those of the barycenter on the contour
families, the same on every lattice `X`), on fields whose contours carry transports within `ε` of
each other. -/
theorem eventually_norm_pathHolonomy_sub_contourBarycenter_lt_uniform {η : ℝ} (hη : 0 < η)
    (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (X : Type*) [AddCommGroup X]
      (e : ι → X) (U : LatticeLink X ι → unitary A) (y : X), U ∈ smallContourSet ε e y n →
        ∀ Γ ∈ contourFamily n,
          ‖((pathHolonomy e U y Γ : unitary A) : A) - contourBarycenter r ε e U y n‖ < η := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_norm_sub_unitaryExpBarycenter_lt (A := A) (κ := contourFamily n) hη]
    with r hr
  filter_upwards [hr] with ε h X _ e U y hU Γ hΓ
  exact h (fun Γ : contourFamily n ↦ pathHolonomy e U y Γ) _
    (fun j k ↦ hU j j.2 k k.2) ⟨Γ, hΓ⟩

/-- **The averaged contour variables are close to the transports along the contours** on fields
whose contours carry transports within `ε` of each other: for every `η > 0`, for all small `r`
and `ε`. -/
theorem eventually_norm_pathHolonomy_sub_contourBarycenter_lt {X : Type*} [AddCommGroup X]
    (e : ι → X) {η : ℝ} (hη : 0 < η) (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (U : LatticeLink X ι → unitary A)
      (y : X), U ∈ smallContourSet ε e y n → ∀ Γ ∈ contourFamily n,
        ‖((pathHolonomy e U y Γ : unitary A) : A) - contourBarycenter r ε e U y n‖ < η :=
  (eventually_norm_pathHolonomy_sub_contourBarycenter_lt_uniform (A := A) hη s).mono fun _ h ↦
    h.mono fun _ h n hn ↦ h n hn X e

/-! ### The generator of (0.12) as a sum over the sites of the block -/

/-- **The block average (0.12)** `exp (i ∑ₙ L^{-d} arg (𝐔-loop n)) U(c)`. -/
theorem barycentricBlockAverage_eq_expUnitary_sum {X : Type*} [AddCommGroup X] (r ε : ℝ)
    (e : ι → X) (L : ℕ) (U : LatticeLink X ι → unitary A) (y : X) (μ : ι) :
    barycentricBlockAverage r ε e L U y μ = selfAdjoint.expUnitary (∑ n ∈ blockOffsets L,
      ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        Unitary.argSelfAdjoint (barycentricBlockLoop r ε e L U y μ n)) *
          pathHolonomy e U y (List.replicate L (μ, true)) := by
  rw [barycentricBlockAverage]
  congr 2
  apply Subtype.ext
  change barycentricBlockAverageGenerator r ε e L U y μ = _
  rw [barycentricBlockAverageGenerator]
  simp [neg_I_smul_cfc_log_coe_unitary]

/-! ### The column of a face link in (0.12) -/

omit [Fintype ι] [LinearOrder ι] in
/-- **A straight path factors through its link `j`**: `k` steps along `μ` from `x`, for `j < k`,
are `j` steps, the link `⟨x + j e μ, μ⟩`, and the remaining `k - 1 - j` steps. -/
theorem pathHolonomy_replicate_eq_mul_mul {X G : Type*} [AddCommGroup X] [Group G] (e : ι → X)
    (U : LatticeLink X ι → G) (x : X) (μ : ι) {j k : ℕ} (hj : j < k) :
    pathHolonomy e U x (List.replicate k (μ, true)) =
      pathHolonomy e U x (List.replicate j (μ, true)) * U ⟨x + j • e μ, μ⟩ *
        pathHolonomy e U (x + j • e μ + e μ) (List.replicate (k - 1 - j) (μ, true)) := by
  have hk : List.replicate k (μ, true) = List.replicate j (μ, true) ++
      (μ, true) :: List.replicate (k - 1 - j) (μ, true) := by
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  rw [hk, pathHolonomy_append, pathHolonomy_cons, pathEnd_replicate, mul_assoc]
  rfl

variable {r ε : ℝ} {L N : ℕ} {ν : ι → ι}

/-- The offsets of a block on the column of the face link along `μ`. -/
noncomputable def columnOffsets (L : ℕ) (ν : ι → ι) (μ : ι) : Finset (ι → ℤ) :=
  (blockOffsets L).filter fun n ↦ ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ

/-- The offsets of a block off the column of the face link along `μ`. -/
noncomputable def offColumnOffsets (L : ℕ) (ν : ι → ι) (μ : ι) : Finset (ι → ℤ) :=
  (blockOffsets L).filter fun n ↦ ¬ ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ

variable (r ε L N) in
/-- The loop (0.12) through the offset `n` of the coarse link from the block `z` along `μ`. -/
noncomputable def baryLoop (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (n : ι → ℤ) : unitary A :=
  barycentricBlockLoop r ε (Pi.single · 1) L U (torusBlockCenter L N z) μ n

variable (r ε L N) in
/-- The part of the loop (0.12) through `n` before the face link: the averaged contour variable
and the straight path to the face. -/
noncomputable def baryPrefix (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (n : ι → ℤ) : unitary A :=
  contourBarycenter r ε (Pi.single · 1) U (torusBlockCenter L N z) n *
    pathHolonomy (Pi.single · 1) U (blockSite L N z n)
      (List.replicate (facePosition L n μ) (μ, true))

variable (r ε L N) in
/-- The part of the loop (0.12) through `n` after the face link: the rest of the straight path,
the averaged contour variable of the next block reversed and the coarse link reversed. -/
noncomputable def barySuffix (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (n : ι → ℤ) : unitary A :=
  pathHolonomy (Pi.single · 1) U
      (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
      (List.replicate (L - 1 - facePosition L n μ) (μ, true)) *
    (contourBarycenter r ε (Pi.single · 1) U (torusBlockCenter L N (z + Pi.single μ 1)) n)⁻¹ *
      (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (List.replicate L (μ, true)))⁻¹

variable (r ε L N) in
/-- The part of the generator of (0.12) off the column of the face link. -/
noncomputable def baryOffColumnGenerator (ν : ι → ι) (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) : selfAdjoint A :=
  ∑ n ∈ offColumnOffsets L ν μ, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    Unitary.argSelfAdjoint (baryLoop r ε L N z μ U n)

theorem barycentricBlockLoop_torus (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (n : ι → ℤ) [NeZero L] [NeZero N] :
    baryLoop r ε L N z μ U n =
      contourBarycenter r ε (Pi.single · 1) U (torusBlockCenter L N z) n *
        pathHolonomy (Pi.single · 1) U (blockSite L N z n) (List.replicate L (μ, true)) *
          (contourBarycenter r ε (Pi.single · 1) U (torusBlockCenter L N (z + Pi.single μ 1))
            n)⁻¹ *
            (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
              (List.replicate L (μ, true)))⁻¹ := by
  rw [baryLoop, barycentricBlockLoop, torusBlockCenter_add_single, ← blockSite_zero,
    blockSite_add_sum, zero_add, blockSite_zero]

/-- **A loop of (0.12) through the column factors through the face link.** -/
theorem baryLoop_eq_mul_mul [NeZero L] [NeZero N] {μ : ι} (hνμ : ν μ ≠ μ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N) {n : ι → ℤ}
    (hn : n ∈ columnOffsets L ν μ) :
    baryLoop r ε L N z μ U n = baryPrefix r ε L N z μ U n * U (faceLink L N ν ⟨z, μ⟩) *
      barySuffix r ε L N z μ U n := by
  obtain ⟨hn, hcol⟩ := Finset.mem_filter.1 hn
  obtain ⟨hj, -⟩ := facePosition_lt (mem_blockOffsets.1 hn μ)
  rw [barycentricBlockLoop_torus, pathHolonomy_replicate_eq_mul_mul _ U _ μ hj,
    blockSite_add_nsmul, mk_blockSite_facePosition_eq_faceLink z hνμ hn hcol, baryPrefix,
    barySuffix, ← blockSite_add_nsmul,
    ← mk_blockSite_facePosition_eq_faceLink (N := N) z hνμ hn hcol]
  simp only [blockSite_add_nsmul, mul_assoc]

/-- **The block average (0.12) through the face link**: the exponential average over the offsets
of the column, with weights `L^{-d}`, of the parts of the loops before and after the face link,
the generator off the column and the coarse link. -/
theorem barycentricBlockAverage_eq_expAverage [NeZero L] [NeZero N] {μ : ι} (hνμ : ν μ ≠ μ)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) (z : ι → ZMod N) :
    barycentricBlockAverage r ε (Pi.single · 1) L U (torusBlockCenter L N z) μ =
      Unitary.expAverage A (fun _ : columnOffsets L ν μ ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹)
        (fun k ↦ baryPrefix r ε L N z μ U k.1) (fun k ↦ barySuffix r ε L N z μ U k.1)
        (baryOffColumnGenerator r ε L N ν z μ U)
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (List.replicate L (μ, true)))
        (U (faceLink L N ν ⟨z, μ⟩)) := by
  rw [barycentricBlockAverage_eq_expUnitary_sum, Unitary.expAverage]
  congr 2
  rw [← Finset.sum_filter_add_sum_filter_not (blockOffsets L)
    (fun n ↦ ∀ κ, κ ≠ μ → n κ = faceOffset L (ν μ) μ κ)]
  congr 1
  rw [Finset.sum_coe_sort (columnOffsets L ν μ) fun n ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    Unitary.argSelfAdjoint (baryPrefix r ε L N z μ U n * U (faceLink L N ν ⟨z, μ⟩) *
      barySuffix r ε L N z μ U n)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [← baryLoop_eq_mul_mul hνμ U z hn]
  rfl

omit [LinearOrder ι] in
/-- **Locality of the averaged contour variables**: `𝐔(y, x)` depends only on the transports along
the contours from `y` to `x`. -/
theorem contourBarycenter_eq_of_eq [DecidableEq ι] {X : Type*} [AddGroup X] (e : ι → X)
    {U V : LatticeLink X ι → unitary A} (y : X) (n : ι → ℤ)
    (h : ∀ Γ ∈ contourFamily n, pathHolonomy e U y Γ = pathHolonomy e V y Γ) :
    contourBarycenter r ε e U y n = contourBarycenter r ε e V y n := by
  rw [contourBarycenter, contourBarycenter, h _ (axialWord_mem_contourFamily n)]
  congr 1
  exact funext fun Γ ↦ h Γ Γ.2

section Local

variable [NeZero L] [NeZero N] (hL : 2 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
  {U V : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
  (hUV : ∀ l, l ∉ Set.range (faceLink L N ν) → U l = V l)
include hL hν hUV

theorem contourBarycenter_torus_eq_of_eq (z : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
    contourBarycenter r ε (Pi.single · 1) U (torusBlockCenter L N z) n =
      contourBarycenter r ε (Pi.single · 1) V (torusBlockCenter L N z) n :=
  contourBarycenter_eq_of_eq _ _ n fun _ hΓ ↦ pathHolonomy_eq_of_forall_faceLink_notMem
    (fun c ↦ faceLink_notMem_pathLinks_of_mem_contourFamily hL hν c z hn hΓ) hUV

theorem baryPrefix_eq_of_eq (z : ι → ZMod N) (μ : ι) {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
    baryPrefix r ε L N z μ U n = baryPrefix r ε L N z μ V n := by
  rw [baryPrefix, baryPrefix, contourBarycenter_torus_eq_of_eq hL hν hUV z hn,
    pathHolonomy_eq_of_forall_faceLink_notMem
      (fun c ↦ faceLink_notMem_pathLinks_replicate_facePosition hL hν c z μ hn) hUV]

theorem barySuffix_eq_of_eq (z : ι → ZMod N) (μ : ι) {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
    barySuffix r ε L N z μ U n = barySuffix r ε L N z μ V n := by
  rw [barySuffix, barySuffix, contourBarycenter_torus_eq_of_eq hL hν hUV _ hn,
    pathHolonomy_eq_of_forall_faceLink_notMem
      (fun c ↦ faceLink_notMem_pathLinks_replicate_after hL hν c z μ hn) hUV,
    pathHolonomy_replicate_eq_of_eq hL hν hUV z μ]

theorem baryOffColumnGenerator_eq_of_eq (z : ι → ZMod N) (μ : ι) :
    baryOffColumnGenerator r ε L N ν z μ U = baryOffColumnGenerator r ε L N ν z μ V := by
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  obtain ⟨hn, hcol⟩ := Finset.mem_filter.1 hn
  congr 2
  rw [barycentricBlockLoop_torus, barycentricBlockLoop_torus,
    contourBarycenter_torus_eq_of_eq hL hν hUV z hn,
    contourBarycenter_torus_eq_of_eq hL hν hUV _ hn,
    pathHolonomy_replicate_eq_of_eq hL hν hUV z μ]
  congr 3
  refine pathHolonomy_eq_of_forall_faceLink_notMem (fun c hc ↦ hcol ?_) hUV
  rw [mem_pathLinks_replicate_true] at hc
  obtain ⟨i, hi, hi'⟩ := hc
  obtain ⟨rfl, -, h⟩ := eq_of_mk_eq_faceLink hL hν c z _ hn hi hi'.symm
  intro κ hκ
  have := congrFun h κ
  simpa [Pi.single_apply, hκ] using this

/-- **The block-averaging map (0.12) of a field equal to `U` off the face links**: on the
coarse link `c`, the exponential average of the field on the face link of `c` with the parameters
of `U`. -/
theorem torusBarycentricBlockAverageMap_eq_expAverage_of_eq (c : LatticeLink (ι → ZMod N) ι) :
    torusBarycentricBlockAverageMap r ε L N V c = Unitary.expAverage A
      (fun _ : columnOffsets L ν c.dir ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹)
      (fun k ↦ baryPrefix r ε L N c.site c.dir U k.1)
      (fun k ↦ barySuffix r ε L N c.site c.dir U k.1)
      (baryOffColumnGenerator r ε L N ν c.site c.dir U) (pathHolonomy (Pi.single · 1) U
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))) (V (faceLink L N ν c)) := by
  change barycentricBlockAverage r ε (Pi.single · 1) L V (torusBlockCenter L N c.site) c.dir = _
  have hpre : (fun k : columnOffsets L ν c.dir ↦ baryPrefix r ε L N c.site c.dir V k.1) =
      fun k ↦ baryPrefix r ε L N c.site c.dir U k.1 := funext fun k ↦
    (baryPrefix_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 k.2).1).symm
  have hsuf : (fun k : columnOffsets L ν c.dir ↦ barySuffix r ε L N c.site c.dir V k.1) =
      fun k ↦ barySuffix r ε L N c.site c.dir U k.1 := funext fun k ↦
    (barySuffix_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 k.2).1).symm
  rw [barycentricBlockAverage_eq_expAverage (hν c.dir) V c.site, hpre, hsuf,
    baryOffColumnGenerator_eq_of_eq hL hν hUV c.site c.dir,
    pathHolonomy_replicate_eq_of_eq hL hν hUV c.site c.dir]

/-- **A loop (0.12) of the column of a field equal to `U` off the face links** factors through its
face link with the transports of `U` before and after it. -/
theorem baryLoop_eq_of_eq (c : LatticeLink (ι → ZMod N) ι) {n : ι → ℤ}
    (hn : n ∈ columnOffsets L ν c.dir) :
    baryLoop r ε L N c.site c.dir V n = baryPrefix r ε L N c.site c.dir U n *
      V (faceLink L N ν c) * barySuffix r ε L N c.site c.dir U n := by
  rw [baryLoop_eq_mul_mul (hν c.dir) V c.site hn,
    baryPrefix_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 hn).1,
    barySuffix_eq_of_eq hL hν hUV c.site c.dir (Finset.mem_filter.1 hn).1]

end Local

/-! ### Small fields in (0.12) -/

omit [Fintype ι] [LinearOrder ι] in
/-- `‖a s b p - a' s b' p‖ ≤ ‖a - a'‖ + ‖b - b'‖` for unitaries. -/
theorem norm_mul_mul_mul_sub_le (a a' s b b' p : unitary A) :
    ‖((a * s * b * p : unitary A) : A) - ((a' * s * b' * p : unitary A) : A)‖ ≤
      ‖(a : A) - a'‖ + ‖(b : A) - b'‖ := by
  have h : ((a * s * b * p : unitary A) : A) - ((a' * s * b' * p : unitary A) : A) =
      ((a : A) - a') * ((s * b * p : unitary A) : A) +
        ((a' * s : unitary A) : A) * ((b : A) - b') * (p : A) := by
    simp only [Submonoid.coe_mul]
    noncomm_ring
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  rw [CStarRing.norm_mul_coe_unitary, mul_assoc, CStarRing.norm_coe_unitary_mul,
    CStarRing.norm_mul_coe_unitary]

section SmallBary

variable [NeZero L] [NeZero N] {δ η : ℝ} (hδ : 0 ≤ δ)
  {U : LatticeLink (ι → ZMod (L * N)) ι → unitary A}
  (hU : U ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ)
  (hδε : ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε)
  (hbary : ∀ n ∈ blockOffsets L, ∀ y : ι → ZMod (L * N),
    U ∈ smallContourSet ε (Pi.single · 1) y n → ∀ Γ ∈ contourFamily n,
      ‖((pathHolonomy (Pi.single · 1) U y Γ : unitary A) : A) -
        contourBarycenter r ε (Pi.single · 1) U y n‖ < η)
include hδ hU hδε hbary

omit [NeZero L] [NeZero N] hbary in
theorem mem_smallContourSet_of_mem_smallPlaquetteSet (y : ι → ZMod (L * N)) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) : U ∈ smallContourSet ε (Pi.single · 1) y n := fun _ hΓ _ hΓ' ↦
  (norm_pathHolonomy_sub_le_of_mem_contourFamily (fun p ↦ (hU p).le) hδ hn hΓ hΓ' y).trans_lt hδε

omit [NeZero L] [NeZero N] in
/-- **Before the face link, the loops (0.12) of a column carry nearly the same transport.** -/
theorem norm_baryPrefix_sub_lt (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ) {n : ι → ℤ}
    (hn : n ∈ columnOffsets L ν μ) :
    ‖(baryPrefix r ε L N z μ U n : A) - pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
      ((ν μ, false) :: List.replicate (topOffset L).toNat (μ, true))‖ < η := by
  obtain ⟨hn, hcol⟩ := Finset.mem_filter.1 hn
  set Γ₀ := axialWord (faceOrder (ν μ) μ) n
  have hΓ₀ : Γ₀ ∈ contourFamily n := axialWord_faceOrder_mem_contourFamily hνμ n
  rw [← pathHolonomy_loopPrefix_faceOrder U z hνμ hn hcol, loopPrefix, pathHolonomy_append,
    pathEnd_of_mem_contourFamily hΓ₀, ← blockSite_zero, blockSite_add_sum, zero_add, blockSite_zero,
    baryPrefix]
  have h := CStarRing.norm_coe_unitary_mul_mul_sub 1
    (pathHolonomy (Pi.single · 1) U (blockSite L N z n)
      (List.replicate (facePosition L n μ) (μ, true)))
    (contourBarycenter r ε (Pi.single · 1) U (torusBlockCenter L N z) n)
    (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ₀)
  simp only [one_mul] at h
  rw [h, norm_sub_rev]
  exact hbary n hn _ (mem_smallContourSet_of_mem_smallPlaquetteSet hδ hU hδε _ hn) Γ₀ hΓ₀

/-- **After the face link, the loops (0.12) of a column carry nearly the same transport.** -/
theorem norm_barySuffix_sub_lt (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ) {n : ι → ℤ}
    (hn : n ∈ columnOffsets L ν μ) :
    ‖(barySuffix r ε L N z μ U n : A) - pathHolonomy (Pi.single · 1) U
        (blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) + Pi.single μ 1)
        (List.replicate (L / 2) (μ, true) ++
          (ν μ, true) :: FreeGroup.invRev (List.replicate L (μ, true)))‖ < η := by
  obtain ⟨hn, hcol⟩ := Finset.mem_filter.1 hn
  set Γ₀ := axialWord (faceOrder (ν μ) μ) n
  have hΓ₀ : Γ₀ ∈ contourFamily n := axialWord_faceOrder_mem_contourFamily hνμ n
  rw [← pathHolonomy_loopSuffix_faceOrder U z hνμ hn hcol, pathHolonomy_loopSuffix_eq U z μ hn hΓ₀,
    barySuffix, CStarRing.norm_coe_unitary_mul_mul_sub, CStarRing.norm_coe_unitary_inv_sub_inv,
    norm_sub_rev]
  exact hbary n hn _ (mem_smallContourSet_of_mem_smallPlaquetteSet hδ hU hδε _ hn) Γ₀ hΓ₀

/-- **On small fields every loop of (0.12) is close to `1`.** -/
theorem norm_baryLoop_sub_one_le (z : ι → ZMod N) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) :
    ‖(baryLoop r ε L N z μ U n : A) - 1‖ ≤
      2 * η + (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := by
  set Γ₀ := axialWord (Finset.univ : Finset ι).toList n
  have hΓ₀ : Γ₀ ∈ contourFamily n := axialWord_mem_contourFamily n
  have hsc := mem_smallContourSet_of_mem_smallPlaquetteSet hδ hU hδε
  -- the loop of (0.4) through the same contour
  have hW : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) (blockLoopWord L μ Γ₀ Γ₀) =
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ₀ *
        pathHolonomy (Pi.single · 1) U (blockSite L N z n) (List.replicate L (μ, true)) *
          (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (z + Pi.single μ 1)) Γ₀)⁻¹ *
            (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
              (List.replicate L (μ, true)))⁻¹ := by
    have h₁ : pathEnd (Pi.single · 1) (torusBlockCenter L N z) Γ₀ = blockSite L N z n := by
      rw [pathEnd_of_mem_contourFamily hΓ₀, ← blockSite_zero, blockSite_add_sum, zero_add]
    have h₂ : pathEnd (Pi.single · 1) (torusBlockCenter L N z)
        (Γ₀ ++ List.replicate L (μ, true)) =
          pathEnd (Pi.single · 1) (torusBlockCenter L N (z + Pi.single μ 1)) Γ₀ := by
      rw [pathEnd_append, h₁, pathEnd_replicate, pathEnd_of_mem_contourFamily hΓ₀,
        torusBlockCenter_add_single, ← blockSite_zero (L := L) (N := N) z, add_right_comm,
        blockSite_add_sum, zero_add]
    have h₃ : torusBlockCenter L N (z + Pi.single μ 1) =
        pathEnd (Pi.single · 1) (torusBlockCenter L N z) (List.replicate L (μ, true)) := by
      rw [pathEnd_replicate, torusBlockCenter_add_single]
    rw [blockLoopWord, pathHolonomy_append, pathHolonomy_append, pathHolonomy_append, h₁, h₂,
      pathHolonomy_invRev, pathEnd_append, h₂, pathEnd_invRev, h₃, pathHolonomy_invRev]
  have hloop := norm_loopTransport_sub_one_le hδ hU z μ (t := ⟨n, Γ₀, Γ₀⟩)
    (mem_loopIndex.2 ⟨hn, hΓ₀, hΓ₀⟩)
  rw [loopTransport] at hloop
  simp only at hloop
  rw [hW] at hloop
  have h1 : ‖(baryLoop r ε L N z μ U n : A) -
      ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z) Γ₀ *
        pathHolonomy (Pi.single · 1) U (blockSite L N z n) (List.replicate L (μ, true)) *
          (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N (z + Pi.single μ 1)) Γ₀)⁻¹ *
            (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N z)
              (List.replicate L (μ, true)))⁻¹ : unitary A) : A)‖ ≤ η + η := by
    rw [barycentricBlockLoop_torus]
    refine (norm_mul_mul_mul_sub_le _ _ _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev]
      exact (hbary n hn _ (hsc _ hn) Γ₀ hΓ₀).le
    · rw [CStarRing.norm_coe_unitary_inv_sub_inv, norm_sub_rev]
      exact (hbary n hn _ (hsc _ hn) Γ₀ hΓ₀).le
  calc ‖(baryLoop r ε L N z μ U n : A) - 1‖ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (η + η) + (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ := add_le_add h1 hloop
    _ = _ := by ring

omit [NeZero L] [NeZero N] in
/-- Two loops (0.12) of the column carry transports before the face link within `2 η`. -/
theorem norm_baryPrefix_sub_baryPrefix_lt (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ)
    {n n' : ι → ℤ} (hn : n ∈ columnOffsets L ν μ) (hn' : n' ∈ columnOffsets L ν μ) :
    ‖(baryPrefix r ε L N z μ U n : A) - baryPrefix r ε L N z μ U n'‖ < 2 * η := by
  have h₁ := norm_baryPrefix_sub_lt hδ hU hδε hbary z hνμ hn
  have h₂ := norm_baryPrefix_sub_lt hδ hU hδε hbary z hνμ hn'
  rw [norm_sub_rev] at h₂
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η + η := add_lt_add h₁ h₂
    _ = 2 * η := by ring

/-- Two loops (0.12) of the column carry transports after the face link within `2 η`. -/
theorem norm_barySuffix_sub_barySuffix_lt (z : ι → ZMod N) {μ : ι} (hνμ : ν μ ≠ μ)
    {n n' : ι → ℤ} (hn : n ∈ columnOffsets L ν μ) (hn' : n' ∈ columnOffsets L ν μ) :
    ‖(barySuffix r ε L N z μ U n : A) - barySuffix r ε L N z μ U n'‖ < 2 * η := by
  have hs : blockSite L N z (n + Pi.single μ (facePosition L n μ : ℤ)) =
      blockSite L N z (n' + Pi.single μ (facePosition L n' μ : ℤ)) :=
    (congrArg LatticeLink.site (mk_blockSite_facePosition_eq_faceLink (N := N) z hνμ
      (Finset.mem_filter.1 hn).1 (Finset.mem_filter.1 hn).2)).trans
      (congrArg LatticeLink.site (mk_blockSite_facePosition_eq_faceLink z hνμ
        (Finset.mem_filter.1 hn').1 (Finset.mem_filter.1 hn').2)).symm
  have h₁ := norm_barySuffix_sub_lt hδ hU hδε hbary z hνμ hn
  have h₂ := norm_barySuffix_sub_lt hδ hU hδε hbary z hνμ hn'
  rw [norm_sub_rev, ← hs] at h₂
  calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η + η := add_lt_add h₁ h₂
    _ = 2 * η := by ring

end SmallBary

/-- **The generator of (0.12) off the column is small** when the arguments of all its loops are. -/
theorem norm_baryOffColumnGenerator_le (hL : 0 < L) (z : ι → ZMod N) (μ : ι)
    (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ n ∈ blockOffsets L, ‖Unitary.argSelfAdjoint (baryLoop r ε L N z μ U n)‖ ≤ η) :
    ‖baryOffColumnGenerator r ε L N ν z μ U‖ ≤ (blockOffsets (ι := ι) L).card * η := by
  have hsub : offColumnOffsets L ν μ ⊆ blockOffsets (ι := ι) L := Finset.filter_subset _ _
  have hw : ((L : ℝ) ^ Fintype.card ι)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast hL))
  have hw0 : 0 ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ := by positivity
  calc ‖baryOffColumnGenerator r ε L N ν z μ U‖
      ≤ ∑ n ∈ offColumnOffsets L ν μ, ‖((L : ℝ) ^ Fintype.card ι)⁻¹ •
          Unitary.argSelfAdjoint (baryLoop r ε L N z μ U n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ offColumnOffsets L ν μ, η := Finset.sum_le_sum fun n hn ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0]
        calc ((L : ℝ) ^ Fintype.card ι)⁻¹ * ‖Unitary.argSelfAdjoint (baryLoop r ε L N z μ U n)‖
            ≤ 1 * η := mul_le_mul hw (hη n (hsub hn)) (norm_nonneg _) zero_le_one
          _ = η := one_mul η
    _ = (offColumnOffsets L ν μ).card * η := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (blockOffsets (ι := ι) L).card * η := by
        gcongr

theorem faceOffset_mem_columnOffsets (hL : 2 ≤ L) {μ : ι} (hνμ : ν μ ≠ μ) :
    faceOffset L (ν μ) μ ∈ columnOffsets L ν μ :=
  Finset.mem_filter.2 ⟨faceOffset_mem_blockOffsets hL hνμ, fun _ _ ↦ rfl⟩

/-! ### Absolute continuity of the renormalization transformation (0.12) on small fields -/

section TheoremBary

variable [FiniteDimensional ℂ A] [Nontrivial ι] {G : Type*} [Group G] [TopologicalSpace G]
  (τ : G →* unitary A) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (j : E →ₗᵢ[ℝ] selfAdjoint A) (p : selfAdjoint A →L[ℝ] E)

omit [FiniteDimensional ℂ A] [Nontrivial ι] in
/-- **On small fields the coarse field of (0.12) is coordinatewise in the face links**, for fields
with values in a subgroup `τ : G →* unitary A` with Lie algebra `j : E → 𝔲`: the analogue of
`exists_subgroupExpAverage_box_of_mem_smallPlaquetteSet` for the block average with averaged
contour variables. The averaged contour variables of the field `U` are in `τ G` (`hcb`) and
within `η` of the contours (`hbary`), so the parts of the loops before and after the face link
lift to `G` and every loop is in `τ G` near `1`. -/
theorem exists_subgroupExpAverage_box_of_mem_smallPlaquetteSet_bary [IsTopologicalGroup G]
    {L N : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L) {ν : ι → ι} (hν : ∀ μ, ν μ ≠ μ)
    (hτ : Topology.IsEmbedding τ) (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range τ)
    {r₁ : ℝ} (hr₁ : ∀ g : G, ‖(τ g : A) - 1‖ < r₁ → j (p (Unitary.argSelfAdjoint (τ g))) =
      Unitary.argSelfAdjoint (τ g))
    [MeasurableSpace G] [OpensMeasurableSpace G] (μG : Measure G)
    {t₀ : ι → ι → ℤ} (ht₀ : ∀ μ, t₀ μ ∈ columnOffsets L ν μ) {δ' : ι → ℝ}
    (hone : ∀ μ (a b : columnOffsets L ν μ → G) (K : E) (P : G) (ψ : G → G),
      (∀ k, ‖(τ (a k * (a ⟨t₀ μ, ht₀ μ⟩)⁻¹) : A) - 1‖ < δ' μ) →
      (∀ k, ‖(τ ((b ⟨t₀ μ, ht₀ μ⟩)⁻¹ * b k) : A) - 1‖ < δ' μ) → ‖K‖ < δ' μ →
      (∀ g, ‖(τ (a ⟨t₀ μ, ht₀ μ⟩ * g * b ⟨t₀ μ, ht₀ μ⟩) : A) - 1‖ < δ' μ →
        τ (ψ g) = Unitary.expAverage A (fun _ ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹) (τ ∘ a) (τ ∘ b)
          (j K) (τ P) (τ g)) →
        AEMeasurable ψ
          (μG.restrict {g | ‖(τ (a ⟨t₀ μ, ht₀ μ⟩ * g * b ⟨t₀ μ, ht₀ μ⟩) : A) - 1‖ < δ' μ}) ∧
        (μG.restrict {g | ‖(τ (a ⟨t₀ μ, ht₀ μ⟩ * g * b ⟨t₀ μ, ht₀ μ⟩) : A) - 1‖ < δ' μ}).map ψ ≪
          μG)
    (hδr₁ : ∀ μ, 3 * δ' μ ≤ r₁) {δ η η' : ℝ} (hδ : 0 ≤ δ)
    (hδε : ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε)
    (hbary : ∀ n ∈ blockOffsets L, ∀ (U : LatticeLink (ι → ZMod (L * N)) ι → unitary A)
      (y : ι → ZMod (L * N)), U ∈ smallContourSet ε (Pi.single · 1) y n →
        ∀ Γ ∈ contourFamily n, ‖((pathHolonomy (Pi.single · 1) U y Γ : unitary A) : A) -
          contourBarycenter r ε (Pi.single · 1) U y n‖ < η)
    (hpair : ∀ μ, 2 * η < δ' μ)
    (hloop : ∀ μ, 2 * η + (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < δ' μ) (hη'0 : 0 ≤ η')
    (harg : ∀ u : unitary A,
      ‖(u : A) - 1‖ ≤ 2 * η + (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ →
        ‖Unitary.argSelfAdjoint u‖ ≤ η')
    (hη'δ : ∀ μ, ((blockOffsets (ι := ι) L).card : ℝ) * η' < δ' μ)
    {U : LatticeLink (ι → ZMod (L * N)) ι → G}
    (hcb : ∀ n ∈ blockOffsets L, ∀ y : ι → ZMod (L * N),
      contourBarycenter r ε (Pi.single · 1) (τ ∘ U) y n ∈ Set.range τ)
    {M : (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → G}
    (hM : ∀ V, τ ∘ V ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ →
      ∀ c, τ (M V c) = torusBarycentricBlockAverageMap r ε L N (τ ∘ V) c)
    (hU : τ ∘ U ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ) :
    ∃ (O : LatticeLink (ι → ZMod N) ι → Set G) (φ : LatticeLink (ι → ZMod N) ι → G → G),
      (∀ c, MeasurableSet (O c)) ∧ (∀ c, AEMeasurable (φ c) (μG.restrict (O c))) ∧
      (∀ c, (μG.restrict (O c)).map (φ c) ≪ μG) ∧
      ∀ V, τ ∘ V ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ →
        (∀ l, l ∉ Set.range (faceLink L N ν) → U l = V l) →
          ∀ c, V (faceLink L N ν c) ∈ O c ∧ M V c = φ c (V (faceLink L N ν c)) := by
  have hbU := fun n hn y ↦ hbary n hn (τ ∘ U) y
  -- the averaged contour variables of `U`, in `G`
  let B (y : ι → ZMod (L * N)) (n : ι → ℤ) : G :=
    Function.invFun τ (contourBarycenter r ε (Pi.single · 1) (τ ∘ U) y n)
  have hτB (y : ι → ZMod (L * N)) {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
      τ (B y n) = contourBarycenter r ε (Pi.single · 1) (τ ∘ U) y n :=
    Function.invFun_eq (hcb n hn y)
  -- the parts of the loops of the column before and after the face link, in `G`
  let a (c : LatticeLink (ι → ZMod N) ι) (k : columnOffsets L ν c.dir) : G :=
    B (torusBlockCenter L N c.site) k.1 * pathHolonomy (Pi.single · 1) U
      (blockSite L N c.site k.1) (List.replicate (facePosition L k.1 c.dir) (c.dir, true))
  let b (c : LatticeLink (ι → ZMod N) ι) (k : columnOffsets L ν c.dir) : G :=
    pathHolonomy (Pi.single · 1) U
        (blockSite L N c.site (k.1 + Pi.single c.dir (facePosition L k.1 c.dir : ℤ)) +
          Pi.single c.dir 1)
        (List.replicate (L - 1 - facePosition L k.1 c.dir) (c.dir, true)) *
      (B (torusBlockCenter L N (c.site + Pi.single c.dir 1)) k.1)⁻¹ *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true)))⁻¹
  let K (c : LatticeLink (ι → ZMod N) ι) : E :=
    p (baryOffColumnGenerator r ε L N ν c.site c.dir (τ ∘ U))
  let P (c : LatticeLink (ι → ZMod N) ι) : G :=
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))
  let k₀ (c : LatticeLink (ι → ZMod N) ι) : columnOffsets L ν c.dir := ⟨t₀ c.dir, ht₀ c.dir⟩
  have hτa (c : LatticeLink (ι → ZMod N) ι) (k : columnOffsets L ν c.dir) :
      τ (a c k) = baryPrefix r ε L N c.site c.dir (τ ∘ U) k.1 := by
    rw [map_mul, hτB _ (Finset.mem_filter.1 k.2).1, map_pathHolonomy]
    rfl
  have hτb (c : LatticeLink (ι → ZMod N) ι) (k : columnOffsets L ν c.dir) :
      τ (b c k) = barySuffix r ε L N c.site c.dir (τ ∘ U) k.1 := by
    rw [map_mul, map_mul, map_inv, map_inv, hτB _ (Finset.mem_filter.1 k.2).1, map_pathHolonomy,
      map_pathHolonomy]
    rfl
  have hτP (c : LatticeLink (ι → ZMod N) ι) : τ (P c) = pathHolonomy (Pi.single · 1) (τ ∘ U)
      (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) := map_pathHolonomy U τ _ _
  -- the loops are in `τ G`, near `1`
  have hτloop (c : LatticeLink (ι → ZMod N) ι) {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
      ∃ g : G, τ g = baryLoop r ε L N c.site c.dir (τ ∘ U) n := by
    refine ⟨B (torusBlockCenter L N c.site) n * pathHolonomy (Pi.single · 1) U
      (blockSite L N c.site n) (List.replicate L (c.dir, true)) *
        (B (torusBlockCenter L N (c.site + Pi.single c.dir 1)) n)⁻¹ *
          (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
            (List.replicate L (c.dir, true)))⁻¹, ?_⟩
    rw [barycentricBlockLoop_torus, map_mul, map_mul, map_mul, map_inv, map_inv, hτB _ hn,
      hτB _ hn, map_pathHolonomy, map_pathHolonomy]
  -- the generator off the column is in the Lie algebra
  have hjK (c : LatticeLink (ι → ZMod N) ι) :
      j (K c) = baryOffColumnGenerator r ε L N ν c.site c.dir (τ ∘ U) := by
    simp only [K, baryOffColumnGenerator, map_sum, map_smul]
    refine Finset.sum_congr rfl fun n hn ↦ congrArg _ ?_
    have hn' := (Finset.mem_filter.1 hn).1
    obtain ⟨g, hg⟩ := hτloop c hn'
    have hle := norm_baryLoop_sub_one_le hδ hU hδε hbU c.site c.dir hn'
    rw [← hg] at hle ⊢
    refine hr₁ g ?_
    have h0 : 0 ≤ ‖(τ g : A) - 1‖ := norm_nonneg _
    linarith [hloop c.dir, hδr₁ c.dir]
  -- the translates are close to `1` and the generator off the column is small
  have hα (c : LatticeLink (ι → ZMod N) ι) (k : columnOffsets L ν c.dir) :
      ‖(τ (a c k * (a c (k₀ c))⁻¹) : A) - 1‖ < δ' c.dir := by
    rw [map_mul, map_inv, hτa, hτa, ← CStarRing.norm_coe_unitary_sub]
    exact (norm_baryPrefix_sub_baryPrefix_lt hδ hU hδε hbU c.site (hν c.dir) k.2
      (k₀ c).2).trans (hpair c.dir)
  have hβ (c : LatticeLink (ι → ZMod N) ι) (k : columnOffsets L ν c.dir) :
      ‖(τ ((b c (k₀ c))⁻¹ * b c k) : A) - 1‖ < δ' c.dir := by
    rw [map_mul, map_inv, hτb, hτb, CStarRing.norm_coe_unitary_inv_mul_sub_one]
    exact (norm_barySuffix_sub_barySuffix_lt hδ hU hδε hbU c.site (hν c.dir) k.2
      (k₀ c).2).trans (hpair c.dir)
  have hK (c : LatticeLink (ι → ZMod N) ι) : ‖K c‖ < δ' c.dir := by
    rw [← j.norm_map, hjK]
    exact (norm_baryOffColumnGenerator_le (by omega) c.site c.dir (τ ∘ U) hη'0 fun n hn ↦
      harg _ (norm_baryLoop_sub_one_le hδ hU hδε hbU c.site c.dir hn)).trans_lt (hη'δ c.dir)
  -- the exponential average in `G` lifts the exponential average on the box
  let ψ (c : LatticeLink (ι → ZMod N) ι) : G → G := Unitary.subgroupExpAverage τ j p hexp
    (fun _ : columnOffsets L ν c.dir ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹) (a c) (b c) (K c) (P c)
  have hψ (c : LatticeLink (ι → ZMod N) ι) (g : G)
      (hg : ‖(τ (a c (k₀ c) * g * b c (k₀ c)) : A) - 1‖ < δ' c.dir) :
      τ (ψ c g) = Unitary.expAverage A (fun _ : columnOffsets L ν c.dir ↦
        ((L : ℝ) ^ Fintype.card ι)⁻¹) (τ ∘ a c) (τ ∘ b c) (j (K c)) (τ (P c)) (τ g) :=
    Unitary.apply_subgroupExpAverage τ j p hexp _ _ _ _ _ fun k ↦ hr₁ _
      ((Unitary.norm_coe_mul_mul_sub_one_lt τ (a c) (b c) (k₀ c) (hα c) (hβ c) hg k).trans_le
        (hδr₁ c.dir))
  have hOo (c : LatticeLink (ι → ZMod N) ι) :
      IsOpen {g | ‖(τ (a c (k₀ c) * g * b c (k₀ c)) : A) - 1‖ < δ' c.dir} :=
    isOpen_lt ((continuous_subtype_val.comp (hτ.continuous.comp
      ((continuous_const.mul continuous_id).mul continuous_const))).sub continuous_const).norm
      continuous_const
  have hac (c : LatticeLink (ι → ZMod N) ι) :=
    hone c.dir (a c) (b c) (K c) (P c) (ψ c) (hα c) (hβ c) (hK c) (hψ c)
  refine ⟨fun c ↦ {g | ‖(τ (a c (k₀ c) * g * b c (k₀ c)) : A) - 1‖ < δ' c.dir}, ψ,
    fun c ↦ (hOo c).measurableSet, fun c ↦ (hac c).1, fun c ↦ (hac c).2, fun V hV hUV c ↦ ?_⟩
  have hUV' (l : LatticeLink (ι → ZMod (L * N)) ι) (hl : l ∉ Set.range (faceLink L N ν)) :
      (τ ∘ U) l = (τ ∘ V) l :=
    congrArg τ (hUV l hl)
  have hbV := fun n hn y ↦ hbary n hn (τ ∘ V) y
  have hbox : ‖(τ (a c (k₀ c) * V (faceLink L N ν c) * b c (k₀ c)) : A) - 1‖ < δ' c.dir := by
    have h := baryLoop_eq_of_eq (r := r) (ε := ε) hL hν hUV' c (ht₀ c.dir)
    rw [map_mul, map_mul, hτa, hτb, show baryPrefix r ε L N c.site c.dir (τ ∘ U) (t₀ c.dir) *
      τ (V (faceLink L N ν c)) * barySuffix r ε L N c.site c.dir (τ ∘ U) (t₀ c.dir) =
        baryLoop r ε L N c.site c.dir (τ ∘ V) (t₀ c.dir) from h.symm]
    exact (norm_baryLoop_sub_one_le hδ hV hδε hbV c.site c.dir
      (Finset.mem_filter.1 (ht₀ c.dir)).1).trans_lt (hloop c.dir)
  refine ⟨hbox, hτ.injective ?_⟩
  have hfa : (τ ∘ a c) = fun k ↦ baryPrefix r ε L N c.site c.dir (τ ∘ U) k.1 :=
    funext fun k ↦ hτa c k
  have hfb : (τ ∘ b c) = fun k ↦ barySuffix r ε L N c.site c.dir (τ ∘ U) k.1 :=
    funext fun k ↦ hτb c k
  rw [hM V hV c, hψ c _ hbox, torusBarycentricBlockAverageMap_eq_expAverage_of_eq hL hν hUV' c,
    hjK, hτP, hfa, hfb]
  rfl

/-- **The renormalization transformation with the block average (0.12) is absolutely continuous
on small fields, for fields with values in a subgroup of the unitary group** (T. Bałaban,
CMP 109 (1987), (0.12), (0.13), (1.2)): for `τ : G →* unitary A` as in
`eventually_blockTransform_absolutelyContinuous_of_isEmbedding`, whose averaged contour variables
of `G`-fields are in `τ G` for all small `r` and `ε` (`hcb`, (0.9) for `G`), a bi-invariant
probability `μG` on `G` positive on open sets and coarse maps `M r ε` of `G`-fields lifting the
block average (0.12) of the field in `unitary A` on small fields (`hM`): for blocks of side
`L ≥ 2`, in dimension at least `2`, for all small `r`, `ε` and `δ`, the transformation of every
density vanishing off the fields with plaquette holonomies within `δ` of `1` is absolutely
continuous with respect to `μG^{coarse}`. -/
theorem eventually_barycentricBlockTransform_absolutelyContinuous_of_isEmbedding
    [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {L N : ℕ} [NeZero L] [NeZero N] (hL : 2 ≤ L) (hτ : Topology.IsEmbedding τ)
    (hp : ∀ x, p (j x) = x) (hexp : ∀ x : E, selfAdjoint.expUnitary (j x) ∈ Set.range τ)
    (harg : ∃ r > 0, ∀ g : G, ‖(τ g : A) - 1‖ < r →
      j (p (Unitary.argSelfAdjoint (τ g))) = Unitary.argSelfAdjoint (τ g))
    (μG : Measure G) [IsProbabilityMeasure μG] [μG.IsMulLeftInvariant] [μG.IsMulRightInvariant]
    [μG.IsOpenPosMeasure]
    (hcb : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ blockOffsets L,
      ∀ (U : LatticeLink (ι → ZMod (L * N)) ι → G) (y : ι → ZMod (L * N)),
        contourBarycenter r ε (Pi.single · 1) (τ ∘ U) y n ∈ Set.range τ)
    {D : ℝ → ℝ → Set (LatticeLink (ι → ZMod (L * N)) ι → G)}
    {M : ℝ → ℝ → (LatticeLink (ι → ZMod (L * N)) ι → G) → LatticeLink (ι → ZMod N) ι → G}
    (hMD : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEMeasurable (M r ε) ((Measure.pi fun _ ↦ μG).restrict (D r ε)))
    (hM : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ V,
      τ ∘ V ∈ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ →
        ∀ c, τ (M r ε V c) = torusBarycentricBlockAverageMap r ε L N (τ ∘ V) c) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → G) → ℝ≥0∞,
        (∀ U, τ ∘ U ∉ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ →
          ρ U = 0) →
          blockTransform μG (D r ε) (M r ε) ρ ≪ Measure.pi fun _ ↦ μG := by
  classical
  obtain ⟨r₁, hr₁, hr₁j⟩ := harg
  -- a direction off each direction, and the reference offset of each column
  choose ν hν using fun μ : ι ↦ exists_ne μ
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ι → ι → ℤ, ∀ μ, t₀ μ ∈ columnOffsets L ν μ :=
    ⟨fun μ ↦ faceOffset L (ν μ) μ, fun μ ↦ faceOffset_mem_columnOffsets hL (hν μ)⟩
  -- the one-link step on each column, with radius at most `r₁ / 3`
  choose δ'' hδ''pos hδ''2 hone' using fun μ : ι ↦
    Unitary.exists_absolutelyContinuous_map_restrict_of_apply_eq_expAverage τ j p hτ hp hexp
      ⟨r₁, hr₁, hr₁j⟩ μG (κ := columnOffsets L ν μ) (fun _ ↦ ((L : ℝ) ^ Fintype.card ι)⁻¹)
      (fun _ ↦ by positivity) ⟨t₀ μ, ht₀ μ⟩
  set δ' : ι → ℝ := fun μ ↦ min (δ'' μ) (r₁ / 3) with hδ'_def
  have hδ'pos (μ : ι) : 0 < δ' μ := lt_min (hδ''pos μ) (by positivity)
  have hδ'r₁ (μ : ι) : 3 * δ' μ ≤ r₁ := by
    have := min_le_right (δ'' μ) (r₁ / 3)
    linarith
  have hone (μ : ι) := hone' μ (δ' μ) (min_le_left _ _)
  obtain ⟨μ₀⟩ := (inferInstance : Nonempty ι)
  set δ₀ := Finset.univ.inf' ⟨μ₀, Finset.mem_univ _⟩ δ' with hδ₀_def
  have hδ₀pos : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun μ _ ↦ hδ'pos μ
  have hδ₀le (μ : ι) : δ₀ ≤ δ' μ := Finset.inf'_le _ (Finset.mem_univ μ)
  -- the arguments of the loops near `1` are small
  set c₀ : ℝ := ((blockOffsets (ι := ι) L).card : ℝ)
  have hc₀ : 0 ≤ c₀ := Nat.cast_nonneg _
  obtain ⟨δη, hδη, hδη'⟩ :=
    Unitary.exists_norm_argSelfAdjoint_lt (A := A) (ε := δ₀ / (c₀ + 1)) (by positivity)
  set η := min (δ₀ / 4) (δη / 4)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηδ₀ : η ≤ δ₀ / 4 := min_le_left _ _
  have hηδη : η ≤ δη / 4 := min_le_right _ _
  -- small barycenter radii and contour diameters
  filter_upwards [eventually_norm_pathHolonomy_sub_contourBarycenter_lt (A := A) (ι := ι)
      (Pi.single · (1 : ZMod (L * N)) : ι → ι → ZMod (L * N)) hη (blockOffsets L),
    eventually_continuousOn_torusBarycentricBlockAverageMap (A := A) (ι := ι) (L := L) (N := N),
    eventually_smallPlaquetteSet_subset_torusBarycentricBlockAverageDomain (A := A) (ι := ι) L N,
    hcb, hMD, hM] with r hbr hcr hsr hcbr hMDr hMr
  filter_upwards [hbr, hcr, hsr, hcbr, hMDr, hMr, self_mem_nhdsWithin]
    with ε hbary hcont hsub hcbε hmeas hMε hεpos
  -- small plaquettes
  have hC₀ : 0 ≤ ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 := by positivity
  have hC₁ : 0 ≤ (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by positivity
  have hε' : (0 : ℝ) < ε := hεpos
  have hm : 0 < min ε (min (1 / 2) (min (δ₀ / 2) (δη / 2))) :=
    lt_min hε' (lt_min (by norm_num) (lt_min (by positivity) (by positivity)))
  filter_upwards [hMε, Ioo_mem_nhdsGT (show 0 < min ε (min (1 / 2) (min (δ₀ / 2) (δη / 2))) /
    (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 + (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1) by
      positivity)] with δ hMδ hδ ρ hρ
  obtain ⟨hδ0, hδlt⟩ := hδ
  have hb : (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 + (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + 1) *
      δ < min ε (min (1 / 2) (min (δ₀ / 2) (δη / 2))) := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hδlt
  have hm₁ : min ε (min (1 / 2) (min (δ₀ / 2) (δη / 2))) ≤ ε := min_le_left _ _
  have hm₂ : min ε (min (1 / 2) (min (δ₀ / 2) (δη / 2))) ≤ 1 / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hm₃ : min ε (min (1 / 2) (min (δ₀ / 2) (δη / 2))) ≤ δ₀ / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₄ : min ε (min (1 / 2) (min (δ₀ / 2) (δη / 2))) ≤ δη / 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδε : ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε := by nlinarith
  have hδ2 : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < 1 / 2 := by nlinarith
  have hδδ₀ : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < δ₀ / 2 := by nlinarith
  have hδδη : (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ < δη / 2 := by nlinarith
  set e : ι → ι → ZMod (L * N) := (Pi.single · 1)
  have hτc : Continuous fun V : LatticeLink (ι → ZMod (L * N)) ι → G ↦ τ ∘ V :=
    continuous_pi fun l ↦ hτ.continuous.comp (continuous_apply l)
  set S := (fun V : LatticeLink (ι → ZMod (L * N)) ι → G ↦ τ ∘ V) ⁻¹'
    smallPlaquetteSet (A := A) e δ
  have hSD : smallPlaquetteSet (A := A) e δ ⊆ torusBarycentricBlockAverageDomain r ε L N :=
    hsub δ hδ0.le hδε hδ2
  have hSo : IsOpen S := (isOpen_smallPlaquetteSet _ _).preimage hτc
  have hMc : ContinuousOn (M r ε) S := continuousOn_pi.2 fun c ↦
    hτ.isInducing.continuousOn_iff.2 ((continuousOn_pi.1 (hcont.comp hτc.continuousOn
      fun V hV ↦ hSD hV) c).congr fun V hV ↦ hMδ V hV c)
  refine blockTransform_absolutelyContinuous_of_faceLink hL hν μG μG hmeas hSo.measurableSet
    (fun N' hN' ↦ hMc.measurableSet_inter_preimage hSo.measurableSet hN') hρ fun U hU ↦ ?_
  exact exists_subgroupExpAverage_box_of_mem_smallPlaquetteSet_bary τ j p hL hν hτ hexp hr₁j μG
    ht₀ hone hδ'r₁ hδ0.le hδε hbary (fun μ ↦ by linarith [hδ₀le μ])
    (fun μ ↦ by linarith [hδ₀le μ]) (η' := δ₀ / (c₀ + 1)) (by positivity)
    (fun u hu ↦ (hδη' u (hu.trans_lt (by linarith))).le)
    (fun μ ↦ by
      refine lt_of_lt_of_le ?_ (hδ₀le μ)
      change c₀ * (δ₀ / (c₀ + 1)) < δ₀
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith) (fun n hn y ↦ hcbε n hn U y) hMδ hU

variable [MeasurableSpace A] [BorelSpace A]

/-- **The renormalization transformation with the block average (0.12) is absolutely continuous on
small fields** (T. Bałaban, CMP 109 (1987), (0.12), (0.13), (1.2)): for blocks of side `L ≥ 2`,
in dimension at least `2`, a bi-invariant probability `μH` positive on open sets on the unitary
group of a finite-dimensional C⋆-algebra, for all small barycenter radii `r` and contour
diameters `ε`, and all small `δ`, the transformation `T^𝐔ρ` of every density `ρ` vanishing off
the fields with plaquette holonomies within `δ` of `1` is absolutely continuous with respect to
`μH^{coarse}`: the case `τ = id` of
`eventually_barycentricBlockTransform_absolutelyContinuous_of_isEmbedding`. -/
theorem eventually_torusBarycentricBlockTransform_absolutelyContinuous {L N : ℕ} [NeZero L]
    [NeZero N] (hL : 2 ≤ L) (μH : Measure (unitary A)) [IsProbabilityMeasure μH]
    [μH.IsMulLeftInvariant] [μH.IsMulRightInvariant] [μH.IsOpenPosMeasure] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞,
        (∀ U ∉ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ, ρ U = 0) →
          torusBarycentricBlockTransform r ε μH L N ρ ≪ Measure.pi fun _ ↦ μH := by
  filter_upwards [eventually_barycentricBlockTransform_absolutelyContinuous_of_isEmbedding
    (ι := ι) (L := L) (N := N) (MonoidHom.id (unitary A))
    (LinearIsometry.id (R := ℝ) (E := selfAdjoint A)) (ContinuousLinearMap.id ℝ (selfAdjoint A))
    hL Topology.IsEmbedding.id (fun _ ↦ rfl) (fun _ ↦ ⟨_, rfl⟩) ⟨1, one_pos, fun _ _ ↦ rfl⟩ μH
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ _ _ _ _ ↦ ⟨_, rfl⟩)
    (D := fun r ε ↦ torusBarycentricBlockAverageDomain r ε L N)
    (M := fun r ε ↦ torusBarycentricBlockAverageMap r ε L N)
    ((eventually_aemeasurable_torusBarycentricBlockAverageMap (A := A) (ι := ι) (L := L)
      (N := N)).mono fun _ h ↦ h.mono fun _ h' ↦ h'.2 _)
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦
      Eventually.of_forall fun _ _ _ _ ↦ rfl)] with r h
  filter_upwards [h] with ε h'
  filter_upwards [h'] with δ h'' ρ hρ
  exact h'' ρ hρ

/-- **The effective action of (0.12) on small fields** (CMP 109 (0.13), (0.17)): for all small
`r`, `ε` and `δ` and every measurable density `ρ` of finite integral on the domain vanishing off
the fields with plaquette holonomies within `δ` of `1`, `T^𝐔ρ` has the density `exp A_{k+1}` with
respect to `μH^{coarse}`. -/
theorem eventually_torusBarycentricBlockTransform_eq_withDensity {L N : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (μH : Measure (unitary A)) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    [μH.IsMulRightInvariant] [μH.IsOpenPosMeasure] :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ ρ : (LatticeLink (ι → ZMod (L * N)) ι → unitary A) → ℝ≥0∞, Measurable ρ →
        ∫⁻ U in torusBarycentricBlockAverageDomain r ε L N, ρ U ∂(Measure.pi fun _ ↦ μH) ≠ ∞ →
        (∀ U ∉ smallPlaquetteSet (A := A) (Pi.single · (1 : ZMod (L * N))) δ, ρ U = 0) →
          torusBarycentricBlockTransform r ε μH L N ρ = (Measure.pi fun _ ↦ μH).withDensity
            fun V ↦ EReal.exp (blockTransformAction μH μH
              (torusBarycentricBlockAverageDomain r ε L N) (torusBarycentricBlockAverageMap r ε L N)
                ρ V) := by
  filter_upwards [eventually_torusBarycentricBlockTransform_absolutelyContinuous (ι := ι)
    (N := N) hL μH, eventually_aemeasurable_torusBarycentricBlockAverageMap (A := A) (ι := ι)
      (L := L) (N := N)] with r hr hm
  filter_upwards [hr, hm] with ε hε hm'
  filter_upwards [hε] with δ h ρ hρm hfin hρ
  have := isFiniteMeasure_blockTransform (ν := μH) (hm'.2 _) hρm hfin
  exact blockTransform_eq_withDensity_density μH μH (h ρ hρ)

end TheoremBary

end LatticeGauge
