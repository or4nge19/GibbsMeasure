/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity

/-!
# Absolute continuity of the renormalization transformation (0.12) on small fields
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

/-- **The averaged contour variables are close to the transports along the contours** on fields
whose contours carry transports within `ε` of each other: for every `η > 0`, for all small `r`
and `ε`. -/
theorem eventually_norm_pathHolonomy_sub_contourBarycenter_lt {X : Type*} [AddCommGroup X]
    (e : ι → X) {η : ℝ} (hη : 0 < η) (s : Finset (ι → ℤ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ n ∈ s, ∀ (U : LatticeLink X ι → unitary A)
      (y : X), U ∈ smallContourSet ε e y n → ∀ Γ ∈ contourFamily n,
        ‖((pathHolonomy e U y Γ : unitary A) : A) - contourBarycenter r ε e U y n‖ < η := by
  refine eventually_eventually_all_finset s fun n _ ↦ ?_
  filter_upwards [eventually_norm_sub_unitaryExpBarycenter_lt (A := A) (κ := contourFamily n) hη]
    with r hr
  filter_upwards [hr] with ε h U y hU Γ hΓ
  exact h (fun Γ : contourFamily n ↦ pathHolonomy e U y Γ) _
    (fun j k ↦ hU j j.2 k k.2) ⟨Γ, hΓ⟩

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

variable [NeZero L] [NeZero N] (hL : 3 ≤ L) (hν : ∀ μ, ν μ ≠ μ)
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
      ((ν μ, true) :: List.replicate (topOffset L).toNat (μ, true))‖ < η := by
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
          (ν μ, false) :: FreeGroup.invRev (List.replicate L (μ, true)))‖ < η := by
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

end SmallBary

end LatticeGauge
