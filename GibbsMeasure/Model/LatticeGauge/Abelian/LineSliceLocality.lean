/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceSymmetry
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedLink

/-!
# The coordinates of the photon fluctuation space

On the torus `(ℤ/L N)^ι` blocked by odd `L` (`d = #ι`, `ℓ = L N`), with the straight-line average
`Q = torusLineAverage L N`, the averaged axial gauge `τ = torusAxialAverage L N` and the central
bonds `b_c = centralLink L N c`:

* `lineFluctuationSpace` `V_k = {z | τ z = 0, z(b_c) = 0 for every c}` and `lineSliceSpace`
  `𝒵_k = {Z | Q Z = 0, τ Z = 0}`;
* `lineFluctuationSpace_eq_range`: `V_k` is the span of the orthonormal columns of
  `E = sliceBasis N b` (interior vectors `e_i^y`, face point masses `δ_b`), for every orthonormal
  basis `b` of `ker τ_0`; so `dim V_k = (d - 1)(L^d - 1) N^d` (`finrank_lineFluctuationSpace`);
* `exists_linearEquiv_sliceCoordinate`: the completion `C = sliceCoordinate` is a real linear
  bijection `V_k → 𝒵_k`. At `d = 3` this is `local_fluctuation_coordinates` (QED3 `31a47c5`,
  Proposition `prop:local-fluctuation-coordinates`, L5465–5475), with
  `dim V_k = dim 𝒵_k = (2 - 2 L^{-3}) ℓ³`;
* `sum_abs_sliceCoordinate_mul_sliceBasis_le`: every column of `C E` has
  `∑_l |(C E)(l, Υ)| ≤ (d^{1/2} + (2d)^{1/2}) L^{d/2}` (each `Υ` lives on one block,
  `exists_torusBlockIndex_eq_of_sliceBasis_ne_zero`);
* `coordinate_size_locality`: QED3 `31a47c5`, Proposition `prop:coordinate-size-locality`
  (L5516–5537), from this column bound, the row bound
  `sum_abs_sliceCoordinate_mul_sliceBasis_apply_le` (LineSliceDimension), the two `2`-norm bounds
  of LineSliceCoordinates and the support bound
  `torusSupDist_le_of_sliceCoordinate_mul_sliceBasis_ne_zero` (LineWeakenedLink).

## References

* QED3 (`QED3.tex`, `31a47c5`), §§ on the coordinates of `𝒵_k`, L5384–5590 (standing hypotheses
  L4259: odd `L ≥ 5`, `L ∣ ℓ`; `L ≥ 5` is not used here).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The fluctuation space and the slice -/

section Spaces

variable {L N : ℕ} [NeZero L] [NeZero N]

variable (ι L N) in
/-- **The fluctuation space** `V_k = {z | τ z = 0, z(b_c) = 0 for every c}`. -/
def lineFluctuationSpace : Submodule ℝ (LatticeLink (ι → ZMod (L * N)) ι → ℝ) :=
  LinearMap.ker (centralProjection ι L N).mulVecLin ⊓ LinearMap.ker (torusAxialAverage L N)

variable (ι L N) in
/-- **The slice** `𝒵_k = {Z | Q Z = 0, τ Z = 0}`. -/
def lineSliceSpace : Submodule ℝ (LatticeLink (ι → ZMod (L * N)) ι → ℝ) :=
  LinearMap.ker (torusLineAverage L N) ⊓ LinearMap.ker (torusAxialAverage L N)

theorem mem_lineFluctuationSpace {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ} :
    w ∈ lineFluctuationSpace ι L N ↔
      centralProjection ι L N *ᵥ w = 0 ∧ torusAxialAverage L N w = 0 := by
  simp [lineFluctuationSpace]

omit [NeZero L] [NeZero N] in
theorem mem_lineSliceSpace {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ} :
    Z ∈ lineSliceSpace ι L N ↔ torusLineAverage L N Z = 0 ∧ torusAxialAverage L N Z = 0 := by
  simp [lineSliceSpace]

/-- **The basis spans the fluctuation space**: `V_k` is the range of `E = sliceBasis N b`. -/
theorem lineFluctuationSpace_eq_range (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    lineFluctuationSpace ι L N = LinearMap.range (sliceBasis N b).mulVecLin := by
  ext w
  rw [mem_lineFluctuationSpace, ← sliceProjection_mulVec_eq_self_iff hL, LinearMap.mem_range]
  constructor
  · intro hw
    exact ⟨(sliceBasis N b)ᵀ *ᵥ w, by
      rw [mulVecLin_apply, sliceBasis_mulVec_transpose_mulVec_eq hL, hw]⟩
  · rintro ⟨u, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, sliceProjection_mul_sliceBasis hL]

/-- **The dimension of the fluctuation space**: `dim V_k = (d - 1)(L^d - 1) N^d`, the columns of
`E` being orthonormal (`transpose_sliceBasis_mul_self`, `card_sliceBasisIndex`). -/
theorem finrank_lineFluctuationSpace (hL : Odd L) :
    Module.finrank ℝ (lineFluctuationSpace ι L N) =
      (Fintype.card ι - 1) * (L ^ Fintype.card ι - 1) * N ^ Fintype.card ι := by
  classical
  set b := stdOrthonormalBasis ℝ (blockAxialKernel ι L)
  have hinj : Injective (sliceBasis N b).mulVecLin := fun u u' h ↦ by
    have h' := congrArg ((sliceBasis N b)ᵀ *ᵥ ·) h
    simpa only [mulVecLin_apply, mulVec_mulVec, transpose_sliceBasis_mul_self, one_mulVec]
      using h'
  rw [lineFluctuationSpace_eq_range hL b, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_fintype_fun_eq_card, card_sliceBasisIndex hL b]

/-- **The completion is a linear bijection** `C : V_k → 𝒵_k`: `C` maps `V_k` into `𝒵_k`
(`sliceCoordinate_mulVec_mem_slice`), does not shrink norms on `V_k`
(`sum_sq_le_sum_sq_sliceCoordinate_mulVec`), and `C ((1 - Π_c) Z) = Z` on `𝒵_k`
(`sliceCoordinate_one_sub_centralProjection_mulVec`). -/
theorem exists_linearEquiv_sliceCoordinate (hL : Odd L) :
    ∃ e : lineFluctuationSpace ι L N ≃ₗ[ℝ] lineSliceSpace ι L N,
      ∀ w, (e w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) = sliceCoordinate ι L N *ᵥ w := by
  have hmaps : ∀ w ∈ lineFluctuationSpace ι L N,
      (sliceCoordinate ι L N).mulVecLin w ∈ lineSliceSpace ι L N := fun w hw ↦
    mem_lineSliceSpace.2 (sliceCoordinate_mulVec_mem_slice hL (mem_lineFluctuationSpace.1 hw).2)
  have hf : Bijective ((sliceCoordinate ι L N).mulVecLin.restrict hmaps) := by
    refine ⟨fun w w' h ↦ ?_, fun Z ↦ ?_⟩
    · have hC : sliceCoordinate ι L N *ᵥ ((w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) - w') =
          0 := by
        have h' := congrArg Subtype.val h
        simp only [LinearMap.restrict_apply, mulVecLin_apply] at h'
        rw [mulVec_sub, h', sub_self]
      have hle := sum_sq_le_sum_sq_sliceCoordinate_mulVec hL
        (mem_lineFluctuationSpace.1 (sub_mem w.2 w'.2)).1
      rw [hC] at hle
      have hs : ∑ l, ((w : LatticeLink (ι → ZMod (L * N)) ι → ℝ) - w') l ^ 2 = 0 :=
        le_antisymm (by simpa using hle) (sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine Subtype.ext (funext fun l ↦ sub_eq_zero.1 ?_)
      exact pow_eq_zero_iff two_ne_zero |>.1
        ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hs l (mem_univ _))
    · obtain ⟨hQ, hτ⟩ := mem_lineSliceSpace.1 Z.2
      obtain ⟨h1, h2, h3⟩ := sliceCoordinate_one_sub_centralProjection_mulVec hL hQ hτ
      exact ⟨⟨_, mem_lineFluctuationSpace.2 ⟨h1, h2⟩⟩, Subtype.ext h3⟩
  exact ⟨LinearEquiv.ofBijective _ hf, fun w ↦ rfl⟩

/-- **Coordinates for `𝒵_k`** (QED3 `31a47c5`, Proposition `prop:local-fluctuation-coordinates`,
L5465–5475: eq:photon-coordinate-bijection and eq:photon-fluctuation-dimension), `d = 3`, odd
`L`, `ℓ = L N`: the map `C` of eq:photon-central-bond-elimination (`sliceCoordinate`: `C z = z`
off the central bonds, and the value at `b_c` solves `(Q C z)(c) = 0`) is a real linear bijection
`V_k → 𝒵_k`, and `dim V_k = dim 𝒵_k = (2 - 2 L^{-3}) ℓ³`. -/
theorem local_fluctuation_coordinates (hL : Odd L) :
    ∃ e : lineFluctuationSpace (Fin 3) L N ≃ₗ[ℝ] lineSliceSpace (Fin 3) L N,
      (∀ w, (e w : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ) =
        sliceCoordinate (Fin 3) L N *ᵥ w) ∧
      (Module.finrank ℝ (lineFluctuationSpace (Fin 3) L N) : ℝ) =
        (2 - 2 * ((L : ℝ) ^ 3)⁻¹) * ((L : ℝ) * N) ^ 3 ∧
      (Module.finrank ℝ (lineSliceSpace (Fin 3) L N) : ℝ) =
        (2 - 2 * ((L : ℝ) ^ 3)⁻¹) * ((L : ℝ) * N) ^ 3 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_sliceCoordinate (ι := Fin 3) (N := N) hL
  have hV : (Module.finrank ℝ (lineFluctuationSpace (Fin 3) L N) : ℝ) =
      (2 - 2 * ((L : ℝ) ^ 3)⁻¹) * ((L : ℝ) * N) ^ 3 := by
    have hL1 : 1 ≤ L ^ 3 := Nat.one_le_pow _ _ hL.pos
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    rw [finrank_lineFluctuationSpace hL, Fintype.card_fin,
      show (3 - 1) * (L ^ 3 - 1) * N ^ 3 = 2 * (L ^ 3 - 1) * N ^ 3 from rfl]
    push_cast [Nat.cast_sub hL1]
    field_simp
  exact ⟨e, he, hV, by rw [← e.finrank_eq]; exact hV⟩

end Spaces

/-! ### The locality of the completed basis -/

section Locality

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straight-line average sees two blocks**: a nonzero entry `Q(c, l)` has `l` parallel to
`c` and based in the block of `c` or in the next block along `c`. -/
theorem torusBlockIndex_of_toMatrix'_torusLineAverage_apply_ne_zero
    {c : LatticeLink (ι → ZMod N) ι} {l : LatticeLink (ι → ZMod (L * N)) ι}
    (h : LinearMap.toMatrix' (torusLineAverage L N) c l ≠ 0) :
    l.dir = c.dir ∧ (torusBlockIndex L N l.site = c.site ∨
      torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) := by
  rw [LinearMap.toMatrix'_apply, torusLineAverage_apply] at h
  obtain ⟨n, hn, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hp := right_ne_zero_of_mul hne
  rw [pathSum_replicate] at hp
  obtain ⟨j, hj, hjne⟩ := exists_ne_zero_of_sum_ne_zero hp
  rw [Pi.single_apply] at hjne
  split_ifs at hjne with hl
  · subst hl
    refine ⟨rfl, ?_⟩
    have hx : torusBlockIndex L N (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1) =
        c.site := by
      rw [sum_zsmul_single_one]
      exact (torusBlockIndex_torusBlockOffset_torusBlockCenter_add c.site
        (mem_blockOffsets.1 hn)).1
    have h2 := torusBlockIndex_add_nsmul_single_eq_or (L := L) (M := N)
      (torusBlockCenter L N c.site + ∑ ν, n ν • Pi.single ν 1) c.dir (mem_range.1 hj).le
    rw [hx] at h2
    exact h2
  · exact absurd rfl hjne

/-- **Every basis vector lives on one block**: `E(l, Υ) ≠ 0` puts the base site of `l` in one
block `y` depending on `Υ` only (the block of `e_i^y`, the block of the face link of `δ_b`). -/
theorem exists_torusBlockIndex_eq_of_sliceBasis_ne_zero {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ∃ y, ∀ l, sliceBasis N b l Υ ≠ 0 → torusBlockIndex L N l.site = y := by
  rcases Υ with c | f
  · refine ⟨c.1, fun l h ↦ ?_⟩
    simpa [sliceBasisSites] using site_mem_sliceBasisSites_of_ne_zero b h
  · refine ⟨torusBlockIndex L N f.1.site, fun l h ↦ ?_⟩
    rw [sliceBasis_apply_inr] at h
    by_cases hf : f.1 = l
    · rw [hf]
    · simp [hf] at h

/-- **The columns of the completed basis are summable** (`d = #ι`):
`∑_l |(C E)(l, Υ)| ≤ (d^{1/2} + (2d)^{1/2}) L^{d/2}`. The column `Υ` has unit norm and lives on
the `d L^d` links based in one block `y`, so `∑_l |E(l, Υ)| ≤ (d L^d)^{1/2}`; `C` adds
`-L^{d-1} (Q Υ)(c)` at the central bonds `b_c` of the `2d` coarse links `c` based at `y` or at
`y - e_μ` (`torusBlockIndex_of_toMatrix'_torusLineAverage_apply_ne_zero`), and
`L^{2d-2} ‖Q Υ‖² ≤ L^d` (`sum_sq_torusLineAverage_le`). -/
theorem sum_abs_sliceCoordinate_mul_sliceBasis_le (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    ∑ l, |(sliceCoordinate ι L N * sliceBasis N b) l Υ| ≤
      (√(Fintype.card ι : ℝ) + √(2 * Fintype.card ι : ℝ)) * √((L : ℝ) ^ Fintype.card ι) := by
  classical
  obtain ⟨y, hy⟩ := exists_torusBlockIndex_eq_of_sliceBasis_ne_zero b Υ
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hv1 : ∑ l, sliceBasis N b l Υ ^ 2 = 1 := by
    have h := congrFun (congrFun (transpose_sliceBasis_mul_self (N := N) b) Υ) Υ
    simpa [Matrix.mul_apply, sq] using h
  -- the links based in the block `y`
  have hE : ∑ l, |sliceBasis N b l Υ| ≤ √(Fintype.card ι * (L : ℝ) ^ Fintype.card ι) := by
    set U := univ.filter fun l : LatticeLink (ι → ZMod (L * N)) ι ↦ torusBlockIndex L N l.site = y
    have hU : U ⊆ ((blockOffsets L : Finset (ι → ℤ)) ×ˢ (univ : Finset ι)).image
        fun p ↦ (⟨torusBlockCenter L N y + fun ν ↦ (p.1 ν : ZMod (L * N)), p.2⟩ :
          LatticeLink (ι → ZMod (L * N)) ι) := fun l hl ↦ by
      refine mem_image.2 ⟨(torusBlockOffset L N l.site, l.dir),
        mem_product.2 ⟨mem_blockOffsets.2 (torusBlockOffset_mem_box _), mem_univ _⟩, ?_⟩
      have e := torusBlockCenter_torusBlockIndex_add_torusBlockOffset (L := L) (N := N) l.site
      rw [(mem_filter.1 hl).2] at e
      rcases l with ⟨s, μ⟩
      simp only [LatticeLink.mk.injEq] at e ⊢
      exact ⟨e, trivial⟩
    have hcard : (#U : ℝ) ≤ Fintype.card ι * (L : ℝ) ^ Fintype.card ι := by
      have h := (card_le_card hU).trans card_image_le
      rw [card_product, card_blockOffsets, card_univ] at h
      calc (#U : ℝ) ≤ ((L ^ Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by exact_mod_cast h
        _ = _ := by push_cast; ring
    have hsub : ∑ l ∈ U, |sliceBasis N b l Υ| = ∑ l, |sliceBasis N b l Υ| :=
      sum_subset (subset_univ U) fun l _ hl ↦ by
        by_contra hne
        exact hl (mem_filter.2 ⟨mem_univ _, hy l fun h0 ↦ hne (by rw [h0, abs_zero])⟩)
    rw [← hsub]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc (∑ l ∈ U, |sliceBasis N b l Υ|) ^ 2 ≤ #U * ∑ l ∈ U, |sliceBasis N b l Υ| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ #U * 1 := by
          rw [← hv1]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          simp only [sq_abs]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ U) fun _ _ _ ↦ sq_nonneg _
      _ ≤ _ := by rw [mul_one]; exact hcard
  -- the central completion
  obtain ⟨T, hTc, hxT⟩ : ∃ T : Finset (LatticeLink (ι → ZMod N) ι),
      (#T : ℝ) ≤ 2 * Fintype.card ι ∧
        ∀ c ∉ T, torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c = 0 := by
    refine ⟨univ.image fun p : ι × Bool ↦
      (⟨if p.2 then y - Pi.single p.1 1 else y, p.1⟩ : LatticeLink (ι → ZMod N) ι), ?_, ?_⟩
    · have h := card_image_le (s := (univ : Finset (ι × Bool))) (f := fun p : ι × Bool ↦
        (⟨if p.2 then y - Pi.single p.1 1 else y, p.1⟩ : LatticeLink (ι → ZMod N) ι))
      rw [card_univ, Fintype.card_prod, Fintype.card_bool] at h
      calc (#_ : ℝ) ≤ ((Fintype.card ι * 2 : ℕ) : ℝ) := by exact_mod_cast h
        _ = _ := by push_cast; ring
    · intro c hc
      by_contra hne
      rw [← LinearMap.toMatrix'_mulVec] at hne
      obtain ⟨m, -, hm⟩ := exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨-, hyc⟩ := torusBlockIndex_of_toMatrix'_torusLineAverage_apply_ne_zero
        (left_ne_zero_of_mul hm)
      rw [hy m (right_ne_zero_of_mul hm)] at hyc
      refine hc (mem_image.2 ?_)
      rcases c with ⟨z, μ⟩
      rcases hyc with hyc | hyc
      · exact ⟨(μ, false), mem_univ _, by simp [hyc]⟩
      · exact ⟨(μ, true), mem_univ _, by simp [hyc]⟩
  have hx : ∑ c, |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| ≤
      √(2 * Fintype.card ι : ℝ) * √((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) := by
    have hsub : ∑ c ∈ T, |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| =
        ∑ c, |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| :=
      sum_subset (subset_univ T) fun c _ hc ↦ by rw [hxT c hc, abs_zero]
    rw [← hsub, ← Real.sqrt_mul (by positivity)]
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    calc (∑ c ∈ T, |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c|) ^ 2
        ≤ #T * ∑ c ∈ T, |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ 2 * Fintype.card ι * ((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) := by
          refine mul_le_mul hTc ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
          simp only [sq_abs]
          refine (sum_le_sum_of_subset_of_nonneg (subset_univ T)
            fun _ _ _ ↦ sq_nonneg _).trans ?_
          have h := sum_sq_torusLineAverage_le (L := L) (N := N) fun l ↦ sliceBasis N b l Υ
          rwa [hv1, mul_one] at h
  have hCE : ∀ l, (sliceCoordinate ι L N * sliceBasis N b) l Υ = sliceBasis N b l Υ -
      (L : ℝ) ^ Fintype.card ι / L * ∑ c, centralLift ι L N l c *
        torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c := fun l ↦ by
    rw [sliceCoordinate_eq hL, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    refine congrArg (fun t ↦ sliceBasis N b l Υ - (L : ℝ) ^ Fintype.card ι / L * t)
      (sum_congr rfl fun c _ ↦ ?_)
    rw [← LinearMap.toMatrix'_mulVec, mulVec, dotProduct, Matrix.mul_apply]
  have h0 : ∀ l c, 0 ≤ centralLift ι L N l c := fun l c ↦ by
    unfold centralLift; split_ifs <;> norm_num
  have hlift : ∑ l, |∑ c, centralLift ι L N l c *
      torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| ≤
      ∑ c, |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| := by
    calc _ ≤ ∑ l, ∑ c, centralLift ι L N l c *
          |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| :=
          sum_le_sum fun l _ ↦ (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl
            fun c _ ↦ by rw [abs_mul, abs_of_nonneg (h0 l c)]))
      _ = ∑ c, (∑ l, centralLift ι L N l c) *
          |torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c| := by
          rw [sum_comm]; simp only [sum_mul]
      _ = _ := sum_congr rfl fun c _ ↦ by simp [centralLift]
  have hs : (0 : ℝ) ≤ (L : ℝ) ^ Fintype.card ι / L := by positivity
  have hs2 : (L : ℝ) ^ Fintype.card ι / L * √((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹) =
      √((L : ℝ) ^ Fintype.card ι) := by
    rw [← Real.sqrt_sq hs, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    field_simp
  calc ∑ l, |(sliceCoordinate ι L N * sliceBasis N b) l Υ|
      ≤ ∑ l, (|sliceBasis N b l Υ| + (L : ℝ) ^ Fintype.card ι / L * |∑ c, centralLift ι L N l c *
          torusLineAverage L N (fun l ↦ sliceBasis N b l Υ) c|) :=
        sum_le_sum fun l _ ↦ by
          rw [hCE]
          exact (abs_sub _ _).trans (le_of_eq (by rw [abs_mul, abs_of_nonneg hs]))
    _ ≤ √(Fintype.card ι * (L : ℝ) ^ Fintype.card ι) + (L : ℝ) ^ Fintype.card ι / L *
          (√(2 * Fintype.card ι : ℝ) * √((L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹)) := by
        rw [sum_add_distrib, ← mul_sum]
        exact add_le_add hE (mul_le_mul_of_nonneg_left (hlift.trans hx) hs)
    _ = _ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_left_comm, hs2]
        ring

/-- **Bounds for `C`** (QED3 `31a47c5`, Proposition `prop:coordinate-size-locality`,
L5516–5537: eq:photon-coordinate-estimates, the `ℓ¹` bound of a basis image and
eq:photon-coordinate-support), `d = 3`, odd `L`, `ℓ = L N`, in the orthonormal basis
`E = sliceBasis N b` of `V_k` (`lineFluctuationSpace_eq_range`; every orthonormal basis `b` of
`ker τ_0`): every `z ∈ V_k` has `‖z‖₂ ≤ ‖C z‖₂ ≤ √(5L³) ‖z‖₂` and
`‖C z‖_∞ ≤ 3 L^{9/2} max_Υ |z_Υ|`, `z_Υ = (Eᵀ z)(Υ)` (`‖·‖` on functions is the sup norm); every
basis vector `Υ` has `∑_b |(C Υ)(b)| ≤ 14 L^{3/2}`, and `d(b, b') ≤ L` in the periodic sup
distance of the initial sites for `b ∈ supp C Υ`, `b' ∈ supp Υ`. The constants do not depend on
`N`; the source's `L ≥ 5` is not needed. -/
theorem coordinate_size_locality (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) :
    (∀ z ∈ lineFluctuationSpace (Fin 3) L N,
      √(∑ l, z l ^ 2) ≤ √(∑ l, (sliceCoordinate (Fin 3) L N *ᵥ z) l ^ 2) ∧
      √(∑ l, (sliceCoordinate (Fin 3) L N *ᵥ z) l ^ 2) ≤
        √(5 * (L : ℝ) ^ 3) * √(∑ l, z l ^ 2) ∧
      ‖sliceCoordinate (Fin 3) L N *ᵥ z‖ ≤
        3 * (L : ℝ) ^ (9 / 2 : ℝ) * ‖(sliceBasis N b)ᵀ *ᵥ z‖) ∧
    ∀ Υ, ∑ l, |(sliceCoordinate (Fin 3) L N * sliceBasis N b) l Υ| ≤
        14 * (L : ℝ) ^ (3 / 2 : ℝ) ∧
      ∀ l l', (sliceCoordinate (Fin 3) L N * sliceBasis N b) l Υ ≠ 0 →
        sliceBasis N b l' Υ ≠ 0 → ZMod.torusSupDist l.site l'.site ≤ L := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL.pos
  refine ⟨fun z hz ↦ ?_, fun Υ ↦ ⟨?_, fun l l' h h' ↦
    torusSupDist_le_of_sliceCoordinate_mul_sliceBasis_ne_zero hL b h h'⟩⟩
  · obtain ⟨hc, hτ⟩ := mem_lineFluctuationSpace.1 hz
    refine ⟨Real.sqrt_le_sqrt (sum_sq_le_sum_sq_sliceCoordinate_mulVec hL hc), ?_, ?_⟩
    · rw [← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ((sum_sq_sliceCoordinate_mulVec_le hL hc).trans ?_)
      rw [Fintype.card_fin]
      have h3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ hL1
      exact mul_le_mul_of_nonneg_right (by linarith) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hzE : sliceCoordinate (Fin 3) L N *ᵥ z =
          (sliceCoordinate (Fin 3) L N * sliceBasis N b) *ᵥ ((sliceBasis N b)ᵀ *ᵥ z) := by
        rw [← mulVec_mulVec, sliceBasis_mulVec_transpose_mulVec_eq hL,
          (sliceProjection_mulVec_eq_self_iff hL z).2 ⟨hc, hτ⟩]
      rw [hzE]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
      rw [Real.norm_eq_abs, mulVec, dotProduct]
      calc |∑ Υ, (sliceCoordinate (Fin 3) L N * sliceBasis N b) l Υ *
            ((sliceBasis N b)ᵀ *ᵥ z) Υ|
          ≤ ∑ Υ, |(sliceCoordinate (Fin 3) L N * sliceBasis N b) l Υ| *
              ‖(sliceBasis N b)ᵀ *ᵥ z‖ :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Υ _ ↦ by
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                (by simpa using norm_le_pi_norm ((sliceBasis N b)ᵀ *ᵥ z) Υ) (abs_nonneg _))
        _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right
              (sum_abs_sliceCoordinate_mul_sliceBasis_apply_le_fin_three hL b l) (norm_nonneg _)
  · refine (sum_abs_sliceCoordinate_mul_sliceBasis_le hL b Υ).trans ?_
    have h32 : (L : ℝ) ^ (3 / 2 : ℝ) = √((L : ℝ) ^ 3) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    rw [Fintype.card_fin, h32]
    refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h3 : √((3 : ℕ) : ℝ) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have h6 : √(2 * ((3 : ℕ) : ℝ)) ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    linarith

end Locality

end LatticeGauge.Abelian
