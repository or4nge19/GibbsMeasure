/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverse
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.NeumannComposite
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchField

/-!
# Support, norms and curved perturbation of the flat mixed right inverse

For a domain sequence `Ω` and its retained bonds, the face field `J` of retained data
(`structureFaceFieldC`), the defect `E = Q J - I` (`structureFaceDefectC`) and the flat mixed
right inverse `R = J (I - E)` (`structureRightInverseC`) of `LargeField/MixedRightInverse`.
Research source: RS18 round 5, §§17.1, 18.1–18.4 (`codex/research/rs18/solution-r5.md`).

* **One depth at each link (R5.9).** The face field of retained data of the level `j` vanishes
  off the fine links whose larger end-point layer is `K - j`
  (`levelFaceFieldC_apply_eq_zero_of_max_layer_ne`), so `J b` is a single face field at each
  link (`structureFaceFieldC_apply_eq`).
* **The fixed exterior.** A face link of a retained bond has an end point in `Ω₀`
  (`mem_zero_of_face`); `J b` and `R b` vanish on the links with no end point in `Ω₀`
  (`structureFaceFieldC_apply_eq_zero_of_notMem`, `structureRightInverseC_apply_eq_zero_of_notMem`).
* **(R5.10)** `‖J b‖ ≤ ‖b‖` (`norm_structureFaceFieldC_le`).
* **(R5.13)** On a retained bond of level `i < K` the defect is the one-step average of the
  next finer data, `E b = Q (I_{i+1} b_{i+1})`, and `E b = 0` at the finest level
  (`structureFaceDefectC_castSucc_apply`, `structureFaceDefectC_last_apply`); hence
  `‖E b‖ ≤ 4 (d + 1) L ‖b‖` (`norm_structureFaceDefectC_le`).
* **(R5.14)** `‖R b‖ ≤ (1 + 4 (d + 1) L) ‖b‖` (`norm_structureRightInverseC_le`). RS18 states
  `1 + C_Q` with `C_Q = 6 m`, `m = 2 (d + 1) L`, from (R4.24); the one-step bound
  `norm_linearAverageC_le` gives `C_Q = 2 m`, which implies it (for `d = 4`, (R5.31):
  `1 + 20 L ≤ 1 + 60 L`).
* **`R` as a continuous linear map**: `structureFaceFieldCLM`, `structureRightInverseCLM`, with
  `Q ∘ R = 1` (`fderiv_structureLogC_comp_structureRightInverseCLM`) and
  `‖R‖ ≤ 1 + 4 (d + 1) L` (`norm_structureRightInverseCLM_le`), the input `R` of the saddle
  inverse `ContinuousLinearMap.saddleSol` (R5.24).
* **(R5.16), the curved-background inverse.** For the derivative `Q_Z` of the same constraint
  family at a field `Z`, with `δ = ‖(Q_Z - Q) R‖ < 1`, `R_Z = R (1 + (Q_Z - Q) R)⁻¹` has
  `Q_Z R_Z = 1` and `‖R_Z‖ ≤ (1 + 4 (d + 1) L) / (1 - δ)`
  (`fderiv_structureLogC_comp_ringInverse`), from the abstract
  `ContinuousLinearMap.comp_comp_ringInverse_one_add_sub_comp`. Its range lies in that of `R`.
* **(R5.2), the row count.** For separation `ϱ ≥ L`, at most `4 d` pairs `(i, c)`, `c` a
  retained bond of level `i`, have a given fine site in an end-point block of `c`
  (`card_sigma_filter_retainedBonds_le`); at most `2 d` links of a torus have a given end point
  (`card_filter_eq_site_or_eq_target_le`). By `towerIndex_mem_of_mem_levelReadLinks` the rows
  whose read cone contains a link `e` are among those for the site of `e`.

* **(R5.15), the face-count transpose bound.** With the face-count weight
  `p_l = L^{-(d-1) r(l)}` (`faceCountWeight`, `r(l)` the larger layer of the end points of `l`):
  a block has `L^{d-1}` sites at a given offset
  (`card_filter_torusBlockIndex_eq_and_torusBlockOffset_eq_le`), so the face field from the level
  `j` multiplies the `ℓ¹` mass by at most
  `L^{(d-1)(K-j)}` (`sum_norm_faceFieldC_le`, `sum_norm_levelFaceFieldC_le`) and
  `∑_l p_l ‖J b l‖ ≤ ∑_{j,c} ‖b_j c‖` (`sum_faceCountWeight_mul_norm_structureFaceFieldC_le`).
  Paths from distinct base points read a link once per step (`sum_sum_norm_pathGens_le`), so the
  one-step average has column sums `≤ d · 4 (d + 1) L` (`sum_norm_linearAverageC_le`), and so has
  `E` (`sum_sum_norm_structureFaceDefectC_le`). Hence
  `∑_l p_l ‖R b l‖ ≤ (1 + d · 4 (d + 1) L) ∑_{j,c} ‖b_j c‖`
  (`sum_faceCountWeight_mul_norm_structureRightInverseC_le`); RS18 states `1 + 2 d C_Q`,
  `C_Q = 6 m`, which this implies.

* **The multiscale coordinate axial slice** (RS18 §18.3). `R b` vanishes on a fine link whose end
  points lie in one block of the level of its depth (`N > 1`;
  `structureRightInverseC_apply_eq_zero_of_towerIndex_eq`), in particular on the internal links
  of a block of side `L^t` in the layer `t` stratum
  (`structureRightInverseC_apply_eq_zero_of_layer_eq`): the face links cross block faces.

* **The weighted Hilbert bound** (RS18 §18.3). The linearised average has the real kernel
  `λ(c, l) = Q_ab(δ_l)(c)` (`linearAverageC_apply_eq_sum`) with row sums `≤ C_r = 2 (2 d L + 2 L)`
  and column sums `≤ d C_r` (`sum_abs_torusBlockAverage_single_le`,
  `sum_abs_torusBlockAverage_single_coarse_le`), hence the Schur bound
  `∑_c ‖Q h c‖² ≤ C_r · d C_r ∑_l ‖h l‖²` (`sum_norm_sq_linearAverageC_le`); the face field
  commutes with maps fixing `0` (`map_levelFaceFieldC`), so `∑_l p_l ‖J b l‖² ≤ ∑ ‖b‖²`
  (`sum_faceCountWeight_mul_norm_sq_structureFaceFieldC_le`). With
  `sum_sum_norm_sq_structureFaceDefectC_le` and Minkowski:
  `∑_l p_l ‖R b l‖² ≤ (1 + √(C_r · d C_r))² ∑ ‖b‖²`
  (`sum_faceCountWeight_mul_norm_sq_structureRightInverseC_le`), which implies RS18's
  `(1 + C_Q)(1 + 2 d C_Q)` with `C_Q = C_r` (`…_le_one_add_mul`).

* **The face-count weights against the physical scale** (RS18 §18.3: "replacing them by physical
  weights requires a separate comparison"). With the multiscale scale `sc = L^{-j}` on `Ω_j`
  (`sc(x) = (layerScale L K Ω x)⁻¹`, whose curl-aware scaling has the link weights `L^{j(x)}`,
  `curlScaling_layerScale_inv_weight`), `L^{-(d-1)} sc(x)^{d-1} ≤ p_l ≤ sc(x)^{d-1}` at the base
  site `x` of `l` (`faceCountWeight_le_layerScale_inv_pow`, and for a domain sequence with
  `ϱ ≥ 1`, whose layers jump by at most one along a link,
  `layerScale_inv_pow_le_faceCountWeight`).

* **The face-count weights are the mesh weights of the physical current** (RS18 r6 §24.3,
  (R6.16)): `p_l = (L^{-r(l)})^{d-1}` with `L^{-r(l)}` the spacing at which the small-field set
  on domains reads the current at `l` (`faceCountWeight_eq_levelSpacing_linkLayer_pow`); so that
  mesh weight lies within the factor `L^{d-1}` of `sc(x)^{d-1}` at the base site.

**Not in this file** (owed, RS18 §21.1 A1a, lane W118): the uniform smallness of `δ` on the
adapted backgrounds (A1c, PARTIAL in RS18: the localisation of
`norm_stepAverageDeriv_frameFaceField_sub_le` to the face-frame readers and the summable defects
`∑ θ_j ≤ σ`; the full-torus curved inverse (R5.17)–(R5.23) is not formalised either).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The support of the face field of retained data -/

section Support

variable {A : Type*} [CStarAlgebra A] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **A face link of a retained bond has an end point in `Ω₀`**: the end point in the block of the
end point of the bond lying in `Λ_{K-j}`. -/
theorem mem_zero_of_face (hΩ : IsDomainSequence L N K M ϱ Ω) {j : Fin (K + 1)}
    {c : LatticeLink (ι → ZMod (towerSize L N j)) ι} (hc : c ∈ retainedBonds L N K Ω j)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (h₁ : towerIndex L N K j l.site = c.site)
    (h₂ : towerIndex L N K j (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :
    l.site ∈ Ω 0 ∨ l.site + Pi.single l.dir 1 ∈ Ω 0 := by
  have hjK : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
  obtain ⟨hs | hs, -, -⟩ := (mem_retainedBonds).1 hc
  · exact Or.inl ((mem_levelSites_towerIndex_iff hΩ hjK _).1 (by rw [h₁]; exact hs)).1
  · exact Or.inr ((mem_levelSites_towerIndex_iff hΩ hjK _).1 (by rw [h₂]; exact hs)).1

/-- **(R5.9), the face field of retained data of the level `j` lives at the depth `K - j`**: it
vanishes on a fine link the larger layer of whose end points is not `K - j`. -/
theorem levelFaceFieldC_apply_eq_zero_of_max_layer_ne (hΩ : IsDomainSequence L N K M ϱ Ω)
    {j : Fin (K + 1)} {B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A}
    (hB : ∀ c, c ∉ retainedBonds L N K Ω j → B c = 0)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : max (Multiscale.layer K Ω l.site) (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)) ≠
      K - j) :
    levelFaceFieldC A L N K j B l = 0 := by
  rcases levelFaceFieldC_apply_eq_zero_or K j B l with h | ⟨h, hcross⟩
  · exact h
  · rw [h]
    by_cases hc : (⟨towerIndex L N K j l.site, l.dir⟩ : LatticeLink _ ι) ∈ retainedBonds L N K Ω j
    · exact absurd (max_layer_eq_of_face hΩ hc rfl hcross) hl
    · exact hB _ hc

/-- **The face field of retained data vanishes on the fixed exterior**: on the fine links with no
end point in `Ω₀`. -/
theorem levelFaceFieldC_apply_eq_zero_of_notMem (hΩ : IsDomainSequence L N K M ϱ Ω)
    {j : Fin (K + 1)} {B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A}
    (hB : ∀ c, c ∉ retainedBonds L N K Ω j → B c = 0)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (h₁ : l.site ∉ Ω 0)
    (h₂ : l.site + Pi.single l.dir 1 ∉ Ω 0) :
    levelFaceFieldC A L N K j B l = 0 := by
  rcases levelFaceFieldC_apply_eq_zero_or K j B l with h | ⟨h, hcross⟩
  · exact h
  · rw [h]
    by_cases hc : (⟨towerIndex L N K j l.site, l.dir⟩ : LatticeLink _ ι) ∈ retainedBonds L N K Ω j
    · rcases mem_zero_of_face hΩ hc rfl hcross with h | h
      exacts [absurd h h₁, absurd h h₂]
    · exact hB _ hc

/-- **(R5.9), one depth at each link**: on a fine link `l`, `J b` is the face field of the data of
the level `j` with `K - j` the larger layer of the end points of `l`. -/
theorem structureFaceFieldC_apply_eq (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) {j : Fin (K + 1)}
    (hj : (j : ℕ) = K - max (Multiscale.layer K Ω l.site)
      (Multiscale.layer K Ω (l.site + Pi.single l.dir 1))) :
    structureFaceFieldC A L N K (retainedBonds L N K Ω) b l =
      levelFaceFieldC A L N K j
        (fun c ↦ if hc : c ∈ retainedBonds L N K Ω j then b j ⟨c, hc⟩ else 0) l := by
  simp only [structureFaceFieldC, Finset.sum_apply]
  refine Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
  refine levelFaceFieldC_apply_eq_zero_of_max_layer_ne hΩ (fun c hc ↦ dite_eq_right hc)
    fun h ↦ hj' ?_
  have := Multiscale.layer_le K Ω l.site
  have := Multiscale.layer_le K Ω (l.site + Pi.single l.dir 1)
  have := j'.2
  apply Fin.ext
  omega

/-- **The fixed exterior** (RS18 §18.1): `J b` vanishes on the fine links with no end point in
`Ω₀`. -/
theorem structureFaceFieldC_apply_eq_zero_of_notMem (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (h₁ : l.site ∉ Ω 0)
    (h₂ : l.site + Pi.single l.dir 1 ∉ Ω 0) :
    structureFaceFieldC A L N K (retainedBonds L N K Ω) b l = 0 := by
  simp only [structureFaceFieldC, Finset.sum_apply]
  exact Finset.sum_eq_zero fun j _ ↦
    levelFaceFieldC_apply_eq_zero_of_notMem hΩ (fun c hc ↦ dite_eq_right hc) h₁ h₂

/-- **The flat mixed right inverse respects the fixed exterior**: `R b` vanishes on the fine links
with no end point in `Ω₀`. -/
theorem structureRightInverseC_apply_eq_zero_of_notMem (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} (h₁ : l.site ∉ Ω 0)
    (h₂ : l.site + Pi.single l.dir 1 ∉ Ω 0) :
    structureRightInverseC A L N K (retainedBonds L N K Ω) b l = 0 :=
  structureFaceFieldC_apply_eq_zero_of_notMem hΩ _ h₁ h₂

/-- **(R5.10)**, `‖J‖_{∞→∞} ≤ 1`, at a link. -/
theorem norm_structureFaceFieldC_apply_le (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ‖structureFaceFieldC A L N K (retainedBonds L N K Ω) b l‖ ≤ ‖b‖ := by
  rw [structureFaceFieldC_apply_eq hΩ b l (j := ⟨K - max (Multiscale.layer K Ω l.site)
    (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)), by omega⟩) rfl]
  refine (norm_levelFaceFieldC_apply_le K _ _ l).trans
    ((pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun c ↦ ?_)
  split_ifs with hc
  · exact (norm_le_pi_norm (b _) ⟨c, hc⟩).trans (norm_le_pi_norm b _)
  · rw [norm_zero]
    exact norm_nonneg _

/-- **(R5.10)**, `‖J‖_{∞→∞} ≤ 1`. -/
theorem norm_structureFaceFieldC_le (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ‖structureFaceFieldC A L N K (retainedBonds L N K Ω) b‖ ≤ ‖b‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun l ↦ norm_structureFaceFieldC_apply_le hΩ b l

omit [Fintype ι] in
/-- **The face field vanishes inside a block** (RS18 §18.3): if the end points of a fine link `l`
lie in one block of the level `j` and the coarse torus has more than one cell per axis, the face
field from the level `j` vanishes on `l`; its face links cross a face of the blocks. -/
theorem levelFaceFieldC_apply_eq_zero_of_towerIndex_eq (hN : 1 < N) {j : Fin (K + 1)}
    (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : towerIndex L N K j (l.site + Pi.single l.dir 1) = towerIndex L N K j l.site) :
    levelFaceFieldC A L N K j B l = 0 := by
  rcases levelFaceFieldC_apply_eq_zero_or K j B l with h | ⟨-, hcross⟩
  · exact h
  · exfalso
    have : Fact (1 < towerSize L N j) := ⟨lt_of_lt_of_le hN (by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))⟩
    have h1 := congrFun (hl.symm.trans hcross) l.dir
    simp at h1

/-- **The flat mixed right inverse vanishes inside the blocks of its depth** (RS18 §18.3, the
multiscale coordinate axial slice): if the end points of a fine link `l` lie in one block of the
level `j = K - r(l)`, `r(l)` the larger layer of its end points, then `R b l = 0` (`N > 1`). In
particular `R` vanishes on the internal links, hence on the internal axial-tree edges, of a block
of side `L^t` in the layer `t` stratum (`structureRightInverseC_apply_eq_zero_of_layer_eq`). -/
theorem structureRightInverseC_apply_eq_zero_of_towerIndex_eq (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hN : 1 < N) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} {j : Fin (K + 1)}
    (hj : (j : ℕ) = K - max (Multiscale.layer K Ω l.site)
      (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)))
    (hl : towerIndex L N K j (l.site + Pi.single l.dir 1) = towerIndex L N K j l.site) :
    structureRightInverseC A L N K (retainedBonds L N K Ω) b l = 0 := by
  unfold structureRightInverseC
  rw [structureFaceFieldC_apply_eq hΩ _ l hj]
  exact levelFaceFieldC_apply_eq_zero_of_towerIndex_eq hN _ hl

/-- **The flat mixed right inverse vanishes on the internal links of a block in its stratum**
(RS18 §18.3): if both end points of a fine link `l` have layer `t ≤ K` and lie in one block of
side `L^t` (the level `K - t`), then `R b l = 0` (`N > 1`). -/
theorem structureRightInverseC_apply_eq_zero_of_layer_eq (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hN : 1 < N) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} {t : ℕ} (ht : t ≤ K)
    (h₁ : Multiscale.layer K Ω l.site = t)
    (h₂ : Multiscale.layer K Ω (l.site + Pi.single l.dir 1) = t)
    (hl : towerIndex L N K (K - t) (l.site + Pi.single l.dir 1) =
      towerIndex L N K (K - t) l.site) :
    structureRightInverseC A L N K (retainedBonds L N K Ω) b l = 0 :=
  structureRightInverseC_apply_eq_zero_of_towerIndex_eq (j := ⟨K - t, by omega⟩) hΩ hN b
    (by simp [h₁, h₂]) hl

end Support

/-! ### The defect and the sup bound (R5.13)–(R5.14) -/

section Defect

variable {A : Type*} [CStarAlgebra A] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **(R5.13), the defect is the one-step average of the next finer data**: for separation
`ϱ ≥ L`, on a retained bond of level `i < K`, `E b = Q (I_{i+1} b_{i+1})`, `Q` the one-step
linearised average `linearAverageC` and `I_{i+1}` the extension by zero. -/
theorem structureFaceDefectC_castSucc_apply (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (i : Fin K)
    (c : retainedBonds L N K Ω i.castSucc) :
    structureFaceDefectC A L N K (retainedBonds L N K Ω) b i.castSucc c =
      linearAverageC L (towerSize L N i)
        (fun c' : LatticeLink (ι → ZMod (towerSize L N i.succ)) ι ↦
          if hc' : c' ∈ retainedBonds L N K Ω i.succ then b i.succ ⟨c', hc'⟩ else 0) c.1 := by
  rw [structureFaceDefectC_apply, Finset.sum_eq_single i.succ]
  · rw [levelLinearAverageC_castSucc, levelLinearAverageC_levelFaceFieldC]
  · intro j hj hji
    refine levelLinearAverageC_levelFaceFieldC_eq_zero hΩ hϱ
      (fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)) (fun h ↦ hji (Fin.ext ?_)) c.2
      fun c' hc' ↦ dite_eq_right hc'
    simpa using h
  · exact fun h ↦ absurd (Finset.mem_erase.2 ⟨ne_of_gt Fin.castSucc_lt_succ, mem_univ _⟩) h

/-- **The defect vanishes at the finest level**: for separation `ϱ ≥ L`. -/
theorem structureFaceDefectC_last_apply (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (c : retainedBonds L N K Ω (Fin.last K)) :
    structureFaceDefectC A L N K (retainedBonds L N K Ω) b (Fin.last K) c = 0 := by
  rw [structureFaceDefectC_apply]
  refine Finset.sum_eq_zero fun j hj ↦ levelLinearAverageC_levelFaceFieldC_eq_zero hΩ hϱ
    (fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)) ?_ c.2 fun c' hc' ↦ dite_eq_right hc'
  have := j.2
  simp only [Fin.val_last]
  omega

/-- **The row bound of the defect**: for separation `ϱ ≥ L`, `‖E b‖ ≤ 4 (d + 1) L ‖b‖`, from
(R5.13) and the one-step bound `norm_linearAverageC_le`. -/
theorem norm_structureFaceDefectC_le (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ‖structureFaceDefectC A L N K (retainedBonds L N K Ω) b‖ ≤
      4 * (Fintype.card ι + 1) * L * ‖b‖ := by
  have hC : 0 ≤ 4 * ((Fintype.card ι : ℝ) + 1) * L * ‖b‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ (pi_norm_le_iff_of_nonneg hC).2 ?_
  refine Fin.lastCases (fun c ↦ ?_) (fun i c ↦ ?_) i
  · rw [structureFaceDefectC_last_apply hΩ hϱ b c, norm_zero]
    exact hC
  · rw [structureFaceDefectC_castSucc_apply hΩ hϱ b i c]
    refine (norm_linearAverageC_le _ _ (norm_nonneg b) fun l _ ↦ ?_).trans (le_of_eq (by ring))
    split_ifs with hc'
    · exact (norm_le_pi_norm (b i.succ) ⟨l, hc'⟩).trans (norm_le_pi_norm b _)
    · rw [norm_zero]
      exact norm_nonneg _

/-- **(R5.14)**, `‖R‖_{∞→∞} ≤ 1 + C_Q`, with `C_Q = 4 (d + 1) L` (RS18: `6 m`,
`m = 2 (d + 1) L`): for separation `ϱ ≥ L`, `‖R b‖ ≤ (1 + 4 (d + 1) L) ‖b‖`. -/
theorem norm_structureRightInverseC_le (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ‖structureRightInverseC A L N K (retainedBonds L N K Ω) b‖ ≤
      (1 + 4 * (Fintype.card ι + 1) * L) * ‖b‖ := by
  refine (norm_structureFaceFieldC_le hΩ _).trans ((norm_sub_le _ _).trans ?_)
  have := norm_structureFaceDefectC_le hΩ hϱ b
  linarith

end Defect

/-! ### The right inverse as a continuous linear map; the curved background (R5.16) -/

section CLM

variable {A : Type*} [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N]

variable (A L N K) in
/-- **The face field of retained data as a continuous linear map** (`structureFaceFieldC`). -/
noncomputable def structureFaceFieldCLM
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    ((j : Fin (K + 1)) → R j → A) →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A :=
  LinearMap.mkContinuous
    { toFun := structureFaceFieldC A L N K R
      map_add' := fun b b' ↦ by
        simp only [structureFaceFieldC, ← Finset.sum_add_distrib, ← levelFaceFieldC_add]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (funext fun c ↦ ?_)
        by_cases hc : c ∈ R j <;> simp [hc]
      map_smul' := fun a b ↦ by
        simp only [structureFaceFieldC, Finset.smul_sum, ← levelFaceFieldC_smul,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (funext fun c ↦ ?_)
        by_cases hc : c ∈ R j <;> simp [hc] }
    (K + 1) fun b ↦ by
      have hj (j : Fin (K + 1)) : ‖levelFaceFieldC A L N K j
          (fun c ↦ if hc : c ∈ R j then b j ⟨c, hc⟩ else 0)‖ ≤ ‖b‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun l ↦
          (norm_levelFaceFieldC_apply_le K j _ l).trans
            ((pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun c ↦ ?_)
        split_ifs with hc
        · exact (norm_le_pi_norm (b j) ⟨c, hc⟩).trans (norm_le_pi_norm b _)
        · rw [norm_zero]
          exact norm_nonneg _
      change ‖structureFaceFieldC A L N K R b‖ ≤ _
      rw [structureFaceFieldC]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hj j).trans (le_of_eq ?_))
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

@[simp]
theorem structureFaceFieldCLM_apply
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b : (j : Fin (K + 1)) → R j → A) :
    structureFaceFieldCLM A L N K R b = structureFaceFieldC A L N K R b :=
  rfl

variable (A L N K) in
/-- **The flat mixed right inverse as a continuous linear map** (RS18 (R5.12)):
`R = J (I - E)`, `E = Q J - I`. -/
noncomputable def structureRightInverseCLM
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    ((j : Fin (K + 1)) → R j → A) →L[ℂ] LatticeLink (ι → ZMod (towerSize L N K)) ι → A :=
  structureFaceFieldCLM A L N K R ∘L (ContinuousLinearMap.id ℂ _ -
    (fderiv ℂ (structureLogC A L N K R) 0 ∘L structureFaceFieldCLM A L N K R -
      ContinuousLinearMap.id ℂ _))

@[simp]
theorem structureRightInverseCLM_apply
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b : (j : Fin (K + 1)) → R j → A) :
    structureRightInverseCLM A L N K R b = structureRightInverseC A L N K R b :=
  rfl

variable {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **(R5.12) as an operator identity**: for separation `ϱ ≥ L + d + 1`, `Q ∘ R = 1`. -/
theorem fderiv_structureLogC_comp_structureRightInverseCLM (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ) :
    fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) 0 ∘L
        structureRightInverseCLM A L N K (retainedBonds L N K Ω) =
      ContinuousLinearMap.id ℂ _ :=
  ContinuousLinearMap.ext fun b ↦ fderiv_structureLogC_structureRightInverseC hΩ hϱ b

/-- **(R5.14) for the operator norm**: for separation `ϱ ≥ L`, `‖R‖ ≤ 1 + 4 (d + 1) L`. -/
theorem norm_structureRightInverseCLM_le (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ) :
    ‖structureRightInverseCLM A L N K (retainedBonds L N K Ω)‖ ≤
      1 + 4 * (Fintype.card ι + 1) * L :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun b ↦
    norm_structureRightInverseC_le hΩ hϱ b

/-- **(R5.16), the curved-background mixed inverse**: for separation `ϱ ≥ L + d + 1` and a field
`Z`, let `Q_Z` be the derivative at `Z` of the constraint family of the retained bonds and
`δ = ‖(Q_Z - Q) R‖ < 1`. Then `R_Z = R (1 + (Q_Z - Q) R)⁻¹ = ∑_n R (-(Q_Z - Q) R)ⁿ` is a right
inverse of `Q_Z` with `‖R_Z‖ ≤ (1 + 4 (d + 1) L) / (1 - δ)`. -/
theorem fderiv_structureLogC_comp_ringInverse (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
    (h : ‖(fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) Z -
      fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) 0) ∘L
        structureRightInverseCLM A L N K (retainedBonds L N K Ω)‖ < 1) :
    fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) Z ∘L
        (structureRightInverseCLM A L N K (retainedBonds L N K Ω) ∘L Ring.inverse (1 +
          (fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) Z -
            fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) 0) ∘L
              structureRightInverseCLM A L N K (retainedBonds L N K Ω))) =
        ContinuousLinearMap.id ℂ _ ∧
      ‖structureRightInverseCLM A L N K (retainedBonds L N K Ω) ∘L Ring.inverse (1 +
          (fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) Z -
            fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) 0) ∘L
              structureRightInverseCLM A L N K (retainedBonds L N K Ω))‖ ≤
        (1 + 4 * (Fintype.card ι + 1) * L) / (1 - ‖(fderiv ℂ (structureLogC A L N K
          (retainedBonds L N K Ω)) Z - fderiv ℂ (structureLogC A L N K (retainedBonds L N K Ω)) 0)
            ∘L structureRightInverseCLM A L N K (retainedBonds L N K Ω)‖) := by
  have hϱL : (L : ℝ) ≤ ϱ := by
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  refine ⟨ContinuousLinearMap.comp_comp_ringInverse_one_add_sub_comp _ _ _
    (fderiv_structureLogC_comp_structureRightInverseCLM hΩ hϱ) h, ?_⟩
  exact (ContinuousLinearMap.hasSum_and_norm_comp_ringInverse_one_add_sub_comp_le _ _ _ h).2.trans
    (div_le_div_of_nonneg_right (norm_structureRightInverseCLM_le hΩ hϱL) (sub_pos.2 h).le)

end CLM

/-! ### The rows seeing a fine site (R5.2) -/

section Count

variable {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **At most `2 d` links of a torus have a given end point** `q`: the links `(q, μ)` and
`(q - e_μ, μ)`. -/
theorem card_filter_eq_site_or_eq_target_le {n : ℕ} [NeZero n] (q : ι → ZMod n) :
    (univ.filter fun c : LatticeLink (ι → ZMod n) ι ↦
      q = c.site ∨ q = c.site + Pi.single c.dir 1).card ≤ 2 * Fintype.card ι := by
  classical
  calc _ ≤ (univ.image fun p : ι × Bool ↦
        (⟨if p.2 then q else q - Pi.single p.1 1, p.1⟩ : LatticeLink (ι → ZMod n) ι)).card := by
        refine card_le_card fun c hc ↦ ?_
        obtain ⟨s, μ⟩ := c
        rcases (mem_filter.1 hc).2 with h | h
        · exact mem_image.2 ⟨(μ, true), mem_univ _, by simp [h]⟩
        · exact mem_image.2 ⟨(μ, false), mem_univ _, by simp [h]⟩
    _ ≤ (univ : Finset (ι × Bool)).card := card_image_le
    _ = 2 * Fintype.card ι := by simp [mul_comm]

/-- **(R5.2), at most `4 d` retained rows see a fine site**: for separation `ϱ ≥ L`, at most
`4 d` pairs `(i, c)`, `c` a retained bond of level `i`, have the fine site `x` in an end-point
block of `c`. They have `K - i ∈ {r(x), r(x) + 1}` by (R5.1), and at each level at most `2 d`
bonds have the block of `x` as an end point. -/
theorem card_sigma_filter_retainedBonds_le (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (x : ι → ZMod (towerSize L N K)) :
    (univ.sigma fun i : Fin (K + 1) ↦ (retainedBonds L N K Ω i).filter fun c ↦
      towerIndex L N K i x = c.site ∨
        towerIndex L N K i x = c.site + Pi.single c.dir 1).card ≤ 4 * Fintype.card ι := by
  classical
  rw [card_sigma]
  have hrK := Multiscale.layer_le K Ω x
  set T : Finset (Fin (K + 1)) := {⟨K - Multiscale.layer K Ω x, by omega⟩,
    ⟨K - Multiscale.layer K Ω x - 1, by omega⟩} with hT
  have hzero (i : Fin (K + 1)) (hi : i ∉ T) :
      ((retainedBonds L N K Ω i).filter fun c ↦ towerIndex L N K i x = c.site ∨
        towerIndex L N K i x = c.site + Pi.single c.dir 1).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    intro c hc hx
    have a := layer_le_of_towerIndex_mem_retainedBonds hΩ hc hx
    have b := sub_le_layer_add_one_of_towerIndex_mem_retainedBonds hΩ hϱ hc hx
    have := i.2
    refine hi ?_
    simp only [hT, mem_insert, mem_singleton, Fin.ext_iff]
    omega
  rw [← sum_subset (subset_univ T) fun i _ hi ↦ hzero i hi]
  calc ∑ i ∈ T, _ ≤ ∑ _i ∈ T, 2 * Fintype.card ι := sum_le_sum fun i _ ↦
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans
          (card_filter_eq_site_or_eq_target_le (towerIndex L N K i x))
    _ = T.card * (2 * Fintype.card ι) := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * (2 * Fintype.card ι) := Nat.mul_le_mul_right _ ((card_insert_le _ _).trans (by simp))
    _ = 4 * Fintype.card ι := by ring

end Count

/-! ### Column sums of the one-step operators -/

section Column

variable {A : Type*} [CStarAlgebra A]

omit [LinearOrder ι] in
/-- **Paths from distinct base points read a link once per step**: for an injective family `f` of
base points, `∑_c ∑_{a ∈ pathGens h (f c) w} ‖a‖ ≤ |w| ∑_l ‖h l‖`. -/
theorem sum_sum_norm_pathGens_le {X C : Type*} [AddCommGroup X] [Fintype X] [Fintype C]
    (e : ι → X) (h : LatticeLink X ι → A) {f : C → X} (hf : Function.Injective f)
    (w : List (ι × Bool)) :
    ∑ c, ((pathGens e h (f c) w).map (‖·‖)).sum ≤ w.length * ∑ l, ‖h l‖ := by
  classical
  induction w generalizing f with
  | nil => simp
  | cons s w ih =>
    have hf' : Function.Injective fun c ↦ stepTarget e (f c) s := fun c c' hc ↦
      hf (by rcases s with ⟨μ, _ | _⟩ <;> simpa [stepTarget] using hc)
    have hlink : Function.Injective fun c ↦ stepLink e (f c) s := fun c c' hc ↦
      hf (by rcases s with ⟨μ, _ | _⟩ <;> simpa [stepLink] using congrArg LatticeLink.site hc)
    have hstep : ∑ c, ‖stepGen e h (f c) s‖ ≤ ∑ l, ‖h l‖ := by
      have heq : ∀ c, ‖stepGen e h (f c) s‖ = ‖h (stepLink e (f c) s)‖ := fun c ↦ by
        rcases s with ⟨μ, _ | _⟩ <;> simp [stepGen, stepLink, norm_smul, Complex.norm_I]
      simp only [heq]
      rw [← sum_image (f := fun l ↦ ‖h l‖) fun c _ c' _ hc ↦ hlink hc]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _
    simp only [pathGens_cons, List.map_cons, List.sum_cons, sum_add_distrib, List.length_cons]
    have := ih hf'
    push_cast
    linarith

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The column bound of the linearised average** (RS18 §18.2, "only the previous scale
contributes to a given output"): `∑_c ‖Q h c‖ ≤ d · 2 (2 d L + 2 L) ∑_l ‖h l‖`. A fine link is read
by the coarse bonds of the `d` directions, each through paths from the distinct block centres
(`sum_sum_norm_pathGens_le`); the row bound is `norm_linearAverageC_le`. -/
theorem sum_norm_linearAverageC_le (h : LatticeLink (ι → ZMod (L * N)) ι → A) :
    ∑ c, ‖linearAverageC L N h c‖ ≤
      Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L)) * ∑ l, ‖h l‖ := by
  set S := ∑ l, ‖h l‖
  set ℓ : ℝ := 2 * Fintype.card ι * L + 2 * L with hℓ
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ norm_nonneg _
  have hL0 : 0 < L := NeZero.pos L
  have hw0 (τ : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : 0 ≤ loopWeight L τ :=
    (loopWeight_pos hL0 τ).le
  have hP (w : List (ι × Bool)) := sum_sum_norm_pathGens_le (Pi.single · 1) h
    (Abelian.torusBlockCenter_injective (ι := ι) (L := L) (N := N)) w
  have hrow (c : LatticeLink (ι → ZMod N) ι) : ‖linearAverageC L N h c‖ ≤
      ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ * ((pathGens (Pi.single · 1) h
        (torusBlockCenter L N c.site) (blockLoopWord L c.dir τ.2.1 τ.2.2)).map (‖·‖)).sum +
      ((pathGens (Pi.single · 1) h (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true))).map (‖·‖)).sum := by
    simp only [linearAverageC, norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans
      (sum_le_sum fun τ _ ↦ ?_)) (List.norm_sum_le_sum_map_norm _))
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw0 τ)]
    exact mul_le_mul_of_nonneg_left (List.norm_sum_le_sum_map_norm _) (hw0 τ)
  rw [Abelian.sum_latticeLink_eq]
  calc ∑ μ, ∑ z, ‖linearAverageC L N h ⟨z, μ⟩‖
      ≤ ∑ _μ : ι, 2 * ℓ * S := sum_le_sum fun μ _ ↦ by
        refine (sum_le_sum fun z _ ↦ hrow ⟨z, μ⟩).trans ?_
        rw [sum_add_distrib, sum_comm]
        have hloop : ∑ τ ∈ loopIndex (ι := ι) L, ∑ z : ι → ZMod N, loopWeight L τ *
            ((pathGens (Pi.single · 1) h (torusBlockCenter L N z)
              (blockLoopWord L μ τ.2.1 τ.2.2)).map (‖·‖)).sum ≤ ℓ * S := by
          calc _ ≤ ∑ τ ∈ loopIndex (ι := ι) L, loopWeight L τ * (ℓ * S) := by
                refine sum_le_sum fun τ hτ ↦ ?_
                rw [← mul_sum]
                refine mul_le_mul_of_nonneg_left ((hP _).trans ?_) (hw0 τ)
                obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 hτ
                have := Abelian.length_blockLoopWord_le hn hΓ hΓ' μ
                exact mul_le_mul_of_nonneg_right (by rw [hℓ]; exact_mod_cast this) hS
            _ = ℓ * S := by rw [← sum_mul, sum_loopWeight hL0, one_mul]
        have hstr := hP (List.replicate L (μ, true))
        rw [List.length_replicate] at hstr
        have hLℓ : (L : ℝ) ≤ ℓ := by
          have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
          rw [hℓ]
          linarith
        have := mul_le_mul_of_nonneg_right hLℓ hS
        linarith
    _ = Fintype.card ι * (2 * ℓ) * S := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- **The kernel of the linearised average**: `Q h (c) = ∑_l λ(c, l) h(l)` with the real
coefficients `λ(c, l) = Q_ab(δ_l)(c)` of the abelian block average (`Abelian.torusBlockAverage`);
real functionals separate the points of `A` and `map_linearAverageC`. -/
theorem linearAverageC_apply_eq_sum (h : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) :
    linearAverageC L N h c =
      ∑ l, Abelian.torusBlockAverage L N (Pi.single l 1) c • h l := by
  classical
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun φ ↦ ?_
  rw [map_linearAverageC, map_sum]
  have e : (fun l ↦ φ (h l)) = ∑ l, φ (h l) • (Pi.single l 1 : LatticeLink _ ι → ℝ) := by
    funext l'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, map_smul, smul_eq_mul, mul_comm]

/-- **The pointwise majorant of the linearised average**: `‖Q h (c)‖ ≤ ∑_l |λ(c, l)| ‖h l‖`. -/
theorem norm_linearAverageC_apply_le_sum (h : LatticeLink (ι → ZMod (L * N)) ι → A)
    (c : LatticeLink (ι → ZMod N) ι) :
    ‖linearAverageC L N h c‖ ≤
      ∑ l, |Abelian.torusBlockAverage L N (Pi.single l 1) c| * ‖h l‖ := by
  rw [linearAverageC_apply_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]

/-- **The row sums of the kernel of the linearised average** (RS18 (R4.24) at zero):
`∑_l |λ(c, l)| ≤ 2 (2 d L + 2 L)`, from `norm_linearAverageC_le` at the signs of the kernel. -/
theorem sum_abs_torusBlockAverage_single_le (c : LatticeLink (ι → ZMod N) ι) :
    ∑ l, |Abelian.torusBlockAverage L N (Pi.single l 1) c| ≤
      2 * (2 * Fintype.card ι * L + 2 * L) := by
  classical
  set lam : LatticeLink (ι → ZMod (L * N)) ι → ℝ :=
    fun l ↦ Abelian.torusBlockAverage L N (Pi.single l 1) c
  set h : LatticeLink (ι → ZMod (L * N)) ι → ℂ := fun l ↦ if 0 ≤ lam l then 1 else -1
  have hh : ∀ l, ‖h l‖ ≤ 1 := fun l ↦ by simp only [h]; split_ifs <;> simp
  have key := norm_linearAverageC_le h c zero_le_one fun l _ ↦ hh l
  rw [linearAverageC_apply_eq_sum] at key
  have e : ∑ l, Abelian.torusBlockAverage L N (Pi.single l 1) c • h l =
      ((∑ l, |lam l| : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [h, lam]
    split_ifs with h0
    · rw [abs_of_nonneg h0]
      simp
    · rw [abs_of_neg (not_le.1 h0)]
      simp
  rw [e, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
    at key
  simpa using key

/-- **The column sums of the kernel of the linearised average** (RS18 §18.2):
`∑_c |λ(c, l)| ≤ d · 2 (2 d L + 2 L)`, from `sum_norm_linearAverageC_le` at `δ_l`. -/
theorem sum_abs_torusBlockAverage_single_coarse_le (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ∑ c, |Abelian.torusBlockAverage L N (Pi.single l 1) c| ≤
      Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L)) := by
  classical
  have key := sum_norm_linearAverageC_le (A := ℂ) (L := L) (N := N)
    (Pi.single l 1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ)
  have e : ∀ c, linearAverageC L N (Pi.single l 1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ) c =
      ((Abelian.torusBlockAverage L N (Pi.single l 1) c : ℝ) : ℂ) := fun c ↦ by
    rw [linearAverageC_apply_eq_sum, Finset.sum_eq_single l (fun l' _ hl' ↦ by
      simp [Pi.single_eq_of_ne hl']) (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp
  have e1 : ∑ l', ‖(Pi.single l 1 : LatticeLink (ι → ZMod (L * N)) ι → ℂ) l'‖ = 1 := by
    rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [Pi.single_eq_of_ne hl'])
      (fun h ↦ absurd (Finset.mem_univ l) h)]
    simp
  simp only [e, Complex.norm_real, Real.norm_eq_abs, e1, mul_one] at key
  exact key

/-- **The Schur test for the linearised average**: `∑_c ‖Q h (c)‖² ≤ d (2 (2 d L + 2 L))²
∑_l ‖h l‖²`, the row and column sums of its kernel (`Matrix.sum_norm_sq_mulVec_le_of_row_col_sum_le`
on `|λ|`). -/
theorem sum_norm_sq_linearAverageC_le (h : LatticeLink (ι → ZMod (L * N)) ι → A) :
    ∑ c, ‖linearAverageC L N h c‖ ^ 2 ≤
      2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) * ∑ l, ‖h l‖ ^ 2 := by
  classical
  set K : Matrix (LatticeLink (ι → ZMod N) ι) (LatticeLink (ι → ZMod (L * N)) ι) ℝ :=
    Matrix.of fun c l ↦ |Abelian.torusBlockAverage L N (Pi.single l 1) c|
  have hR0 : (0 : ℝ) ≤ 2 * (2 * Fintype.card ι * L + 2 * L) := by positivity
  have hS := Matrix.sum_norm_sq_mulVec_le_of_row_col_sum_le (A := K)
    (R := 2 * (2 * Fintype.card ι * L + 2 * L))
    (C := Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) hR0
    (fun c ↦ by simpa [K] using sum_abs_torusBlockAverage_single_le (L := L) (N := N) c)
    (fun l ↦ by simpa [K] using sum_abs_torusBlockAverage_single_coarse_le (L := L) (N := N) l)
    (fun l ↦ ‖h l‖)
  have hK : ∀ c, K.mulVec (fun l ↦ ‖h l‖) c =
      ∑ l, |Abelian.torusBlockAverage L N (Pi.single l 1) c| * ‖h l‖ := fun c ↦ by
    simp [K, Matrix.mulVec, dotProduct]
  simp only [hK, Real.norm_eq_abs, sq_abs, abs_norm] at hS
  refine le_trans (Finset.sum_le_sum fun c _ ↦ ?_) hS
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_linearAverageC_apply_le_sum h c) 2

end Column

/-! ### The face-link count -/

section FaceCount

variable {A : Type*} [CStarAlgebra A] {L N : ℕ} [NeZero L] [NeZero N]

/-- **A block has `L^{d-1}` sites at a given offset along `μ`.** -/
theorem card_filter_torusBlockIndex_eq_and_torusBlockOffset_eq_le (z : ι → ZMod N) (μ : ι) (o : ℤ) :
    #(univ.filter fun x : ι → ZMod (L * N) ↦
      torusBlockIndex L N x = z ∧ torusBlockOffset L N x μ = o) ≤ L ^ (Fintype.card ι - 1) := by
  set T : Finset (ι → ℤ) := Fintype.piFinset fun ν ↦
    if ν = μ then ({o} : Finset ℤ) else Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ))
  have hI : #(Ico (-((L / 2 : ℕ) : ℤ)) ((L : ℤ) - (L / 2 : ℕ))) = L := by
    rw [Int.card_Ico]
    omega
  have hT : #T = L ^ (Fintype.card ι - 1) := by
    rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ μ), ite_eq_left rfl,
      card_singleton, one_mul,
      prod_congr rfl fun ν hν ↦ by rw [ite_eq_right (ne_of_mem_erase hν), hI], prod_const,
      card_erase_of_mem (mem_univ _), card_univ]
  rw [← hT]
  refine card_le_card_of_injOn (torusBlockOffset L N) (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_
  · obtain ⟨-, hxo⟩ := (mem_filter.1 hx).2
    refine Fintype.mem_piFinset.2 fun ν ↦ ?_
    split_ifs with hν
    · rw [mem_singleton, hν, hxo]
    · have := Nat.mod_lt (x ν).val (NeZero.pos L)
      rw [mem_Ico]
      simp only [torusBlockOffset]
      omega
  · have hx1 := (mem_filter.1 (Finset.mem_coe.1 hx)).2.1
    have hy1 := (mem_filter.1 (Finset.mem_coe.1 hy)).2.1
    calc x = torusBlockCenter L N (torusBlockIndex L N x) +
          fun ν ↦ (torusBlockOffset L N x ν : ZMod (L * N)) :=
          (torusBlockCenter_torusBlockIndex_add_torusBlockOffset x).symm
      _ = torusBlockCenter L N (torusBlockIndex L N y) +
          fun ν ↦ (torusBlockOffset L N y ν : ZMod (L * N)) := by rw [hx1, hy1, hxy]
      _ = y := torusBlockCenter_torusBlockIndex_add_torusBlockOffset y

/-- **The face field multiplies the `ℓ¹` mass by the number `L^{d-1}` of face links**:
`∑_l ‖face B l‖ ≤ L^{d-1} ∑_c ‖B c‖`. -/
theorem sum_norm_faceFieldC_le (B : LatticeLink (ι → ZMod N) ι → A) :
    ∑ l, ‖faceFieldC L N B l‖ ≤ (L : ℝ) ^ (Fintype.card ι - 1) * ∑ c, ‖B c‖ := by
  classical
  rw [Abelian.sum_latticeLink_eq, Abelian.sum_latticeLink_eq, mul_sum]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [← sum_fiberwise univ (torusBlockIndex L N) fun x ↦ ‖faceFieldC L N B ⟨x, μ⟩‖, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  have h₁ : ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L N x = z), ‖faceFieldC L N B ⟨x, μ⟩‖ =
      ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L N x = z),
        if torusBlockOffset L N x μ = (L : ℤ) - (L / 2 : ℕ) - 1 then ‖B ⟨z, μ⟩‖ else 0 :=
    sum_congr rfl fun x hx ↦ by
      rw [faceFieldC, (mem_filter.1 hx).2]
      split_ifs <;> simp
  rw [h₁, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, filter_filter]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact_mod_cast card_filter_torusBlockIndex_eq_and_torusBlockOffset_eq_le z μ _

/-- **The face field from the level `j` multiplies the `ℓ¹` mass by `L^{(d-1)(k-j)}`.** -/
theorem sum_norm_levelFaceFieldC_le (k : ℕ) (j : Fin (k + 1))
    (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A) :
    ∑ l, ‖levelFaceFieldC A L N k j B l‖ ≤
      ((L : ℝ) ^ (Fintype.card ι - 1)) ^ (k - j) * ∑ c, ‖B c‖ := by
  induction k with
  | zero =>
    obtain rfl : j = Fin.last 0 := Fin.ext (Nat.lt_one_iff.1 j.2)
    rw [levelFaceFieldC_last]
    simp
  | succ k ih =>
    cases j using Fin.lastCases with
    | last =>
      rw [levelFaceFieldC_last]
      simp
    | cast i =>
      rw [levelFaceFieldC_succ_castSucc]
      refine (sum_norm_faceFieldC_le (N := towerSize L N k) _).trans ?_
      have hi := i.2
      have hpow : ((L : ℝ) ^ (Fintype.card ι - 1)) ^ (k + 1 - (i.castSucc : ℕ)) =
          (L : ℝ) ^ (Fintype.card ι - 1) * ((L : ℝ) ^ (Fintype.card ι - 1)) ^ (k - i) := by
        rw [Fin.val_castSucc, show k + 1 - (i : ℕ) = (k - i) + 1 by omega, pow_succ']
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih i B) (by positivity)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The face field commutes with maps fixing `0`**: `φ (face^{k-j} B (l)) = face^{k-j} (φ ∘ B)
(l)` for `φ : A → A'`, `φ 0 = 0` (the face field copies values or puts `0`). -/
theorem map_levelFaceFieldC {A' : Type*} [CStarAlgebra A'] (φ : A → A') (hφ : φ 0 = 0)
    (k : ℕ) (j : Fin (k + 1)) (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A)
    (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) :
    φ (levelFaceFieldC A L N k j B l) = levelFaceFieldC A' L N k j (fun c ↦ φ (B c)) l := by
  induction k with
  | zero =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i => exact i.elim0
  | succ k ih =>
    induction j using Fin.lastCases with
    | last => simp only [levelFaceFieldC_last]
    | cast i =>
      rw [levelFaceFieldC_succ_castSucc, levelFaceFieldC_succ_castSucc]
      simp only [faceFieldC]
      split_ifs
      · exact ih i B _
      · exact hφ

/-- **The face field in `ℓ²`**: `∑_l ‖face^{k-j} B (l)‖² ≤ L^{(d-1)(k-j)} ∑_c ‖B c‖²`
(`sum_norm_levelFaceFieldC_le` at `‖B‖²`, `map_levelFaceFieldC`). -/
theorem sum_norm_sq_levelFaceFieldC_le (k : ℕ) (j : Fin (k + 1))
    (B : LatticeLink (ι → ZMod (towerSize L N j)) ι → A) :
    ∑ l, ‖levelFaceFieldC A L N k j B l‖ ^ 2 ≤
      ((L : ℝ) ^ (Fintype.card ι - 1)) ^ (k - j) * ∑ c, ‖B c‖ ^ 2 := by
  have key := sum_norm_levelFaceFieldC_le (A := ℂ) k j fun c ↦ ((‖B c‖ ^ 2 : ℝ) : ℂ)
  have e : ∀ l, ‖levelFaceFieldC ℂ L N k j (fun c ↦ ((‖B c‖ ^ 2 : ℝ) : ℂ)) l‖ =
      ‖levelFaceFieldC A L N k j B l‖ ^ 2 := fun l ↦ by
    rw [← map_levelFaceFieldC (fun a : A ↦ ((‖a‖ ^ 2 : ℝ) : ℂ)) (by simp), Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
  simp only [e, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at key
  exact key

end FaceCount

/-! ### The face-count transpose bound (R5.15) -/

section Transpose

variable {A : Type*} [CStarAlgebra A] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

variable (L K) in
/-- **The face-count weight** `p_l = L^{-(d-1) r(l)}` of a fine link (RS18 §18.3), `r(l)` the
larger layer of its end points: the inverse of the number `L^{(d-1)(K-j)}` of the face links of a
retained bond of the level `j`, `K - j = r(l)` ((R5.9)). They are the `(d - 1)`-th powers of the
spacing at which the physical current reads `l` (`faceCountWeight_eq_levelSpacing_linkLayer_pow`,
RS18 r6 (R6.16)); they are not asserted to be the mesh weights of a Wilson Hessian. -/
noncomputable def faceCountWeight (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ℝ :=
  ((L : ℝ) ^ (Fintype.card ι - 1))⁻¹ ^
    max (Multiscale.layer K Ω l.site) (Multiscale.layer K Ω (l.site + Pi.single l.dir 1))

omit [NeZero L] [NeZero N] in
theorem faceCountWeight_nonneg (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : 0 ≤ faceCountWeight L K Ω l := by
  unfold faceCountWeight
  positivity

omit [NeZero N] in
/-- **The multiscale scale on the carrier objects** (`curlScaling`'s "on nested domains
`sc = L^{-j}` on `Ω_j`"): for `sc(x) = (layerScale L K Ω x)⁻¹ = L^{-j(x)}` the link weight of the
curl-aware scaling is `L^{j(x)}` at the base site. -/
theorem curlScaling_layerScale_inv_weight (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    (curlScaling (A := A) (Pi.single · 1) (fun x ↦ (Multiscale.layerScale L K Ω x)⁻¹)
      (fun x ↦ inv_pos.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) x))).weight
        l = Multiscale.layerScale L K Ω l.site :=
  inv_inv _

omit [NeZero N] in
/-- **The face-count weight is at most the physical scale to the power `d - 1`** (RS18 r5 §18.3,
"replacing them by physical weights requires a separate comparison"): with the multiscale scale
`sc(x) = L^{-j(x)}` (`curlScaling_layerScale_inv_weight`), `p_l ≤ sc(x)^{d-1}` at the base site
`x` of `l`, since `r(l) ≥ j(x)`. -/
theorem faceCountWeight_le_layerScale_inv_pow (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    faceCountWeight L K Ω l ≤ (Multiscale.layerScale L K Ω l.site)⁻¹ ^ (Fintype.card ι - 1) := by
  have hq0 : (0 : ℝ) ≤ ((L : ℝ) ^ (Fintype.card ι - 1))⁻¹ := by positivity
  have hq1 : ((L : ℝ) ^ (Fintype.card ι - 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
  rw [Multiscale.layerScale, inv_pow, ← pow_mul, mul_comm, pow_mul, ← inv_pow]
  exact pow_le_pow_of_le_one hq0 hq1 (le_max_left _ _)

/-- **The face-count weight is at least `L^{-(d-1)}` times the physical scale to the power
`d - 1`** (RS18 r5 §18.3): on a domain sequence with separation `ϱ ≥ 1` the layers jump by at
most one along a link (`layer_add_single_le`), so `r(l) ≤ j(x) + 1` and
`L^{-(d-1)} sc(x)^{d-1} ≤ p_l`. With `faceCountWeight_le_layerScale_inv_pow` the face-count and
the physical weights agree up to the factor `L^{d-1}`. -/
theorem layerScale_inv_pow_le_faceCountWeight (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 1 ≤ ϱ)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ((L : ℝ) ^ (Fintype.card ι - 1))⁻¹ *
        (Multiscale.layerScale L K Ω l.site)⁻¹ ^ (Fintype.card ι - 1) ≤
      faceCountWeight L K Ω l := by
  have hq0 : (0 : ℝ) ≤ ((L : ℝ) ^ (Fintype.card ι - 1))⁻¹ := by positivity
  have hq1 : ((L : ℝ) ^ (Fintype.card ι - 1))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast NeZero.one_le))
  have hjump := Multiscale.layer_add_single_le hΩ.isMultiscaleGeometry hΩ.separated_of_one_le hϱ
    l.site l.dir
  have hpow : ((L : ℝ) ^ Multiscale.layer K Ω l.site)⁻¹ ^ (Fintype.card ι - 1) =
      ((L : ℝ) ^ (Fintype.card ι - 1))⁻¹ ^ Multiscale.layer K Ω l.site := by
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  rw [Multiscale.layerScale, hpow, ← pow_succ']
  exact pow_le_pow_of_le_one hq0 hq1 (max_le (Nat.le_succ _) hjump)

omit [NeZero L] [NeZero N] in
/-- **The face-count weight is the mesh weight of the physical current** (RS18 r6 §24.3,
(R6.16): for `d = 4` the face-count weight is `ℓ_{E,l}^{-3}`, `ℓ_E` the maximum end-point layer
scale, the link-layer convention of the physical current): the small-field set on domains reads
the current at `l` at the spacing `L^{-r(l)}` of its layer (`linkLayer`,
`domainRegularSet`), and `p_l = (L^{-r(l)})^{d-1}`. With
`faceCountWeight_le_layerScale_inv_pow` and `layerScale_inv_pow_le_faceCountWeight` this mesh
weight lies between `L^{-(d-1)} sc(x)^{d-1}` and `sc(x)^{d-1}`. -/
theorem faceCountWeight_eq_levelSpacing_linkLayer_pow
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    faceCountWeight L K Ω l =
      levelSpacing L (linkLayer (Pi.single · 1) K Ω l) ^ (Fintype.card ι - 1) := by
  rw [faceCountWeight, levelSpacing, linkLayer, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
    mul_comm]

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem sum_norm_dite_mem {α : Type*} [Fintype α] [DecidableEq α] (R : Finset α) (b : R → A) :
    ∑ c, ‖if hc : c ∈ R then b ⟨c, hc⟩ else 0‖ = ∑ c, ‖b c‖ := by
  rw [← sum_subset (subset_univ R) fun c _ hc ↦ by rw [dite_eq_right hc, norm_zero],
    ← sum_coe_sort R]
  exact sum_congr rfl fun c _ ↦ by rw [dite_eq_left c.2]

omit [Fintype ι] [LinearOrder ι] in
theorem sum_norm_coe_le {α : Type*} [Fintype α] (s : Finset α) (g : α → A) :
    ∑ c : s, ‖g c‖ ≤ ∑ c, ‖g c‖ := by
  rw [sum_coe_sort s fun c ↦ ‖g c‖]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ ↦ norm_nonneg _

/-- **`‖J‖_{1,p} ≤ 1`** (RS18 §18.3): `∑_l p_l ‖J b l‖ ≤ ∑_{j,c} ‖b_j c‖`; every face link of a
retained bond of level `j` has weight `L^{-(d-1)(K-j)}`
(`levelFaceFieldC_apply_eq_zero_of_max_layer_ne`), and the face field from the level `j`
multiplies the `ℓ¹` mass by at most `L^{(d-1)(K-j)}` (`sum_norm_levelFaceFieldC_le`). -/
theorem sum_faceCountWeight_mul_norm_structureFaceFieldC_le
    (hΩ : IsDomainSequence L N K M ϱ Ω) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ l, faceCountWeight L K Ω l * ‖structureFaceFieldC A L N K (retainedBonds L N K Ω) b l‖ ≤
      ∑ j, ∑ c, ‖b j c‖ := by
  set q : ℝ := (L : ℝ) ^ (Fintype.card ι - 1)
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  set F := fun j : Fin (K + 1) ↦ levelFaceFieldC A L N K j
    fun c ↦ if hc : c ∈ retainedBonds L N K Ω j then b j ⟨c, hc⟩ else 0
  have hterm (j : Fin (K + 1)) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      faceCountWeight L K Ω l * ‖F j l‖ = q⁻¹ ^ (K - j) * ‖F j l‖ := by
    by_cases hl : max (Multiscale.layer K Ω l.site)
        (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)) = K - j
    · rw [faceCountWeight, hl]
    · have h0 : F j l = 0 :=
        levelFaceFieldC_apply_eq_zero_of_max_layer_ne hΩ (fun c hc ↦ dite_eq_right hc) hl
      rw [h0, norm_zero, mul_zero, mul_zero]
  calc ∑ l, faceCountWeight L K Ω l * ‖structureFaceFieldC A L N K (retainedBonds L N K Ω) b l‖
      ≤ ∑ l, ∑ j, faceCountWeight L K Ω l * ‖F j l‖ := sum_le_sum fun l _ ↦ by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (faceCountWeight_nonneg Ω l)
        simp only [structureFaceFieldC, Finset.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ j : Fin (K + 1), q⁻¹ ^ (K - (j : ℕ)) * ∑ l, ‖F j l‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ by rw [mul_sum]; exact sum_congr rfl fun l _ ↦ hterm j l
    _ ≤ ∑ j : Fin (K + 1), q⁻¹ ^ (K - (j : ℕ)) * (q ^ (K - (j : ℕ)) * ∑ c, ‖b j c‖) :=
        sum_le_sum fun j _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sum_norm_dite_mem]
          exact sum_norm_levelFaceFieldC_le K j _
    _ = ∑ j, ∑ c, ‖b j c‖ := sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

/-- **The column bound of the defect** (RS18 §18.2, column sums `≤ 2 d C_Q`): for separation
`ϱ ≥ L`, `∑_{j,c} ‖E b_j c‖ ≤ d C_Q ∑_{j,c} ‖b_j c‖` with `C_Q = 4 (d + 1) L`, from (R5.13) and the
column bound `sum_norm_linearAverageC_le` of the one-step average. -/
theorem sum_sum_norm_structureFaceDefectC_le (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ j, ∑ c, ‖structureFaceDefectC A L N K (retainedBonds L N K Ω) b j c‖ ≤
      Fintype.card ι * (4 * (Fintype.card ι + 1) * L) * ∑ j, ∑ c, ‖b j c‖ := by
  set C : ℝ := Fintype.card ι * (4 * (Fintype.card ι + 1) * L) with hC'
  have hC : 0 ≤ C := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [structureFaceDefectC_last_apply hΩ hϱ, norm_zero, sum_const_zero, add_zero]
  calc ∑ i : Fin K, ∑ c, ‖structureFaceDefectC A L N K (retainedBonds L N K Ω) b i.castSucc c‖
      ≤ ∑ i : Fin K, C * ∑ c, ‖b i.succ c‖ := sum_le_sum fun i _ ↦ by
        simp only [structureFaceDefectC_castSucc_apply hΩ hϱ]
        refine (sum_norm_coe_le _ (linearAverageC L (towerSize L N i) _)).trans
          ((sum_norm_linearAverageC_le _).trans (le_of_eq ?_))
        change _ * ∑ l : LatticeLink (ι → ZMod (towerSize L N i.succ)) ι, _ = _
        rw [sum_norm_dite_mem, hC']
        ring
    _ ≤ C * ∑ j, ∑ c, ‖b j c‖ := by
        rw [← mul_sum, Fin.sum_univ_succ (f := fun j ↦ ∑ c, ‖b j c‖)]
        refine mul_le_mul_of_nonneg_left ?_ hC
        have : 0 ≤ ∑ c, ‖b 0 c‖ := sum_nonneg fun _ _ ↦ norm_nonneg _
        linarith

/-- **(R5.15)**, `‖R‖_{1,p} ≤ 1 + d C_Q` with `C_Q = 4 (d + 1) L` (RS18: `1 + 2 d C_Q`,
`C_Q = 6 m`, `m = 2 (d + 1) L`, which this implies): for separation `ϱ ≥ L`,
`∑_l p_l ‖R b l‖ ≤ (1 + d · 4 (d + 1) L) ∑_{j,c} ‖b_j c‖`, from `R = J (I - E)`,
`‖J‖_{1,p} ≤ 1` and the column bound of `E`. -/
theorem sum_faceCountWeight_mul_norm_structureRightInverseC_le
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ l, faceCountWeight L K Ω l *
        ‖structureRightInverseC A L N K (retainedBonds L N K Ω) b l‖ ≤
      (1 + Fintype.card ι * (4 * (Fintype.card ι + 1) * L)) * ∑ j, ∑ c, ‖b j c‖ := by
  refine (sum_faceCountWeight_mul_norm_structureFaceFieldC_le hΩ
    (b - structureFaceDefectC A L N K (retainedBonds L N K Ω) b)).trans ?_
  have hE := sum_sum_norm_structureFaceDefectC_le hΩ hϱ b
  calc ∑ j, ∑ c, ‖(b - structureFaceDefectC A L N K (retainedBonds L N K Ω) b) j c‖
      ≤ ∑ j, ∑ c, (‖b j c‖ + ‖structureFaceDefectC A L N K (retainedBonds L N K Ω) b j c‖) :=
        sum_le_sum fun j _ ↦ sum_le_sum fun c _ ↦ norm_sub_le _ _
    _ = ∑ j, ∑ c, ‖b j c‖ +
        ∑ j, ∑ c, ‖structureFaceDefectC A L N K (retainedBonds L N K Ω) b j c‖ := by
        simp only [sum_add_distrib]
    _ ≤ _ := by linarith

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem sum_norm_sq_dite_mem {α : Type*} [Fintype α] [DecidableEq α] (R : Finset α) (b : R → A) :
    ∑ c, ‖if hc : c ∈ R then b ⟨c, hc⟩ else 0‖ ^ 2 = ∑ c, ‖b c‖ ^ 2 := by
  rw [← sum_subset (subset_univ R) fun c _ hc ↦ by rw [dite_eq_right hc, norm_zero, sq,
    mul_zero], ← sum_coe_sort R]
  exact sum_congr rfl fun c _ ↦ by rw [dite_eq_left c.2]

/-- **`‖J‖_{ℓ²(p)} ≤ 1`** (RS18 §18.3): `∑_l p_l ‖J b l‖² ≤ ∑_{j,c} ‖b_j c‖²`; one depth at
each link ((R5.9)) and `sum_norm_sq_levelFaceFieldC_le`. -/
theorem sum_faceCountWeight_mul_norm_sq_structureFaceFieldC_le
    (hΩ : IsDomainSequence L N K M ϱ Ω) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ l, faceCountWeight L K Ω l *
        ‖structureFaceFieldC A L N K (retainedBonds L N K Ω) b l‖ ^ 2 ≤
      ∑ j, ∑ c, ‖b j c‖ ^ 2 := by
  set q : ℝ := (L : ℝ) ^ (Fintype.card ι - 1)
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  set F := fun j : Fin (K + 1) ↦ levelFaceFieldC A L N K j
    fun c ↦ if hc : c ∈ retainedBonds L N K Ω j then b j ⟨c, hc⟩ else 0
  have hterm (j : Fin (K + 1)) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      faceCountWeight L K Ω l * ‖F j l‖ ^ 2 = q⁻¹ ^ (K - j) * ‖F j l‖ ^ 2 := by
    by_cases hl : max (Multiscale.layer K Ω l.site)
        (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)) = K - j
    · rw [faceCountWeight, hl]
    · have h0 : F j l = 0 :=
        levelFaceFieldC_apply_eq_zero_of_max_layer_ne hΩ (fun c hc ↦ dite_eq_right hc) hl
      rw [h0, norm_zero, sq, mul_zero, mul_zero, mul_zero]
  have hpt (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖structureFaceFieldC A L N K (retainedBonds L N K Ω) b l‖ ^ 2 ≤ ∑ j, ‖F j l‖ ^ 2 := by
    rw [structureFaceFieldC_apply_eq hΩ b l (j := ⟨K - max (Multiscale.layer K Ω l.site)
      (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)), by omega⟩) rfl]
    exact single_le_sum (f := fun j ↦ ‖F j l‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ _)
  calc ∑ l, faceCountWeight L K Ω l *
          ‖structureFaceFieldC A L N K (retainedBonds L N K Ω) b l‖ ^ 2
      ≤ ∑ l, ∑ j, faceCountWeight L K Ω l * ‖F j l‖ ^ 2 := sum_le_sum fun l _ ↦ by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hpt l) (faceCountWeight_nonneg Ω l)
    _ = ∑ j : Fin (K + 1), q⁻¹ ^ (K - (j : ℕ)) * ∑ l, ‖F j l‖ ^ 2 := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ by rw [mul_sum]; exact sum_congr rfl fun l _ ↦ hterm j l
    _ ≤ ∑ j : Fin (K + 1), q⁻¹ ^ (K - (j : ℕ)) * (q ^ (K - (j : ℕ)) * ∑ c, ‖b j c‖ ^ 2) :=
        sum_le_sum fun j _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sum_norm_sq_dite_mem]
          exact sum_norm_sq_levelFaceFieldC_le K j _
    _ = ∑ j, ∑ c, ‖b j c‖ ^ 2 := sum_congr rfl fun j _ ↦ by
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

/-- **The defect in `ℓ²`** (RS18 §18.2): for separation `ϱ ≥ L`,
`∑_{j,c} ‖E b_j c‖² ≤ C_r C_c ∑_{j,c} ‖b_j c‖²`, `C_r = 2 (2 d L + 2 L)`, `C_c = d C_r`: (R5.13) and
the Schur test for the one-step average (`sum_norm_sq_linearAverageC_le`). -/
theorem sum_sum_norm_sq_structureFaceDefectC_le (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ j, ∑ c, ‖structureFaceDefectC A L N K (retainedBonds L N K Ω) b j c‖ ^ 2 ≤
      2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) * ∑ j, ∑ c, ‖b j c‖ ^ 2 := by
  set C : ℝ := 2 * (2 * Fintype.card ι * L + 2 * L) *
    (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) with hC'
  have hC : 0 ≤ C := by positivity
  rw [Fin.sum_univ_castSucc]
  simp only [structureFaceDefectC_last_apply hΩ hϱ, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sum_const_zero, add_zero]
  calc ∑ i : Fin K, ∑ c, ‖structureFaceDefectC A L N K (retainedBonds L N K Ω) b i.castSucc c‖ ^ 2
      ≤ ∑ i : Fin K, C * ∑ c, ‖b i.succ c‖ ^ 2 := sum_le_sum fun i _ ↦ by
        simp only [structureFaceDefectC_castSucc_apply hΩ hϱ]
        have hsub := sum_norm_sq_linearAverageC_le (L := L) (N := towerSize L N i)
          (fun c' : LatticeLink (ι → ZMod (towerSize L N i.succ)) ι ↦
            if hc' : c' ∈ retainedBonds L N K Ω i.succ then b i.succ ⟨c', hc'⟩ else 0)
        change _ ≤ C * _
        refine le_trans ?_ (hsub.trans_eq ?_)
        · rw [sum_coe_sort (retainedBonds L N K Ω i.castSucc) fun c ↦ ‖linearAverageC L
            (towerSize L N i) (fun c' : LatticeLink (ι → ZMod (towerSize L N i.succ)) ι ↦
              if hc' : c' ∈ retainedBonds L N K Ω i.succ then b i.succ ⟨c', hc'⟩ else 0) c‖ ^ 2]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
        · change _ * ∑ l : LatticeLink (ι → ZMod (towerSize L N i.succ)) ι, _ = _
          rw [sum_norm_sq_dite_mem, hC']
    _ ≤ C * ∑ j, ∑ c, ‖b j c‖ ^ 2 := by
        rw [← mul_sum, Fin.sum_univ_succ (f := fun j ↦ ∑ c, ‖b j c‖ ^ 2)]
        refine mul_le_mul_of_nonneg_left ?_ hC
        have : 0 ≤ ∑ c, ‖b 0 c‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith

/-- **The weighted Hilbert bound of the flat mixed right inverse** (RS18 §18.3): for separation
`ϱ ≥ L`, `∑_l p_l ‖R b l‖² ≤ (1 + √(C_r C_c))² ∑_{j,c} ‖b_j c‖²`, `C_r = 2 (2 d L + 2 L) =
4 (d + 1) L`, `C_c = d C_r` (face-count weights `p_l`, `faceCountWeight`): `R = J (I - E)`,
`‖J‖_{ℓ²(p)} ≤ 1` and the Schur bound of `E`, through Minkowski. It implies RS18's
`√((1 + C_Q)(1 + 2 d C_Q))`
(`sum_faceCountWeight_mul_norm_sq_structureRightInverseC_le_one_add_mul`). -/
theorem sum_faceCountWeight_mul_norm_sq_structureRightInverseC_le
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ l, faceCountWeight L K Ω l *
        ‖structureRightInverseC A L N K (retainedBonds L N K Ω) b l‖ ^ 2 ≤
      (1 + Real.sqrt (2 * (2 * Fintype.card ι * L + 2 * L) *
        (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))))) ^ 2 *
        ∑ j, ∑ c, ‖b j c‖ ^ 2 := by
  classical
  set C : ℝ := 2 * (2 * Fintype.card ι * L + 2 * L) *
    (Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L)))
  have hC : 0 ≤ C := by positivity
  set E := structureFaceDefectC A L N K (retainedBonds L N K Ω) b
  set S := ∑ j, ∑ c, ‖b j c‖ ^ 2
  set T := ∑ j, ∑ c, ‖E j c‖ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT : T ≤ C * S := sum_sum_norm_sq_structureFaceDefectC_le hΩ hϱ b
  have hJ := sum_faceCountWeight_mul_norm_sq_structureFaceFieldC_le hΩ (b - E)
  have hcs : ∑ j, ∑ c, ‖b j c‖ * ‖E j c‖ ≤ Real.sqrt S * Real.sqrt T := by
    simp only [S, T, sum_sigma']
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hmink : ∑ j, ∑ c, ‖(b - E) j c‖ ^ 2 ≤ (Real.sqrt S + Real.sqrt T) ^ 2 := by
    calc ∑ j, ∑ c, ‖(b - E) j c‖ ^ 2
        ≤ ∑ j, ∑ c, (‖b j c‖ ^ 2 + 2 * (‖b j c‖ * ‖E j c‖) + ‖E j c‖ ^ 2) :=
          sum_le_sum fun j _ ↦ sum_le_sum fun c _ ↦ by
            have := norm_sub_le (b j c) (E j c)
            have h0 := norm_nonneg ((b - E) j c)
            calc ‖(b - E) j c‖ ^ 2 ≤ (‖b j c‖ + ‖E j c‖) ^ 2 :=
                  pow_le_pow_left₀ h0 this 2
              _ = _ := by ring
      _ = S + 2 * ∑ j, ∑ c, ‖b j c‖ * ‖E j c‖ + T := by
          simp only [sum_add_distrib, mul_sum]
          rfl
      _ ≤ S + 2 * (Real.sqrt S * Real.sqrt T) + T := by linarith
      _ = (Real.sqrt S + Real.sqrt T) ^ 2 := by
          rw [add_sq, Real.sq_sqrt hS, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
            sq_nonneg _)]
          ring
  have hsqrtT : Real.sqrt T ≤ Real.sqrt C * Real.sqrt S := by
    rw [← Real.sqrt_mul hC]
    exact Real.sqrt_le_sqrt hT
  calc ∑ l, faceCountWeight L K Ω l *
          ‖structureRightInverseC A L N K (retainedBonds L N K Ω) b l‖ ^ 2
      ≤ ∑ j, ∑ c, ‖(b - E) j c‖ ^ 2 := hJ
    _ ≤ (Real.sqrt S + Real.sqrt T) ^ 2 := hmink
    _ ≤ (Real.sqrt S + Real.sqrt C * Real.sqrt S) ^ 2 := by
        gcongr
    _ = (1 + Real.sqrt C) ^ 2 * S := by
        rw [show Real.sqrt S + Real.sqrt C * Real.sqrt S = (1 + Real.sqrt C) * Real.sqrt S by
          ring, mul_pow, Real.sq_sqrt hS]

/-- **RS18's form of the weighted Hilbert bound** (§18.3, `√((1 + C_Q)(1 + 2 d C_Q))`, here with
`C_Q = 2 (2 d L + 2 L)`): `(1 + √(C_Q · d C_Q))² ≤ (1 + C_Q)(1 + 2 d C_Q)`, by `2 √d ≤ 1 + d`. -/
theorem sum_faceCountWeight_mul_norm_sq_structureRightInverseC_le_one_add_mul
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    ∑ l, faceCountWeight L K Ω l *
        ‖structureRightInverseC A L N K (retainedBonds L N K Ω) b l‖ ^ 2 ≤
      (1 + 2 * (2 * Fintype.card ι * L + 2 * L)) *
        (1 + 2 * Fintype.card ι * (2 * (2 * Fintype.card ι * L + 2 * L))) *
        ∑ j, ∑ c, ‖b j c‖ ^ 2 := by
  refine (sum_faceCountWeight_mul_norm_sq_structureRightInverseC_le hΩ hϱ b).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)
  set Q : ℝ := 2 * (2 * Fintype.card ι * L + 2 * L)
  set d : ℝ := (Fintype.card ι : ℝ)
  have hQ : 0 ≤ Q := by positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have e : Real.sqrt (Q * (d * Q)) = Real.sqrt d * Q := by
    rw [show Q * (d * Q) = d * Q ^ 2 by ring, Real.sqrt_mul hd, Real.sqrt_sq hQ]
  rw [e]
  have hsd := Real.sq_sqrt hd
  have hs0 := Real.sqrt_nonneg d
  have h2 : 2 * Real.sqrt d ≤ 1 + d := by nlinarith [sq_nonneg (Real.sqrt d - 1)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hQ, sq_nonneg Q]

end Transpose

end LatticeGauge
