/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorant
public import GibbsMeasure.Model.LatticeGauge.LocalAverageBound
public import GibbsMeasure.Model.LatticeGauge.CovariantStep

/-!
# One step of the block-sum average acting on `|A|` (CMP 98 (139))

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, (139): the
linear part `Q(V₀) = Q_{V₀} + Q''(V₀)` of one step of the new average at a background `V₀` whose
plaquettes are within `α₀` of `1` satisfies `|Q_{V₀} A| ≤ Q |A|` and
`|Q''(V₀) A| ≤ C₁' L² α₀ Q'' |A|`, pointwise on the coarse links, `Q''` the support operator
(140). In the carrier `Q(V₀) = L⁻¹ Q^B(V₀)` (`stepBlockSumAverage`, for the contour family of
CMP 109 (0.4)), `Q = L⁻¹ torusLineAverage` and `Q'' = L^{-d} blockPairSum (torusBlockIndex L M)`.

* **Locality** (`stepBlockSumAverage_congr`): `Q^B(W) Y (c)` depends only on `Y` on the links
  with both ends in the two blocks of `c`: the loops and the straight path of the double-contour
  average (`torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord`) and the contours of the two
  contour potentials (`torusBlockIndex_of_mem_pathLinks_axialWord`) stay there.
* **Near the flat field** (`norm_stepBlockSumAverage_sub_one_le_of_pair`): if the plaquettes are
  within `δ` and the links with both ends in the two blocks of `c` within `ε` of `1`,
  `‖Q^B(W) Y (c) - Q^B(1) Y (c)‖ ≤ C_B (δ + ε) sup ‖Y‖`, from the one-step comparison (I3) for
  the root part, the linearised transports for the contour potentials and the averaged link;
  every read stays in the two blocks. Hence the ball form (`norm_stepBlockSumAverage_sub_one_le`,
  links within `R = 2 (d + 1) L` of the block centre; the blocks lie within `(d + 1) L`,
  `torusDist_torusBlockCenter_le_of_mem_pair`) and, by locality and linearity, the support form
  `≤ C_B (δ + ε) ∑_{two blocks} ‖Y‖` (`norm_stepBlockSumAverage_sub_one_le_sum`, rs21 (3.9)).
* **The main term** (`norm_stepBlockSumAverage_one_le`): `‖Q^B(1) Y (c)‖ ≤ torusLineAverage ‖Y‖`.
* **(139)** (`norm_stepBlockSumAverage_sub_baseFrame_le`, `norm_stepBlockSumAverage_le`,
  `norm_inv_smul_stepBlockSumAverage_le`): in the axial frame from the block centre
  (`baseFrame`, Bałaban's `R_{0,c₋}`) the links within `R` are within `R δ` of `1`; covariance,
  locality and the bound near the flat field give `|Q(V₀) A| ≤ Q |A| + C α₀ Q'' |A|` with
  `C = stepMajorantConst`, depending on `d`, `L` and `A` only.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### Locality -/

section Path

variable {X : Type*} [AddGroup X] (e : ι → X) (W : LatticeLink X ι → unitary A)

omit [Fintype ι] [LinearOrder ι] in
/-- **Locality of the linearised transport**: `h_w(Y)` depends only on `Y` on the links of the
path. -/
theorem pathHolonomyDeriv_congr {Y Y' : LatticeLink X ι → selfAdjoint A} {x : X}
    {w : List (ι × Bool)} (h : ∀ l ∈ pathLinks e x w, Y l = Y' l) :
    pathHolonomyDeriv W e Y x w = pathHolonomyDeriv W e Y' x w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    simp only [pathLinks_cons, List.mem_cons, forall_eq_or_imp] at h
    rw [pathHolonomyDeriv, pathHolonomyDeriv, ih h.2]
    congr 1
    obtain ⟨μ, _ | _⟩ := s <;> simp_all [stepTransportDeriv, stepLink]

end Path

section Average

variable {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **Locality of the double-contour average**: it depends only on the field on the links of its
loops and of its straight path. -/
theorem blockAverage_congr {L : ℕ} {U U' : LatticeLink X ι → unitary A} {y : X} {μ : ι}
    (hloop : ∀ n ∈ blockOffsets L, ∀ Γ ∈ contourFamily n, ∀ Γ' ∈ contourFamily n,
      ∀ l ∈ pathLinks e y (blockLoopWord L μ Γ Γ'), U l = U' l)
    (hstr : ∀ l ∈ pathLinks e y (List.replicate L (μ, true)), U l = U' l) :
    blockAverage e L U y μ = blockAverage e L U' y μ := by
  have hg : blockAverageGenerator e L U y μ = blockAverageGenerator e L U' y μ := by
    unfold blockAverageGenerator
    refine sum_congr rfl fun n hn ↦ congrArg _ (sum_congr rfl fun Γ hΓ ↦ congrArg _
      (sum_congr rfl fun Γ' hΓ' ↦ congrArg _ ?_))
    rw [pathHolonomy_congr (hloop n hn Γ hΓ Γ' hΓ')]
  unfold blockAverage
  rw [pathHolonomy_congr hstr]
  congr 2
  exact Subtype.ext hg

end Average

section Torus

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- **The lines of the double-contour average stay in the two blocks**: from the site `y + n` of
the block `z` (`y` its centre, `n` an offset of the block), the sites `y + n + s e_μ`, `s ≤ L`,
lie in `z` or in `z + e_μ`. -/
theorem torusBlockIndex_torusBlockCenter_add_add_nsmul (z : ι → ZMod M) (μ : ι) {n : ι → ℤ}
    (hn : n ∈ blockOffsets L) {s : ℕ} (hs : s ≤ L) :
    torusBlockIndex L M (torusBlockCenter L M z + ∑ ν, n ν • (Pi.single ν 1 : ι → ZMod (L * M)) +
        s • (Pi.single μ 1 : ι → ZMod (L * M))) ∈
      ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) := by
  have hz : torusBlockIndex L M (torusBlockCenter L M z +
      ∑ ν, n ν • (Pi.single ν 1 : ι → ZMod (L * M))) = z :=
    torusBlockIndex_torusBlockCenter_add_sum z hn
  rcases torusBlockIndex_add_nsmul_single_eq_or (torusBlockCenter L M z +
    ∑ ν, n ν • (Pi.single ν 1 : ι → ZMod (L * M))) μ hs with h | h <;> rw [h, hz] <;> simp

/-- **The loops of the double-contour average stay in the two blocks**: every link of a loop of
the average on the coarse link `(z, μ)`, read from the centre of `z`, has both ends in `z` or in
`z + e_μ`. -/
theorem torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord {z : ι → ZMod M} {μ : ι}
    {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L)
    {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) (blockLoopWord L μ t.2.1 t.2.2)) :
    torusBlockIndex L M l.site ∈ ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) ∧
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  set e : ι → ι → ZMod (L * M) := (Pi.single · 1) with he
  set y := torusBlockCenter L M z with hy
  have hax (z' : ι → ZMod M) {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily t.1)
      {l : LatticeLink (ι → ZMod (L * M)) ι} (hl : l ∈ pathLinks e (torusBlockCenter L M z') Γ) :
      torusBlockIndex L M l.site = z' ∧ torusBlockIndex L M (l.site + Pi.single l.dir 1) = z' := by
    obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 hΓ
    exact torusBlockIndex_of_mem_pathLinks_axialWord ho z' (mem_blockOffsets.1 hn) hl
  have hstr (k : ℕ) (hk : k ≤ L) :
      torusBlockIndex L M (y + k • e μ) ∈ ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) := by
    rcases torusBlockIndex_torusBlockCenter_add_nsmul (L := L) z μ hk with h | h
    · exact mem_insert.2 (Or.inl h)
    · exact mem_insert.2 (Or.inr (mem_singleton.2 h))
  have hline (k : ℕ) (hk : k ≤ L) :
      torusBlockIndex L M (y + ∑ ν, t.1 ν • e ν + k • e μ) ∈
        ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) :=
    torusBlockIndex_torusBlockCenter_add_add_nsmul z μ hn hk
  have hy' : torusBlockCenter L M (z + Pi.single μ 1) = y + L • e μ :=
    torusBlockCenter_add_single z μ
  have hend₁ : pathEnd e y (t.2.1 ++ List.replicate L (μ, true)) =
      pathEnd e (torusBlockCenter L M (z + Pi.single μ 1)) t.2.2 := by
    rw [pathEnd_append, pathEnd_of_mem_contourFamily hΓ, pathEnd_replicate,
      pathEnd_of_mem_contourFamily hΓ', hy']
    abel
  have hend₂ : pathEnd e y (t.2.1 ++ List.replicate L (μ, true) ++ FreeGroup.invRev t.2.2) =
      pathEnd e y (List.replicate L (μ, true)) := by
    rw [pathEnd_append, hend₁, pathEnd_invRev, hy', pathEnd_replicate]
  have hsucc (x : ι → ZMod (L * M)) (k : ℕ) : x + k • e μ + Pi.single μ 1 = x + (k + 1) • e μ := by
    rw [succ_nsmul, add_assoc]
  unfold blockLoopWord at hl
  rw [pathLinks_append, pathLinks_append, pathLinks_append] at hl
  simp only [List.mem_append] at hl
  rcases hl with ((h1 | h2) | h3) | h4
  · obtain ⟨a, b⟩ := hax z hΓ h1
    simp [a, b]
  · rw [pathEnd_of_mem_contourFamily hΓ, mem_pathLinks_replicate_true] at h2
    obtain ⟨k, hk, rfl⟩ := h2
    refine ⟨hline k hk.le, ?_⟩
    change torusBlockIndex L M (y + ∑ ν, t.1 ν • e ν + k • e μ + Pi.single μ 1) ∈ _
    rw [hsucc]
    exact hline (k + 1) hk
  · rw [hend₁, pathLinks_invRev, List.mem_reverse] at h3
    obtain ⟨a, b⟩ := hax (z + Pi.single μ 1) hΓ' h3
    simp [a, b]
  · rw [hend₂, pathLinks_invRev, List.mem_reverse, mem_pathLinks_replicate_true] at h4
    obtain ⟨k, hk, rfl⟩ := h4
    refine ⟨hstr k hk.le, ?_⟩
    change torusBlockIndex L M (y + k • e μ + Pi.single μ 1) ∈ _
    rw [hsucc]
    exact hstr (k + 1) hk

/-- **Locality of the block-averaging map**: the coarse link `c` depends only on the fine field on
the links with both ends in the two blocks of `c`. -/
theorem torusBlockAverageMap_congr {U U' : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {c : LatticeLink (ι → ZMod M) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → U l = U' l) :
    torusBlockAverageMap L M U c = torusBlockAverageMap L M U' c := by
  refine blockAverage_congr _ (fun n hn Γ hΓ Γ' hΓ' l hl ↦ ?_) fun l hl ↦ ?_
  · obtain ⟨h1, h2⟩ := torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord
      (t := ⟨n, Γ, Γ'⟩) (mem_loopIndex.2 ⟨hn, hΓ, hΓ'⟩) hl
    exact h l h1 h2
  · rw [mem_pathLinks_replicate_true] at hl
    obtain ⟨k, hk, rfl⟩ := hl
    have hstr (k : ℕ) (hk : k ≤ L) : torusBlockIndex L M (torusBlockCenter L M c.site +
        k • (Pi.single c.dir 1 : ι → ZMod (L * M))) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod M)) := by
      rcases torusBlockIndex_torusBlockCenter_add_nsmul (L := L) c.site c.dir hk with h | h
      · exact mem_insert.2 (Or.inl h)
      · exact mem_insert.2 (Or.inr (mem_singleton.2 h))
    refine h _ (hstr k hk.le) ?_
    change torusBlockIndex L M (torusBlockCenter L M c.site +
      k • (Pi.single c.dir 1 : ι → ZMod (L * M)) + Pi.single c.dir 1) ∈ _
    rw [add_assoc, ← succ_nsmul]
    exact hstr (k + 1) hk

/-- **Locality of the one-step linearised average**: at every background, `q(W) Y (c) = 0` if
`Y` vanishes on the links of the two blocks of `c`. The coordinate of `c` is constant along `τ Y`;
where it is not differentiable its row is `0`. -/
theorem stepAverageDeriv_apply_eq_zero {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} {c : LatticeLink (ι → ZMod M) ι}
    (hY : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → Y l = 0) :
    stepAverageDeriv L M W Y c = 0 := by
  have hconst : (fun τ : ℝ ↦ ((stepCoord L M W (τ • Y) c : selfAdjoint A) : A)) = fun _ ↦ 0 := by
    funext τ
    have hM : torusBlockAverageMap L M (twistField W (τ • Y)) c = torusBlockAverageMap L M W c :=
      torusBlockAverageMap_congr fun l h1 h2 ↦ by
        simp [twistField, hY l h1 h2, selfAdjoint.expUnitary_zero]
    simp only [stepCoord, hM, mul_inv_cancel, Unitary.argSelfAdjoint_one, ZeroMemClass.coe_zero]
  by_cases hW : DifferentiableAt ℝ (fun Y ↦ stepCoord L M W Y c) 0
  · have hd := hasDerivAt_coe_stepCoord_smul W c hW Y
    rw [hconst] at hd
    exact Subtype.ext (hd.unique (hasDerivAt_const 0 0))
  · rw [stepAverageDeriv_apply_eq_fderiv_apply, fderiv_zero_of_not_differentiableAt hW]
    rfl

/-- **Locality of the contour potential**: `Λ(V) Y (z)` depends only on `Y` on the links with
both ends in the block `z` (the contours from its centre stay in it). -/
theorem stepContourPotential_congr {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    {Y Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} {z : ι → ZMod M}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z → Y l = Y' l) :
    stepContourPotential F L M V Y z = stepContourPotential F L M V Y' z := by
  ext
  simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk, contourAverage]
  refine sum_congr rfl fun n hn ↦ congrArg _ (sum_congr rfl fun Γ hΓ ↦ congrArg _ ?_)
  refine pathHolonomyDeriv_congr _ _ fun l hl ↦ ?_
  obtain ⟨o, ho, ho', rfl⟩ := mem_contourFamily.1 ((hF n).2 hΓ)
  obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
  exact h l h1 h2

/-- **Locality of one step of the block-sum average** (the support of CMP 98 (124)): at every
background, `Q^B(W) Y (c)` depends only on `Y` on the links with both ends in the two blocks of
`c`. -/
theorem stepBlockSumAverage_congr {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {Y Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} {c : LatticeLink (ι → ZMod M) ι}
    (h : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → Y l = Y' l) :
    stepBlockSumAverage F W Y c = stepBlockSumAverage F W Y' c := by
  rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
  have hZ : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → (Y - Y') l = 0 :=
    fun l h1 h2 ↦ sub_eq_zero.2 (h l h1 h2)
  have hΛ (z : ι → ZMod M) (hz : z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)) :
      stepContourPotential F L M W (Y - Y') z = 0 := by
    rw [stepContourPotential_congr hF W (Y' := 0) fun l h1 h2 ↦ hZ l (h1 ▸ hz) (h2 ▸ hz),
      map_zero, Pi.zero_apply]
  rw [stepBlockSumAverage_apply, Pi.sub_apply, stepAverageDeriv_apply_eq_zero hZ, zero_sub,
    neg_eq_zero]
  ext
  rw [coe_gaugeDirection_apply, hΛ c.site (by simp), hΛ (c.target (Pi.single · 1)) (by
    simp [LatticeLink.target])]
  simp

end Torus

/-! ### One step near the flat field -/

section Near

omit [Fintype ι] in
/-- **Prefixes of a short path through links near the flat field**: if `|w| ≤ R` and the links of
`w` from `x` are within `ε` of `1`, the transports along its prefixes are within `R ε` of `1`. -/
theorem norm_pathHolonomy_take_sub_one_le_of_mem {n : ℕ}
    {W : LatticeLink (ι → ZMod n) ι → unitary A} {x : ι → ZMod n} {w : List (ι × Bool)} {R ε : ℝ}
    (hw : (w.length : ℝ) ≤ R) (hε0 : 0 ≤ ε)
    (hε : ∀ l ∈ pathLinks (Pi.single · 1) x w, ‖((W l : unitary A) : A) - 1‖ ≤ ε) (k : ℕ) :
    ‖((pathHolonomy (Pi.single · 1) W x (w.take k) : unitary A) : A) - 1‖ ≤ R * ε := by
  refine (norm_pathHolonomy_sub_one_le fun l hl ↦ hε l ?_).trans ?_
  · rw [pathLinks_take] at hl
    exact List.mem_of_mem_take hl
  · have h : ((w.take k).length : ℝ) ≤ R :=
      le_trans (by exact_mod_cast List.length_take_le' k w) hw
    exact mul_le_mul_of_nonneg_right h hε0

/-- **Prefixes of a short path near the flat field**: if `|w| ≤ R` and the links within `R` of `x`
are within `ε` of `1`, the transports along the prefixes of `w` from `x` are within `R ε` of `1`. -/
theorem norm_pathHolonomy_take_sub_one_le {n : ℕ} [NeZero n]
    {W : LatticeLink (ι → ZMod n) ι → unitary A} {x : ι → ZMod n} {w : List (ι × Bool)} {R ε : ℝ}
    (hw : (w.length : ℝ) ≤ R) (hε0 : 0 ≤ ε)
    (hε : ∀ l : LatticeLink (ι → ZMod n) ι, torusDist l.site x ≤ R →
      ‖((W l : unitary A) : A) - 1‖ ≤ ε) (k : ℕ) :
    ‖((pathHolonomy (Pi.single · 1) W x (w.take k) : unitary A) : A) - 1‖ ≤ R * ε :=
  norm_pathHolonomy_take_sub_one_le_of_mem hw hε0
    (fun l hl ↦ hε l ((torusDist_le_of_mem_pathLinks hl).trans hw)) k

variable {L M : ℕ} [NeZero L] [NeZero M]

omit [NeZero M] in
/-- **The contour potential near the flat field**: if the links of the contours from the centre
of `z` are within `ε` of `1`, then `‖Λ(W) Y (z) - Λ(1) Y (z)‖ ≤ 2 (d L)² ε η` for `‖Y‖ ≤ η`. -/
theorem norm_stepContourPotential_sub_one_le {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (W : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    {Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A} {η ε : ℝ} (hY : ∀ l, ‖Y l‖ ≤ η)
    (hη : 0 ≤ η) (hε0 : 0 ≤ ε) (z : ι → ZMod M)
    (hlink : ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
      ∀ l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) Γ,
        ‖((W l : unitary A) : A) - 1‖ ≤ ε) :
    ‖(stepContourPotential F L M W Y z : A) - (stepContourPotential F L M 1 Y z : A)‖ ≤
      2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * ε * η := by
  set y := torusBlockCenter L M z
  have e : (stepContourPotential F L M W Y z : A) - (stepContourPotential F L M 1 Y z : A) =
      contourAverage F L fun _ Γ ↦ pathHolonomyDeriv W (Pi.single · 1) Y y Γ -
        pathHolonomyDeriv 1 (Pi.single · 1) Y y Γ := by
    simp only [stepContourPotential, LinearMap.coe_mk, AddHom.coe_mk]
    rw [contourAverage_sub]
  rw [e]
  refine norm_contourAverage_le hF fun n hn Γ hΓ ↦ ?_
  have hlen : (Γ.length : ℝ) ≤ ((Fintype.card ι * L : ℕ) : ℝ) := by
    exact_mod_cast length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
  have hpre : ∀ k ≤ Γ.length, ‖(((1 : unitary A) * pathHolonomy (Pi.single · 1) W y (Γ.take k) :
      unitary A) : A) - 1‖ ≤ ((Fintype.card ι * L : ℕ) : ℝ) * ε := fun k _ ↦ by
    rw [one_mul]
    refine (norm_pathHolonomy_sub_one_le fun l hl ↦ hlink n hn Γ hΓ l ?_).trans ?_
    · rw [pathLinks_take] at hl
      exact List.mem_of_mem_take hl
    · exact mul_le_mul_of_nonneg_right
        ((by exact_mod_cast List.length_take_le' k Γ : ((Γ.take k).length : ℝ) ≤ Γ.length).trans
          hlen) hε0
  have h := norm_unitaryConj_pathHolonomyDeriv_sub_le (Pi.single · 1) W Y hY Γ y 1 hpre
  have h1 (a : A) : unitaryConj (1 : unitary A) a = a := by simp [unitaryConj_apply]
  rw [h1] at h
  refine h.trans ?_
  have hdL : (0 : ℝ) ≤ ((Fintype.card ι * L : ℕ) : ℝ) := Nat.cast_nonneg _
  calc 2 * (Γ.length : ℝ) * (((Fintype.card ι * L : ℕ) : ℝ) * ε) * η
      ≤ 2 * ((Fintype.card ι * L : ℕ) : ℝ) * (((Fintype.card ι * L : ℕ) : ℝ) * ε) * η := by
        gcongr
    _ = 2 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * ε * η := by ring

/-- **The main term of one step** (CMP 98 (139), first inequality, read at the trivial field):
`‖Q^B(1) Y (c)‖ ≤ torusLineAverage ‖Y‖ (c)`. In every real coordinate `Q^B(1)` is the line average
(`map_stepBlockSumAverage_one`); a dual vector of norm `≤ 1` reads the norm. -/
theorem norm_stepBlockSumAverage_one_le (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod M) ι) :
    ‖(stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
      A)‖ ≤ Abelian.torusLineAverage L M (fun l ↦ ‖Y l‖) c := by
  obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ
    ((stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
      A))
  have h := map_stepBlockSumAverage_one (g : A →L[ℝ] ℝ).toLinearMap (V := 1) rfl Y c
  simp only [ContinuousLinearMap.coe_coe] at h
  have hgx' : g (stepBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c : A) =
      ‖(stepBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c : A)‖ := by
    simpa using hgx
  rw [← hgx', h]
  refine Abelian.torusLineAverage_mono (fun l ↦ ?_) c
  calc g (Y l : A) ≤ ‖g (Y l : A)‖ := Real.le_norm_self _
    _ ≤ ‖g‖ * ‖(Y l : A)‖ := g.le_opNorm _
    _ ≤ 1 * ‖(Y l : A)‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    _ = ‖Y l‖ := one_mul _

variable (ι A) in
/-- **The constant of one step of the block-sum average near the flat field**
(`norm_stepBlockSumAverage_sub_one_le`): `C_q (1 + R) + 4 (d L)² + 2 d L (π / 2 R² + L)`,
`R = 2 (d + 1) L`, `C_q = stepCompareConst` the constant of the one-step comparison (I3). -/
noncomputable def stepBlockSumConst (L : ℕ) [NeZero L] : ℝ :=
  stepCompareConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) +
    4 * ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 + 2 * ((Fintype.card ι * L : ℕ) : ℝ) *
      (Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 + L)

theorem stepBlockSumConst_nonneg (L : ℕ) [NeZero L] : 0 ≤ stepBlockSumConst ι A L := by
  have := stepCompareConst_nonneg (ι := ι) (A := A) L
  unfold stepBlockSumConst
  positivity

omit [NeZero M] in
/-- **The straight transport of a coarse link stays in its two blocks.** -/
theorem torusBlockIndex_mem_of_mem_pathLinks_replicate [NeZero M] (z : ι → ZMod M) (μ : ι)
    {l : LatticeLink (ι → ZMod (L * M)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L M z) (List.replicate L (μ, true))) :
    torusBlockIndex L M l.site ∈ ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) ∧
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) := by
  rw [mem_pathLinks_replicate_true] at hl
  obtain ⟨k, hk, rfl⟩ := hl
  have hstr (k : ℕ) (hk : k ≤ L) : torusBlockIndex L M (torusBlockCenter L M z +
      k • (Pi.single μ 1 : ι → ZMod (L * M))) ∈ ({z, z + Pi.single μ 1} : Finset (ι → ZMod M)) := by
    rcases torusBlockIndex_torusBlockCenter_add_nsmul (L := L) z μ hk with h | h
    · exact mem_insert.2 (Or.inl h)
    · exact mem_insert.2 (Or.inr (mem_singleton.2 h))
  refine ⟨hstr k hk.le, ?_⟩
  change torusBlockIndex L M (torusBlockCenter L M z +
    k • (Pi.single μ 1 : ι → ZMod (L * M)) + Pi.single μ 1) ∈ _
  rw [add_assoc, ← succ_nsmul]
  exact hstr (k + 1) hk

/-- **The two blocks of a coarse link lie near the centre of the first**: a site of the block `z`
or of `z + e_μ` is within `(d + 1) L` of the centre of `z`. -/
theorem torusDist_torusBlockCenter_le_of_mem_pair {z : ι → ZMod M} {μ : ι}
    {x : ι → ZMod (L * M)}
    (hx : torusBlockIndex L M x ∈ ({z, z + Pi.single μ 1} : Finset (ι → ZMod M))) :
    torusDist x (torusBlockCenter L M z) ≤ ((Fintype.card ι + 1) * L : ℕ) := by
  have : NeZero (L * M) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne M)⟩
  have hblock (z' : ι → ZMod M) (x : ι → ZMod (L * M)) (h : torusBlockIndex L M x = z') :
      torusDist x (torusBlockCenter L M z') ≤ Fintype.card ι * L := by
    have hc : torusBlockCenter L M z' = torusBlockSite L M z'
        (fun _ ↦ ⟨L / 2, Nat.div_lt_self (NeZero.pos L) one_lt_two⟩) := by
      funext ν
      simp [torusBlockCenter, torusBlockSite]
    have hx := torusBlockSite_torusBlockIndex_torusBlockPos (L := L) (N := M) x
    rw [h] at hx
    have := torusDist_torusBlockSite_le (L := L) (N := M) z' (torusBlockPos L M x)
      (fun _ ↦ ⟨L / 2, Nat.div_lt_self (NeZero.pos L) one_lt_two⟩)
    rwa [hx, ← hc] at this
  have hshift (y : ι → ZMod (L * M)) (n : ℕ) :
      torusDist (y + n • (Pi.single μ 1 : ι → ZMod (L * M))) y ≤ n := by
    induction n with
    | zero => simp [torusDist_self]
    | succ n ih =>
      calc torusDist (y + (n + 1) • (Pi.single μ 1 : ι → ZMod (L * M))) y
          ≤ torusDist (y + (n + 1) • (Pi.single μ 1 : ι → ZMod (L * M)))
              (y + n • (Pi.single μ 1 : ι → ZMod (L * M))) +
            torusDist (y + n • (Pi.single μ 1 : ι → ZMod (L * M))) y := torusDist_triangle _ _ _
        _ ≤ 1 + n := by
          refine add_le_add ?_ ih
          rw [succ_nsmul, ← add_assoc, torusDist_comm]
          exact torusDist_add_single_le _ μ
        _ = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rcases mem_insert.1 hx with h | h
  · refine (hblock z x h).trans ?_
    push_cast
    nlinarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
  · have h' := hblock _ x (mem_singleton.1 h)
    rw [torusBlockCenter_add_single] at h'
    calc torusDist x (torusBlockCenter L M z) ≤ torusDist x (torusBlockCenter L M z +
          L • (Pi.single μ 1 : ι → ZMod (L * M))) + torusDist (torusBlockCenter L M z +
            L • (Pi.single μ 1 : ι → ZMod (L * M))) (torusBlockCenter L M z) :=
          torusDist_triangle _ _ _
      _ ≤ Fintype.card ι * L + L := add_le_add h' (hshift _ L)
      _ = ((Fintype.card ι + 1) * L : ℕ) := by push_cast; ring

/-- **One step of the block-sum average near the flat field, on the two blocks** (the remainder
`Q''(V₀)` of CMP 98 (124), (139), in a gauge where the field is near `1` on the blocks; rs21 §3.3,
N1): if the plaquettes of `W` are within `δ < stepCompareRadius` of `1` and the links with both
ends in the two blocks of `c` are within `ε` of `1`, then for `‖Y‖ ≤ η`
`‖Q^B(W) Y (c) - Q^B(1) Y (c)‖ ≤ stepBlockSumConst (δ + ε) η`. Every transport read lies on the
loops, the straight path or the contours, which stay in the two blocks. -/
theorem norm_stepBlockSumAverage_sub_one_le_of_pair
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {δ ε η : ℝ} (hδ : 0 ≤ δ) (hδρ : δ < stepCompareRadius ι A L)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (c : LatticeLink (ι → ZMod M) ι)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (hY : ∀ l, ‖Y l‖ ≤ η) :
    ‖(stepBlockSumAverage contourFamily W Y c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
          A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) * η := by
  rw [stepBlockSumConst]
  set R : ℝ := ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) with hR
  set dL : ℝ := ((Fintype.card ι * L : ℕ) : ℝ) with hdL
  set Cq := stepCompareConst ι A L with hCq
  set y := torusBlockCenter L M c.site with hy
  set e : ι → ι → ZMod (L * M) := (Pi.single · 1) with he
  have hCq0 : 0 ≤ Cq := stepCompareConst_nonneg L
  have hη : 0 ≤ η := (norm_nonneg _).trans (hY ⟨0, c.dir⟩)
  have hstr (l : LatticeLink (ι → ZMod (L * M)) ι)
      (hl : l ∈ pathLinks e y (List.replicate L (c.dir, true))) :
      ‖((W l : unitary A) : A) - 1‖ ≤ ε :=
    hε l (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).1
      (torusBlockIndex_mem_of_mem_pathLinks_replicate c.site c.dir hl).2
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hstr ⟨y, c.dir⟩ (by
    rw [mem_pathLinks_replicate_true]
    exact ⟨0, NeZero.pos L, by simp⟩))
  have hR0 : 0 ≤ R := Nat.cast_nonneg _
  have hdL0 : 0 ≤ dL := Nat.cast_nonneg _
  have hLR : (L : ℝ) ≤ R := by
    rw [hR]
    exact_mod_cast (show L ≤ 2 * (Fintype.card ι + 1) * L by nlinarith)
  -- the root part
  have hq := norm_stepAverageDeriv_sub_linearAverageC_le W hδ hδρ hW c (ε := R * ε)
    (fun t ht k _ ↦ norm_pathHolonomy_take_sub_one_le_of_mem (by
      have h := length_blockLoopWord_le_of_mem ht c.dir
      rw [hR]
      exact_mod_cast h) hε0 (fun l hl ↦ hε l
        (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).1
        (torusBlockIndex_mem_of_mem_pathLinks_blockLoopWord ht hl).2) k)
    (fun k _ ↦ norm_pathHolonomy_take_sub_one_le_of_mem (by simpa using hLR) hε0 hstr k) Y hY
  rw [← coe_stepAverageDeriv_one] at hq
  -- the contour potentials at the two ends
  have hax (z : ι → ZMod M) (hz : z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
      (n : ι → ℤ) (hn : n ∈ blockOffsets L) (Γ : List (ι × Bool)) (hΓ : Γ ∈ contourFamily n)
      (l : LatticeLink (ι → ZMod (L * M)) ι) (hl : l ∈ pathLinks e (torusBlockCenter L M z) Γ) :
      ‖((W l : unitary A) : A) - 1‖ ≤ ε := by
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hΓ
    obtain ⟨h1, h2⟩ := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hl
    exact hε l (h1 ▸ hz) (h2 ▸ hz)
  have hΛ₀ := norm_stepContourPotential_sub_one_le isContourChoice_contourFamily W hY hη hε0
    c.site (hax c.site (by simp))
  have hΛ₁ := norm_stepContourPotential_sub_one_le isContourChoice_contourFamily W hY hη hε0
    (c.site + Pi.single c.dir 1) (hax _ (by simp))
  rw [← hdL] at hΛ₀ hΛ₁
  -- the averaged link
  have hbar := norm_torusBlockAverageMap_sub_one_le_of_near (V := W) c hδ hRM (fun p _ ↦ hW p)
    (a := ε) hstr
  rw [← hR] at hbar
  have hlam : ‖(stepContourPotential contourFamily L M
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y (c.site + Pi.single c.dir 1) : A)‖ ≤
      dL * η := by
    refine norm_contourAverage_le isContourChoice_contourFamily fun n hn Γ hΓ ↦
      (norm_pathHolonomyDeriv_le _ _ Y hY _ Γ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hη
    rw [hdL]
    exact_mod_cast length_le_of_mem_contourFamily hn hΓ
  -- the decomposition
  set Wc := torusBlockAverageMap L M W c
  set a₀ := (stepContourPotential contourFamily L M W Y c.site : A)
  set b₀ := (stepContourPotential contourFamily L M
    (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c.site : A)
  set a₁ := (stepContourPotential contourFamily L M W Y (c.site + Pi.single c.dir 1) : A)
  set b₁ := (stepContourPotential contourFamily L M
    (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y (c.site + Pi.single c.dir 1) : A)
  have hexp : (stepBlockSumAverage contourFamily W Y c : A) -
      (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
        A) = ((stepAverageDeriv L M W Y c : A) - (stepAverageDeriv L M 1 Y c : A)) - (a₀ - b₀) +
      (unitaryConj Wc (a₁ - b₁) + (unitaryConj Wc b₁ - b₁)) := by
    rw [stepBlockSumAverage_apply, stepBlockSumAverage_apply, Pi.sub_apply, Pi.sub_apply,
      AddSubgroupClass.coe_sub, AddSubgroupClass.coe_sub, coe_gaugeDirection_apply,
      coe_gaugeDirection_apply, torusBlockAverageMap_one, map_sub, unitaryConj_apply,
      unitaryConj_apply]
    simp only [Pi.one_apply, OneMemClass.coe_one, one_mul, star_one, mul_one]
    change _ - (a₀ - (Wc : A) * a₁ * star (Wc : A)) - (_ - (b₀ - b₁)) = _
    noncomm_ring
  rw [hexp]
  have hconj := norm_unitaryConj_sub_le Wc b₁
  calc ‖((stepAverageDeriv L M W Y c : A) - (stepAverageDeriv L M 1 Y c : A)) - (a₀ - b₀) +
        (unitaryConj Wc (a₁ - b₁) + (unitaryConj Wc b₁ - b₁))‖
      ≤ ‖(stepAverageDeriv L M W Y c : A) - (stepAverageDeriv L M 1 Y c : A)‖ + ‖a₀ - b₀‖ +
          (‖a₁ - b₁‖ + 2 * ‖(Wc : A) - 1‖ * ‖b₁‖) := by
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans le_rfl) ?_)
        refine (norm_add_le _ _).trans (add_le_add (norm_unitaryConj_apply _ _).le hconj)
    _ ≤ Cq * (δ + R * ε) * η + 2 * dL ^ 2 * ε * η +
          (2 * dL ^ 2 * ε * η + 2 * (Real.pi / 2 * (R ^ 2 * δ) + L * ε) * (dL * η)) := by
        gcongr
    _ ≤ (Cq * (1 + R) + 4 * dL ^ 2 + 2 * dL * (Real.pi / 2 * R ^ 2 + L)) * (δ + ε) * η := by
        have h1 : δ + R * ε ≤ (1 + R) * (δ + ε) := by nlinarith
        have h2 : Real.pi / 2 * (R ^ 2 * δ) + L * ε ≤ (Real.pi / 2 * R ^ 2 + L) * (δ + ε) := by
          have : 0 ≤ Real.pi / 2 * R ^ 2 * ε + L * δ := by positivity
          nlinarith
        have h1' := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCq0 hη)
        have h2' := mul_le_mul_of_nonneg_left h2 (mul_nonneg (mul_nonneg zero_le_two hdL0) hη)
        have h3 : 4 * dL ^ 2 * ε * η ≤ 4 * dL ^ 2 * (δ + ε) * η := by
          have := mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * dL ^ 2) hδ) hη
          nlinarith
        nlinarith

/-- **One step of the block-sum average near the flat field** (the remainder `Q''(V₀)` of
CMP 98 (124), (139), in a gauge where the field is near `1` around the block): if the plaquettes
of `W` are within `δ < stepCompareRadius` of `1` and the links within `R = 2 (d + 1) L` of the
centre of the block of `c` are within `ε` of `1`, then for `‖Y‖ ≤ η`
`‖Q^B(W) Y (c) - Q^B(1) Y (c)‖ ≤ stepBlockSumConst (δ + ε) η`. The two blocks of `c` lie within
`(d + 1) L` of the centre (`norm_stepBlockSumAverage_sub_one_le_of_pair`). -/
theorem norm_stepBlockSumAverage_sub_one_le {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {δ ε η : ℝ} (hδ : 0 ≤ δ) (hδρ : δ < stepCompareRadius ι A L)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (c : LatticeLink (ι → ZMod M) ι)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusDist l.site (torusBlockCenter L M c.site) ≤
      ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (hY : ∀ l, ‖Y l‖ ≤ η) :
    ‖(stepBlockSumAverage contourFamily W Y c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
          A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) * η :=
  norm_stepBlockSumAverage_sub_one_le_of_pair hδ hδρ hRM hW c (fun l h1 _ ↦ hε l
    ((torusDist_torusBlockCenter_le_of_mem_pair h1).trans (by
      exact_mod_cast (show (Fintype.card ι + 1) * L ≤ 2 * (Fintype.card ι + 1) * L by
        nlinarith)))) Y hY

/-- **One step of the block-sum average near the flat field, summed over the two blocks**
(rs21 §3.3, the support operator of (3.9); CMP 98 (139)–(140)): with the hypotheses of
`norm_stepBlockSumAverage_sub_one_le_of_pair`, for every `Y`,
`‖Q^B(W) Y (c) - Q^B(1) Y (c)‖ ≤ stepBlockSumConst (δ + ε) ∑ ‖Y(l)‖`, the sum over the links with
both ends in the two blocks of `c`. Both averages read only those links
(`stepBlockSumAverage_congr`); split `Y` there into its links and apply the bound to each. -/
theorem norm_stepBlockSumAverage_sub_one_le_sum
    {W : LatticeLink (ι → ZMod (L * M)) ι → unitary A}
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hδρ : δ < stepCompareRadius ι A L)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    (hW : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ δ)
    (c : LatticeLink (ι → ZMod M) ι)
    (hε : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → ‖((W l : unitary A) : A) - 1‖ ≤ ε)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    ‖(stepBlockSumAverage contourFamily W Y c : A) -
        (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c :
          A)‖ ≤ stepBlockSumConst ι A L * (δ + ε) *
      ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
        torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖Y l‖ := by
  classical
  set P := univ.filter (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
    torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
    torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset _)) with hP
  set Y' : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A := ∑ l ∈ P, Pi.single l (Y l)
    with hY'
  have hYY' : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → Y l = Y' l := fun l h1 h2 ↦ by
    rw [hY', Finset.sum_apply, Finset.sum_eq_single l (fun l' _ hl' ↦ Pi.single_eq_of_ne' hl' _)
      (fun h ↦ absurd (mem_filter.2 ⟨mem_univ _, h1, h2⟩) h), Pi.single_eq_same]
  rw [stepBlockSumAverage_congr isContourChoice_contourFamily hYY',
    stepBlockSumAverage_congr isContourChoice_contourFamily hYY', hY', map_sum, map_sum,
    Finset.sum_apply, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum,
    AddSubmonoidClass.coe_finsetSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ ?_)
  refine norm_stepBlockSumAverage_sub_one_le_of_pair hδ hδρ hRM hW c hε _ fun l' ↦ ?_
  by_cases h : l' = l
  · subst h
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, norm_zero]
    exact norm_nonneg _

end Near

/-! ### One step acting on `|A|` (CMP 98 (139)) -/

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- **CMP 98 (139), the remainder `Q''(V₀)`**: on the torus `(ℤ/LM)^ι`, `L M ≥ 2 (R + 1)`,
`R = 2 (d + 1) L`, at a background `V` whose plaquettes are within `δ < stepCompareRadius` of
`1`, with `u` the axial frame from the centre `y` of the block of the coarse link `c`
(`baseFrame`, Bałaban's `R_{0,c₋}`), the block-sum average is the transported flat average
`Q_{V₀} B = Ad(u(y)⁻¹) Q^B(1) (Ad(u⁻¹) B)` up to `C_B (1 + R) δ ∑_{B(c₋) ∪ B(c₊)} ‖B‖`. In the
frame the links within `R` are within `R δ` of `1` (`norm_baseAxial_sub_one_le_of_le`); by
covariance the difference is that of `Q^B` there and at `1`, which reads only the two blocks
(`stepBlockSumAverage_congr`) and is bounded near the flat field
(`norm_stepBlockSumAverage_sub_one_le`). -/
theorem norm_stepBlockSumAverage_sub_baseFrame_le
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L)
    (hV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    ‖(stepBlockSumAverage contourFamily V B c : A) -
        unitaryConj (baseFrame V (torusBlockCenter L M c.site) (torusBlockCenter L M c.site))⁻¹
          (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
            (frameConjInv (fun x ↦ (baseFrame V (torusBlockCenter L M c.site) x)⁻¹) B) c)‖ ≤
      stepBlockSumConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * δ *
        blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c := by
  set R : ℕ := 2 * (Fintype.card ι + 1) * L with hR
  set y := torusBlockCenter L M c.site with hy
  set u := baseFrame V y with hu
  set V' := baseAxial V y with hV'
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) B with hY'
  set S := blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c with hS
  -- the axial gauge from the centre
  have hV'p : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V' p : unitary A) : A) - 1‖ ≤ δ :=
    fun p ↦ by
      rw [hV', baseAxial, norm_plaquetteHolonomy_gaugeTransform_sub_one]
      exact hV p
  have hV'l : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusDist l.site y ≤ (R : ℝ) →
      ‖((V' l : unitary A) : A) - 1‖ ≤ R * δ :=
    fun l hl ↦ norm_baseAxial_sub_one_le_of_le hδ y hRM (fun p _ ↦ hV p) l hl
  have hdV := differentiableAt_stepCoord V hδ hδρ hV
  have hdV' := differentiableAt_stepCoord V' hδ hδρ hV'p
  -- covariance
  have hYY : frameConjInv u Y' = B := by
    funext l
    refine Subtype.ext ?_
    rw [coe_frameConjInv_apply, hY', coe_frameConjInv_apply, inv_inv]
    simp only [← Unitary.star_eq_inv, Unitary.coe_star, star_star, ← mul_assoc,
      Unitary.star_mul_self_of_mem (u l.site).2, one_mul]
    rw [mul_assoc, Unitary.star_mul_self_of_mem (u l.site).2, mul_one]
  have hcov := coe_stepBlockSumAverage_gaugeTransform contourFamily u (V := V) (V' := V') rfl hdV
    hdV' Y' c
  rw [hYY] at hcov
  have hB : (stepBlockSumAverage contourFamily V B c : A) =
      unitaryConj (u y)⁻¹ (stepBlockSumAverage contourFamily V' Y' c) := by
    rw [hcov, unitaryConj_inv_unitaryConj]
  -- the restriction to the two blocks
  have hY'n : ∀ l, ‖Y' l‖ = ‖B l‖ := fun l ↦ by
    change ‖(Y' l : A)‖ = ‖(B l : A)‖
    rw [hY', coe_frameConjInv_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
  set Z : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A := fun l ↦
    if torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) then Y' l else 0 with hZ
  have hZY : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      torusBlockIndex L M l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) → Y' l = Z l :=
    fun l h1 h2 ↦ by simp only [hZ, h1, h2, and_self, ↓reduceIte]
  have hZn : ∀ l, ‖Z l‖ ≤ S := fun l ↦ by
    simp only [hZ]
    split_ifs with h
    · rw [hY'n]
      exact le_blockPairSum _ (fun _ ↦ norm_nonneg _) (by simpa using h.1) (by simpa using h.2)
    · rw [norm_zero]
      exact blockPairSum_nonneg _ (fun _ ↦ norm_nonneg _) c
  have hrem := norm_stepBlockSumAverage_sub_one_le hδ hδρ hRM hV'p c (ε := R * δ) hV'l Z hZn
  rw [← stepBlockSumAverage_congr isContourChoice_contourFamily hZY,
    ← stepBlockSumAverage_congr isContourChoice_contourFamily (W := 1) hZY] at hrem
  rw [hB, ← map_sub, norm_unitaryConj_apply]
  refine hrem.trans (le_of_eq ?_)
  ring

/-- **CMP 98 (139), the two inequalities together**: under the hypotheses of
`norm_stepBlockSumAverage_sub_baseFrame_le`,
`‖Q^B(V) B (c)‖ ≤ torusLineAverage ‖B‖ (c) + C_B (1 + R) δ ∑_{B(c₋) ∪ B(c₊)} ‖B‖`: the main term
`|Q_{V₀} A| ≤ Q |A|` is the flat average of the transported field
(`norm_stepBlockSumAverage_one_le`), whose norms are those of `B`. -/
theorem norm_stepBlockSumAverage_le (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L)
    (hV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    ‖(stepBlockSumAverage contourFamily V B c : A)‖ ≤
      Abelian.torusLineAverage L M (fun l ↦ ‖B l‖) c +
        stepBlockSumConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * δ *
          blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c := by
  set y := torusBlockCenter L M c.site
  set u := baseFrame V y
  set Y' := frameConjInv (fun x ↦ (u x)⁻¹) B with hY'
  have hY'n : (fun l ↦ ‖Y' l‖) = fun l ↦ ‖B l‖ := funext fun l ↦ by
    change ‖(Y' l : A)‖ = ‖(B l : A)‖
    rw [hY', coe_frameConjInv_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
  have hmain := norm_stepBlockSumAverage_one_le Y' c
  rw [hY'n] at hmain
  refine (norm_le_insert' _ (unitaryConj (u y)⁻¹ (stepBlockSumAverage contourFamily
    (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y' c))).trans (add_le_add ?_
      (norm_stepBlockSumAverage_sub_baseFrame_le hRM hδ hδρ hV B c))
  rw [norm_unitaryConj_apply]
  exact hmain

variable (ι A) in
/-- **The constant of CMP 98 (139) in Bałaban's normalisation**: `C_B (1 + R) L^{d - 1}`,
`R = 2 (d + 1) L` (`norm_inv_smul_stepBlockSumAverage_le`); it depends on `d`, `L` and `A` only. -/
noncomputable def stepMajorantConst (L : ℕ) [NeZero L] : ℝ :=
  stepBlockSumConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) *
    (L : ℝ) ^ Fintype.card ι / L

theorem stepMajorantConst_nonneg (L : ℕ) [NeZero L] : 0 ≤ stepMajorantConst ι A L := by
  have := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  unfold stepMajorantConst
  positivity

/-- **CMP 98 (139) in Bałaban's normalisation** (T. Bałaban, CMP 98 (1985), 17, (139)–(140)): on
the torus `(ℤ/LM)^ι`, `L M ≥ 2 (2 (d + 1) L + 1)`, at a background `V` whose plaquettes are within
`α₀ < stepCompareRadius` of `1`, the one-step operator `Q(V₀) = L⁻¹ Q^B(V₀)` satisfies
`|Q(V₀) A| ≤ Q |A| + C α₀ Q'' |A|` on every coarse link `c`, with `Q = L⁻¹ torusLineAverage`,
`(Q'' |A|)_c = L^{-d} ∑_{b ∈ B(c₋) ∪ B(c₊)} |A_b|` (140) and `C = stepMajorantConst`, which
depends on `d`, `L` and `A` only, not on the torus (Bałaban's `C₁' L²`). -/
theorem norm_inv_smul_stepBlockSumAverage_le
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hα₀ρ : α₀ < stepCompareRadius ι A L)
    (hV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ α₀)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    ‖(L : ℝ)⁻¹ • (stepBlockSumAverage contourFamily V B c : A)‖ ≤
      (L : ℝ)⁻¹ * Abelian.torusLineAverage L M (fun l ↦ ‖B l‖) c + stepMajorantConst ι A L * α₀ *
        (((L : ℝ) ^ Fintype.card ι)⁻¹ * blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c) := by
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLd : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le)]
  refine (mul_le_mul_of_nonneg_left (norm_stepBlockSumAverage_le hRM hα₀ hα₀ρ hV B c)
    (inv_nonneg.2 hL.le)).trans (le_of_eq ?_)
  unfold stepMajorantConst
  field_simp

end Step

end LatticeGauge
