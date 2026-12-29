/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverseBound
public import GibbsMeasure.Model.LatticeGauge.TowerFaceInverse
public import GibbsMeasure.Model.LatticeGauge.BlockSumBound
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerMajorant
public import Mathlib.Algebra.Order.Field.GeomSum

/-!
# The mixed right inverse at a curved background

For a background `U` of the finest torus of the tower and retained bonds `R j` at every level, the
linearised averages on the retained bonds `Q_U` (`structureAverageDeriv`: the linearised averages
`Q_j(U)` of `TowerFluctuation`, the derivatives of the right-trivialised averaged fields), the
face right inverse of retained data `J_U = ∑_j J_j I_j` (`structureFaceInverse`, `J_j` the face
right inverse along the tower `towerFaceInverse`, `I_j` the extension by zero `structureExtend`),
the defect `E_U = Q_U J_U - 1` (`structureFaceDefect`) and `R_U = J_U (1 - E_U)`
(`structureRightInverse`). Research source: RS18 round 5, §19.2
(`codex/research/rs18/solution-r5.md`), (R5.21). The flat counterparts (complex coordinates at the
flat field) are `structureFaceFieldC`, `structureFaceDefectC`, `structureRightInverseC` of
`LargeField/MixedRightInverse`.

**Everything is on the read cone of the retained bonds** (RS18 §19.3, A1c): sets `S ℓ` of links
closed under reading (`blockAverageReadLinks`) with `R j ⊆ S j`. The hypotheses at the background
are those of `towerAverageDeriv_towerFaceInverse_of_rows` on the rows of `S` only: the row chain
rule `Q_ℓ(U)(c) = (q_ℓ ∘ Q_{ℓ+1}(U))(c)`, `c ∈ S ℓ` (`H`, from
`exists_towerAverageDeriv_apply_eq_of_cone` for backgrounds whose loops on `S` are near `1`), and
the plaquettes of `Ū^{ℓ+1}(U)` in the box of the frame of each row of `S ℓ` within `a_ℓ` of `1`
with `a_ℓ < stepCompareRadius`, `θ_ℓ = C a_ℓ < 1`, on a tower with `2 R < L N`. Nothing is
assumed off the cone; the global forms are the case `S ℓ = univ`.

* `structureFaceDefect_apply`: **the defect on a retained bond** is the sum of the linearised
  averages of the face right inverses of the other levels (`Q_i J_i = 1` on the rows of `S i`).
* `towerAverageDeriv_towerFaceInverse_apply_eq_zero_of_forall`: `Q_i(U) J_j B (c) = 0` if `B`
  vanishes on the level-`j` links of the crossing links read on `c` (the locality
  `towerAverageDeriv_apply_eq_zero_of_cone` and the support `towerFaceInverse_apply_eq_zero`).
* **`E_U² = 0`** for separation `ϱ ≥ L + d + 1` (`structureFaceDefect_structureFaceDefect`):
  the geometric two-step exclusion of the flat case (R5.11), unchanged at a curved background.
* **(R5.21)** `Q_U R_U = 1` (`structureAverageDeriv_comp_structureRightInverse`, and
  `exists_structureAverageDeriv_comp_structureRightInverse` with the radius of the chain rule).

**Bounds, supremum norms.** One depth at each link
(`towerFaceInverse_structureExtend_apply_eq_zero`, `structureFaceInverse_apply_eq`), so
`‖J_U b‖ ≤ e^{2σ} ‖b‖` for `θ_ℓ ≤ 1 / 2`, `∑ θ_ℓ ≤ σ`
(`norm_structureFaceInverse_apply_le`); (R5.13) at `U`: `E_U b = q_i (I_{i+1} b_{i+1})` on the
level `i < K` and `0` at `K` (`structureFaceDefect_castSucc_apply`,
`structureFaceDefect_last_apply`), so `‖E_U b‖ ≤ (C_Q + 1 / 2) ‖b‖`, `C_Q = 4 (d + 1) L`
(`norm_structureFaceDefect_le`, from `norm_stepAverageDeriv_apply_apply_le_of_near`), and
`‖R_U b‖ ≤ e^{2σ} (1 + C_Q + 1 / 2) ‖b‖` (`norm_structureRightInverse_le` from the row chain rule;
`exists_norm_structureRightInverse_le` with it proved, for loops near `1` on `S`), which
implies the supremum part `e^{2σ} (1 + B_q)` of (R5.23), `B_q = 2 d L^d (C_Q + 1 / 2)`.

**Face-count transpose bounds.** `∑_l ‖r_W B l‖ ≤ L^{d-1} (1 - θ)⁻¹ ∑_c ‖B c‖`
(`sum_norm_stepFaceInverse_le`), `∑_l ‖J_i B l‖ ≤ (L^{d-1})^{K-i} κ_i ∑_c ‖B c‖`
(`sum_norm_towerFaceInverse_le`) and `∑_l p_l ‖J_U b l‖ ≤ e^{2σ} ∑_{j,c} ‖b_j c‖` with the
face-count weights `p_l` (`sum_faceCountWeight_mul_norm_structureFaceInverse_le`).

The column bound of `q(W)` on a set `T` of rows, `∑_{c ∈ T} ‖q(W) Y c‖ ≤ 2 d (C_Q + θ) ∑_l ‖Y l‖`
(entries bounded by `C_Q + θ`, at most `2 d` coarse links reading a fine link;
`sum_norm_stepAverageDeriv_apply_le`),
gives the column bound of `E_U` (`sum_sum_norm_structureFaceDefect_le`) and the transpose part of
(R5.23) for `R_U`: `∑_l p_l ‖R_U b l‖ ≤ e^{2σ} (1 + 2 d (C_Q + 1 / 2)) ∑_{j,c} ‖b_j c‖`
(`sum_faceCountWeight_mul_norm_structureRightInverse_le` from the row chain rule;
`exists_sum_faceCountWeight_mul_norm_structureRightInverse_le` with it proved), which implies RS18's
`e^{2σ} (1 + 2 d B_q)`.

**The curvature profile (A1c (iii)).** For a fine field with plaquettes within `α₀ η²` of `1`
(CMP 98 (52); for `exp Z` with `‖Z‖_η ≤ r` on the curl-aware ball, `α₀ = r + 16 r²` by
`norm_plaquetteHolonomy_expField_sub_one_le_of_curlC`) the averaged fields
`Ū^{ℓ+1}` have plaquettes within `a_ℓ = 2 α₀ L^{-2(ℓ+1)}`
(`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_inv_pow`), `∑_ℓ L^{-2(ℓ+1)} ≤ (L² - 1)⁻¹`
(`sum_range_inv_pow_succ_sq_le`), so `∑ θ_ℓ ≤ σ = 2 C α₀ / (L² - 1)` and (R5.23) holds on that ball
uniformly in the volume and the depth (`exists_norm_structureRightInverse_le_of_plaquette`;
witness `norm_structureRightInverse_one_le`).

**Not here.** The cone of an adapted background (RS18 §19.3): that its loops and the plaquettes of
the boxes of its rows are small is the regularity of the background on the read cone of its
retained bonds, to be supplied by the large-field step that builds it; the identification of the
complexified blocks `(D_c)_ℂ` with the blocks of the complex derivative of the holomorphic average
(`TowerFaceInverse`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-! ### The objects -/

section Defs

omit [Nonempty ι] [NeZero L] [NeZero N] in
variable (A) in
/-- **The extension by zero of retained data of the level `j`** (RS18 §18.1, `I_j`). -/
noncomputable def structureExtend
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (j : Fin (K + 1)) :
    ((j : Fin (K + 1)) → R j → selfAdjoint A) →L[ℝ]
      (LatticeLink (ι → ZMod (towerSize L N j)) ι → selfAdjoint A) :=
  ContinuousLinearMap.pi fun c ↦ if hc : c ∈ R j then
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : R j ↦ selfAdjoint A) ⟨c, hc⟩).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin (K + 1) ↦ R j → selfAdjoint A) j)
  else 0

omit [Nonempty ι] [NeZero L] [NeZero N] in
theorem structureExtend_apply
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (j : Fin (K + 1)) (b : (j : Fin (K + 1)) → R j → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
    structureExtend A R j b c = if hc : c ∈ R j then b j ⟨c, hc⟩ else 0 := by
  simp only [structureExtend, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- **The face right inverse of retained data at a background** (RS18 §19.2, `J_U = ∑_j J_j I_j`):
`J_j = towerFaceInverse` from the level `j`. -/
noncomputable def structureFaceInverse
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    ((j : Fin (K + 1)) → R j → selfAdjoint A) →L[ℝ] FineField ι A L N K :=
  ∑ j : Fin (K + 1), (towerFaceInverse L N K U j).comp (structureExtend A R j)

omit [Nonempty ι] [NeZero L] [NeZero N] in
/-- **The linearised averages on the retained bonds at a background** (RS18 (R5.21), `Q_U`): the
linearised averages `Q_j(U)` (`towerAverageDeriv`) on the retained bonds `R j` of every level. -/
noncomputable def structureAverageDeriv
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    FineField ι A L N K →L[ℝ] ((j : Fin (K + 1)) → R j → selfAdjoint A) :=
  ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c : R j ↦
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦ selfAdjoint A)
      (c : LatticeLink (ι → ZMod (towerSize L N j)) ι)).comp (towerAverageDeriv U j)

/-- **The defect of the face right inverse at a background** (RS18 §19.2, `E_U = Q_U J_U - 1`). -/
noncomputable def structureFaceDefect
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    ((j : Fin (K + 1)) → R j → selfAdjoint A) →L[ℝ] ((j : Fin (K + 1)) → R j → selfAdjoint A) :=
  (structureAverageDeriv U R).comp (structureFaceInverse U R) - ContinuousLinearMap.id ℝ _

/-- **The mixed right inverse at a background** (RS18 (R5.21), `R_U = J_U (1 - E_U)`). -/
noncomputable def structureRightInverse
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    ((j : Fin (K + 1)) → R j → selfAdjoint A) →L[ℝ] FineField ι A L N K :=
  (structureFaceInverse U R).comp (ContinuousLinearMap.id ℝ _ - structureFaceDefect U R)

omit [Nonempty ι] [NeZero L] [NeZero N] in
@[simp]
theorem structureAverageDeriv_apply
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (Y : FineField ι A L N K) (j : Fin (K + 1)) (c : R j) :
    structureAverageDeriv U R Y j c = towerAverageDeriv U j Y c :=
  rfl

theorem structureFaceInverse_apply
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (b : (j : Fin (K + 1)) → R j → selfAdjoint A) :
    structureFaceInverse U R b =
      ∑ j : Fin (K + 1), towerFaceInverse L N K U j (structureExtend A R j b) := by
  simp [structureFaceInverse]

end Defs

/-! ### The defect and the right inverse (R5.21) -/

section Mixed

/-- **The defect on a retained bond** (RS18 §19.2, on a read cone): for sets `S ℓ` of links closed
under reading containing the bonds `R j`, at a background whose rows on `S` satisfy the chain rule
(`H`) with `D_c` invertible for `c ∈ S ℓ`, `E_U b (i, c)` is the sum over the other levels `j ≠ i`
of the linearised averages `Q_i(U) J_j I_j b` on `c`, since `Q_i(U) J_i I_i b = I_i b` on the rows
of `S i` (`towerAverageDeriv_towerFaceInverse_of_rows`). -/
theorem structureFaceDefect_apply (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ R j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    (b : (j : Fin (K + 1)) → R j → selfAdjoint A) (i : Fin (K + 1)) (c : R i) :
    structureFaceDefect U R b i c = ∑ j ∈ univ.erase i,
      towerAverageDeriv U i (towerFaceInverse L N K U j (structureExtend A R j b)) c := by
  have hi : (i : ℕ) ≤ K := Nat.le_of_lt_succ i.2
  have hB : ∀ c' ∉ S i, structureExtend A R i b c' = 0 := fun c' hc' ↦ by
    rw [structureExtend_apply, dite_eq_right fun h ↦ hc' (hRS i c' h)]
  simp only [structureFaceDefect, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, Pi.sub_apply, structureAverageDeriv_apply,
    structureFaceInverse_apply, map_sum, Finset.sum_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    towerAverageDeriv_towerFaceInverse_of_rows hN S hS H hU hi _ hB c (hRS i c c.2),
    structureExtend_apply, dite_eq_left c.2, add_sub_cancel_left]

/-- **Vanishing of a linearised average of a face right inverse on a row of a read cone**: for
sets `S ℓ` of links closed under reading at a background whose rows on `S` satisfy the chain rule,
if `B` vanishes on the link of level `j` of every fine link crossing a face of level `j` whose end
points lie in the blocks of level `i` of the end points of `c ∈ S i`, then `Q_i(U) J_j B (c) = 0`
(`towerAverageDeriv_apply_eq_zero_of_cone`). -/
theorem towerAverageDeriv_towerFaceInverse_apply_eq_zero_of_forall
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    {S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)}
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    {i j : ℕ} (hi : i ≤ K) (hj : j ≤ K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} (hc : c ∈ S i)
    {B : LatticeLink (ι → ZMod (towerSize L N j)) ι → selfAdjoint A}
    (hB : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (towerIndex L N K i l.site = c.site ∨
        towerIndex L N K i l.site = c.site + Pi.single c.dir 1) →
      (towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N K i (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      towerIndex L N K j (l.site + Pi.single l.dir 1) =
        towerIndex L N K j l.site + Pi.single l.dir 1 →
      B ⟨towerIndex L N K j l.site, l.dir⟩ = 0) :
    towerAverageDeriv U i (towerFaceInverse L N K U j B) c = 0 :=
  towerAverageDeriv_apply_eq_zero_of_cone hS H hi hc fun l h₁ h₂ ↦
    towerFaceInverse_apply_eq_zero U hj (hB l (by simpa using h₁) (by simpa using h₂))

variable {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **`E_U² = 0`** (RS18 §19.2, (R5.11) at a curved background, on the read cone of the retained
bonds): for separation `ϱ ≥ L + d + 1`, sets `S ℓ` closed under reading containing the retained
bonds, and a background whose rows on `S` satisfy the chain rule with `D_c` invertible on `S`, the
defect of the face right inverse of the retained bonds has square zero. -/
theorem structureFaceDefect_structureFaceDefect (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    structureFaceDefect U (retainedBonds L N K Ω)
      (structureFaceDefect U (retainedBonds L N K Ω) b) = 0 := by
  have hϱL : (L : ℝ) ≤ ϱ := by
    have : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    linarith
  funext i c
  rw [structureFaceDefect_apply hN _ S hRS hS H hU]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  refine towerAverageDeriv_towerFaceInverse_apply_eq_zero_of_forall hS H
    (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2) (hRS i c c.2) fun l hr₁ hr₂ hcross ↦ ?_
  rw [structureExtend_apply]
  split_ifs with hc'
  · have hj1 : (j : ℕ) = i + 1 :=
      (val_eq_or_eq_succ_of_face_read hΩ hϱL c.2 hc' rfl hcross hr₁ hr₂).resolve_left
        fun h ↦ hji (Fin.ext h)
    rw [structureFaceDefect_apply hN _ S hRS hS H hU]
    refine Finset.sum_eq_zero fun j' hj' ↦ ?_
    have hj'j : j' ≠ j := Finset.ne_of_mem_erase hj'
    refine towerAverageDeriv_towerFaceInverse_apply_eq_zero_of_forall hS H
      (Nat.le_of_lt_succ j.2) (Nat.le_of_lt_succ j'.2) (hRS j _ hc') fun l' hr₁' hr₂' hcross' ↦ ?_
    rw [structureExtend_apply]
    split_ifs with hc''
    · exfalso
      have hj'1 : (j' : ℕ) = j + 1 :=
        (val_eq_or_eq_succ_of_face_read hΩ hϱL hc' hc'' rfl hcross' hr₁' hr₂').resolve_left
          fun h ↦ hj'j (Fin.ext h)
      have hj'K := j'.2
      -- `l'.site` has layer at most `K - j'`, so it is not in `Ω_{K-i-1}`
      have hlay := layer_le_of_towerIndex_mem_retainedBonds hΩ hc'' (Or.inl rfl)
      have hmem := mem_pred_of_towerIndex_mem_pair hΩ hϱ hj1 (by omega)
        ((mem_retainedBonds).1 c.2).1 hr₁' (Or.inl rfl) hr₁
      have hx0 := hΩ.antitone_le (Nat.zero_le _) (by omega) hmem
      have := (hΩ.mem_iff_le_layer (by omega) hx0).1 hmem
      omega
    · rfl
  · rfl

/-- **The mixed right inverse at a curved background, on the read cone of the retained bonds**
(RS18 (R5.21)): for separation `ϱ ≥ L + d + 1`, sets `S ℓ` closed under reading containing the
retained bonds, and a background whose rows on `S` satisfy the chain rule with `D_c` invertible on
`S`, `R_U = J_U (1 - E_U)` is a right inverse of the linearised averages on the retained bonds,
`Q_U R_U = (1 + E_U)(1 - E_U) = 1`. -/
theorem structureAverageDeriv_comp_structureRightInverse (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ) :
    (structureAverageDeriv U (retainedBonds L N K Ω)).comp
        (structureRightInverse U (retainedBonds L N K Ω)) = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun b ↦ ?_
  have hQJ (x : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
      structureAverageDeriv U (retainedBonds L N K Ω)
          (structureFaceInverse U (retainedBonds L N K Ω) x) =
        structureFaceDefect U (retainedBonds L N K Ω) x + x := by
    simp [structureFaceDefect]
  simp only [structureRightInverse, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply, map_sub, hQJ,
    structureFaceDefect_structureFaceDefect hN S hRS hS H hU hΩ hϱ]
  abel

/-- **The mixed right inverse at a curved background, on the read cone of the retained bonds,
uniformly in the volume and the depth** (RS18 (R5.21), §19.3): there is `r > 0` such that on every
tower with `2 R < L N`, for every domain sequence with separation `ϱ ≥ L + d + 1` and sets `S ℓ` of
links closed under reading containing the retained bonds, at every background `U` whose loops on
the links of `S ℓ`, `ℓ < K`, are within `r` of `1` and whose rows of `S ℓ` have the plaquettes of
the boxes of their frames within `a_ℓ < stepCompareRadius` of `1` with `θ_ℓ = C a_ℓ < 1`:
`Q_U R_U = 1` (the row chain rule by `exists_towerAverageDeriv_apply_eq_of_cone`). Nothing is
assumed off the cone. -/
theorem exists_structureAverageDeriv_comp_structureRightInverse : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
    ∀ (M : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
    IsDomainSequence L N K M ϱ Ω → (L : ℝ) + Fintype.card ι + 1 ≤ ϱ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)),
    (∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1)) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1))
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ < r) →
    ∀ a : ℕ → ℝ, (∀ ℓ < K, 0 ≤ a ℓ) → (∀ ℓ < K, a ℓ < stepCompareRadius ι A L) →
    (∀ ℓ < K, stepOntoConst ι A L * a ℓ < 1) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ) →
    (structureAverageDeriv U (retainedBonds L N K Ω)).comp
      (structureRightInverse U (retainedBonds L N K Ω)) = ContinuousLinearMap.id ℝ _ := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_apply_eq_of_cone (ι := ι) (A := A) (L := L)
  exact ⟨r, hr, fun N K _ hN M ϱ Ω hΩ hϱ U S hRS hS hloop a ha₀ haρ hθ hW ↦
    structureAverageDeriv_comp_structureRightInverse hN S hRS hS (H N U S hS hloop).2
      (fun ℓ hℓ c hc ↦ (isUnit_and_norm_ringInverse_stepFaceBlock_le
        (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).1
        (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).2 _ c (ha₀ ℓ hℓ) (haρ ℓ hℓ) (hW ℓ hℓ c hc)
        (hθ ℓ hℓ)).1) hΩ hϱ⟩

/-- **Witness of the hypotheses**: at the flat background (`a = 0`, every link in the cone), on
every tower with `2 R < L N` and for every domain sequence with separation `ϱ ≥ L + d + 1`,
`Q_1 R_1 = 1`. -/
theorem structureAverageDeriv_comp_structureRightInverse_one
    (hN : 2 * stepFrameRadius ι L < L * N) (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) + Fintype.card ι + 1 ≤ ϱ) :
    (structureAverageDeriv (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (retainedBonds L N K Ω)).comp (structureRightInverse 1 (retainedBonds L N K Ω)) =
      ContinuousLinearMap.id ℝ _ := by
  obtain ⟨r, hr, H⟩ :=
    exists_structureAverageDeriv_comp_structureRightInverse (ι := ι) (A := A) (L := L)
  exact H N K hN M ϱ Ω hΩ hϱ 1 (fun _ ↦ Set.univ) (fun _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ _ _ ↦ Set.mem_univ _) (fun ℓ hℓ c _ t ht ↦ towerLoopsNear_one hr ℓ hℓ c t ht)
    (fun _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ stepCompareRadius_pos L) (fun _ _ ↦ by simp)
    (fun ℓ _ _ _ p _ ↦ by simp [levelFieldN_one, plaquetteHolonomy, squareHolonomy])

end Mixed

/-! ### The bounds (R5.22)–(R5.23) in the supremum norms -/

section Bounds

variable {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

omit [Nonempty ι] in
theorem norm_structureExtend_apply_le
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (j : Fin (K + 1)) (b : (j : Fin (K + 1)) → R j → selfAdjoint A) :
    ‖structureExtend A R j b‖ ≤ ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg b)).2 fun c ↦ ?_
  rw [structureExtend_apply]
  split_ifs with hc
  · exact (norm_le_pi_norm (b j) ⟨c, hc⟩).trans (norm_le_pi_norm b _)
  · rw [norm_zero]
    exact norm_nonneg _

/-- **(R5.9) at a curved background, one depth at each link**: `J_j I_j b` vanishes on the fine
links whose larger end-point layer is not `K - j`. -/
theorem towerFaceInverse_structureExtend_apply_eq_zero (hΩ : IsDomainSequence L N K M ϱ Ω)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : Fin (K + 1)}
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : max (Multiscale.layer K Ω l.site) (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)) ≠
      K - j) :
    towerFaceInverse L N K U j (structureExtend A (retainedBonds L N K Ω) j b) l = 0 :=
  towerFaceInverse_apply_eq_zero U (Nat.le_of_lt_succ j.2) fun hcross ↦ by
    rw [structureExtend_apply]
    split_ifs with hc
    · exact absurd (max_layer_eq_of_face hΩ hc rfl hcross) hl
    · rfl

/-- **(R5.10) at a curved background**: `J_U b` is, on each fine link `l`, the face right inverse
of the data of the level `j` with `K - j` the larger end-point layer of `l`. -/
theorem structureFaceInverse_apply_eq (hΩ : IsDomainSequence L N K M ϱ Ω)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) {j : Fin (K + 1)}
    (hj : (j : ℕ) = K - max (Multiscale.layer K Ω l.site)
      (Multiscale.layer K Ω (l.site + Pi.single l.dir 1))) :
    structureFaceInverse U (retainedBonds L N K Ω) b l =
      towerFaceInverse L N K U j (structureExtend A (retainedBonds L N K Ω) j b) l := by
  rw [structureFaceInverse_apply, Finset.sum_apply]
  refine Finset.sum_eq_single j (fun j' _ hj' ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
  refine towerFaceInverse_structureExtend_apply_eq_zero hΩ U b fun h ↦ hj' ?_
  have := Multiscale.layer_le K Ω l.site
  have := Multiscale.layer_le K Ω (l.site + Pi.single l.dir 1)
  have := j'.2
  apply Fin.ext
  omega

/-- **(R5.20) for `J_U` on the read cone of the retained bonds**: on a tower with `2 R < L N`, for
sets `S ℓ` of links closed under reading containing the retained bonds of a domain sequence, at a
background whose rows of `S ℓ` have the plaquettes of the boxes of their frames within
`a_ℓ < stepCompareRadius` of `1` with `θ_ℓ = C a_ℓ ≤ 1 / 2` and `∑_{ℓ < K} θ_ℓ ≤ σ`,
`‖J_U b‖ ≤ e^{2σ} ‖b‖` (`norm_towerFaceInverse_apply_le_exp_of_rows`). -/
theorem norm_structureFaceInverse_apply_le (hN : 2 * stepFrameRadius ι L < L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    {a : ℕ → ℝ} {σ : ℝ}
    (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hσ : ∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    ‖structureFaceInverse U (retainedBonds L N K Ω) b‖ ≤ Real.exp (2 * σ) * ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l ↦ ?_
  set j : Fin (K + 1) := ⟨K - max (Multiscale.layer K Ω l.site)
    (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)), by omega⟩
  rw [structureFaceInverse_apply_eq hΩ U b l (j := j) rfl]
  have hB : ∀ c ∉ S j, structureExtend A (retainedBonds L N K Ω) j b c = 0 := fun c hc ↦ by
    rw [structureExtend_apply, dite_eq_right fun h ↦ hc (hRS j c h)]
  refine (norm_le_pi_norm _ l).trans ((norm_towerFaceInverse_apply_le_exp_of_rows hN U S
    (fun ℓ hℓ l h ↦ hS ℓ hℓ _ h l (mk_mem_blockAverageReadLinks_torusBlockIndex l.site l.dir))
    ha₀ haρ hθ hσ hW (Nat.le_of_lt_succ j.2) _ hB).trans ?_)
  exact mul_le_mul_of_nonneg_left (norm_structureExtend_apply_le _ j b) (Real.exp_pos _).le

/-- **Vanishing of a linearised average of a face right inverse of retained data**: for
separation `ϱ ≥ L`, the face right inverse of data on the retained bonds of the level `j` has
zero linearised average on the retained bonds of every level `i` with `j ≠ i, i + 1`, at a
background whose rows on a read cone `S` of the retained bonds satisfy the chain rule. -/
theorem towerAverageDeriv_towerFaceInverse_structureExtend_eq_zero
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ) {i j : Fin (K + 1)}
    (hji : (j : ℕ) ≠ i) (hji' : (j : ℕ) ≠ i + 1) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ retainedBonds L N K Ω i)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    towerAverageDeriv U i
      (towerFaceInverse L N K U j (structureExtend A (retainedBonds L N K Ω) j b)) c = 0 :=
  towerAverageDeriv_towerFaceInverse_apply_eq_zero_of_forall hS H (Nat.le_of_lt_succ i.2)
    (Nat.le_of_lt_succ j.2) (hRS i c hc) fun l hr₁ hr₂ hcross ↦ by
      rw [structureExtend_apply]
      split_ifs with hc'
      · rcases val_eq_or_eq_succ_of_face_read hΩ hϱ hc hc' rfl hcross hr₁ hr₂ with h | h
        exacts [absurd h hji, absurd h hji']
      · rfl

/-- **(R5.13) at a curved background, the defect is the one-step linearised average of the next
finer data**: for separation `ϱ ≥ L`, at a background whose rows on a read cone `S` of the retained
bonds satisfy the chain rule with `D_c` invertible on `S`, on a retained bond of level `i < K`,
`E_U b = q_i (I_{i+1} b_{i+1})`, `q_i = q(Ū^{i+1}(U))` (`stepAverageDeriv`): the first `K - i - 1`
steps of `Q_i(U) = q_i ∘ Q_{i+1}(U)` cancel against `J_{i+1}`. -/
theorem structureFaceDefect_castSucc_apply (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) (i : Fin K)
    (c : retainedBonds L N K Ω i.castSucc) :
    structureFaceDefect U (retainedBonds L N K Ω) b i.castSucc c =
      stepAverageDeriv L (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (structureExtend A (retainedBonds L N K Ω) i.succ b) c.1 := by
  have hc : c.1 ∈ S i := hRS i.castSucc c c.2
  rw [structureFaceDefect_apply hN _ S hRS hS H hU, Finset.sum_eq_single i.succ]
  · have h₂ := towerAverageDeriv_towerFaceInverse_of_rows hN S hS H hU (i := (i : ℕ) + 1) i.2
      (structureExtend A (retainedBonds L N K Ω) i.succ b) fun c' hc' ↦ by
        rw [structureExtend_apply, dite_eq_right fun h ↦ hc' (hRS i.succ c' h)]
    change towerAverageDeriv U (i : ℕ) (towerFaceInverse L N K U ((i : ℕ) + 1)
      (structureExtend A (retainedBonds L N K Ω) i.succ b)) c.1 = _
    rw [H i.2 c.1 hc]
    exact stepAverageDeriv_apply_congr_of_readLinks fun l hl ↦ h₂ l (hS i i.2 c.1 hc l hl)
  · intro j hj hji
    refine towerAverageDeriv_towerFaceInverse_structureExtend_eq_zero S hRS hS H hΩ hϱ
      (fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)) (fun h ↦ hji (Fin.ext ?_)) c.2 b
    simpa using h
  · exact fun h ↦ absurd (Finset.mem_erase.2 ⟨ne_of_gt Fin.castSucc_lt_succ, mem_univ _⟩) h

/-- **The defect vanishes at the finest level** at a curved background, for separation
`ϱ ≥ L`, at a background whose rows on a read cone of the retained bonds satisfy the chain rule. -/
theorem structureFaceDefect_last_apply (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    (hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c))
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A)
    (c : retainedBonds L N K Ω (Fin.last K)) :
    structureFaceDefect U (retainedBonds L N K Ω) b (Fin.last K) c = 0 := by
  rw [structureFaceDefect_apply hN _ S hRS hS H hU]
  refine Finset.sum_eq_zero fun j hj ↦ towerAverageDeriv_towerFaceInverse_structureExtend_eq_zero
    S hRS hS H hΩ hϱ (fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h)) ?_ c.2 b
  have := j.2
  simp only [Fin.val_last]
  omega

/-- **The row bound of the defect at a curved background** ((R5.22) in the supremum norm): for
separation `ϱ ≥ L`, at a background whose rows on a read cone `S` of the retained bonds satisfy the
chain rule and have the plaquettes of the boxes of their frames within `a_ℓ` of `1` with
`θ_ℓ ≤ 1 / 2`, `‖E_U b‖ ≤ (4 (d + 1) L + 1 / 2) ‖b‖`, from (R5.13) and the one-row bound
`norm_stepAverageDeriv_apply_apply_le_of_near` (`C_Q + θ_ℓ`). -/
theorem norm_structureFaceDefect_le (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    {a : ℕ → ℝ} (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    ‖structureFaceDefect U (retainedBonds L N K Ω) b‖ ≤
      (4 * (Fintype.card ι + 1) * L + 1 / 2) * ‖b‖ := by
  have hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c) :=
    fun ℓ hℓ c hc ↦ (isUnit_and_norm_ringInverse_stepFaceBlock_le
      (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).1 (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).2
      _ c (ha₀ ℓ hℓ) (haρ ℓ hℓ) (hW ℓ hℓ c hc) ((hθ ℓ hℓ).trans_lt (by norm_num))).1
  have hC : 0 ≤ (4 * ((Fintype.card ι : ℝ) + 1) * L + 1 / 2) * ‖b‖ := by positivity
  refine (pi_norm_le_iff_of_nonneg hC).2 fun i ↦ (pi_norm_le_iff_of_nonneg hC).2 ?_
  refine Fin.lastCases (fun c ↦ ?_) (fun i c ↦ ?_) i
  · rw [structureFaceDefect_last_apply hN S hRS hS H hU hΩ hϱ b c, norm_zero]
    exact hC
  · rw [structureFaceDefect_castSucc_apply hN S hRS hS H hU hΩ hϱ b i c]
    obtain ⟨hN', -⟩ := stepFrameRadius_lt_towerSize (ι := ι) hN i
    refine (norm_stepAverageDeriv_apply_apply_le_of_near hN' _ c.1 (ha₀ i i.2) (haρ i i.2)
      (hW i i.2 c.1 (hRS i.castSucc c c.2)) _).trans ?_
    exact mul_le_mul (by linarith [hθ i i.2]) (norm_structureExtend_apply_le _ _ b)
      (norm_nonneg _) (by positivity)

/-- **The supremum bound of `R_U` from the row chain rule on a read cone** (the reduction of RS18
(R5.23), supremum part, to the row chain rule `H`; the statement at the source's hypotheses is
`exists_norm_structureRightInverse_le`): on a tower with `2 R < L N`, for sets `S ℓ` closed under
reading containing the retained bonds, at a background whose rows on `S` satisfy the chain rule and
have the plaquettes of the boxes of their frames within `a_ℓ < stepCompareRadius` of `1` with
`θ_ℓ = C a_ℓ ≤ 1 / 2` and `∑_{ℓ < K} θ_ℓ ≤ σ`, for separation `ϱ ≥ L`,
`‖R_U b‖ ≤ e^{2σ} (1 + 4 (d + 1) L + 1 / 2) ‖b‖`. -/
theorem norm_structureRightInverse_le (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    {a : ℕ → ℝ} (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    {σ : ℝ} (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hσ : ∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    ‖structureRightInverse U (retainedBonds L N K Ω) b‖ ≤
      Real.exp (2 * σ) * (1 + (4 * (Fintype.card ι + 1) * L + 1 / 2)) * ‖b‖ := by
  rw [structureRightInverse, ContinuousLinearMap.comp_apply]
  refine (norm_structureFaceInverse_apply_le hN U S hRS hS ha₀ haρ hθ hσ hW hΩ _).trans ?_
  have hE := norm_structureFaceDefect_le hN S hRS hS H ha₀ haρ hθ hW hΩ hϱ b
  have hs := norm_sub_le b (structureFaceDefect U (retainedBonds L N K Ω) b)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  simp only [sub_apply, ContinuousLinearMap.id_apply]
  linarith

/-- **(R5.23) in the supremum norm, on the read cone of the retained bonds** (RS18 §19.2–§19.3;
the row chain rule by `exists_towerAverageDeriv_apply_eq_of_cone`): there is `r > 0` such that on
every tower with `2 R < L N`, for every domain sequence with separation `ϱ ≥ L` and sets `S ℓ` of
links closed under reading containing the retained bonds, at every background `U` whose loops on
the links of `S ℓ`, `ℓ < K`, are within `r` of `1` and whose rows of `S ℓ` have the plaquettes of
the boxes of their frames within `a_ℓ < stepCompareRadius` of `1` with `θ_ℓ = C a_ℓ ≤ 1 / 2` and
`∑_{ℓ < K} θ_ℓ ≤ σ`: `‖R_U b‖ ≤ e^{2σ} (1 + 4 (d + 1) L + 1 / 2) ‖b‖`. RS18 states
`e^{2σ} (1 + B_q)` with `B_q = 2 d L^d (C_Q + 1 / 2) ≥ C_Q + 1 / 2`, which this implies. Nothing
is assumed off the cone. -/
theorem exists_norm_structureRightInverse_le : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
    ∀ (M : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
    IsDomainSequence L N K M ϱ Ω → (L : ℝ) ≤ ϱ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)),
    (∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1)) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1))
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ < r) →
    ∀ a : ℕ → ℝ, (∀ ℓ < K, 0 ≤ a ℓ) → (∀ ℓ < K, a ℓ < stepCompareRadius ι A L) →
    ∀ σ : ℝ, (∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2) →
    (∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ) →
    ∀ b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A,
      ‖structureRightInverse U (retainedBonds L N K Ω) b‖ ≤
        Real.exp (2 * σ) * (1 + (4 * (Fintype.card ι + 1) * L + 1 / 2)) * ‖b‖ := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_apply_eq_of_cone (ι := ι) (A := A) (L := L)
  exact ⟨r, hr, fun N K _ hN M ϱ Ω hΩ hϱ U S hRS hS hloop a ha₀ haρ σ hθ hσ hW b ↦
    norm_structureRightInverse_le hN S hRS hS (H N U S hS hloop).2 ha₀ haρ hθ hσ hW hΩ hϱ b⟩

end Bounds

/-! ### The face-count transpose bounds -/

section Transpose

variable {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **The face-count transpose bound of `r_W`** (RS18 §19.1): a coarse link has `L^{d-1}` face
links, on each of which `r_W B` has norm at most `(1 - θ)⁻¹ ‖B c‖` (the transports are unitary), so
`∑_l ‖r_W B l‖ ≤ L^{d-1} (1 - θ)⁻¹ ∑_c ‖B c‖`: with the fine face weight `L^{-(d-1)}` the column
bound is `(1 - θ)⁻¹`. Row by row: for `B` supported in a set `T` of coarse links whose rows have
the plaquettes of the boxes of their frames within `a₀` of `1`. -/
theorem sum_norm_stepFaceInverse_le {N : ℕ} [NeZero N] (hN : 2 * stepFrameRadius ι L < L * N)
    (hN3 : 3 ≤ N) (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L) (T : Set (LatticeLink (ι → ZMod N) ι))
    (hW : ∀ c ∈ T, ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (hθ : stepOntoConst ι A L * a₀ < 1) (B : LatticeLink (ι → ZMod N) ι → selfAdjoint A)
    (hB : ∀ c ∉ T, B c = 0) :
    ∑ l, ‖stepFaceInverse L N W B l‖ ≤
      (L : ℝ) ^ (Fintype.card ι - 1) * ((1 - stepOntoConst ι A L * a₀)⁻¹ * ∑ c, ‖B c‖) := by
  set B' := fun c ↦ Ring.inverse (stepFaceBlock L N W c) (B c) with hB'
  have hpt (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ‖stepFaceInverse L N W B l‖ ≤ ‖faceFieldC L N (fun c ↦ ((‖B' c‖ : ℝ) : ℂ)) l‖ := by
    simp only [stepFaceInverse, frameFaceField, faceFieldC]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      change ‖((selfAdjoint.unitaryConjLinear _ (B' _) : selfAdjoint A) : A)‖ ≤ _
      rw [selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply, norm_unitaryConj_apply]
      rfl
    · simp
  have hκ : 0 ≤ (1 - stepOntoConst ι A L * a₀)⁻¹ := inv_nonneg.2 (by linarith)
  calc ∑ l, ‖stepFaceInverse L N W B l‖
      ≤ ∑ l, ‖faceFieldC L N (fun c ↦ ((‖B' c‖ : ℝ) : ℂ)) l‖ := sum_le_sum fun l _ ↦ hpt l
    _ ≤ (L : ℝ) ^ (Fintype.card ι - 1) * ∑ c, ‖((‖B' c‖ : ℝ) : ℂ)‖ := sum_norm_faceFieldC_le _
    _ ≤ (L : ℝ) ^ (Fintype.card ι - 1) * ((1 - stepOntoConst ι A L * a₀)⁻¹ * ∑ c, ‖B c‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_sum]
        refine sum_le_sum fun c _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        by_cases hc : c ∈ T
        · exact ((Ring.inverse (stepFaceBlock L N W c)).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right
              (isUnit_and_norm_ringInverse_stepFaceBlock_le hN hN3 W c ha₀ ha₀ρ (hW c hc) hθ).2
              (norm_nonneg _))
        · simp only [hB', hB c hc, map_zero, norm_zero, mul_zero, le_refl]

/-- **The face-count transpose bound of `J_i`** (RS18 §19.2, row by row): on a tower with
`2 R < L N`, for row sets `S ℓ` as in `norm_towerFaceInverse_apply_le_of_rows` whose rows have the
plaquettes of the boxes of their frames within `a_ℓ < stepCompareRadius` of `1` with
`θ_ℓ = C a_ℓ < 1`, `∑_l ‖J_i B l‖ ≤ (L^{d-1})^{K-i} κ_i ∑_c ‖B c‖`,
`κ_i = ∏_{i ≤ ℓ < K} (1 - θ_ℓ)⁻¹`, for `B` supported in `S i`. -/
theorem sum_norm_towerFaceInverse_le (hN : 2 * stepFrameRadius ι L < L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ < K, ∀ l : LatticeLink (ι → ZMod (towerSize L N (ℓ + 1))) ι,
      (⟨torusBlockIndex L (towerSize L N ℓ) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N ℓ)) ι) ∈ S ℓ → l ∈ S (ℓ + 1))
    {a : ℕ → ℝ} (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ < 1)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ) {i : ℕ} (hi : i ≤ K)
    (B : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) (hB : ∀ c ∉ S i, B c = 0) :
    ∑ l, ‖towerFaceInverse L N K U i B l‖ ≤ ((L : ℝ) ^ (Fintype.card ι - 1)) ^ (K - i) *
      ((∏ ℓ ∈ Finset.Ico i K, (1 - stepOntoConst ι A L * a ℓ)⁻¹) * ∑ c, ‖B c‖) := by
  induction hi using Nat.decreasingInduction with
  | self => simp
  | of_succ i hiK ih =>
    obtain ⟨hN', hN3⟩ := stepFrameRadius_lt_towerSize (ι := ι) hN i
    set q : ℝ := (L : ℝ) ^ (Fintype.card ι - 1)
    set P := ∏ ℓ ∈ Finset.Ico (i + 1) K, (1 - stepOntoConst ι A L * a ℓ)⁻¹
    have hP : 0 ≤ P := Finset.prod_nonneg fun ℓ hℓ ↦ inv_nonneg.2 (by
      linarith [hθ ℓ (Finset.mem_Ico.1 hℓ).2])
    have hq : 0 ≤ q := by positivity
    have h₁ : ∑ c : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι,
        ‖stepFaceInverse L (towerSize L N i) (levelFieldN A L N K U (i + 1)) B c‖ ≤
        q * ((1 - stepOntoConst ι A L * a i)⁻¹ * ∑ c, ‖B c‖) :=
      sum_norm_stepFaceInverse_le hN' hN3 _ (ha₀ i hiK) (haρ i hiK) (S i) (hW i hiK) (hθ i hiK) B
        hB
    rw [towerFaceInverse_of_lt U hiK, Finset.prod_eq_prod_Ico_succ_bot hiK,
      show K - i = K - (i + 1) + 1 by omega, pow_succ]
    refine (ih _ fun l hl ↦ stepFaceInverse_apply_eq_zero _
      (hB _ fun h ↦ hl (hS i hiK l h))).trans ?_
    calc q ^ (K - (i + 1)) * (P * ∑ c, ‖stepFaceInverse L (towerSize L N i)
          (levelFieldN A L N K U (i + 1)) B c‖)
        ≤ q ^ (K - (i + 1)) * (P * (q * ((1 - stepOntoConst ι A L * a i)⁻¹ * ∑ c, ‖B c‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hP) (by positivity)
      _ = _ := by ring

omit [Nonempty ι] in
theorem sum_norm_structureExtend_apply
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (j : Fin (K + 1)) (b : (j : Fin (K + 1)) → R j → selfAdjoint A) :
    ∑ c, ‖structureExtend A R j b c‖ = ∑ c, ‖b j c‖ := by
  simp only [structureExtend_apply]
  rw [← sum_subset (subset_univ (R j)) fun c _ hc ↦ by rw [dite_eq_right hc, norm_zero],
    ← sum_coe_sort (R j)]
  exact sum_congr rfl fun c _ ↦ by rw [dite_eq_left c.2]

/-- **`‖J_U‖_{1,p} ≤ e^{2σ}`** (RS18 (R5.23), the transpose part for `J_U`): with the face-count
weights `p_l = L^{-(d-1) r(l)}` (`faceCountWeight`), `∑_l p_l ‖J_U b l‖ ≤ e^{2σ} ∑_{j,c} ‖b_j c‖`,
for `θ_ℓ ≤ 1 / 2` and `∑_{ℓ < K} θ_ℓ ≤ σ` (one depth at each link,
`towerFaceInverse_structureExtend_apply_eq_zero`, and `sum_norm_towerFaceInverse_le`), on the
read cone `S` of the retained bonds: the rows of `S ℓ` have the plaquettes of the boxes of their
frames within `a_ℓ` of `1`. -/
theorem sum_faceCountWeight_mul_norm_structureFaceInverse_le
    (hN : 2 * stepFrameRadius ι L < L * N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    {a : ℕ → ℝ} {σ : ℝ}
    (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hσ : ∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    (hΩ : IsDomainSequence L N K M ϱ Ω)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    ∑ l, faceCountWeight L K Ω l * ‖structureFaceInverse U (retainedBonds L N K Ω) b l‖ ≤
      Real.exp (2 * σ) * ∑ j, ∑ c, ‖b j c‖ := by
  set q : ℝ := (L : ℝ) ^ (Fintype.card ι - 1)
  have hq : q ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hθ' : ∀ ℓ < K, stepOntoConst ι A L * a ℓ < 1 :=
    fun ℓ hℓ ↦ (hθ ℓ hℓ).trans_lt (by norm_num)
  have hC := stepOntoConst_nonneg (ι := ι) (A := A) L
  have hκ (j : Fin (K + 1)) :
      ∏ ℓ ∈ Finset.Ico (j : ℕ) K, (1 - stepOntoConst ι A L * a ℓ)⁻¹ ≤ Real.exp (2 * σ) :=
    Real.prod_inv_one_sub_le_exp_two_mul _
      (fun ℓ hℓ ↦ mul_nonneg hC (ha₀ ℓ (Finset.mem_Ico.1 hℓ).2))
      (fun ℓ hℓ ↦ hθ ℓ (Finset.mem_Ico.1 hℓ).2)
      ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun ℓ hℓ ↦ Finset.mem_range.2 (Finset.mem_Ico.1 hℓ).2) fun ℓ hℓ _ ↦
          mul_nonneg hC (ha₀ ℓ (Finset.mem_range.1 hℓ))).trans hσ)
  set F := fun j : Fin (K + 1) ↦
    towerFaceInverse L N K U j (structureExtend A (retainedBonds L N K Ω) j b)
  have hterm (j : Fin (K + 1)) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      faceCountWeight L K Ω l * ‖F j l‖ = q⁻¹ ^ (K - j) * ‖F j l‖ := by
    by_cases hl : max (Multiscale.layer K Ω l.site)
        (Multiscale.layer K Ω (l.site + Pi.single l.dir 1)) = K - j
    · rw [faceCountWeight, hl]
    · have h0 : F j l = 0 := towerFaceInverse_structureExtend_apply_eq_zero hΩ U b hl
      rw [h0, norm_zero, mul_zero, mul_zero]
  calc ∑ l, faceCountWeight L K Ω l * ‖structureFaceInverse U (retainedBonds L N K Ω) b l‖
      ≤ ∑ l, ∑ j, faceCountWeight L K Ω l * ‖F j l‖ := sum_le_sum fun l _ ↦ by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (faceCountWeight_nonneg Ω l)
        rw [structureFaceInverse_apply, Finset.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ j : Fin (K + 1), q⁻¹ ^ (K - (j : ℕ)) * ∑ l, ‖F j l‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ by rw [mul_sum]; exact sum_congr rfl fun l _ ↦ hterm j l
    _ ≤ ∑ j : Fin (K + 1), q⁻¹ ^ (K - (j : ℕ)) * (q ^ (K - (j : ℕ)) *
          (Real.exp (2 * σ) * ∑ c, ‖b j c‖)) := sum_le_sum fun j _ ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_norm_towerFaceInverse_le hN U S
          (fun ℓ hℓ l h ↦ hS ℓ hℓ _ h l (mk_mem_blockAverageReadLinks_torusBlockIndex l.site l.dir))
          ha₀ haρ hθ' hW (Nat.le_of_lt_succ j.2) _ fun c hc ↦ by
            rw [structureExtend_apply, dite_eq_right fun h ↦ hc (hRS j c h)]).trans ?_
        rw [sum_norm_structureExtend_apply]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hκ j)
          (sum_nonneg fun _ _ ↦ norm_nonneg _)) (by positivity)
    _ = Real.exp (2 * σ) * ∑ j, ∑ c, ‖b j c‖ := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hq, one_pow, one_mul]

/-- **The column bound of the one-step linearised average** (RS18 §19.2, the entries of `q` in
(R5.23), row by row): on a coarse torus with `2 R < L N`, for a set `T` of coarse links whose rows
have the plaquettes of `W` in the boxes of their frames within `a₀ < stepCompareRadius` of `1`,
`∑_{c ∈ T} ‖q(W) Y c‖ ≤ 2 d (4 (d + 1) L + C a₀) ∑_l ‖Y l‖`. The entry of `q(W)` at `(c, l)`,
`c ∈ T`, is bounded by `C_Q + θ` (`norm_stepAverageDeriv_apply_apply_le_of_near` at `Pi.single l`)
and
vanishes unless the block of `l.site` is an end point of `c` (`stepAverageDeriv_apply_eq_zero`),
which holds for at most `2 d` links `c` (`card_filter_eq_site_or_eq_target_le`). -/
theorem sum_norm_stepAverageDeriv_apply_le {N : ℕ} [NeZero N]
    (hN : 2 * stepFrameRadius ι L < L * N)
    (W : LatticeLink (ι → ZMod (L * N)) ι → unitary A) {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    (ha₀ρ : a₀ < stepCompareRadius ι A L) (T : Finset (LatticeLink (ι → ZMod N) ι))
    (hW : ∀ c ∈ T, ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L N c.site ν).valMinAbs| ≤ stepFrameRadius ι L) →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ a₀)
    (Y : LatticeLink (ι → ZMod (L * N)) ι → selfAdjoint A) :
    ∑ c ∈ T, ‖stepAverageDeriv L N W Y c‖ ≤
      2 * Fintype.card ι * (4 * (Fintype.card ι + 1) * L + stepOntoConst ι A L * a₀) *
        ∑ l, ‖Y l‖ := by
  classical
  set C : ℝ := 4 * (Fintype.card ι + 1) * L + stepOntoConst ι A L * a₀
  have hC : 0 ≤ C := by have := stepOntoConst_nonneg (ι := ι) (A := A) L; positivity
  have hent (l : LatticeLink (ι → ZMod (L * N)) ι) (c : LatticeLink (ι → ZMod N) ι)
      (hc : c ∈ T) : ‖stepAverageDeriv L N W (Pi.single l (Y l)) c‖ ≤ C * ‖Y l‖ := by
    refine (norm_stepAverageDeriv_apply_apply_le_of_near hN W c ha₀ ha₀ρ (hW c hc) _).trans ?_
    rw [Pi.norm_single]
  have hcol (l : LatticeLink (ι → ZMod (L * N)) ι) :
      ∑ c ∈ T, ‖stepAverageDeriv L N W (Pi.single l (Y l)) c‖ ≤
        2 * Fintype.card ι * (C * ‖Y l‖) := by
    have hcard := card_filter_eq_site_or_eq_target_le (torusBlockIndex L N l.site)
    have hsub : T.filter (fun c : LatticeLink (ι → ZMod N) ι ↦
        torusBlockIndex L N l.site = c.site ∨
          torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) ⊆
        univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦
          torusBlockIndex L N l.site = c.site ∨
            torusBlockIndex L N l.site = c.site + Pi.single c.dir 1 :=
      filter_subset_filter _ (subset_univ T)
    rw [← sum_subset (filter_subset (fun c : LatticeLink (ι → ZMod N) ι ↦
      torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) T) fun c hcT hc ↦ ?_]
    · refine (sum_le_card_nsmul _ _ _ fun c hc ↦ hent l c (mem_filter.1 hc).1).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (((Nat.cast_le (α := ℝ)).2
        ((card_le_card hsub).trans hcard)).trans_eq ?_) (by positivity)
      push_cast
      ring
    · rw [stepAverageDeriv_apply_eq_zero fun l' h₁ _ ↦ ?_, norm_zero]
      by_cases hl : l' = l
      · rw [hl, Finset.mem_insert, Finset.mem_singleton] at h₁
        exact (hc (mem_filter.2 ⟨hcT, h₁⟩)).elim
      · exact Pi.single_eq_of_ne hl _
  calc ∑ c ∈ T, ‖stepAverageDeriv L N W Y c‖
      ≤ ∑ c ∈ T, ∑ l, ‖stepAverageDeriv L N W (Pi.single l (Y l)) c‖ := sum_le_sum fun c _ ↦ by
        conv_lhs => rw [← Finset.univ_sum_single Y, map_sum, Finset.sum_apply]
        exact norm_sum_le _ _
    _ = ∑ l, ∑ c ∈ T, ‖stepAverageDeriv L N W (Pi.single l (Y l)) c‖ := sum_comm
    _ ≤ ∑ l, 2 * Fintype.card ι * (C * ‖Y l‖) := sum_le_sum fun l _ ↦ hcol l
    _ = 2 * Fintype.card ι * C * ∑ l, ‖Y l‖ := by rw [mul_sum]; simp only [mul_assoc]

/-- **The column bound of the defect at a curved background** ((R5.22) in the `ℓ¹` norm): for
separation `ϱ ≥ L` and `θ_ℓ ≤ 1 / 2`,
`∑_{j,c} ‖(E_U b)_j c‖ ≤ 2 d (4 (d + 1) L + 1 / 2) ∑_{j,c} ‖b_j c‖`, from (R5.13)
(`structureFaceDefect_castSucc_apply`, `structureFaceDefect_last_apply`) and the column bound
`sum_norm_stepAverageDeriv_apply_le` of each `q_i` on the retained bonds), at a background whose
rows on a read cone `S` of the retained bonds satisfy the chain rule and have the plaquettes of the
boxes of their frames within `a_ℓ` of `1`. -/
theorem sum_sum_norm_structureFaceDefect_le (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    {a : ℕ → ℝ} (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    ∑ j, ∑ c, ‖structureFaceDefect U (retainedBonds L N K Ω) b j c‖ ≤
      2 * Fintype.card ι * (4 * (Fintype.card ι + 1) * L + 1 / 2) * ∑ j, ∑ c, ‖b j c‖ := by
  have hU : ∀ ℓ < K, ∀ c ∈ S ℓ,
      IsUnit (stepFaceBlock L (towerSize L N ℓ) (levelFieldN A L N K U (ℓ + 1)) c) :=
    fun ℓ hℓ c hc ↦ (isUnit_and_norm_ringInverse_stepFaceBlock_le
      (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).1 (stepFrameRadius_lt_towerSize (ι := ι) hN ℓ).2
      _ c (ha₀ ℓ hℓ) (haρ ℓ hℓ) (hW ℓ hℓ c hc) ((hθ ℓ hℓ).trans_lt (by norm_num))).1
  set C : ℝ := 2 * Fintype.card ι * (4 * (Fintype.card ι + 1) * L + 1 / 2)
  have hC : 0 ≤ C := by positivity
  have hrow (i : Fin K) : ∑ c, ‖structureFaceDefect U (retainedBonds L N K Ω) b i.castSucc c‖ ≤
      C * ∑ c, ‖b i.succ c‖ := by
    obtain ⟨hN', -⟩ := stepFrameRadius_lt_towerSize (ι := ι) hN i
    simp_rw [structureFaceDefect_castSucc_apply hN S hRS hS H hU hΩ hϱ b i]
    rw [sum_coe_sort (retainedBonds L N K Ω i.castSucc) fun c ↦ ‖stepAverageDeriv L
      (towerSize L N i) (levelFieldN A L N K U (i + 1))
        (structureExtend A (retainedBonds L N K Ω) i.succ b) c‖]
    refine (sum_norm_stepAverageDeriv_apply_le hN' _ (ha₀ i i.2) (haρ i i.2)
      (retainedBonds L N K Ω i.castSucc) (fun c hc ↦ hW i i.2 c (hRS i.castSucc c hc))
      _).trans ?_
    have hle : 2 * (Fintype.card ι : ℝ) * (4 * (Fintype.card ι + 1) * L +
        stepOntoConst ι A L * a i) ≤ C :=
      mul_le_mul_of_nonneg_left (by linarith [hθ i i.2]) (by positivity)
    exact (mul_le_mul_of_nonneg_right hle (sum_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
      (congrArg (C * ·) (sum_norm_structureExtend_apply (retainedBonds L N K Ω) i.succ b))
  rw [Fin.sum_univ_castSucc]
  simp only [structureFaceDefect_last_apply hN S hRS hS H hU hΩ hϱ b, norm_zero,
    sum_const_zero, add_zero]
  calc ∑ i : Fin K, ∑ c, ‖structureFaceDefect U (retainedBonds L N K Ω) b i.castSucc c‖
      ≤ ∑ i : Fin K, C * ∑ c, ‖b i.succ c‖ := sum_le_sum fun i _ ↦ hrow i
    _ ≤ C * ∑ j, ∑ c, ‖b j c‖ := by
        rw [← mul_sum, Fin.sum_univ_succ (f := fun j ↦ ∑ c, ‖b j c‖)]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sum_nonneg fun _ _ ↦
          norm_nonneg _)) hC

/-- **The transpose bound of `R_U` from the row chain rule on a read cone** (the reduction of RS18
(R5.23), transpose part, to the row chain rule `H`; the statement at the source's hypotheses is
`exists_sum_faceCountWeight_mul_norm_structureRightInverse_le`): on a tower with `2 R < L N`, for
sets `S ℓ` closed under reading containing the retained bonds, at a background whose rows on `S`
satisfy the chain rule and have the plaquettes of the boxes of their frames within
`a_ℓ < stepCompareRadius` of `1` with `θ_ℓ = C a_ℓ ≤ 1 / 2` and `∑_{ℓ < K} θ_ℓ ≤ σ`, for separation
`ϱ ≥ L`, with the face-count weights `p_l` (`faceCountWeight`),
`∑_l p_l ‖R_U b l‖ ≤ e^{2σ} (1 + 2 d (4 (d + 1) L + 1 / 2)) ∑_{j,c} ‖b_j c‖`
(`sum_faceCountWeight_mul_norm_structureFaceInverse_le` at `(1 - E_U) b` and
`sum_sum_norm_structureFaceDefect_le`). -/
theorem sum_faceCountWeight_mul_norm_structureRightInverse_le
    (hN : 2 * stepFrameRadius ι L < L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hRS : ∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j)
    (hS : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ {ℓ : ℕ}, ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι A L N K,
      towerAverageDeriv U ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN A L N K U (ℓ + 1)) (towerAverageDeriv U (ℓ + 1) Y) c)
    {a : ℕ → ℝ} (ha₀ : ∀ ℓ < K, 0 ≤ a ℓ) (haρ : ∀ ℓ < K, a ℓ < stepCompareRadius ι A L)
    {σ : ℝ} (hθ : ∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2)
    (hσ : ∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ)
    (hW : ∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ)
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : (L : ℝ) ≤ ϱ)
    (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    ∑ l, faceCountWeight L K Ω l * ‖structureRightInverse U (retainedBonds L N K Ω) b l‖ ≤
      Real.exp (2 * σ) * (1 + 2 * Fintype.card ι * (4 * (Fintype.card ι + 1) * L + 1 / 2)) *
        ∑ j, ∑ c, ‖b j c‖ := by
  rw [structureRightInverse, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply]
  refine (sum_faceCountWeight_mul_norm_structureFaceInverse_le hN U S hRS hS ha₀ haρ hθ hσ hW
    hΩ _).trans ?_
  have hE := sum_sum_norm_structureFaceDefect_le hN S hRS hS H ha₀ haρ hθ hW hΩ hϱ b
  have hs : ∑ j, ∑ c, ‖(b - structureFaceDefect U (retainedBonds L N K Ω) b) j c‖ ≤
      ∑ j, ∑ c, ‖b j c‖ + ∑ j, ∑ c, ‖structureFaceDefect U (retainedBonds L N K Ω) b j c‖ := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ ↦ ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun c _ ↦ norm_sub_le _ _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  linarith

/-- **(R5.23), the transpose part for `R_U`, on the read cone of the retained bonds** (RS18
§19.2–§19.3; the row chain rule by `exists_towerAverageDeriv_apply_eq_of_cone`): there is `r > 0`
such that on every tower with `2 R < L N`, for every domain sequence with separation `ϱ ≥ L` and
sets `S ℓ` of links closed under reading containing the retained bonds, at every background `U`
whose loops on the links of `S ℓ`, `ℓ < K`, are within `r` of `1` and whose rows of `S ℓ` have the
plaquettes of the boxes of their frames within `a_ℓ < stepCompareRadius` of `1` with
`θ_ℓ = C a_ℓ ≤ 1 / 2` and `∑_{ℓ < K} θ_ℓ ≤ σ`, with the face-count weights `p_l`,
`∑_l p_l ‖R_U b l‖ ≤ e^{2σ} (1 + 2 d (4 (d + 1) L + 1 / 2)) ∑_{j,c} ‖b_j c‖`. RS18 states
`e^{2σ} (1 + 2 d B_q)` with `B_q = 2 d L^d (C_Q + 1 / 2) ≥ C_Q + 1 / 2`, which this implies.
Nothing is assumed off the cone. -/
theorem exists_sum_faceCountWeight_mul_norm_structureRightInverse_le : ∃ r > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
    ∀ (M : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
    IsDomainSequence L N K M ϱ Ω → (L : ℝ) ≤ ϱ →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)),
    (∀ j : Fin (K + 1), ∀ c ∈ retainedBonds L N K Ω j, c ∈ S j) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1)) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1))
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary A) : A) - 1‖ < r) →
    ∀ a : ℕ → ℝ, (∀ ℓ < K, 0 ≤ a ℓ) → (∀ ℓ < K, a ℓ < stepCompareRadius ι A L) →
    ∀ σ : ℝ, (∀ ℓ < K, stepOntoConst ι A L * a ℓ ≤ 1 / 2) →
    (∑ ℓ ∈ Finset.range K, stepOntoConst ι A L * a ℓ ≤ σ) →
    (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ p : LatticePlaquette (ι → ZMod (L * towerSize L N ℓ)) ι,
      (∀ ν, |(p.site ν - torusBlockCenter L (towerSize L N ℓ) c.site ν).valMinAbs| ≤
        stepFrameRadius ι L) →
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (ℓ + 1)) p : unitary A) : A) -
        1‖ ≤ a ℓ) →
    ∀ b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A,
      ∑ l, faceCountWeight L K Ω l * ‖structureRightInverse U (retainedBonds L N K Ω) b l‖ ≤
        Real.exp (2 * σ) * (1 + 2 * Fintype.card ι * (4 * (Fintype.card ι + 1) * L + 1 / 2)) *
          ∑ j, ∑ c, ‖b j c‖ := by
  obtain ⟨r, hr, H⟩ := exists_towerAverageDeriv_apply_eq_of_cone (ι := ι) (A := A) (L := L)
  exact ⟨r, hr, fun N K _ hN M ϱ Ω hΩ hϱ U S hRS hS hloop a ha₀ haρ σ hθ hσ hW b ↦
    sum_faceCountWeight_mul_norm_structureRightInverse_le hN S hRS hS (H N U S hS hloop).2 ha₀ haρ
      hθ hσ hW hΩ hϱ b⟩

end Transpose

/-! ### The curvature profile from the plaquettes of the fine field (A1c (iii)) -/

section Profile

omit [Nonempty ι] in
/-- **The curvature profile of the averaged fields** (RS18 §19.2, the profile
`a_j ≤ α L^{-2(K-j)}`; T. Bałaban, CMP 98 (1985), Proposition 2 along the tower,
`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`): on the tower with `L ≥ 2` and
`2 ((2 d + 3) L + 1) ≤ L N`, if every plaquette of the fine field is within `α₀ η²` of `1`,
`η = L^{-K}`, and `432 κ² α₀ ≤ 1/3`, every plaquette of level `i ≤ K` is within `2 α₀ L^{-2i}` of
`1`. -/
theorem norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_inv_pow (hL : 2 ≤ L)
    (hN : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N)
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hκ : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * α₀ ≤ 1 / 3)
    (hU : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2)
    {i : ℕ} (hiK : i ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U i) p : unitary A) : A) - 1‖ ≤
      2 * α₀ * (((L : ℝ) ^ i)⁻¹) ^ 2 := by
  have h := norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ hU hiK p
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hK : (L : ℝ) ^ K = (L : ℝ) ^ (K - i) * (L : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hiK]
  have e : (L : ℝ) ^ (K - i) * ((L : ℝ) ^ K)⁻¹ = ((L : ℝ) ^ i)⁻¹ := by
    rw [hK, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL0), one_mul]
  rwa [e] at h

/-- **The profile is summable uniformly in the depth**: `∑_{ℓ < K} L^{-2(ℓ+1)} ≤ (L² - 1)⁻¹` for
`L ≥ 2`. -/
theorem sum_range_inv_pow_succ_sq_le {x : ℝ} (hx : 2 ≤ x) (K : ℕ) :
    ∑ ℓ ∈ Finset.range K, ((x ^ (ℓ + 1))⁻¹) ^ 2 ≤ (x ^ 2 - 1)⁻¹ := by
  set y : ℝ := (x ^ 2)⁻¹ with hy
  have hx2 : 4 ≤ x ^ 2 := by nlinarith
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have e : ∀ ℓ : ℕ, ((x ^ (ℓ + 1))⁻¹) ^ 2 = y * y ^ ℓ := fun ℓ ↦ by
    rw [hy, ← pow_succ', inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm]
  simp_rw [e, ← Finset.mul_sum]
  have hg : ∑ ℓ ∈ Finset.range K, y ^ ℓ ≤ (1 - y)⁻¹ := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hy0.le hy1
    rwa [← Finset.range_eq_Ico, pow_zero, one_div] at h
  calc y * ∑ ℓ ∈ Finset.range K, y ^ ℓ ≤ y * (1 - y)⁻¹ := mul_le_mul_of_nonneg_left hg hy0.le
    _ = (x ^ 2 - 1)⁻¹ := by
        rw [hy]
        field_simp

/-- **(R5.23) on the plaquette ball, uniformly in the volume and the depth** (A1c (iii): `∑ θ_ℓ ≤ σ`
from the curvature profile, RS18 §19.2): there is `α > 0` such that on every tower with `L ≥ 2`,
`2 R < L N` and `2 ((2 d + 3) L + 1) ≤ L N`, at every fine field `U` whose plaquettes are within
`α₀ η²` of `1`, `0 ≤ α₀ ≤ α`, `η = L^{-K}`, for every domain sequence with separation `ϱ ≥ L`:
`‖R_U b‖ ≤ e^{2σ} (1 + 4 (d + 1) L + 1 / 2) ‖b‖` with `σ = 2 C α₀ / (L² - 1)`,
`C = stepOntoConst` (`θ_ℓ = 2 C α₀ L^{-2(ℓ+1)}`). The loops of every level are near `1`
(`towerLoopsNear_of_plaquettes`), so the chain rule holds. The curl-aware ball enters through
`α₀`: for `‖Z‖_η ≤ r` the plaquettes of `exp Z` are within `η² (r + 16 r²)` of `1`
(`norm_plaquetteHolonomy_expField_sub_one_le_of_curlC`, in the complexified chart). Every link is in
the cone here (`S ℓ = univ`): the hypothesis is on every plaquette of the fine field. -/
theorem exists_norm_structureRightInverse_le_of_plaquette (hL : 2 ≤ L) : ∃ α > 0,
    ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
    2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α₀ : ℝ), 0 ≤ α₀ → α₀ ≤ α →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (M : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K M ϱ Ω → (L : ℝ) ≤ ϱ →
      ∀ b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A,
        ‖structureRightInverse U (retainedBonds L N K Ω) b‖ ≤
          Real.exp (2 * (2 * stepOntoConst ι A L * α₀ / ((L : ℝ) ^ 2 - 1))) *
            (1 + (4 * (Fintype.card ι + 1) * L + 1 / 2)) * ‖b‖ := by
  obtain ⟨r, hr, H⟩ := exists_norm_structureRightInverse_le (ι := ι) (A := A) (L := L)
  set κ : ℝ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκ
  set C := stepOntoConst ι A L with hCdef
  set m : ℝ := (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 with hm
  have hC : 0 ≤ C := stepOntoConst_nonneg L
  have hρ := stepCompareRadius_pos (ι := ι) (A := A) L
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL21 : 0 < (L : ℝ) ^ 2 - 1 := by nlinarith
  set α : ℝ := min (min (1 / (3 * (432 * κ ^ 2 + 1))) (stepCompareRadius ι A L / 4))
    (min (1 / (4 * (C + 1))) (r / (4 * (m + 1)))) with hαdef
  have hα : 0 < α := by positivity
  refine ⟨α, hα, fun N K _ hN hN' U α₀ hα₀ hα₀α hU M ϱ Ω hΩ hϱ b ↦ ?_⟩
  have hα₁ : α₀ ≤ 1 / (3 * (432 * κ ^ 2 + 1)) :=
    hα₀α.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hα₂ : α₀ ≤ stepCompareRadius ι A L / 4 :=
    hα₀α.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hα₃ : α₀ ≤ 1 / (4 * (C + 1)) := hα₀α.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₄ : α₀ ≤ r / (4 * (m + 1)) := hα₀α.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ' : 432 * κ ^ 2 * α₀ ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at hα₁
    nlinarith
  -- the profile
  have hlev := fun {i : ℕ} (hi : i ≤ K) ↦
    norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul_inv_pow hL hN' hα₀ hκ' hU hi
  have hinv : ∀ i : ℕ, 0 ≤ ((L : ℝ) ^ i)⁻¹ ^ 2 ∧ ((L : ℝ) ^ i)⁻¹ ^ 2 ≤ 1 := fun i ↦ by
    have h1 : (1 : ℝ) ≤ (L : ℝ) ^ i := one_le_pow₀ (by linarith)
    have h2 : ((L : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    have h3 : 0 ≤ ((L : ℝ) ^ i)⁻¹ := by positivity
    exact ⟨by positivity, pow_le_one₀ h3 h2⟩
  set a : ℕ → ℝ := fun ℓ ↦ 2 * α₀ * (((L : ℝ) ^ (ℓ + 1))⁻¹) ^ 2 with hadef
  have ha0 : ∀ ℓ, 0 ≤ a ℓ := fun ℓ ↦ mul_nonneg (by positivity) (hinv (ℓ + 1)).1
  have hale : ∀ ℓ, a ℓ ≤ 2 * α₀ := fun ℓ ↦
    mul_le_of_le_one_right (by positivity) (hinv (ℓ + 1)).2
  -- the loops of every level
  have hloops : TowerLoopsNear A L N K r U := by
    refine towerLoopsNear_of_plaquettes U (a := 2 * α₀) (by positivity) ?_ fun j hj p ↦
      (hlev hj p).trans (mul_le_of_le_one_right (by positivity) (hinv j).2)
    rw [lt_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hα₄
    nlinarith
  refine (H N K hN M ϱ Ω hΩ hϱ U (fun _ ↦ Set.univ) (fun _ _ _ ↦ Set.mem_univ _)
    (fun _ _ _ _ _ _ ↦ Set.mem_univ _) (fun ℓ hℓ c _ t ht ↦ hloops ℓ hℓ c t ht) a
    (fun ℓ _ ↦ ha0 ℓ) (fun ℓ _ ↦ ?_) (2 * C * α₀ / ((L : ℝ) ^ 2 - 1)) (fun ℓ _ ↦ ?_) ?_
    (fun ℓ _ _ _ p _ ↦ hlev (i := ℓ + 1) (by omega) p) b).trans (le_of_eq (by ring_nf))
  · exact (hale ℓ).trans_lt (by linarith)
  · have h := mul_le_mul_of_nonneg_left (hale ℓ) hC
    rw [le_div_iff₀ (by positivity)] at hα₃
    nlinarith
  · have hs := sum_range_inv_pow_succ_sq_le hLR K
    calc ∑ ℓ ∈ Finset.range K, C * a ℓ
        = 2 * C * α₀ * ∑ ℓ ∈ Finset.range K, (((L : ℝ) ^ (ℓ + 1))⁻¹) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by simp only [hadef]; ring
      _ ≤ 2 * C * α₀ * ((L : ℝ) ^ 2 - 1)⁻¹ :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 2 * C * α₀ / ((L : ℝ) ^ 2 - 1) := by rw [div_eq_mul_inv]

/-- **Witness of the hypotheses**: at the flat field (`α₀ = 0`, `σ = 0`), on every tower with
`L ≥ 2`, `2 R < L N`, `2 ((2 d + 3) L + 1) ≤ L N` and every domain sequence with separation
`ϱ ≥ L`, `‖R_1 b‖ ≤ (1 + 4 (d + 1) L + 1 / 2) ‖b‖`. -/
theorem norm_structureRightInverse_one_le (hL : 2 ≤ L) (hN : 2 * stepFrameRadius ι L < L * N)
    (hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N) {M : ℕ} {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hϱ : (L : ℝ) ≤ ϱ) (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → selfAdjoint A) :
    ‖structureRightInverse (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
        (retainedBonds L N K Ω) b‖ ≤ (1 + (4 * (Fintype.card ι + 1) * L + 1 / 2)) * ‖b‖ := by
  obtain ⟨α, hα, H⟩ := exists_norm_structureRightInverse_le_of_plaquette (ι := ι) (A := A) hL
  have h := H N K hN hN' 1 0 le_rfl hα.le
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) M ϱ Ω hΩ hϱ b
  simpa using h

end Profile

end LatticeGauge
