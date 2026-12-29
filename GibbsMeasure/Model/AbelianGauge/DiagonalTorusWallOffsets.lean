/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusWallSourceClass
public import GibbsMeasure.Model.AbelianGauge.AdmissibleTranslate

/-!
# The wall chessboard of `D(a, b, 2m)` at the diagonal offsets moved by one width

The wall chessboard at the source's class
(`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible`) covers the
doubled offsets `O = (O₀, 0, O₂) + 2ℓ(u)`, `O₀ = -2` (`oddMinus`, `o₋ ≢ o₊ (mod 2)`) or `0`
(`o₋ ≡ o₊`), `O₂ = -1` or (`site`) `0`, `u ∈ ℤ³`: every admissible offset. Moving the offset of
`ℓ₋` by one width `H` gives the same family of open cells with the indices moved by one
(`realCell_add_single`, [QED3] `eq:slab-cells`, QED3.tex 31a47c5 L2018–2023): for odd `H` this
reaches `o₋ ≢ o₊ (mod 2)` from the walls of `ℓ₋` at `H ℤ` (a relabelling corollary). The brick of
representatives moves by one cell; the cell leaving the
brick is brought back by the period `a (e₀ - e₁)` of `D(a, b, 2m)`, which keeps the source's class
and the evaluation on the torus (`image_add_realCell_diagFrame`, `obsTranslate_mem_admissible`,
`quotRead_obsTranslate_of_eq_zero`).

* `AbelianGauge.image_add_realCell_diagFrame`, `AbelianGauge.realCell_add_single`: the open cells
  of the diagonal frame under translations by whole cells and under a shift of one offset.
* `AbelianGauge.quotRead_obsTranslate_of_eq_zero`: the evaluation of the translate by a period.
* `AbelianGauge.val_finRotate_eq_ite`, `AbelianGauge.val_finRotate_symm_eq_ite`: the values of the
  rotation of `Fin M`.
* `norm_chamberFunctional_diagTorus_translate_le_wallCopy_admissible_shift`:
  `eq:slab-chessboard-rectangular` (L2047–2052) on `D(a, b, 2m)` at the source's class for the
  offsets `o = (u₀ - u₁ - [oddMinus] + H, u₀ + u₁, u₂ - 1/2)` (or, `site`, `u₂`); the moved
  family of cells is the family of the offsets `o - (H, 0, 0)` relabelled.

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-admissible-product` (L1552–1565), `eq:slab-cells`
  (L2018–2030), `eq:slab-chessboard-norm` (L2036–2044), `thm:slab-chessboard` (L2045–2072).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm
  RandomField

namespace AbelianGauge

open LatticeGauge

/-! ### The open cells of the diagonal frame under translations and offset shifts -/

section CellShift

/-- **A translated open cell of the diagonal frame is an open cell**: if the doubled heights of `v`
are whole multiples `W kᵢ` of the doubled width, `Q_κ + v = Q_{κ + k}` (the diagonal-frame form of
`image_add_realCell_coordFrame`). -/
theorem image_add_realCell_diagFrame (O : Fin 3 → ℤ) (W : ℤ) (κ : Fin 3 → ℤ) {v k : Fin 3 → ℤ}
    (hk : ∀ i, 2 * dotInt (diagFrame i) v = W * k i) :
    (· + intVec v) '' realCell diagFrame O W κ = realCell diagFrame O W (κ + k) := by
  ext x
  rw [Set.image_add_right, Set.mem_preimage]
  refine forall_congr' fun i ↦ ?_
  have e : realDot (diagFrame i) (x + -intVec v) =
      realDot (diagFrame i) x - dotInt (diagFrame i) v := by
    rw [realDot_add, ← intVec_neg, realDot_intVec]
    simp only [dotInt, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    push_cast
    ring
  have hki : (2 * dotInt (diagFrame i) v : ℝ) = (W : ℝ) * k i := by exact_mod_cast hk i
  rw [e]
  simp only [Pi.add_apply]
  push_cast
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith

/-- **Shifting the doubled offset of one direction by the doubled width shifts the index**:
`Q_κ(O + W eᵢ) = Q_{κ + eᵢ}(O)`. -/
theorem realCell_add_single (O : Fin 3 → ℤ) (W : ℤ) (κ : Fin 3 → ℤ) (i : Fin 3) :
    realCell diagFrame (O + Pi.single i W) W κ =
      realCell diagFrame O W (κ + Pi.single i 1) := by
  ext x
  refine forall_congr' fun j ↦ ?_
  by_cases hj : j = i
  · subst hj
    simp only [Pi.add_apply, Pi.single_eq_same]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]

end CellShift

/-! ### The evaluation of a translate by a period -/

section PeriodRead

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] {s : Type*} [Fintype s]

/-- **The evaluation on a quotient of the translate by a period is the evaluation**: for
`F ∈ 𝒜_Γ(U)` and `p v = 0`, `ι_p(τ_v F) = ι_p F` (`quotRead_obsTranslate`). -/
theorem quotRead_obsTranslate_of_eq_zero
    [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (hr : r ≠ 0)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (p : (Fin (n + 1) → ℤ) →+ X) {v : Fin (n + 1) → ℤ} (hv : p v = 0)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (obsTranslate v F) c = quotRead p r F c := by
  rw [quotRead_obsTranslate hr hF p v c, hv]
  simp only [siteShift_zero, siteRelabel_refl, ExteriorAlgebra.map_id, AlgHom.id_apply,
    AbelianGauge.pullbackConfig_translate_zero]

end PeriodRead

/-! ### The rotation of the cell indices -/

section Rotate

/-- **The value of the rotation of `Fin M`**: `finRotate M i = i + 1`, wrapping `M - 1` to `0`
(`coe_finRotate` at `M = n + 1`). -/
theorem val_finRotate_eq_ite {M : ℕ} (i : Fin M) :
    (finRotate M i : ℕ) = if (i : ℕ) + 1 = M then 0 else (i : ℕ) + 1 := by
  cases M with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    by_cases h : (i : ℕ) = n
    · rw [ite_eq_left (Fin.ext (by simpa using h)), ite_eq_left (by omega)]
    · rw [ite_eq_right (fun h' ↦ h (by simpa using congrArg Fin.val h')),
        ite_eq_right (by omega)]

/-- **The value of the inverse rotation of `Fin M`**: `0 ↦ M - 1`, `i ↦ i - 1` otherwise. -/
theorem val_finRotate_symm_eq_ite {M : ℕ} (i : Fin M) :
    ((finRotate M).symm i : ℕ) = if (i : ℕ) = 0 then M - 1 else (i : ℕ) - 1 := by
  have h := val_finRotate_eq_ite ((finRotate M).symm i)
  rw [Equiv.apply_symm_apply] at h
  have hlt := ((finRotate M).symm i).isLt
  split_ifs at h ⊢ <;> omega

end Rotate

/-! ### The wall chessboard at the offsets shifted by one cell -/

section WallOffsetShift

open MeasureTheory.GibbsMeasure (cellMove)

variable (a b m : ℕ) {site oddMinus : Bool} (N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s]
    (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
open scoped ComplexOrder in
/-- **The chessboard estimate of `D(a, b, 2m)` at the source's class with the diagonal offset
moved by one width** ([QED3] `eq:slab-chessboard-rectangular`, QED3.tex 31a47c5 L2047–2052, with
`‖G‖_𝕋 = Z_𝕋[Fold_𝕋 G]^{1/N}` of `eq:slab-chessboard-norm` L2036–2044, on `D(a, b, 2m)`): for
the open cells `Q'_κ` of the diagonal frame with doubled offsets
`O = (O₀, 0, O₂) + 2ℓ(u) + (2H, 0, 0)` (`O₀ = -2`, `oddMinus`, or `0`; `O₂ = -1` or, `site`, `0`)
and doubled width `2H` (`eq:slab-cells` L2018–2023, `o₋ = u₀ - u₁ - [oddMinus] + H`), `a = N₀ H`,
`b = N₁ H`, `m = N₂ H`, and `G_κ = ι F_κ`,
`F_κ ∈ 𝒜_{Γ_κ}(Q'_κ)` (`eq:slab-admissible-product` L1552–1565),

  `|Z[∏_κ G_κ]| ≤ ∏_κ Z[Fold^u_{σκ} G_κ]^{1/N}` in `ℂ`,  `N = ∏_i 2Nᵢ`,

on `τ_{-u}^* τ_D`: `Q'_κ = Q_{σκ}` is the open cell of the offsets `(O₀, 0, O₂) + 2ℓ(u)` with the
index `σκ = κ + e₀` (modulo `2N₀`, `finRotate`; `realCell_add_single`), so `Fold^u_{σκ} G_κ` is the
fold of `G_κ` from its own cell, the source's seminorm (the copies carry the cell `Q'_κ` to every
cell). For the cell with `κ₀ = 2N₀ - 1` the integrand is moved back by the period `a (e₀ - e₁)`
(`image_add_realCell_diagFrame`, `obsTranslate_mem_admissible`,
`quotRead_obsTranslate_of_eq_zero`); then
`norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible` applies to
the relabelled family. For odd `H` and the walls of `ℓ₋` at `H ℤ` this reaches the offsets
`o₋ ≢ o₊ (mod 2)`, which `oddMinus` covers at every `H`
(`norm_chamberFunctional_diagTorus_le_prod_wallCopy_of_admissible_offset`). -/
theorem norm_chamberFunctional_diagTorus_translate_le_wallCopy_admissible_shift
    {H : ℕ} (ha : a = N 0 * H) (hb : b = N 1 * H) (hm : m = N 2 * H) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (u : Fin 3 → ℤ) {O : Fin 3 → ℤ}
    (hO : ∀ i, O i =
      ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt (diagFrame i) u +
        (Pi.single 0 (2 * (H : ℤ)) : Fin 3 → ℤ) i)
    {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame O (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r
          (fun q ↦ ((∏ κ, G κ) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c j i x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u))).symm
            (MeasureTheory.GibbsMeasure.wallCopy
                (diagTorusFrameReflectOf a b m s r hγ hγγ site oddMinus c)
              (diagTorusFrameReflectOne a b m s r hγ hγγ site oddMinus
                ![![(H : ℤ), 0, 0], ![(H : ℤ), 0, 0], ![0, 0, (H : ℤ)]] c)
              ((j : ℕ) : ℤ) ((i : ℕ) : ℤ)
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-u)) x)))
          (Function.update κ 0 (finRotate (2 * N 0) (κ 0))) (G κ) κ') q : _)) ^
            (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have hN0 : 0 < N 0 := NeZero.pos (N 0)
  have hOO : O = (fun i ↦ ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt
      (diagFrame i) u) +
      Pi.single 0 (2 * (H : ℤ)) := funext fun i ↦ hO i
  -- the relabelling `σ⁻¹ : κ ↦ κ - e₀` of the brick and the cells it carries
  have hσi (κ : ∀ i, Fin (2 * N i)) :
      ((fun i ↦ (((Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0))) i : ℕ) : ℤ)) +
        Pi.single 0 1 : Fin 3 → ℤ) =
      (fun i ↦ ((κ i : ℕ) : ℤ)) + Pi.single 0 (if (κ 0 : ℕ) = 0 then (2 * N 0 : ℤ) else 0) := by
    funext i
    fin_cases i
    · have h := val_finRotate_symm_eq_ite (κ 0)
      simp only [Fin.zero_eta, Pi.add_apply, Function.update_self, Pi.single_eq_same]
      split_ifs at h ⊢ with h0 <;> omega
    · simp
    · simp
  -- the period `a (e₀ - e₁)` moves the cell `2N₀` to the cell `0`
  have hper : QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (![-(a : ℤ), (a : ℤ), 0] : Fin 3 → ℤ) = 0 := by
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, mem_diagTorus]
    exact ⟨⟨-1, by simp; ring⟩, ⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have himg (κ : Fin 3 → ℤ) :
      (· + intVec (![-(a : ℤ), (a : ℤ), 0] : Fin 3 → ℤ)) '' realCell diagFrame
        (fun i ↦ ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt
            (diagFrame i) u) (2 * (H : ℤ))
          (κ + Pi.single 0 (2 * N 0 : ℤ)) =
      realCell diagFrame (fun i ↦
          ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt (diagFrame i) u)
          (2 * (H : ℤ)) κ := by
    have haZ : (a : ℤ) = N 0 * H := by exact_mod_cast ha
    have hk (i : Fin 3) : 2 * dotInt (diagFrame i) (![-(a : ℤ), (a : ℤ), 0] : Fin 3 → ℤ) =
        2 * (H : ℤ) * (-Pi.single 0 (2 * N 0 : ℤ) : Fin 3 → ℤ) i := by
      fin_cases i
      · simp [dotInt_diagFrame_zero, haZ]
        ring
      · simp [dotInt_diagFrame_one]
      · simp [dotInt_diagFrame_two]
    rw [image_add_realCell_diagFrame _ _ _ hk, add_neg_cancel_right]
  -- the relabelled family
  obtain ⟨F', hF'⟩ : ∃ F' : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ), ∀ κ, F' κ =
        if (κ 0 : ℕ) = 0 then obsTranslate (![-(a : ℤ), (a : ℤ), 0] : Fin 3 → ℤ)
          (F (Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0))))
        else F (Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0))) := ⟨_, fun _ ↦ rfl⟩
  have hFm (κ : ∀ i, Fin (2 * N i)) : F' κ ∈ admissible s r
      (Γ (Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0))))
      (realCell diagFrame (fun i ↦
          ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 * dotInt (diagFrame i) u)
          (2 * (H : ℤ))
        fun i ↦ ((κ i : ℕ) : ℤ)) := by
    have h := hF (Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0)))
    rw [hOO, realCell_add_single, hσi] at h
    rw [hF' κ]
    split_ifs with h0
    · rw [ite_eq_left h0] at h
      have h2 := obsTranslate_mem_admissible h (![-(a : ℤ), (a : ℤ), 0] : Fin 3 → ℤ)
      rwa [himg] at h2
    · rw [ite_eq_right h0, Pi.single_zero, add_zero] at h
      exact h
  have hGm (κ : ∀ i, Fin (2 * N i)) c : (G (Function.update κ 0 ((finRotate (2 * N 0)).symm
      (κ 0))) c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F' κ) c := by
    rw [hG, hF' κ]
    split_ifs
    · exact (quotRead_obsTranslate_of_eq_zero hr.ne' (hF _) _ hper c).symm
    · rfl
  have key := norm_chamberFunctional_diagTorus_translate_le_prod_cellMove_wallCopy_of_admissible a b
    m N r hγ hγγ ha hb hm hw hρ M hr u (O := fun i ↦
        ![bif oddMinus then -2 else 0, 0, bif site then 0 else -1] i + 2 *
        dotInt (diagFrame i) u)
    (fun _ ↦ rfl) hFm (fun κ ↦ G (Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0)))) hGm
  beta_reduce at key
  -- the reindexing `κ ↦ κ - e₀`
  have hbij : Function.Bijective fun κ : (∀ i, Fin (2 * N i)) ↦
      Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun κ ↦ Function.update κ 0
      (finRotate (2 * N 0) (κ 0)), fun κ ↦ ?_, fun κ ↦ ?_⟩ <;>
      simp only [Function.update_idem, Function.update_self, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply, Function.update_eq_self]
  have hL : ∏ κ, G (Function.update κ 0 ((finRotate (2 * N 0)).symm (κ 0))) = ∏ κ, G κ :=
    Fintype.prod_bijective _ hbij _ _ fun _ ↦ rfl
  rw [hL] at key
  refine key.trans_eq (Fintype.prod_bijective _ hbij _ _ fun κ ↦ ?_)
  simp only [Function.update_idem, Function.update_self, Equiv.apply_symm_apply,
    Function.update_eq_self]

end WallOffsetShift

end AbelianGauge
