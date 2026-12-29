/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinatePermutation

/-!
# The coordinate bound of the reflected copies and of their coordinate folds

The proof of thm:diag-amplification (QED3.tex 31a47c5:3222–3378) places the copies `G^{g_a}` of
an integrand `G` under the coarse diagonal wall group in distinct coordinate cells and applies a
second chessboard estimate: "Each resulting coordinate fold contains copies of only one
insertion, all with the same time direction, so eq:diag-coordinate-bound applies" (:3229–3231),
and "a cell with a copy of `G` has a fold consisting of a character and its coordinate images;
the geometry above supplies the free columns and disjoint embedding, so its fold is bounded by
`C^{N''_i} Z_{T_i}[1]`" (:3362–3366). This file proves these two consumptions of the coordinate
bound `CoordinateBound`.

* **A reflection after a transport is a reflection** (`coverReflection_coverIsometry`,
  `coverReflect_map_coverIsometry`, `obsReflect_mul_eq_obsReflect_obsIsometry`):
  `Θ_{m h, J''} = Θ_{m, J'} ∘ (h, S, S')` when `J' S'ᴴ = J'' = Sᴴ J'`.
* **Every affine signed permutation is a coordinate word times a linear one**
  (`coordWordAff_mul_inr_mirror`): `g = τ_t ∘ (x₀ ↦ -x₀) ∘ π`.
* **The coordinate bound of a reflected copy** (`CoordinateBound.obsReflect`): if an even local
  integrand `G` of `B` has the coordinate bound `C`, its Grassmann reflection `Θ_{g, J} G` in any
  mirror (any `g` whose linear part is reflected by a Hermitian involution `J`,
  `J γ_v J = -γ_{g v}`) has the coordinate bound `C` in `g B`: `Θ_{g, J} = T_t Θ_{x₀ ↦ -x₀} π`
  with the unitary intertwiner `S = γ₀ J` of `π`, so this is `CoordinateBound.coordWordObs` after
  `CoordinateBound.signedPerm`. The diagonal mirrors `ℓ_± = c` of the source with
  `J = γ_{n̂}` are instances (`CoordinateBound.obsReflect_mirrorReflection`, witness of the
  hypotheses on `J`). With the translations (`CoordinateBound.coordWordObs`) every copy under the
  diagonal wall group has the coordinate bound of `G`, in its own time direction.
* **Words of the coordinate group** (`exists_coordWordAff_eq`): every element of `W_c` is the
  geometric element of a word.
* **The coordinate fold is a placement** (`isPlacement_coordWordAff_of_torusWallGroup`): for a
  cube in an open cell of a coordinate cell structure with half-integer walls carried by `C(L)`,
  any words of any representatives of the wall group modulo the periods form a placement
  (`isPlacement_of_torusWallGroup`).
* **The fold bound of a cell** (`CoordinateBound.norm_fold_le`,
  `CoordinateBound.norm_fold_obsReflect_le`): the fold `∏_q (φ_{β'} H)^{W_q}` of a character
  times an integrand with the coordinate bound `C` satisfies
  `|Z_{C(L)}[φ_β Fold]| ≤ C^{N''} Z_{C(L)}[1]`, `N''` the number of cells; in particular for the
  reflected copies of `G` and (`C = 1`) for a character alone.

These are steps of the proof of thm:diag-amplification, NOT the theorem: its adapted chessboard
estimate on `D_i`, the coordinate chessboard eq:slab-chessboard-coordinate, the coarse placement
geometry eq:diag-coarse-widths–eq:diag-coarse-cell-counts and the pressure comparison are not
assembled here.

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L1132–1141,
  L3084–3115, L3222–3378.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped Pointwise

namespace AbelianGauge

/-! ### A reflection after a transport -/

section Compose

variable {n : ℕ} {s : Type*} [Fintype s]

/-- **A reflection after a transport is a reflection of the composite**, on the generators of the
cover: `Θ_{m, J'} ∘ (h, S, S') = Θ_{m h, J''}` when `J' S'ᴴ = J''` (the `ψ` rule) and
`Sᴴ J' = J''` (the `ψ̄` rule). -/
theorem coverReflection_coverIsometry (m h : AffineSignedPerm (Fin (n + 1)))
    {S S' J' J'' : Matrix s s ℂ} (h₁ : J' * S'ᴴ = J'') (h₂ : Sᴴ * J' = J'')
    (x : CoverGen n s →₀ ℂ) :
    coverReflection m J' (coverIsometry h S S' x) = coverReflection (m * h) J'' x := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x₁ x₂ hx₁ hx₂ => rw [map_add, map_add, hx₁, hx₂, map_add]
  | single q a =>
    obtain ⟨⟨⟨⟨v, σ⟩, α⟩, i⟩, rfl⟩ := toLex.surjective q
    have hL : coverReflection m J' (coverIsometry h S S'
        (Finsupp.single (toLex (((v, σ), α), i)) a)) =
        star a • ∑ β, star (if i = 0 then S'ᵀ β α else S β α) •
          -∑ δ, (if i = 0 then J' δ β else J' β δ) •
            Finsupp.single (toLex (((m • h • v, m.right * (h.right * σ)), δ), i.rev)) (1 : ℂ) := by
      rw [coverIsometry, LinearMap.comp_apply, Finsupp.lmapDomain_apply,
        Finsupp.mapDomain_single, coverSpin_single, map_smulₛₗ, map_sum]
      simp only [ofLex_coverGenIsometry, ofLex_toLex, map_smulₛₗ, coverReflection_single,
        starRingEnd_apply, star_one, one_smul, coverReflImage_toLex]
      rfl
    have hcoef : ∀ δ, (if i = 0 then J'' δ α else J'' α δ) =
        ∑ β, (if i = 0 then J' δ β else J' β δ) * star (if i = 0 then S'ᵀ β α else S β α) := by
      intro δ
      fin_cases i
      · simp [← h₁, Matrix.mul_apply]
      · simp only [← h₂, Matrix.mul_apply, conjTranspose_apply]
        simp [mul_comm]
    have hv : (m * h) • v = m • h • v := mul_smul m h v
    have hσ : (m * h).right * σ = m.right * (h.right * σ) := by
      rw [SemidirectProduct.mul_right, mul_assoc]
    rw [coverReflection_single, coverReflImage_toLex, hL, hv, hσ]
    simp only [smul_neg, Finset.sum_neg_distrib]
    rw [sum_smul_sum_smul]
    simp only [Finset.smul_sum, smul_smul, hcoef, Finset.sum_smul]

/-- **A reflection after a transport is a reflection of the composite**, on the Grassmann algebra
of the cover: `Θ_{m, J'}(ℓ x) = Θ_{m h, J''} x`, `ℓ` the substitution `coverIsometry h S S'`. -/
theorem coverReflect_map_coverIsometry (m h : AffineSignedPerm (Fin (n + 1)))
    {S S' J' J'' : Matrix s s ℂ} (h₁ : J' * S'ᴴ = J'') (h₂ : Sᴴ * J' = J'')
    (x : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverReflect m J' (ExteriorAlgebra.map (coverIsometry h S S') x) =
      coverReflect (m * h) J'' x := by
  have hh : (mapSemilinear (coverReflection m J')).comp
      (ExteriorAlgebra.map (coverIsometry h S S')).toRingHom =
      mapSemilinear (coverReflection (m * h) J'') := by
    apply ringHom_ext
    · intro c
      simp
    · intro v
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, mapSemilinear_ι, map_apply_ι]
      exact congrArg (ι ℂ) (coverReflection_coverIsometry m h h₁ h₂ v)
  rw [coverReflect_apply, coverReflect_apply]
  exact congrArg CliffordAlgebra.reverse (RingHom.congr_fun hh x)

/-- **A reflection after a transport is a reflection of the composite**, on the observables of the
cover: `Θ_{m h, J''} F = Θ_{m, J'} (h F)` for `J' S'ᴴ = J'' = Sᴴ J'`. -/
theorem obsReflect_mul_eq_obsReflect_obsIsometry (m h : AffineSignedPerm (Fin (n + 1)))
    {S S' J' J'' : Matrix s s ℂ} (h₁ : J' * S'ᴴ = J'') (h₂ : Sᴴ * J' = J'')
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    obsReflect (m * h) J'' F = obsReflect m J' (obsIsometry h S S' F) := by
  funext Â
  rw [obsReflect_apply, obsReflect_apply, obsIsometry_apply, ← fieldPull_mul,
    coverReflect_map_coverIsometry m h h₁ h₂]

end Compose

/-! ### Affine signed permutations as coordinate words times linear ones -/

section Decompose

variable {n : ℕ}

/-- **The coordinate mirror `x₀ ↦ -x₀` is linear.** -/
theorem coordMoveAff_inr_zero_zero :
    coordMoveAff (n := n) (.inr (0, 0)) =
      SemidirectProduct.inr (coordMoveAff (n := n) (.inr (0, 0))).right := by
  refine SemidirectProduct.ext ?_ rfl
  simp [coordMoveAff, mirrorReflection]

/-- The linear part of the coordinate mirror `x₀ ↦ -x₀` is an involution. -/
theorem coordMoveAff_inr_zero_zero_right_mul_self :
    (coordMoveAff (n := n) (.inr (0, 0))).right * (coordMoveAff (n := n) (.inr (0, 0))).right =
      1 := by
  have h := mirrorReflection_mul_self (ι := Fin (n + 1)) (n := Pi.single 0 1)
    (by simp [dotProduct, Pi.single_apply]) 0
  exact congrArg SemidirectProduct.right h

/-- **An affine signed permutation is its translation after its linear part**:
`g = τ_t ∘ g.right`, `t` the translation part. -/
theorem translation_mul_inr_right {ι : Type*} (g : AffineSignedPerm ι) :
    translation (translationPart g) * SemidirectProduct.inr g.right = g := by
  have ht : g * (SemidirectProduct.inr g.right)⁻¹ = translation (translationPart g) := by
    rw [eq_translation_of_right_eq_one (g := g * (SemidirectProduct.inr g.right)⁻¹)
      (by simp)]
    congr 1
    rw [translationPart_mul, ← map_inv, translationPart_inr, smul_zero, add_zero]
  rw [← ht, inv_mul_cancel_right]

/-- **Every affine signed permutation is a coordinate word times a linear signed permutation**:
`g = τ_t ∘ (x₀ ↦ -x₀) ∘ π`, `t` the translation part of `g`, `π = r₀ g.right`, `r₀` the linear
part of the mirror. -/
theorem coordWordAff_mul_inr_mirror (g : AffineSignedPerm (Fin (n + 1))) :
    coordWordAff [.inl (translationPart g), .inr (0, 0)] *
      SemidirectProduct.inr ((coordMoveAff (n := n) (.inr (0, 0))).right * g.right) = g := by
  have hmR : coordMoveAff (n := n) (.inr (0, 0)) *
      SemidirectProduct.inr ((coordMoveAff (n := n) (.inr (0, 0))).right * g.right) =
      SemidirectProduct.inr g.right :=
    (congrArg (· * SemidirectProduct.inr ((coordMoveAff (n := n) (.inr (0, 0))).right * g.right))
      coordMoveAff_inr_zero_zero).trans (by
        rw [← map_mul, ← mul_assoc, coordMoveAff_inr_zero_zero_right_mul_self, one_mul])
  rw [coordWordAff_cons, coordWordAff_cons, coordWordAff_nil, mul_one, mul_assoc, hmR]
  exact translation_mul_inr_right g

/-- **The coordinate mirror `x_μ ↦ -x_μ` is the sign flip of `e_μ`**, without translation. -/
theorem coordMoveAff_inr_zero (μ : Fin (n + 1)) :
    coordMoveAff (n := n) (.inr (μ, 0)) =
      SemidirectProduct.inr (SemidirectProduct.inl (Pi.mulSingle μ (-1))) := by
  refine SemidirectProduct.ext ?_ (right_mirrorReflection_single μ 0)
  simp [coordMoveAff, mirrorReflection]

/-- **Every element of the coordinate group `W_c` is the geometric element of a word**: the
translation by its translation part after the mirrors `x_μ ↦ -x_μ` of its negative signs. -/
theorem exists_coordWordAff_eq {g : AffineSignedPerm (Fin (n + 1))}
    (hg : g ∈ coordSubgroup (Fin (n + 1))) :
    ∃ W : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)), coordWordAff W = g := by
  classical
  let D : Finset (Fin (n + 1)) := Finset.univ.filter fun μ ↦ g.right.left μ = -1
  refine ⟨.inl (translationPart g) :: D.toList.map fun μ ↦ .inr (μ, 0), ?_⟩
  have hφ : (coordMoveAff (n := n) ∘ fun μ : Fin (n + 1) ↦
      (.inr (μ, 0) : (Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ))) =
      ((SemidirectProduct.inr : SignedPerm (Fin (n + 1)) →* AffineSignedPerm (Fin (n + 1))).comp
        SemidirectProduct.inl) ∘ fun μ ↦ Pi.mulSingle μ (-1) :=
    funext fun μ ↦ coordMoveAff_inr_zero μ
  have hD : ∏ μ ∈ D, Pi.mulSingle μ (-1 : ℤˣ) = g.right.left := by
    funext i
    simp only [Finset.prod_apply, Pi.mulSingle_apply, Finset.prod_ite_eq, D, Finset.mem_filter,
      Finset.mem_univ, true_and]
    split_ifs with hi
    · exact hi.symm
    · exact ((Int.units_eq_one_or _).resolve_right hi).symm
  have hright : g.right = SemidirectProduct.inl g.right.left :=
    SemidirectProduct.ext rfl (mem_coordSubgroup.1 hg)
  rw [coordWordAff_cons, coordWordAff, List.map_map, hφ, ← List.map_map, ← map_list_prod,
    Finset.prod_map_toList, hD, MonoidHom.comp_apply, ← hright]
  exact translation_mul_inr_right g

end Decompose

/-! ### The coordinate bound of a reflected copy -/

section Reflect

open scoped ComplexOrder

/-- The Pauli doubling `γ_μ = diag(σ_μ, -σ_μ)` is a Clifford family. -/
theorem pauliDouble_anticomm (μ ν : Fin 3) :
    fromBlocks (pauli μ) 0 0 (-pauli μ) * fromBlocks (pauli ν) 0 0 (-pauli ν) +
      fromBlocks (pauli ν) 0 0 (-pauli ν) * fromBlocks (pauli μ) 0 0 (-pauli μ) =
        if μ = ν then 2 else 0 :=
  fromBlocks_neg_anticomm pauli_mul_add_pauli_mul μ ν

/-- **The spin matrix of a mirror normal conjugates by the reflection**:
`γ_{m̂} γ_v γ_{m̂} = -γ_{r_m v}` for an integer normal `m` with `m ⬝ᵥ m ∣ 2`. -/
theorem spinMatrix_unitNormal_mul_mul_pauli {m : Fin 3 → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    (v : Fin 3 → ℝ) :
    spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal m) *
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v *
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal m) =
      -spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        (SignedPerm.reflection m hm • v) := by
  rw [reflection_smul_eq hm]
  exact spinMatrix_mul_spinMatrix_mul pauliDouble_anticomm (unitNormal_dotProduct_self hm) v

/-- The unit normal of a coordinate vector is the coordinate vector. -/
theorem unitNormal_single_one (μ : Fin 3) :
    unitNormal (Pi.single μ 1 : Fin 3 → ℤ) = Pi.single μ 1 := by
  funext i
  simp [unitNormal, dotProduct, Pi.single_apply]

/-- The Pauli matrix `γ₀` conjugates by the mirror `x₀ ↦ -x₀`:
`γ₀ γ_v γ₀ = -γ_{r₀ v}`. -/
theorem pauliDouble_zero_mul_spinMatrix_mul (v : Fin 3 → ℝ) :
    fromBlocks (pauli 0) 0 0 (-pauli 0) *
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v *
        fromBlocks (pauli 0) 0 0 (-pauli 0) =
      -spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        ((coordMoveAff (n := 2) (.inr (0, 0))).right • v) := by
  have h := spinMatrix_unitNormal_mul_mul_pauli (m := Pi.single 0 1)
    (by simp [dotProduct, Pi.single_apply]) v
  rw [unitNormal_single_one, spinMatrix_single, Complex.ofReal_one, one_smul] at h
  exact h

/-- `γ₀` is a Hermitian involution. -/
theorem pauliDouble_zero_mul_self :
    fromBlocks (pauli 0) 0 0 (-pauli 0) * fromBlocks (pauli 0) 0 0 (-pauli 0) = 1 := by
  have h := spinMatrix_mul_self_of_dotProduct pauliDouble_anticomm
    (a := (Pi.single 0 1 : Fin 3 → ℝ)) (by simp [dotProduct, Pi.single_apply])
  rw [spinMatrix_single, Complex.ofReal_one, one_smul] at h
  exact h

/-- **The coordinate bound of a reflected copy** (QED3.tex 31a47c5:3229–3231, "Each resulting
coordinate fold contains copies of only one insertion, all with the same time direction, so
eq:diag-coordinate-bound applies"; the copies are by the Grassmann reflections `Θ`, :1132–1141,
2025–2030): if an even local integrand `G` of `B = cube y R` has the coordinate bound `C`, then
for every affine signed permutation `g` and every Hermitian involution `J` reflecting the linear
part of `g` (`J γ_v J = -γ_{g v}`, the spin matrix of a mirror), the reflected copy
`Θ_{g, J} G` has the coordinate bound `C` in `g B`. Indeed `g = τ_t (x₀ ↦ -x₀) π`
(`coordWordAff_mul_inr_mirror`) and `Θ_{g, J} = T_t Θ_{x₀ ↦ -x₀, γ₀} ∘ π` with the unitary
intertwiner `S = γ₀ J` of `π` (`obsReflect_mul_eq_obsReflect_obsIsometry`), so the bound is
`CoordinateBound.coordWordObs` after the transport clause `CoordinateBound.signedPerm`. -/
theorem CoordinateBound.obsReflect
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {y : Fin 3 → ℝ} {R C : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R) (h : CoordinateBound r w ρ M G y R C)
    (g : AffineSignedPerm (Fin 3)) {J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hJ : J.IsHermitian) (hJJ : J * J = 1)
    (hJγ : ∀ v, J * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * J =
      -spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (g.right • v)) :
    CoordinateBound r w ρ M (AbelianGauge.obsReflect g J G) (g • y) R C := by
  have hγ0 : (fromBlocks (pauli 0) 0 0 (-pauli 0))ᴴ = fromBlocks (pauli 0) 0 0 (-pauli 0) :=
    (isHermitian_fromBlocks_pauli 0).eq
  have hSS : (fromBlocks (pauli 0) 0 0 (-pauli 0) * J) *
      (fromBlocks (pauli 0) 0 0 (-pauli 0) * J)ᴴ = 1 := by
    rw [conjTranspose_mul, hJ.eq, hγ0, Matrix.mul_assoc, ← Matrix.mul_assoc J J, hJJ,
      Matrix.one_mul, pauliDouble_zero_mul_self]
  have hS : ∀ v, (fromBlocks (pauli 0) 0 0 (-pauli 0) * J) *
      spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v *
        (fromBlocks (pauli 0) 0 0 (-pauli 0) * J)ᴴ =
      spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        (((coordMoveAff (n := 2) (.inr (0, 0))).right * g.right) • v) := fun v ↦ by
    have e1 : (fromBlocks (pauli 0) 0 0 (-pauli 0) * J) *
        spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v *
          (fromBlocks (pauli 0) 0 0 (-pauli 0) * J)ᴴ =
        fromBlocks (pauli 0) 0 0 (-pauli 0) *
          (J * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * J) *
            fromBlocks (pauli 0) 0 0 (-pauli 0) := by
      rw [conjTranspose_mul, hJ.eq, hγ0]
      simp only [Matrix.mul_assoc]
    rw [e1, hJγ, Matrix.mul_neg, Matrix.neg_mul, pauliDouble_zero_mul_spinMatrix_mul, neg_neg,
      mul_smul]
  have h₁ : fromBlocks (pauli 0) 0 0 (-pauli 0) *
      (fromBlocks (pauli 0) 0 0 (-pauli 0) * J)ᴴᴴ = J := by
    rw [conjTranspose_conjTranspose, ← Matrix.mul_assoc, pauliDouble_zero_mul_self,
      Matrix.one_mul]
  have h₂ : (fromBlocks (pauli 0) 0 0 (-pauli 0) * J)ᴴ * fromBlocks (pauli 0) 0 0 (-pauli 0) =
      J := by
    rw [conjTranspose_mul, hJ.eq, hγ0, Matrix.mul_assoc, pauliDouble_zero_mul_self,
      Matrix.mul_one]
  have hkey : AbelianGauge.obsReflect g J G =
      AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        [.inl (translationPart g), .inr (0, 0)]
        (obsIsometry (SemidirectProduct.inr ((coordMoveAff (n := 2) (.inr (0, 0))).right *
          g.right)) (fromBlocks (pauli 0) 0 0 (-pauli 0) * J)
          (fromBlocks (pauli 0) 0 0 (-pauli 0) * J)ᴴ G) := by
    conv_lhs => rw [← coordWordAff_mul_inr_mirror g]
    rw [coordWordAff_cons, coordWordAff_cons, coordWordAff_nil, mul_one, mul_assoc]
    change AbelianGauge.obsReflect (translation (translationPart g) * _) J G = _
    rw [obsReflect_translation_mul, obsReflect_mul_eq_obsReflect_obsIsometry _ _ h₁ h₂]
    rfl
  have hy : coordWordAff [.inl (translationPart g), .inr (0, 0)] •
      (((coordMoveAff (n := 2) (.inr (0, 0))).right * g.right) • y) = g • y := by
    rw [← inr_smul, ← mul_smul, coordWordAff_mul_inr_mirror]
  rw [hkey, ← hy]
  exact (h.signedPerm hr hG _ hSS hS).coordWordObs _

/-- **The coordinate bound of the copy in a mirror** (witness of the hypotheses of
`CoordinateBound.obsReflect`): for every mirror `g = mirrorReflection m hm k` (integer normal `m`
with `m ⬝ᵥ m ∣ 2`, in particular the diagonal mirrors `ℓ_∓ = x₁ ∓ x₂ = k` of the source with
`m = e₀ ∓ e₁`, QED3.tex 31a47c5:2018–2030, 3225–3260) and its spin matrix `J = γ_{m̂}`
(eq:reg-grassmann-reflection, :1132–1141), the reflected copy `Θ_{g, J} G` of an even local
integrand with the coordinate bound `C` has the coordinate bound `C` in `g B`. -/
theorem CoordinateBound.obsReflect_mirrorReflection
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {y : Fin 3 → ℝ} {R C : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R) (h : CoordinateBound r w ρ M G y R C)
    {m : Fin 3 → ℤ} (hm : m ⬝ᵥ m ∣ 2) (k : ℤ) :
    CoordinateBound r w ρ M (AbelianGauge.obsReflect (mirrorReflection m hm k)
      (spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (unitNormal m)) G)
      (mirrorReflection m hm k • y) R C :=
  h.obsReflect hr hG _ (spinMatrix_isHermitian isHermitian_fromBlocks_pauli _)
    (spinMatrix_mul_self_of_dotProduct pauliDouble_anticomm (unitNormal_dotProduct_self hm))
    (spinMatrix_unitNormal_mul_mul_pauli hm)

end Reflect

/-! ### The coordinate fold of a cell -/

section Fold

/-- **A placement reindexed by an equivalence is a placement.** -/
theorem _root_.CubicalCochain.IsPlacement.comp_equiv {ι : Type*} [DecidableEq ι]
    {Γ : AddSubgroup (ι → ℤ)} {B : Set (ι → ℝ)} {κ κ' : Type*} {g : κ → AffineSignedPerm ι}
    (h : IsPlacement Γ B g) (e : κ' ≃ κ) : IsPlacement Γ B (g ∘ e) := by
  have := h.finite
  refine ⟨?_, Finite.of_equiv _ e.symm, fun j ↦ h.mem_coordSubgroup (e j),
    fun j ↦ h.embeds (e j), fun j j' γ hγ hne ↦ h.disjoint (e j) (e j') γ hγ
      (hne.imp e.injective.ne id), fun μ ↦ ?_⟩
  · obtain ⟨j⟩ := h.nonempty
    exact ⟨e.symm j⟩
  · obtain ⟨σ, hσ, hfree⟩ := h.freeColumn μ
    exact ⟨σ, hσ, fun j ↦ hfree (e j)⟩

/-- **The coordinate fold of a cube is a placement in `C(L)`** (QED3.tex 31a47c5:3307–3311,
"Folding one such box in the coordinate structure gives a disjoint placement with free columns,
since every image stays inside its open cell"): let the coordinate cell structure with
half-integer walls (odd doubled origins `o`) and width `h''` (doubled width `2h''`) be carried
by `C(L)` (`L_a = 2 h'' K_a`), let the nonzero periods of `C(L)` be longer than the enlarged
cube in some coordinate, and let the cube lie in an open cell. Then for every enumeration `e` of
the wall group modulo the periods, every choice of representatives and every choice of words
`W a` for them, the images `coordWordAff (W a) • cube` form a placement
(`isPlacement_of_torusWallGroup`). -/
theorem isPlacement_coordWordAff_of_torusWallGroup {o : Fin 3 → ℤ} (ho : ∀ μ, Odd (o μ))
    {h'' : ℤ} (hh : 0 < h'') (L : Fin 3 → ℕ) {K : Fin 3 → ℕ} (hK : ∀ a, 0 < K a)
    (hLK : ∀ a, (L a : ℤ) = 2 * h'' * K a) {z : Fin 3 → ℝ} {ρ : ℝ}
    (hsys : ∀ γ ∈ (cubicProjHom L).ker, γ ≠ 0 → ∃ i, 2 * ρ + 2 < |(γ i : ℝ)|)
    {κ₀ : Fin 3 → ℤ} (hbox : cube z ρ ⊆ realCell coordFrame o (2 * h'') κ₀)
    (rep : torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ)) →
      wallGroup coordFrame o (2 * h''))
    (hrep : ∀ q, (QuotientGroup.mk (rep q) :
      torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ))) = q)
    {k : ℕ} (e : Fin k ≃ torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ)))
    (W : Fin k → List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ)))
    (hW : ∀ a, coordWordAff (W a) = (rep (e a)).1) :
    IsPlacement (cubicProjHom L).ker (cube z ρ) fun a ↦ coordWordAff (W a) := by
  rw [ker_cubicProjHom] at hsys ⊢
  have hfun : (fun a ↦ coordWordAff (W a)) = (fun q ↦ (rep q).1) ∘ e := funext hW
  rw [hfun]
  exact (isPlacement_of_torusWallGroup ho hh hLK hK hsys hbox rep hrep).comp_equiv e

/-- **Words for the coordinate fold exist** (non-vacuity of the word premise of
`isPlacement_coordWordAff_of_torusWallGroup`): every element of a coordinate wall group is the
geometric element of a word (`exists_coordWordAff_eq`, `wallGroup_coordFrame_le_coordSubgroup`). -/
theorem exists_coordWordAff_eq_wallGroup (o : Fin 3 → ℤ) (h'' : ℤ) {k : ℕ}
    (rep : Fin k → wallGroup coordFrame o (2 * h'')) :
    ∃ W : Fin k → List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ)), ∀ a, coordWordAff (W a) = (rep a).1 := by
  choose W hW using fun a ↦
    exists_coordWordAff_eq (wallGroup_coordFrame_le_coordSubgroup o (2 * h'') (rep a).2)
  exact ⟨W, hW⟩

open scoped ComplexOrder

/-- **The fold bound of a coordinate cell** (QED3.tex 31a47c5:3360–3366, in the proof of
thm:diag-amplification: "A cell with a character alone has fold bounded by `Z_{T_i}[1]`. A cell
with a copy of `G` has a fold consisting of a character and its coordinate images; the geometry
above supplies the free columns and disjoint embedding, so its fold is bounded by
`C^{N''_i} Z_{T_i}[1]`"): if `H` has the coordinate bound `C` in a cube lying in an open cell of
a coordinate cell structure with half-integer walls carried by `C(L)`, `L_μ ≥ 4`, whose nonzero
periods are longer than the enlarged cube, then the fold `∏_a (φ_{β'} H)^{W a}` over the wall
group modulo the periods (any enumeration, representatives and words) of the cell integrand
`φ_{β'} H`, `φ_{β'} = e^{i⟨β', dÂ⟩}` a curvature character on a finite set `P` of plaquettes,
satisfies `|Z_{C(L)}[φ_β Fold]| ≤ C^{N''} Z_{C(L)}[1]` in every covering presentation with the
characters `-1` and for every real `β` (`N''` the number of cells). A character alone is the
case `H = 1`, `C = 1` (`coordinateBound_one`). This is the cell step, NOT the chessboard
estimate eq:slab-chessboard-coordinate that combines the cells. -/
theorem CoordinateBound.norm_fold_le {r : ℝ} {w : Fin 4 → ℝ} {ρ M : ℝ}
    {H : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {z : Fin 3 → ℝ} {ρ' C : ℝ}
    (h : CoordinateBound r w ρ M H z ρ' C)
    (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
    (β' : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ)
    (L : Fin 3 → ℕ) [∀ i, NeZero (L i)]
    [LinearOrder (((∀ i, ZMod (L i)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (hL4 : ∀ μ, 4 ≤ L μ) {o : Fin 3 → ℤ} (ho : ∀ μ, Odd (o μ)) {h'' : ℤ} (hh : 0 < h'')
    {K : Fin 3 → ℕ} (hK : ∀ a, 0 < K a) (hLK : ∀ a, (L a : ℤ) = 2 * h'' * K a)
    (hsys : ∀ γ ∈ (cubicProjHom L).ker, γ ≠ 0 → ∃ i, 2 * ρ' + 2 < |(γ i : ℝ)|)
    {κ₀ : Fin 3 → ℤ} (hbox : cube z ρ' ⊆ realCell coordFrame o (2 * h'') κ₀)
    (rep : torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ)) →
      wallGroup coordFrame o (2 * h''))
    (hrep : ∀ q, (QuotientGroup.mk (rep q) :
      torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ))) = q)
    {k : ℕ} (e : Fin k ≃ torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ)))
    (W : Fin k → List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ)))
    (hW : ∀ a, coordWordAff (W a) = (rep (e a)).1)
    (τ : CubicalCell (∀ i, ZMod (L i)) (Fin 3) 1 → Circle) (b : (Fin 3 → ℤ) → Circle)
    (hτ : ∀ v ν, τ (linkEquiv (cubicProjHom L v, ν)) = (b v)⁻¹ * b (v + Pi.single ν 1))
    (hb : ∀ v μ, b (v + (L μ : ℤ) • Pi.single μ 1) = -b v)
    (β : CubicalCell (∀ i, ZMod (L i)) (Fin 3) 2 → ℝ) :
    ((‖chamberFunctional (cubicProjHom L) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        w ρ M τ r (fun c ↦ Complex.exp ((∑ σ, β σ *
          fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c σ : ℝ) *
            Complex.I) • (List.ofFn fun a ↦ coverTwist (cubicProjHom L) b
              (liftRead (cubicProjHom L) (AbelianGauge.coordWordObs
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a)
                (fun Â ↦ Complex.exp ((∑ σ ∈ P,
                  β' σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) • H Â))
                c)).prod)‖ : ℝ) : ℂ) ≤
      (C : ℂ) ^ k * chamberFunctional (cubicProjHom L)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r 1 :=
  (h.character P β').2 L hL4 τ b hτ hb k W
    (isPlacement_coordWordAff_of_torusWallGroup ho hh L hK hLK hsys hbox rep hrep e W hW) β

/-- **The fold bound of a cell holding a reflected copy** (QED3.tex 31a47c5:3229–3231 with
:3360–3366: "Each resulting coordinate fold contains copies of only one insertion, all with the
same time direction, so eq:diag-coordinate-bound applies"): if an even local integrand `G` of
`B = cube y R` has the coordinate bound `C`, and its copy `Θ_{g, J} G` in a mirror (`J` a
Hermitian involution with `J γ_v J = -γ_{g v}`; the diagonal mirrors with `J = γ_{n̂}`,
`CoordinateBound.obsReflect_mirrorReflection`) lies, with `g B`, in an open cell of a coordinate
cell structure with half-integer walls carried by `C(L)`, then the fold of `φ_{β'} Θ_{g, J} G`
over the coordinate wall group satisfies `|Z_{C(L)}[φ_β Fold]| ≤ C^{N''} Z_{C(L)}[1]`: one
coordinate fold holds copies of the one integrand `Θ_{g, J} G` (one time direction), whose
coordinate bound is that of `G` (`CoordinateBound.obsReflect`). -/
theorem CoordinateBound.norm_fold_obsReflect_le
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))] {r : ℝ} (hr : 0 < r)
    {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)} {y : Fin 3 → ℝ} {R C : ℝ}
    (hG : G ∈ boxObsEven (Fin 2 ⊕ Fin 2) r y R) (h : CoordinateBound r w ρ M G y R C)
    (g : AffineSignedPerm (Fin 3)) {J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ}
    (hJ : J.IsHermitian) (hJJ : J * J = 1)
    (hJγ : ∀ v, J * spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) v * J =
      -spinMatrix (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (g.right • v))
    (P : Finset (CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1)))
    (β' : CubicalCell (Fin 3 → ℤ) (Fin 3) (1 + 1) → ℝ)
    (L : Fin 3 → ℕ) [∀ i, NeZero (L i)]
    [LinearOrder (((∀ i, ZMod (L i)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (hL4 : ∀ μ, 4 ≤ L μ) {o : Fin 3 → ℤ} (ho : ∀ μ, Odd (o μ)) {h'' : ℤ} (hh : 0 < h'')
    {K : Fin 3 → ℕ} (hK : ∀ a, 0 < K a) (hLK : ∀ a, (L a : ℤ) = 2 * h'' * K a)
    (hsys : ∀ γ ∈ (cubicProjHom L).ker, γ ≠ 0 → ∃ i, 2 * R + 2 < |(γ i : ℝ)|)
    {κ₀ : Fin 3 → ℤ} (hbox : cube (g • y) R ⊆ realCell coordFrame o (2 * h'') κ₀)
    (rep : torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ)) →
      wallGroup coordFrame o (2 * h''))
    (hrep : ∀ q, (QuotientGroup.mk (rep q) :
      torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ))) = q)
    {k : ℕ} (e : Fin k ≃ torusWallGroup coordFrame o (2 * h'') (fun i ↦ (L i : ℤ)))
    (W : Fin k → List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ)))
    (hW : ∀ a, coordWordAff (W a) = (rep (e a)).1)
    (τ : CubicalCell (∀ i, ZMod (L i)) (Fin 3) 1 → Circle) (b : (Fin 3 → ℤ) → Circle)
    (hτ : ∀ v ν, τ (linkEquiv (cubicProjHom L v, ν)) = (b v)⁻¹ * b (v + Pi.single ν 1))
    (hb : ∀ v μ, b (v + (L μ : ℤ) • Pi.single μ 1) = -b v)
    (β : CubicalCell (∀ i, ZMod (L i)) (Fin 3) 2 → ℝ) :
    ((‖chamberFunctional (cubicProjHom L) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
        w ρ M τ r (fun c ↦ Complex.exp ((∑ σ, β σ *
          fieldStrength (fun μ ↦ cubicProjHom L (Pi.single μ 1)) r 1 c σ : ℝ) *
            Complex.I) • (List.ofFn fun a ↦ coverTwist (cubicProjHom L) b
              (liftRead (cubicProjHom L) (AbelianGauge.coordWordObs
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a)
                (fun Â ↦ Complex.exp ((∑ σ ∈ P,
                  β' σ * coboundary (fun i ↦ Pi.single i 1) 1 Â σ : ℝ) * Complex.I) •
                    AbelianGauge.obsReflect g J G Â))
                c)).prod)‖ : ℝ) : ℂ) ≤
      (C : ℂ) ^ k * chamberFunctional (cubicProjHom L)
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r 1 :=
  (h.obsReflect hr hG g hJ hJJ hJγ).norm_fold_le P β' L hL4 ho hh hK hLK hsys hbox rep hrep e W
    hW τ b hτ hb β

end Fold

end AbelianGauge
