/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransformOf
public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassStepChart

/-!
# Block transports normalising a linear part

`IsBlockTransport.Normalises L M₀ 𝒯 Q` (CMP 98 (14), (125)): `Q` is the line sums plus the coarse
difference of the linear potential of the transports `𝒯`, read through `relativeLogAverageOf`.
The words of the contour family normalise the linear part `linearAverageC` of CMP 109 (0.4)
(`IsBlockTransport.normalises_contourFamily_linearAverageC`, from `linearAverageC_eq_lineSum_add`).
-/

@[expose] public section

open Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

section Clause

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- `IsBlockTransport.Normalises L M₀ 𝒯 Q` (CMP 98 (14), (125)): on every torus `M ≥ M₀`, along
every `𝔰𝔲(n)`-valued field `X`, `-i` times the coarse difference of the logarithmic averages of `𝒯`
at `exp (i t X)` has derivative `Q X c` minus the line sums of `X` at `t = 0`. -/
def IsBlockTransport.Normalises (L M₀ : ℕ) [NeZero L]
    (𝒯 : (M : ℕ) → (ι → ℤ) → List ((LatticeLink (ι → ZMod (L * M)) ι →
      Matrix.specialUnitaryGroup n ℂ) → (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ))
    (Q : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix n n ℂ) : Prop :=
  ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
    ∀ (X : LatticeLink (ι → ZMod (L * M)) ι → Matrix.tracelessSelfAdjoint n)
      (c : LatticeLink (ι → ZMod M) ι),
      HasDerivAt (fun t : ℝ ↦ -(Complex.I •
          (relativeLogAverageOf L (Matrix.specialUnitaryGroup n ℂ).subtype.toHomUnits
              (fun _ _ ↦ 1) 1 (fun l ↦ Matrix.specialUnitaryGroup.expI (t • X l)) c.site
              (localLog ℂ (Matrix n n ℂ)) (𝒯 M) -
            relativeLogAverageOf L (Matrix.specialUnitaryGroup n ℂ).subtype.toHomUnits
              (fun _ _ ↦ 1) 1 (fun l ↦ Matrix.specialUnitaryGroup.expI (t • X l))
              (c.target (Pi.single · 1)) (localLog ℂ (Matrix n n ℂ)) (𝒯 M))))
        (Q M (lieIncl n _ X) c - ((L : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
            ∑ s ∈ range L, lieIncl n _ X ⟨x + s • Pi.single c.dir 1, c.dir⟩) 0

end Clause

section Generic

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L : ℕ}

/-- `-i` commutes with real weighted double sums. -/
theorem neg_I_smul_sum_smul_smul_sum {α β : Type*} (s : Finset α) (t : α → Finset β) (r : ℝ)
    (d : α → ℝ) (x : α → β → A) :
    -(Complex.I • ∑ q ∈ s, r • d q • ∑ Γ ∈ t q, x q Γ) =
      ∑ q ∈ s, r • d q • ∑ Γ ∈ t q, -(Complex.I • x q Γ) := by
  simp only [Finset.smul_sum, smul_neg, Finset.sum_neg_distrib, smul_comm Complex.I]

/-- At the flat background the logarithmic average of the words of `F` is the mean over the
offsets and the words of `log φ` of the transports from the centre (CMP 98 (105) at `V₀ = 1`). -/
theorem relativeLogAverageOf_one_pathHolonomy [NeZero L] {M : ℕ} [NeZero M] {G : Type*}
    [Group G] (φ : G →* Aˣ) (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (V : LatticeLink (ι → ZMod (L * M)) ι → G) (z : ι → ZMod M) (log : A → A) :
    relativeLogAverageOf L φ (fun _ _ ↦ 1) 1 V z log (fun q ↦ (F q).toList.map fun Γ
        (W : LatticeLink (ι → ZMod (L * M)) ι → G) (x : ι → ZMod (L * M)) ↦
          pathHolonomy (Pi.single · 1) W (torusBlockCenter L M (torusBlockIndex L M x)) Γ) =
      ∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ((F q).card : ℝ)⁻¹ •
        ∑ Γ ∈ F q, log ((φ (pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) Γ) : Aˣ) :
          A) := by
  unfold relativeLogAverageOf
  refine sum_congr rfl fun q hq ↦ ?_
  have hi := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
    (mem_blockOffsets.1 hq)).1
  simp only [List.map_map, Function.comp_def, List.length_map, Finset.length_toList, hi,
    pathHolonomy_one, inv_one, mul_one, Finset.sum_map_toList]

/-- **The linear potential of the words of a contour choice**: along `exp (i t h)` the logarithmic
average has derivative the mean of the step-generator sums along the words from the centre. -/
theorem hasDerivAt_relativeLogAverageOf_one_expField [NeZero L] {M : ℕ} [NeZero M]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) (h : LatticeLink (ι → ZMod (L * M)) ι → A)
    (z : ι → ZMod M) :
    HasDerivAt (fun t : ℝ ↦ relativeLogAverageOf L (MonoidHom.id Aˣ) (fun _ _ ↦ 1) 1
        (expField (t • h)) z (localLog ℂ A) fun q ↦ (F q).toList.map fun Γ
          (W : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (x : ι → ZMod (L * M)) ↦
            pathHolonomy (Pi.single · 1) W (torusBlockCenter L M (torusBlockIndex L M x)) Γ)
      (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ((F q).card : ℝ)⁻¹ •
        ∑ Γ ∈ F q, (pathGens (Pi.single · 1) h (torusBlockCenter L M z) Γ).sum) 0 := by
  simp only [relativeLogAverageOf_one_pathHolonomy, MonoidHom.id_apply]
  exact HasDerivAt.fun_sum fun q _ ↦ ((HasDerivAt.fun_sum fun Γ _ ↦
    hasDerivAt_localLog_pathHolonomy_expField_smul_zero (Pi.single · 1) h
      (torusBlockCenter L M z) Γ).fun_const_smul _).fun_const_smul _

omit [CStarAlgebra A] in
/-- A sum over the block of `z` is a sum over the offsets from its centre. -/
theorem sum_filter_torusBlockIndex_eq_sum_blockOffsets [NeZero L] {M : ℕ} [NeZero M] {E : Type*}
    [AddCommMonoid E] (z : ι → ZMod M) (f : (ι → ZMod (L * M)) → E) :
    ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = z), f x =
      ∑ q ∈ blockOffsets L, f (torusBlockCenter L M z + ∑ ν, q ν • Pi.single ν 1) :=
  (sum_filter_torusBlockIndex_eq z f).trans (Abelian.sum_blockOffsets_torusBlockCenter_add z f).symm

/-- Real coordinates of the line sums are the straight-line average of `φ ∘ h`. -/
theorem map_lineSum_eq_torusLineAverage [NeZero L] {M : ℕ} [NeZero M] (φ : A →L[ℝ] ℝ)
    (h : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    φ (((L : ℂ) ^ Fintype.card ι)⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ s ∈ range L, h ⟨x + s • Pi.single c.dir 1, c.dir⟩) =
      Abelian.torusLineAverage L M (fun l ↦ φ (h l)) c := by
  have hL : ((L : ℂ) ^ Fintype.card ι)⁻¹ = ((((L : ℝ) ^ Fintype.card ι)⁻¹ : ℝ) : ℂ) := by
    simp
  rw [hL, Complex.coe_smul, map_smul, sum_filter_torusBlockIndex_eq_sum_blockOffsets, map_sum,
    Abelian.torusLineAverage_apply, smul_eq_mul, Finset.mul_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [Abelian.pathSum_replicate, map_sum]

/-- Real coordinates of `-i` times the mean contour potential are the abelian contour potential of
`φ ∘ h`. -/
theorem map_neg_I_smul_sum_contourFamily [NeZero L] {M : ℕ} [NeZero M] (φ : A →L[ℝ] ℝ)
    (h : LatticeLink (ι → ZMod (L * M)) ι → A) (z : ι → ZMod M) :
    φ (-(Complex.I • ∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        ((contourFamily q).card : ℝ)⁻¹ • ∑ Γ ∈ contourFamily q,
          (pathGens (Pi.single · 1) h (torusBlockCenter L M z) Γ).sum)) =
      Abelian.contourPotential L M (fun l ↦ φ (h l)) z := by
  rw [neg_I_smul_sum_smul_smul_sum, Abelian.contourPotential, map_sum]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
  refine congrArg _ (sum_congr rfl fun Γ _ ↦ ?_)
  rw [map_neg_I_smul_sum_pathGens]

/-- **The linear part of (0.4) is the line sums plus `-i` times the coarse difference of the mean
contour potential** (CMP 98 (14) with the contour family of CMP 109 (0.4)). -/
theorem linearAverageC_eq_lineSum_add [NeZero L] {M : ℕ} [NeZero M]
    (h : LatticeLink (ι → ZMod (L * M)) ι → A) (c : LatticeLink (ι → ZMod M) ι) :
    linearAverageC L M h c = ((L : ℂ) ^ Fintype.card ι)⁻¹ •
        ∑ x ∈ univ.filter (fun x ↦ torusBlockIndex L M x = c.site),
          ∑ s ∈ range L, h ⟨x + s • Pi.single c.dir 1, c.dir⟩ +
      -(Complex.I • ((∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          ((contourFamily q).card : ℝ)⁻¹ • ∑ Γ ∈ contourFamily q,
            (pathGens (Pi.single · 1) h (torusBlockCenter L M c.site) Γ).sum) -
        ∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          ((contourFamily q).card : ℝ)⁻¹ • ∑ Γ ∈ contourFamily q,
            (pathGens (Pi.single · 1) h
              (torusBlockCenter L M (c.target (Pi.single · 1))) Γ).sum)) := by
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  rw [smul_sub, neg_sub', map_sub, map_add, map_sub, map_linearAverageC,
    congrFun (Abelian.torusBlockAverage_eq_torusLineAverage_sub_gradient _) c, Pi.sub_apply,
    Abelian.gradient_apply, map_lineSum_eq_torusLineAverage, map_neg_I_smul_sum_contourFamily,
    map_neg_I_smul_sum_contourFamily]
  ring

end Generic

section SpecialUnitary

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

omit [Fintype ι] in
/-- The `SU(n)` field `exp (i t X)` has the transports of the field of units `exp (i t X)`. -/
theorem coe_pathHolonomy_expI_smul {M : ℕ}
    (X : LatticeLink (ι → ZMod (L * M)) ι → Matrix.tracelessSelfAdjoint n) (t : ℝ)
    (y : ι → ZMod (L * M)) (w : List (ι × Bool)) :
    ((pathHolonomy (Pi.single · 1) (fun l ↦ Matrix.specialUnitaryGroup.expI (t • X l)) y w :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      ((pathHolonomy (Pi.single · 1) (expField (t • lieIncl n _ X)) y w : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) := by
  have hf : (fun l ↦ Matrix.specialUnitaryGroup.expI (t • X l)) = specialUnitaryField
      (lieIncl n _ (t • X)) (fieldStar_lieIncl _) (lieIncl_mem_tracelessFields _) :=
    expI_comp_eq_specialUnitaryField (t • X)
  rw [hf, coe_pathHolonomy_specialUnitaryField]
  exact congrArg (fun Z ↦ ((pathHolonomy (Pi.single · 1) (expField Z) y w : (Matrix n n ℂ)ˣ) :
    Matrix n n ℂ)) (map_smul (lieIncl n _) t X)

/-- `hasDerivAt_relativeLogAverageOf_one_expField` on `SU(n)` fields `exp (i t X)`, `X` an
`𝔰𝔲(n)`-valued field. -/
theorem hasDerivAt_relativeLogAverageOf_one_expI [NeZero L] {M : ℕ} [NeZero M]
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (X : LatticeLink (ι → ZMod (L * M)) ι → Matrix.tracelessSelfAdjoint n) (z : ι → ZMod M) :
    HasDerivAt (fun t : ℝ ↦ relativeLogAverageOf L
        (Matrix.specialUnitaryGroup n ℂ).subtype.toHomUnits (fun _ _ ↦ 1) 1
        (fun l ↦ Matrix.specialUnitaryGroup.expI (t • X l)) z (localLog ℂ (Matrix n n ℂ))
        fun q ↦ (F q).toList.map fun Γ
          (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
          (x : ι → ZMod (L * M)) ↦
            pathHolonomy (Pi.single · 1) W (torusBlockCenter L M (torusBlockIndex L M x)) Γ)
      (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ • ((F q).card : ℝ)⁻¹ •
        ∑ Γ ∈ F q, (pathGens (Pi.single · 1) (lieIncl n _ X) (torusBlockCenter L M z) Γ).sum)
      0 := by
  refine (hasDerivAt_relativeLogAverageOf_one_expField F (lieIncl n _ X) z).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [relativeLogAverageOf_one_pathHolonomy, MonoidHom.coe_toHomUnits,
    Submonoid.coe_subtype, MonoidHom.id_apply, coe_pathHolonomy_expI_smul]

/-- **The contour-family words normalise the linear part of (0.4)** (CMP 98 (14), (125)). -/
theorem IsBlockTransport.normalises_contourFamily_linearAverageC [NeZero L] (M₀ : ℕ) :
    IsBlockTransport.Normalises (n := n) L M₀ (fun M q ↦ (contourFamily q).toList.map fun Γ
      (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
      (x : ι → ZMod (L * M)) ↦
        pathHolonomy (Pi.single · 1) W (torusBlockCenter L M (torusBlockIndex L M x)) Γ)
      (linearAverageC L) := by
  intro M _ _ X c
  refine (((hasDerivAt_relativeLogAverageOf_one_expI contourFamily X c.site).sub
    (hasDerivAt_relativeLogAverageOf_one_expI contourFamily X
      (c.target (Pi.single · 1)))).fun_const_smul Complex.I).fun_neg.congr_deriv ?_
  rw [linearAverageC_eq_lineSum_add (lieIncl n _ X) c]
  exact (add_sub_cancel_left _ _).symm

/-- **Witness**: the matched pair of (0.4) on `SU(2)`, `d = 4`, `L = 2`. Exercises: (i) premise
satisfiability, the three clauses of a matched pair together at the printed objects. -/
example : IsBlockAverage (ι := Fin 4) (n := Fin 2) 2 1 (torusSpecialUnitaryBlockAverageMap 2) ∧
    IsBlockTransport (n := Fin 2) 2 1 (fun M q ↦ (contourFamily q).toList.map fun Γ
      (W : LatticeLink (Fin 4 → ZMod (2 * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (x : Fin 4 → ZMod (2 * M)) ↦
        pathHolonomy (Pi.single · 1) W (torusBlockCenter 2 M (torusBlockIndex 2 M x)) Γ) ∧
    IsBlockTransport.Normalises (n := Fin 2) 2 1 (fun M q ↦ (contourFamily q).toList.map fun Γ
      (W : LatticeLink (Fin 4 → ZMod (2 * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (x : Fin 4 → ZMod (2 * M)) ↦
        pathHolonomy (Pi.single · 1) W (torusBlockCenter 2 M (torusBlockIndex 2 M x)) Γ)
      (linearAverageC 2) :=
  ⟨isBlockAverage_torusSpecialUnitaryBlockAverageMap, isBlockTransport_contourFamily 1,
    IsBlockTransport.normalises_contourFamily_linearAverageC 1⟩

end SpecialUnitary

end LatticeGauge
