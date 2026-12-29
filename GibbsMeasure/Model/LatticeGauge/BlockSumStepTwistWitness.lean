/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwistBound
public import GibbsMeasure.Model.LatticeGauge.BlockSumStepTwistLink
public import GibbsMeasure.Model.LatticeGauge.BlockSumChart
public import GibbsMeasure.Model.LatticeGauge.RegularGlue
public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# CMP 99b (3.79) with a non-zero left side

Said first: the objects are the carrier's one-step block-sum averages
`Q^B(V) = stepBlockSumAverage contourFamily V` over the block average (0.4) of T. Bałaban, CMP 109
(1987), with the contour family (a READING of the print's `Q(V)` of CMP 99b (1985), extract
B.md:317–327, over CMP 98 (42)), on HERMITIAN fields. The left side of (3.79),
`F₂(B) B' = Q(exp (i B) V) B' - Q(V) B'` (B.md:321), is NOT identically zero: at the trivial
background `V = 1` a twist `B` whose field `exp (i B)` is a gauge transformation of `1` that is `1`
at the centre of the block of `c` and `g` elsewhere moves the average of a constant field `X` that
`g` does not fix.

* `exists_selfAdjoint_conj_ne_of_mul_ne`: a unitary that does not commute with a unitary moves a
  Hermitian element under conjugation;
* `norm_coe_mul_inv_sub_one_le`: `‖a b⁻¹ - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖` for unitaries;
* `coe_stepBlockSumAverage_gaugeTransform_one_ne`: the averages at `u · 1` and at `1` differ on the
  constant field `X` (gauge covariance of the average and its value at the trivial field, the
  straight-line average of CMP 95 (1.11));
* `exists_stepBlockSumAverage_twistField_one_sub_ne_zero`: the WITNESS, the hypotheses of (3.79)
  met at `V = 1` with a non-zero left side, on `(ℤ/26)²`, `L = 2`, `2 × 2` matrices.
-/

@[expose] public section

open Finset Complex Matrix
open scoped Real Matrix.Norms.L2Operator

namespace LatticeGauge

section Algebra

variable {A : Type*} [CStarAlgebra A]

/-- Said first: a fact of the unitaries of a C⋆-algebra; no printed counterpart.

**A unitary that does not commute with a unitary moves a Hermitian element**: if `g h ≠ h g`, there
is a self-adjoint `X` with `g X g⋆ ≠ X` (through `h = Re h + i Im h`). -/
theorem exists_selfAdjoint_conj_ne_of_mul_ne {g h : unitary A} (hgh : g * h ≠ h * g) :
    ∃ X : selfAdjoint A, (g : A) * (X : A) * star (g : A) ≠ X := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  have e := realPart_add_I_smul_imaginaryPart (h : A)
  have hh : (g : A) * (h : A) * star (g : A) = h := by
    calc (g : A) * (h : A) * star (g : A) =
        (g : A) * ((realPart (h : A) : A) + I • (imaginaryPart (h : A) : A)) * star (g : A) := by
          rw [e]
      _ = (g : A) * (realPart (h : A) : A) * star (g : A) +
          I • ((g : A) * (imaginaryPart (h : A) : A) * star (g : A)) := by
          rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      _ = (realPart (h : A) : A) + I • (imaginaryPart (h : A) : A) := by
          rw [hcon, hcon]
      _ = h := e
  apply hgh
  apply Subtype.ext
  change (g : A) * (h : A) = (h : A) * (g : A)
  have hgg : star (g : A) * (g : A) = 1 := Unitary.coe_star_mul_self g
  calc (g : A) * (h : A) = (g : A) * (h : A) * (star (g : A) * (g : A)) := by
        rw [hgg, mul_one]
    _ = (g : A) * (h : A) * star (g : A) * (g : A) := by simp only [mul_assoc]
    _ = (h : A) * (g : A) := by rw [hh]

/-- Said first: a fact of the unitaries of a C⋆-algebra; no printed counterpart.

**The distance of a quotient of unitaries to `1`**: `‖a b⁻¹ - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖`. -/
theorem norm_coe_mul_inv_sub_one_le (a b : unitary A) :
    ‖((a * b⁻¹ : unitary A) : A) - 1‖ ≤ ‖(a : A) - 1‖ + ‖(b : A) - 1‖ := by
  have hb : (b : A) * ((b⁻¹ : unitary A) : A) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one]
  have e : ((a * b⁻¹ : unitary A) : A) - 1 = ((a : A) - b) * ((b⁻¹ : unitary A) : A) := by
    rw [sub_mul, hb, Submonoid.coe_mul]
  rw [e, CStarRing.norm_mul_coe_unitary]
  calc ‖(a : A) - b‖ ≤ ‖(a : A) - 1‖ + ‖1 - (b : A)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖(a : A) - 1‖ + ‖(b : A) - 1‖ := by rw [norm_sub_rev 1]

end Algebra

section Witness

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- Said first: about the carrier's one-step block-sum average (a READING of the print's `Q(V)`
over the block average (0.4) of CMP 109), on HERMITIAN fields; no printed counterpart as stated
(the gauge covariance (3.32) of CMP 99b, extract A.md:261, at a pure gauge, with the value of the
average at the trivial field, the straight-line average of CMP 95 (1.11)).

**The average at a pure gauge of the trivial field moves a constant field**: for `L ≥ 2` with
`1 ≠ 0` in `ℤ/LM`, a gauge transformation `u` equal to `1` at the centre of the block of `c` and
to `g` at every other site, and a self-adjoint `X` with `g⁻¹ X g ≠ X`,
`Q^B(u · 1) X (c) ≠ Q^B(1) X (c)` for the constant field `X`. The difference is
`Q^B(1) ((Ad u⁻¹ - 1) X) (c)`, and a real functional `φ` with `φ (g⁻¹ X g - X) = ‖g⁻¹ X g - X‖`
takes on it the straight-line average of a function `≥ 0` that is positive on the second link of
the line from the centre. -/
theorem coe_stepBlockSumAverage_gaugeTransform_one_ne {L M : ℕ} [NeZero L] [NeZero M]
    (hL : 2 ≤ L) (h1 : (1 : ZMod (L * M)) ≠ 0) (c : LatticeLink (ι → ZMod M) ι)
    (u : (ι → ZMod (L * M)) → unitary A) (g : unitary A)
    (hu : u (torusBlockCenter L M c.site) = 1)
    (hg : ∀ x, x ≠ torusBlockCenter L M c.site → u x = g) (X : selfAdjoint A)
    (hX : ((g⁻¹ : unitary A) : A) * (X : A) * star ((g⁻¹ : unitary A) : A) ≠ X) :
    (stepBlockSumAverage contourFamily
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1)
        (fun _ ↦ X) c : A) ≠
      stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
        (fun _ ↦ X) c := by
  intro heq
  have hW : ((g⁻¹ : unitary A) : A) * (X : A) * star ((g⁻¹ : unitary A) : A) - X ≠ 0 :=
    sub_ne_zero.2 hX
  obtain ⟨φ, -, hφW⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hW)
  -- the one-step coordinates at the two flat backgrounds are differentiable
  have hd' : DifferentiableAt ℝ (stepCoord L M
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1)) 0 :=
    differentiableAt_stepCoord _ le_rfl (stepCompareRadius_pos L) fun p ↦ by
      rw [plaquetteHolonomy_gaugeTransform_one]
      simp
  have hd1 : DifferentiableAt ℝ
      (stepCoord L M (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)) 0 :=
    differentiableAt_stepCoord _ le_rfl (stepCompareRadius_pos L) fun p ↦ by
      have h := plaquetteHolonomy_gaugeTransform_one (e := (Pi.single · 1))
        (1 : (ι → ZMod (L * M)) → unitary A) p
      rw [gaugeTransform_one] at h
      rw [h]
      simp
  -- gauge covariance at `u(centre) = 1`
  have hcov := coe_stepBlockSumAverage_gaugeTransform contourFamily u (V := 1) rfl hd1 hd'
    (fun _ ↦ X) c
  rw [hu, unitaryConj_apply] at hcov
  simp only [OneMemClass.coe_one, one_mul, star_one, mul_one] at hcov
  -- the value of the difference in `φ`
  have e2 : (stepBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
      (frameConjInv u (fun _ ↦ X) - fun _ ↦ X) c : A) =
      (stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
        (frameConjInv u (fun _ ↦ X)) c : A) -
        stepBlockSumAverage contourFamily (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
          (fun _ ↦ X) c := by
    rw [map_sub, Pi.sub_apply, AddSubgroupClass.coe_sub]
  have e3 := map_stepBlockSumAverage_one (φ : A →ₗ[ℝ] ℝ)
    (V := (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)) rfl
    (frameConjInv u (fun _ ↦ X) - fun _ ↦ X) c
  rw [e2, map_sub, ← hcov, heq, sub_self] at e3
  set Z : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A :=
    frameConjInv u (fun _ ↦ X) - fun _ ↦ X with hZdef
  -- the field `(Ad u⁻¹ - 1) X` in `φ`
  have hZ : ∀ l : LatticeLink (ι → ZMod (L * M)) ι,
      (φ : A →ₗ[ℝ] ℝ) (Z l : A) =
        if l.site = torusBlockCenter L M c.site then 0
        else ‖((g⁻¹ : unitary A) : A) * (X : A) * star ((g⁻¹ : unitary A) : A) - X‖ := by
    intro l
    rw [hZdef, ContinuousLinearMap.coe_coe, Pi.sub_apply, AddSubgroupClass.coe_sub,
      coe_frameConjInv_apply]
    by_cases h : l.site = torusBlockCenter L M c.site
    · rw [h, hu]
      simp
    · rw [hg _ h]
      simp only [h, ↓reduceIte]
      exact hφW
  have hnn : ∀ l, 0 ≤ (φ : A →ₗ[ℝ] ℝ) (Z l : A) :=
    fun l ↦ by
      rw [hZ l]
      split_ifs <;> positivity
  have hpos : ∀ l : LatticeLink (ι → ZMod (L * M)) ι, l.site ≠ torusBlockCenter L M c.site →
      0 < (φ : A →ₗ[ℝ] ℝ) (Z l : A) := fun l hl ↦ by
    rw [hZ l, ite_eq_right hl]
    exact norm_pos_iff.2 hW
  -- the straight-line average is positive
  have hLA : 0 < Abelian.torusLineAverage L M
      (fun l ↦ (φ : A →ₗ[ℝ] ℝ) (Z l : A)) c := by
    rw [Abelian.torusLineAverage_apply]
    have h0 : (0 : ι → ℤ) ∈ blockOffsets L :=
      mem_blockOffsets.2 fun μ ↦ by
        simp only [Pi.zero_apply]
        omega
    refine Finset.sum_pos' (fun n _ ↦ mul_nonneg (by positivity) ?_)
      ⟨0, h0, mul_pos (by positivity) ?_⟩
    · rw [Abelian.pathSum_replicate]
      exact Finset.sum_nonneg fun j _ ↦ hnn _
    · rw [Abelian.pathSum_replicate]
      refine Finset.sum_pos' (fun j _ ↦ hnn _) ⟨1, Finset.mem_range.2 (by omega), hpos _ ?_⟩
      change torusBlockCenter L M c.site + ∑ ν, (0 : ι → ℤ) ν • Pi.single ν (1 : ZMod (L * M)) +
        (1 : ℕ) • Pi.single c.dir (1 : ZMod (L * M)) ≠ torusBlockCenter L M c.site
      simp only [Pi.zero_apply, zero_zsmul, Finset.sum_const_zero, add_zero, one_nsmul]
      intro h
      apply h1
      have h' := congrFun h c.dir
      simpa using h'
  exact (ne_of_lt hLA) e3

end Witness

/-- Said first: a WITNESS for `exists_norm_stepBlockSumAverage_twistField_sub_le` (CMP 99b (3.79),
extract B.md:319–327), applied there at the colour algebra of the complex `2 × 2` matrices (the
`L²` operator norm), on `(ℤ/26)²` with `L = 2`, at the trivial background `V = 1`. It does NOT
show: a background with curvature (here `exp (i B)` is a gauge transformation of the trivial field,
so every plaquette and every loop of `exp (i B)` is `1`); a depth above one; a layered background;
that the bound of (3.79) is attained or its constant sharp.

**(3.79) with a non-zero left side**: the statement records only that some `r > 0`, `C ≥ 0` exist
(in the proof they are those of `exists_norm_stepBlockSumAverage_twistField_sub_le`); what it shows
is `Q^B(exp (i B)) X (c) ≠ Q^B(1) X (c)` for some `B ≠ 0`.
There are a coarse link `c`, a Hermitian field `B` with `‖B‖ ≤ r` on every link, and a
constant Hermitian field `X` such that the hypotheses of
(3.79) hold at `V = 1`, `β = r`, its conclusion
`‖Q^B(exp (i B)) X (c) - Q^B(1) X (c)‖ ≤ C r ∑_{R(c)} ‖X‖` holds, and its left side is NOT zero.
The field `exp (i B)` is `u · 1` for the gauge transformation `u` equal to `1` at the centre of the
block of `c` and to a unitary `g` near `1` elsewhere, and `g⁻¹ X g ≠ X`. -/
theorem exists_stepBlockSumAverage_twistField_one_sub_ne_zero :
    ∃ (r C : ℝ) (c : LatticeLink (Fin 2 → ZMod 13) (Fin 2))
      (B : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))
      (X : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)),
      0 < r ∧ 0 ≤ C ∧ B ≠ 0 ∧ (∀ l, ‖B l‖ ≤ r) ∧
      0 < ‖(stepBlockSumAverage contourFamily
            (twistField (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) B) (fun _ ↦ X) c :
                Matrix (Fin 2) (Fin 2) ℂ) -
          stepBlockSumAverage contourFamily
            (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
            (fun _ ↦ X) c‖ ∧
      ‖(stepBlockSumAverage contourFamily
            (twistField (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
              unitary (Matrix (Fin 2) (Fin 2) ℂ)) B) (fun _ ↦ X) c :
                Matrix (Fin 2) (Fin 2) ℂ) -
          stepBlockSumAverage contourFamily
            (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ))
            (fun _ ↦ X) c‖ ≤
        C * r * ∑ _l ∈ univ.filter (fun l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) ↦
          torusBlockIndex 2 13 l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          torusBlockIndex 2 13 (l.site + Pi.single l.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)), ‖X‖ := by
  obtain ⟨r, C, hr, hC, H⟩ := exists_norm_stepBlockSumAverage_twistField_sub_le
    (ι := Fin 2) (A := Matrix (Fin 2) (Fin 2) ℂ) 2
  obtain ⟨ra, Ca, hra, hCa, harg⟩ := exists_norm_argSelfAdjoint_sub_le (Matrix (Fin 2) (Fin 2) ℂ)
  have hCa1 : (0 : ℝ) < 2 * (Ca + 1) := by linarith
  obtain ⟨δ, hδ0, hδra, hδ1, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ ≤ ra ∧ δ ≤ 1 / 2 ∧
      δ * (2 * (Ca + 1)) ≤ r :=
    ⟨min (ra / 2) (min (1 / 2) (r / (2 * (Ca + 1)))),
      lt_min (half_pos hra) (lt_min (by norm_num) (div_pos hr hCa1)),
      by linarith [min_le_left (ra / 2) (min (1 / 2) (r / (2 * (Ca + 1))))],
      (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ hCa1).1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- two unitaries near `1` that do not commute, and a Hermitian `X` that `g⁻¹` moves
  obtain ⟨g, h, hg, -, hgh⟩ := exists_unitary_fin_two_mul_ne hδ0
  have hgh' : g⁻¹ * h ≠ h * g⁻¹ := fun hc ↦
    hgh (by simpa [mul_assoc] using (congrArg (fun x ↦ g * x * g) hc).symm)
  obtain ⟨X, hX⟩ := exists_selfAdjoint_conj_ne_of_mul_ne hgh'
  obtain ⟨c⟩ : Nonempty (LatticeLink (Fin 2 → ZMod 13) (Fin 2)) := ⟨⟨0, 0⟩⟩
  -- the gauge transformation: `1` at the centre of the block of `c`, `g` elsewhere
  obtain ⟨u, hu1, hug, hun⟩ : ∃ u : (Fin 2 → ZMod (2 * 13)) → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      u (torusBlockCenter 2 13 c.site) = 1 ∧ (∀ x, x ≠ torusBlockCenter 2 13 c.site → u x = g) ∧
      ∀ x, ‖((u x : unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ δ :=
    ⟨fun x ↦ if x = torusBlockCenter 2 13 c.site then 1 else g, by simp,
      fun x hx ↦ by simp [hx], fun x ↦ by
        dsimp only
        split_ifs <;> simp [hg, hδ0.le]⟩
  have hV : ∀ l : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l :
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * δ :=
    fun l ↦ by
      have e : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l =
          u l.site * (u (l.target (Pi.single · 1)))⁻¹ := by
        change u l.site * (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) l * (u (l.target (Pi.single · 1)))⁻¹ = _
        rw [Pi.one_apply, mul_one]
      rw [e]
      linarith [norm_coe_mul_inv_sub_one_le (u l.site) (u (l.target (Pi.single · 1))),
        hun l.site, hun (l.target (Pi.single · 1))]
  -- the twist `B = arg (u · 1)`
  have hB : ∀ l, ‖Unitary.argSelfAdjoint
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)‖ ≤ r :=
    fun l ↦ by
      have h := harg (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)
        1 ((hV l).trans hδra) (by simp [hra.le])
      simp only [Unitary.argSelfAdjoint_one, ZeroMemClass.coe_zero, sub_zero,
        OneMemClass.coe_one] at h
      calc ‖Unitary.argSelfAdjoint
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)‖
          ≤ Ca * ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l :
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := h
        _ ≤ Ca * (2 * δ) := mul_le_mul_of_nonneg_left (hV l) hCa
        _ ≤ r := by nlinarith
  have hTV : twistField (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) →
      unitary (Matrix (Fin 2) (Fin 2) ℂ)) (fun l ↦ Unitary.argSelfAdjoint
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 := by
    funext l
    simp only [twistField, Pi.one_apply, mul_one]
    exact expUnitary_argSelfAdjoint (by linarith [hV l])
  -- the left side is not zero
  have hcore := coe_stepBlockSumAverage_gaugeTransform_one_ne (by norm_num) (by decide) c u g
    hu1 hug X hX
  refine ⟨r, C, c, fun l ↦ Unitary.argSelfAdjoint
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l), X, hr, hC,
    fun hB0 ↦ ?_, hB, ?_, ?_⟩
  · have h1V : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        (1 : LatticeLink (Fin 2 → ZMod (2 * 13)) (Fin 2) → unitary (Matrix (Fin 2) (Fin 2) ℂ)) =
        1 := by
      rw [← hTV, hB0, twistField_zero]
    exact hcore (by rw [h1V])
  · rw [hTV]
    exact norm_pos_iff.2 (sub_ne_zero.2 hcore)
  · refine H 13 1 c _ hr.le le_rfl (fun t _ ↦ ?_) (fun l _ _ ↦ hB l) (fun _ ↦ X)
    rw [pathHolonomy_one]
    simp [hr.le]

end LatticeGauge
