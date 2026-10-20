/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Crossing
public import GibbsMeasure.Model.AbelianGauge.Reflection
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Prod
public import GibbsMeasure.Mathlib.MeasureTheory.ReflectionPositivity.Gram

/-!
# Reflection positivity of the photon measure across a mirror

For a finite cubical cochain complex with a `SplitReflection`, the Gaussian photon weight
is reflection positive for bounded measurable observables of the closed upper half,
including arbitrary integer charges on the cut cells (`integral_rpIntegrand_nonneg`).

The quotient measure is represented on a symmetric fundamental box and split into boundary,
upper, reflected upper and cut coordinates. Integrating the cut coordinates gives the positive
semidefinite charged crossing kernel. A uniform integer Gaussian sum bounds the half weights,
so the diagonal integrability needed by the Gram-kernel argument is proved at each boundary.

This is the photon part of [Q] Theorem 2.5 / [M] Theorem 4.10. Geometric instances of
`SplitReflection` and the chamber-fermion contribution are separate results.
-/

@[expose] public section

open MeasureTheory CubicalCochain Set Real Matrix
open scoped ENNReal ComplexConjugate ComplexOrder

/-- `exp (i ∑ xᵢ) = ∏ exp (i xᵢ)` on the circle. -/
theorem Circle.exp_sum {κ : Type*} (s : Finset κ) (f : κ → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, Circle.exp_add, ih]

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {e : ι → X} {r : ℝ}
  {k : ℕ}

/-! ### Symmetric boxes and unconstrained representatives -/

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] in
/-- Each real cochain has a unique integer shift into `(t, t + r]` on every cell. -/
theorem existsUnique_add_mul_mem_Ioc (hr : 0 < r) (t : ℝ) (A : CubicalCell X ι k → ℝ) :
    ∃! n : CubicalCell X ι k → ℤ, ∀ b, A b + r * n b ∈ Ioc t (t + r) := by
  have h b := existsUnique_add_zsmul_mem_Ioc hr (A b) t
  simp only [zsmul_eq_mul] at h
  choose n hn hu using h
  refine ⟨n, fun b ↦ by simpa [mul_comm] using hn b, fun m hm ↦ funext fun b ↦ hu b (m b) ?_⟩
  simpa [mul_comm] using hm b

variable [Fintype X]

/-- **Every box `(t, t + r]^{k-cells} × univ` is a fundamental domain** of the integer shifts,
for Lebesgue measure times counting measure. -/
theorem isAddFundamentalDomain_Ioc (hr : 0 < r) (t : ℝ) :
    IsAddFundamentalDomain (integerShift e r k).range.op
      ((univ.pi fun _ ↦ Ioc t (t + r)) ×ˢ univ)
      ((volume : Measure (CubicalCell X ι k → ℝ)).prod
        (Measure.count : Measure (cocycles ℤ e (k + 1)))) := by
  refine .mk' ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc).prod
    MeasurableSet.univ).nullMeasurableSet fun p ↦ ?_
  obtain ⟨n, hn, hu⟩ := existsUnique_add_mul_mem_Ioc hr t p.1
  have hvadd : ∀ g : (integerShift e r k).range.op, g +ᵥ p = p + AddOpposite.unop (g : _) :=
    fun _ ↦ rfl
  refine ⟨⟨AddOpposite.op (integerShift e r k n), op_integerShift_mem n⟩, ?_, fun g hg ↦ ?_⟩
  · change p + integerShift e r k n ∈ (univ.pi fun _ ↦ Ioc t (t + r)) ×ˢ univ
    exact ⟨fun b _ ↦ hn b, mem_univ _⟩
  · obtain ⟨m, hm⟩ := AddMonoidHom.mem_range.1 (AddSubgroup.mem_op.1 g.2)
    have hg' : p + integerShift e r k m ∈ (univ.pi fun _ ↦ Ioc t (t + r)) ×ˢ univ := by
      rw [hm, ← hvadd]
      exact hg
    have hmn : m = n := hu m fun b ↦ (mem_prod.1 hg').1 b (mem_univ b)
    refine Subtype.ext ?_
    change (g : _) = AddOpposite.op (integerShift e r k n)
    rw [← hmn, hm, AddOpposite.op_unop]

variable (e r k) in
/-- The configuration of an **unconstrained representative** `(A, z)`, `z` any integer cochain:
`(A, z)` if `z` is closed, `0` otherwise (a null set for the measure below). -/
noncomputable def mkU (p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ)) :
    Configuration e r k :=
  if h : coboundary e (k + 1) p.2 = 0 then
    ((p.1, (⟨p.2, mem_cocycles_iff.2 h⟩ : cocycles ℤ e (k + 1))) : Configuration e r k)
  else 0

theorem mkU_of_closed {p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ)}
    (h : coboundary e (k + 1) p.2 = 0) :
    mkU e r k p =
      ((p.1, (⟨p.2, mem_cocycles_iff.2 h⟩ : cocycles ℤ e (k + 1))) : Configuration e r k) := by
  simp [mkU, h]

@[simp]
theorem mkU_coe (A : CubicalCell X ι k → ℝ) (z : cocycles ℤ e (k + 1)) :
    mkU e r k (A, (z : CubicalCell X ι (k + 1) → ℤ)) = ((A, z) : Configuration e r k) := by
  rw [mkU_of_closed (p := (A, (z : CubicalCell X ι (k + 1) → ℤ))) (mem_cocycles_iff.1 z.2)]

theorem measurable_mkU : Measurable (mkU e r k (X := X) (ι := ι)) := by
  refine measurable_from_prod_countable_left fun z ↦ ?_
  by_cases h : coboundary e (k + 1) z = 0
  · simp only [mkU, h]
    exact measurable_mk.comp (by fun_prop)
  · simp only [mkU, h]
    exact measurable_const

variable (X ι r k) in
/-- The measure on the unconstrained representatives over the box `(t, t + r]^{k-cells}`:
Lebesgue measure on the box times counting measure on all integer `(k + 1)`-cochains. -/
noncomputable def boxMeasure (t : ℝ) :
    Measure ((CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ)) :=
  (volume.restrict (univ.pi fun _ ↦ Ioc t (t + r))).prod Measure.count

/-- **The configuration measure from the unconstrained representatives**: over any box
`(t, t + r]^{k-cells}`, `∫ g = ∫_{A ∈ box} ∑_{z : (k+1)-cochains, d z = 0} g (A, z)`. -/
theorem volume_eq_map_boxMeasure (hr : 0 < r) (t : ℝ) :
    (volume : Measure (Configuration e r k)) =
      ((boxMeasure X ι r k t).restrict {p | coboundary e (k + 1) p.2 = 0}).map (mkU e r k) := by
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  have hC : MeasurableSet {p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) |
      coboundary e (k + 1) p.2 = 0} :=
    measurable_snd (MeasurableSet.of_discrete (s := {z : CubicalCell X ι (k + 1) → ℤ |
      coboundary e (k + 1) z = 0}))
  rw [lintegral_map hg measurable_mkU, ← lintegral_indicator hC,
    lintegral_eq_setLIntegral hr (isAddFundamentalDomain_Ioc hr t) hg,
    ← Measure.restrict_prod_eq_prod_univ, boxMeasure,
    lintegral_prod (fun p : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      g (p : Configuration e r k)) (hg.comp measurable_mk).aemeasurable,
    lintegral_prod (fun a ↦ {p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) |
      coboundary e (k + 1) p.2 = 0}.indicator (fun a ↦ g (mkU e r k a)) a)
      ((hg.comp measurable_mkU).indicator hC).aemeasurable]
  refine lintegral_congr fun A ↦ ?_
  rw [lintegral_count, lintegral_count]
  calc ∑' z : cocycles ℤ e (k + 1), g ((A, z) : Configuration e r k)
      = ∑' z : cocycles ℤ e (k + 1), g (mkU e r k (A, (z : CubicalCell X ι (k + 1) → ℤ))) :=
        tsum_congr fun z ↦ congrArg g (mkU_coe A z).symm
    _ = ∑' z, (cocycles ℤ e (k + 1) : Set (CubicalCell X ι (k + 1) → ℤ)).indicator
          (fun z ↦ g (mkU e r k (A, z))) z :=
        tsum_subtype (cocycles ℤ e (k + 1) : Set (CubicalCell X ι (k + 1) → ℤ))
          fun z ↦ g (mkU e r k (A, z))
    _ = _ := tsum_congr fun z ↦ by
        by_cases hz : coboundary e (k + 1) z = 0
        · rw [indicator_of_mem (mem_cocycles_iff.2 hz),
            indicator_of_mem (show (A, z) ∈ {p : (CubicalCell X ι k → ℝ) ×
              (CubicalCell X ι (k + 1) → ℤ) | coboundary e (k + 1) p.2 = 0} from hz)]
        · rw [indicator_of_notMem (fun h ↦ hz (mem_cocycles_iff.1 h)),
            indicator_of_notMem (show (A, z) ∉ {p : (CubicalCell X ι k → ℝ) ×
              (CubicalCell X ι (k + 1) → ℤ) | coboundary e (k + 1) p.2 = 0} from hz)]

/-! ### The symmetric interval -/

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] [Fintype X] in
/-- Lebesgue measure on `(-b, b]` is invariant under `t ↦ -t` (the endpoints are null). -/
theorem measurePreserving_neg_restrict_Ioc (b : ℝ) :
    MeasurePreserving (Neg.neg : ℝ → ℝ) (volume.restrict (Ioc (-b) b))
      (volume.restrict (Ioc (-b) b)) := by
  refine ⟨measurable_neg, ?_⟩
  have h1 : (Neg.neg : ℝ → ℝ) ⁻¹' (Neg.neg ⁻¹' Ioc (-b) b) = Ioc (-b) b := by
    ext x
    simp
  have h2 : (Neg.neg : ℝ → ℝ) ⁻¹' Ioc (-b) b = Ico (-b) b := by
    ext x
    simp only [mem_preimage, mem_Ioc, mem_Ico, neg_lt_neg_iff, neg_le]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h', h⟩
  conv_lhs => rw [← h1]
  rw [← Measure.restrict_map measurable_neg (measurableSet_Ioc.preimage measurable_neg),
    Measure.map_neg_eq_self, h2]
  exact Measure.restrict_congr_set Ico_ae_eq_Ioc

omit [Fintype ι] [Fintype X] in
/-- Multiplication by an orientation sign preserves Lebesgue measure on `(-b, b]`. -/
theorem measurePreserving_mul_orientation_restrict_Ioc {θ : LatticeReflection e} (b : ℝ)
    (I : Finset ι) :
    MeasurePreserving (fun t : ℝ ↦ orientation (R := ℝ) θ.dirs θ.sign I * t)
      (volume.restrict (Ioc (-b) b)) (volume.restrict (Ioc (-b) b)) := by
  rcases θ.orientation_eq_one_or I with h | h
  · rw [← θ.intCast_orientation, h, Int.cast_one]
    exact (MeasurePreserving.id _).congr (by fun_prop) (ae_of_all _ fun t ↦ (one_mul t).symm)
  · rw [← θ.intCast_orientation, h, Int.cast_neg, Int.cast_one]
    exact (measurePreserving_neg_restrict_Ioc b).congr (by fun_prop)
      (ae_of_all _ fun t ↦ (neg_one_mul t).symm)

/-! ### Splitting the representatives along the mirror -/

section Split

variable [DecidableEq X] (M : SplitReflection e)

/-- The signs of the split coordinates: the orientation sign on the lower cells, `1` elsewhere. -/
noncomputable def splitSign (n : ℕ) : M.Bd n ⊕ ((M.Up n ⊕ M.Up n) ⊕ M.Ct n) → ℝ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (Sum.elim (fun _ ↦ 1) fun u ↦
    orientation (R := ℝ) M.dirs M.sign ((u : CubicalCell X ι n).dirs : Finset ι)) fun _ ↦ 1)

/-- **Splitting the real cochains along the mirror preserves the product of Lebesgue measures on
the box `(-b, b]`**: the coordinates are permuted (`cellSplit`) and those of the lower cells are
read through the reflection, up to signs. -/
theorem measurePreserving_splitLinearEquiv_real (n : ℕ) (b : ℝ) :
    MeasurePreserving (M.splitLinearEquiv n ℝ)
      (Measure.pi fun _ : CubicalCell X ι n ↦ volume.restrict (Ioc (-b) b))
      ((Measure.pi fun _ : M.Bd n ↦ volume.restrict (Ioc (-b) b)).prod
        (((Measure.pi fun _ : M.Up n ↦ volume.restrict (Ioc (-b) b)).prod
          (Measure.pi fun _ : M.Up n ↦ volume.restrict (Ioc (-b) b))).prod
            (Measure.pi fun _ : M.Ct n ↦ volume.restrict (Ioc (-b) b)))) := by
  set ν := volume.restrict (Ioc (-b) b)
  have E1 := (measurePreserving_piCongrLeft (fun _ : CubicalCell X ι n ↦ ν) (M.cellSplit n)).symm
  have E2 : MeasurePreserving
      (fun (g : M.Bd n ⊕ ((M.Up n ⊕ M.Up n) ⊕ M.Ct n) → ℝ) i ↦ splitSign M n i * g i)
      (Measure.pi fun _ ↦ ν) (Measure.pi fun _ ↦ ν) := by
    refine measurePreserving_pi (fun _ ↦ ν) (fun _ ↦ ν) fun i ↦ ?_
    rcases i with _ | (_ | u) | _
    · exact (MeasurePreserving.id ν).congr (by fun_prop) (ae_of_all _ fun t ↦ (one_mul t).symm)
    · exact (MeasurePreserving.id ν).congr (by fun_prop) (ae_of_all _ fun t ↦ (one_mul t).symm)
    · exact measurePreserving_mul_orientation_restrict_Ioc (θ := M.toLatticeReflection) b _
    · exact (MeasurePreserving.id ν).congr (by fun_prop) (ae_of_all _ fun t ↦ (one_mul t).symm)
  have E3 := measurePreserving_sumPiEquivProdPi
    (fun _ : M.Bd n ⊕ ((M.Up n ⊕ M.Up n) ⊕ M.Ct n) ↦ ν)
  have E4 := (MeasurePreserving.id (Measure.pi fun _ : M.Bd n ↦ ν)).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : (M.Up n ⊕ M.Up n) ⊕ M.Ct n ↦ ν))
  have E5 := (MeasurePreserving.id (Measure.pi fun _ : M.Bd n ↦ ν)).prod
    ((measurePreserving_sumPiEquivProdPi (fun _ : M.Up n ⊕ M.Up n ↦ ν)).prod
      (MeasurePreserving.id (Measure.pi fun _ : M.Ct n ↦ ν)))
  refine (E5.comp (E4.comp (E3.comp (E2.comp E1)))).congr
    (M.splitLinearEquiv n ℝ).toLinearMap.continuous_of_finiteDimensional.measurable
    (ae_of_all _ fun A ↦ ?_)
  ext i
  · change splitSign M n (.inl i) * A i = A i
    simp [splitSign]
  · change splitSign M n (.inr (.inl (.inl i))) * A i = A i
    simp [splitSign]
  · change splitSign M n (.inr (.inl (.inr i))) * A (M.cellMap i) =
      pullback M.toFun M.dirs M.sign e n A i
    simp [splitSign, M.pullback_eq]
  · change splitSign M n (.inr (.inr i)) * A i = A i
    simp [splitSign]

/-- The split of the real cochains as a measurable equivalence (a linear isomorphism of
finite-dimensional spaces). -/
noncomputable def splitReal (n : ℕ) :
    (CubicalCell X ι n → ℝ) ≃ᵐ (M.Bd n → ℝ) × (((M.Up n → ℝ) × (M.Up n → ℝ)) × (M.Ct n → ℝ)) :=
  (M.splitLinearEquiv n ℝ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

/-- The split of the integer cochains as a measurable equivalence (the spaces are countable and
discrete). -/
noncomputable def splitInt (n : ℕ) :
    (CubicalCell X ι n → ℤ) ≃ᵐ (M.Bd n → ℤ) × (((M.Up n → ℤ) × (M.Up n → ℤ)) × (M.Ct n → ℤ))
    where
  toEquiv := (M.splitLinearEquiv n ℤ).toEquiv
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

theorem measurePreserving_splitInt (n : ℕ) :
    MeasurePreserving (splitInt M n) Measure.count
      (Measure.count.prod ((Measure.count.prod Measure.count).prod Measure.count)) := by
  rw [Measure.count_prod_count, Measure.count_prod_count, Measure.count_prod_count]
  exact (splitInt M n).measurePreserving_count

variable (r) in
/-- Lebesgue measure on `(-r/2, r/2]` in each real coordinate of `S → ℝ`. -/
noncomputable abbrev boxPi (S : Type*) [Fintype S] : Measure (S → ℝ) :=
  Measure.pi fun _ : S ↦ volume.restrict (Ioc (-(r / 2)) (r / 2))

instance (S : Type*) [Fintype S] : SigmaFinite (boxPi r S) := by
  unfold boxPi
  infer_instance

variable (r) in
/-- The measure of one block of split variables: Lebesgue measure on `(-r/2, r/2]` for each real
coordinate, counting measure on the integer coordinates. -/
noncomputable abbrev blockMeasure (S T : Type*) [Fintype S] : Measure ((S → ℝ) × (T → ℤ)) :=
  (boxPi r S).prod Measure.count

instance (S T : Type*) [Fintype S] [Finite T] : SigmaFinite (blockMeasure r S T) := by
  unfold blockMeasure
  infer_instance

/-- **The split of the unconstrained representatives** along the mirror:
`(A, z) ↦ (((A, z) on the boundary, ((A, z) on the upper cells, (θ* A, θ* z) on the upper cells)),
(A, z) on the cut cells)`. -/
noncomputable def splitRep (n : ℕ) :
    ((CubicalCell X ι n → ℝ) × (CubicalCell X ι (n + 1) → ℤ)) ≃ᵐ
      (((M.Bd n → ℝ) × (M.Bd (n + 1) → ℤ)) × (((M.Up n → ℝ) × (M.Up (n + 1) → ℤ)) ×
        ((M.Up n → ℝ) × (M.Up (n + 1) → ℤ)))) × ((M.Ct n → ℝ) × (M.Ct (n + 1) → ℤ)) :=
  ((splitReal M n).prodCongr (splitInt M (n + 1))).trans
    (MeasurableEquiv.prodProdProdComm.trans
      (((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.prodProdProdComm.trans
        (MeasurableEquiv.prodProdProdComm.prodCongr (MeasurableEquiv.refl _)))).trans
          MeasurableEquiv.prodAssoc.symm))

/-- **The inverse of the split assembles the four parts** of the real and of the integer
cochain. -/
theorem splitRep_symm_apply
    (q : (((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) × (((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)))) × ((M.Ct k → ℝ) × (M.Ct (k + 1) → ℤ))) :
    (splitRep M k).symm q =
      (M.assemble q.1.1.1 q.1.2.1.1 q.1.2.2.1 q.2.1,
        M.assemble q.1.1.2 q.1.2.1.2 q.1.2.2.2 q.2.2) :=
  rfl

/-- **The split of the representatives preserves the measure**: the box measure over
`(-r/2, r/2]` is carried to the product of the block measures of the boundary, upper (twice) and cut
cells. -/
theorem measurePreserving_splitRep :
    MeasurePreserving (splitRep M k) (boxMeasure X ι r k (-(r / 2)))
      (((blockMeasure r (M.Bd k) (M.Bd (k + 1))).prod
        ((blockMeasure r (M.Up k) (M.Up (k + 1))).prod
          (blockMeasure r (M.Up k) (M.Up (k + 1))))).prod
        (blockMeasure r (M.Ct k) (M.Ct (k + 1)))) := by
  have hb : -(r / 2) + r = r / 2 := by ring
  have hA : MeasurePreserving (splitReal M k)
      (volume.restrict (univ.pi fun _ : CubicalCell X ι k ↦ Ioc (-(r / 2)) (-(r / 2) + r)))
      ((boxPi r (M.Bd k)).prod (((boxPi r (M.Up k)).prod (boxPi r (M.Up k))).prod
        (boxPi r (M.Ct k)))) := by
    rw [hb, volume_pi, Measure.restrict_pi_pi]
    exact measurePreserving_splitLinearEquiv_real M k (r / 2)
  have h1 := hA.prod (measurePreserving_splitInt M (k + 1))
  have h2 := measurePreserving_prodProdProdComm (boxPi r (M.Bd k))
    (((boxPi r (M.Up k)).prod (boxPi r (M.Up k))).prod (boxPi r (M.Ct k)))
    (Measure.count : Measure (M.Bd (k + 1) → ℤ))
    (((Measure.count : Measure (M.Up (k + 1) → ℤ)).prod
      (Measure.count : Measure (M.Up (k + 1) → ℤ))).prod
        (Measure.count : Measure (M.Ct (k + 1) → ℤ)))
  have h3 := (MeasurePreserving.id (blockMeasure r (M.Bd k) (M.Bd (k + 1)))).prod
    (measurePreserving_prodProdProdComm ((boxPi r (M.Up k)).prod (boxPi r (M.Up k)))
      (boxPi r (M.Ct k)) ((Measure.count : Measure (M.Up (k + 1) → ℤ)).prod
        (Measure.count : Measure (M.Up (k + 1) → ℤ)))
      (Measure.count : Measure (M.Ct (k + 1) → ℤ)))
  have h4 := (MeasurePreserving.id (blockMeasure r (M.Bd k) (M.Bd (k + 1)))).prod
    ((measurePreserving_prodProdProdComm (boxPi r (M.Up k)) (boxPi r (M.Up k))
      (Measure.count : Measure (M.Up (k + 1) → ℤ))
      (Measure.count : Measure (M.Up (k + 1) → ℤ))).prod
        (MeasurePreserving.id (blockMeasure r (M.Ct k) (M.Ct (k + 1)))))
  have h5 := (measurePreserving_prodAssoc (blockMeasure r (M.Bd k) (M.Bd (k + 1)))
    ((blockMeasure r (M.Up k) (M.Up (k + 1))).prod (blockMeasure r (M.Up k) (M.Up (k + 1))))
    (blockMeasure r (M.Ct k) (M.Ct (k + 1)))).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

/-! ### The field strength and the closedness in split coordinates -/

/-- **The field strength of the closed upper half**: that of the representative with boundary
part `p` and upper part `x` and no other parts. On the upper and boundary plaquettes it is the
field strength of every representative with these parts (`field_assemble_upper`). -/
noncomputable def fieldUp (r : ℝ) (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ))
    (x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) : CubicalCell X ι (k + 1) → ℝ :=
  coboundary e k (M.assemble p.1 x.1 0 0) + fun σ ↦ r * ((M.assemble p.2 x.2 0 0 σ : ℤ) : ℝ)

theorem field_assemble_upper (pA : M.Bd k → ℝ) (xA yA : M.Up k → ℝ) (ξA : M.Ct k → ℝ)
    (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ) (ξz : M.Ct (k + 1) → ℤ)
    {σ : CubicalCell X ι (k + 1)} (hσ : σ ∈ M.upper (k + 1) ∪ M.boundary (k + 1)) :
    (coboundary e k (M.assemble pA xA yA ξA) +
      fun σ ↦ r * ((M.assemble pz xz yz ξz σ : ℤ) : ℝ)) σ = fieldUp M r (pA, pz) (xA, xz) σ := by
  have hz : M.assemble pz xz yz ξz σ = M.assemble pz xz 0 0 σ := by
    rcases hσ with h | h
    · exact (M.assemble_upper _ _ _ _ ⟨σ, h⟩).trans (M.assemble_upper _ _ _ _ ⟨σ, h⟩).symm
    · exact (M.assemble_boundary _ _ _ _ ⟨σ, h⟩).trans (M.assemble_boundary _ _ _ _ ⟨σ, h⟩).symm
  simp only [fieldUp, Pi.add_apply, M.coboundary_assemble_upper pA xA yA ξA hσ, hz]

theorem field_assemble_lower (pA : M.Bd k → ℝ) (xA yA : M.Up k → ℝ) (ξA : M.Ct k → ℝ)
    (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ) (ξz : M.Ct (k + 1) → ℤ)
    (σ : M.Up (k + 1)) :
    (coboundary e k (M.assemble pA xA yA ξA) +
      fun σ ↦ r * ((M.assemble pz xz yz ξz σ : ℤ) : ℝ)) (M.cellMap σ) =
      orientation (R := ℝ) M.dirs M.sign ((σ : CubicalCell X ι (k + 1)).dirs : Finset ι) *
        fieldUp M r (pA, pz) (yA, yz) σ := by
  have hz := M.assemble_lower pz xz yz ξz σ
  have hz' : M.assemble pz yz 0 0 σ = yz σ := M.assemble_upper _ _ _ _ σ
  simp only [fieldUp, Pi.add_apply, M.coboundary_assemble_lower pA xA yA ξA σ, hz, hz']
  rw [← M.intCast_orientation (R := ℝ)]
  push_cast
  ring

theorem field_assemble_boundary (pA : M.Bd k → ℝ) (xA : M.Up k → ℝ)
    (pz : M.Bd (k + 1) → ℤ) (xz : M.Up (k + 1) → ℤ) (σ : M.Bd (k + 1)) :
    fieldUp M r (pA, pz) (xA, xz) σ = fieldUp M r (pA, pz) 0 σ := by
  have h1 : M.assemble pz xz 0 0 σ = M.assemble pz 0 0 0 σ :=
    (M.assemble_boundary _ _ _ _ σ).trans (M.assemble_boundary _ _ _ _ σ).symm
  simp only [fieldUp, Pi.add_apply, M.coboundary_assemble_boundary pA xA 0 0 σ, h1,
    Prod.fst_zero, Prod.snd_zero]

/-- The incidence matrix of the cut `(n + 1)`-cells on the cut `n`-cells. -/
noncomputable def cutIncidence (n : ℕ) : Matrix (M.Ct (n + 1)) (M.Ct n) ℤ :=
  Matrix.of fun σ b ↦ coboundary e n (Pi.single (b : CubicalCell X ι n) 1 :
    CubicalCell X ι n → ℤ) σ

theorem field_assemble_cut (pA : M.Bd k → ℝ) (xA yA : M.Up k → ℝ) (ξA : M.Ct k → ℝ)
    (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ) (ξz : M.Ct (k + 1) → ℤ)
    (σ : M.Ct (k + 1)) :
    (coboundary e k (M.assemble pA xA yA ξA) +
      fun σ ↦ r * ((M.assemble pz xz yz ξz σ : ℤ) : ℝ)) σ =
      coboundary e k (M.assemble 0 xA 0 0) σ - coboundary e k (M.assemble 0 yA 0 0) σ +
        ((cutIncidence M k).map (Int.cast : ℤ → ℝ) *ᵥ ξA) σ + r * ξz σ := by
  simp only [Pi.add_apply, M.coboundary_assemble_cut pA xA yA ξA σ, M.assemble_cut,
    M.coboundary_assemble_cut_part, Matrix.mulVec, dotProduct, Matrix.map_apply, cutIncidence,
    Matrix.of_apply]

/-- The upper cubes of the closed upper half are closed. -/
def ClosedUp (pz : M.Bd (k + 1) → ℤ) (xz : M.Up (k + 1) → ℤ) : Prop :=
  ∀ Q : M.Up (k + 2), coboundary e (k + 1) (M.assemble pz xz 0 0) Q = 0

/-- The boundary cubes are closed. -/
def ClosedBd (pz : M.Bd (k + 1) → ℤ) : Prop :=
  ∀ Q : M.Bd (k + 2), coboundary e (k + 1) (M.assemble pz 0 0 0) Q = 0

/-- The integer flux of the upper faces of the cut cubes. -/
noncomputable def cutFlux (xz : M.Up (k + 1) → ℤ) : M.Ct (k + 2) → ℤ :=
  fun Q ↦ coboundary e (k + 1) (M.assemble 0 xz 0 0) Q

/-- The real field of the upper faces of the cut plaquettes. -/
noncomputable def cutField (xA : M.Up k → ℝ) : M.Ct (k + 1) → ℝ :=
  fun σ ↦ coboundary e k (M.assemble 0 xA 0 0) σ

/-- **Closedness in split coordinates** ([Q] (2.35), [M] Lemma 4.5): an assembled integer
cochain is closed iff the boundary cubes, the upper cubes of each half and the cut cubes are, the
last condition reading `κ (x) - κ (y) + D₂ ξ = 0`. -/
theorem coboundary_assemble_eq_zero_iff (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ)
    (ξz : M.Ct (k + 1) → ℤ) :
    coboundary e (k + 1) (M.assemble pz xz yz ξz) = 0 ↔
      ClosedBd M pz ∧ ClosedUp M pz xz ∧ ClosedUp M pz yz ∧
        cutFlux M xz - cutFlux M yz + cutIncidence M (k + 1) *ᵥ ξz = 0 := by
  have hcut (Q : M.Ct (k + 2)) : coboundary e (k + 1) (M.assemble pz xz yz ξz) Q =
      (cutFlux M xz - cutFlux M yz + cutIncidence M (k + 1) *ᵥ ξz) Q := by
    simp only [M.coboundary_assemble_cut pz xz yz ξz Q, M.coboundary_assemble_cut_part,
      cutFlux, Pi.add_apply, Pi.sub_apply, Matrix.mulVec, dotProduct, cutIncidence,
      Matrix.of_apply, Int.cast_id]
  constructor
  · intro h
    refine ⟨fun Q ↦ ?_, fun Q ↦ ?_, fun Q ↦ ?_, funext fun Q ↦ ?_⟩
    · rw [← M.coboundary_assemble_boundary pz xz yz ξz Q, h, Pi.zero_apply]
    · rw [← M.coboundary_assemble_upper pz xz yz ξz (Or.inl Q.2), h, Pi.zero_apply]
    · have h1 := M.coboundary_assemble_lower pz xz yz ξz Q
      rw [h, Pi.zero_apply] at h1
      rcases M.orientation_eq_one_or ((Q : CubicalCell X ι (k + 2)).dirs : Finset ι) with
        ho | ho <;> rw [ho] at h1 <;> linarith
    · rw [← hcut, h, Pi.zero_apply, Pi.zero_apply]
  · rintro ⟨hb, hx, hy, hc⟩
    funext Q
    rcases M.mem_upper_or_mem_lower_or Q with h | h | h | h
    · rw [M.coboundary_assemble_upper pz xz yz ξz (Or.inl h)]
      exact hx ⟨Q, h⟩
    · have h1 := M.coboundary_assemble_lower pz xz yz ξz ⟨M.cellMap Q, h⟩
      simp only [M.cellMap_cellMap] at h1
      rw [h1, hy ⟨M.cellMap Q, h⟩, mul_zero, Pi.zero_apply]
    · rw [M.coboundary_assemble_boundary pz xz yz ξz ⟨Q, h⟩]
      exact hb ⟨Q, h⟩
    · rw [hcut ⟨Q, h⟩, hc]
      rfl

/-- **The sum of the squares of the field strength in split coordinates**: boundary plaquettes,
upper plaquettes of each half, and cut plaquettes. -/
theorem sum_sq_field_assemble (pA : M.Bd k → ℝ) (xA yA : M.Up k → ℝ) (ξA : M.Ct k → ℝ)
    (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ) (ξz : M.Ct (k + 1) → ℤ) :
    ∑ σ, (coboundary e k (M.assemble pA xA yA ξA) +
      fun σ ↦ r * ((M.assemble pz xz yz ξz σ : ℤ) : ℝ)) σ ^ 2 =
      ∑ σ : M.Bd (k + 1), fieldUp M r (pA, pz) 0 σ ^ 2 +
        ∑ σ : M.Up (k + 1), fieldUp M r (pA, pz) (xA, xz) σ ^ 2 +
        ∑ σ : M.Up (k + 1), fieldUp M r (pA, pz) (yA, yz) σ ^ 2 +
        ∑ σ : M.Ct (k + 1), (cutField M xA σ - cutField M yA σ +
          ((cutIncidence M k).map (Int.cast : ℤ → ℝ) *ᵥ ξA) σ + r * ξz σ) ^ 2 := by
  rw [← (M.cellSplit (k + 1)).sum_comp, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  simp only [SplitReflection.cellSplit_inl, SplitReflection.cellSplit_inr_inl_inl,
    SplitReflection.cellSplit_inr_inl_inr, SplitReflection.cellSplit_inr_inr]
  have hB (σ : M.Bd (k + 1)) := field_assemble_upper M pA xA yA ξA pz xz yz ξz (r := r)
    (Or.inr σ.2)
  have hU (σ : M.Up (k + 1)) := field_assemble_upper M pA xA yA ξA pz xz yz ξz (r := r)
    (Or.inl σ.2)
  simp only [hB, hU, field_assemble_lower M pA xA yA ξA pz xz yz ξz,
    field_assemble_cut M pA xA yA ξA pz xz yz ξz, field_assemble_boundary M pA xA pz xz,
    mul_pow, cutField]
  have ho (σ : M.Up (k + 1)) : orientation (R := ℝ) M.dirs M.sign
      ((σ : CubicalCell X ι (k + 1)).dirs : Finset ι) ^ 2 = 1 := by
    rw [sq, orientation_mul_orientation]
  simp only [ho, one_mul]
  ring

/-! ### Observables of the closed upper half and the charge of the cut links -/

/-- The cells of the closed upper half: upper or boundary. -/
abbrev ClosedUpper (n : ℕ) := {c : CubicalCell X ι n // c ∈ M.upper n ∪ M.boundary n}

noncomputable instance (n : ℕ) : Fintype (ClosedUpper M n) := Fintype.ofFinite _

/-- **The data of the closed upper half** of a configuration: the phases of the upper and
boundary `k`-cells and the field strength on the upper and boundary `(k + 1)`-cells. An observable
of the closed upper half is a function of these data ([Q] `𝒢⁺`, [M] Definition 4.9). -/
noncomputable def upperData (c : Configuration e r k) :
    (ClosedUpper M k → AddCircle r) × (ClosedUpper M (k + 1) → ℝ) :=
  (fun b ↦ phase e r k c b, fun σ ↦ fieldStrength e r k c σ)

/-- The data of the closed upper half in split coordinates. -/
noncomputable def upData (r : ℝ) (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ))
    (x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) :
    (ClosedUpper M k → AddCircle r) × (ClosedUpper M (k + 1) → ℝ) :=
  (fun b ↦ ((M.assemble p.1 x.1 0 0 b : ℝ) : AddCircle r), fun σ ↦ fieldUp M r p x σ)

/-- **The charge of the cut links**: `∏_b u_b ^ c_b`, `u_b = exp (2πi A(b) / r)` the phase of
the cut link `b`. These are the photon phases carried by the fermion crossing modes at a link
plane ([Q] Proposition 2.4, (2.33)). -/
noncomputable def cutCharge (c : M.Ct k → ℤ) (conf : Configuration e r k) : ℂ :=
  ((∏ b : M.Ct k, (phase e r k conf b).toCircle ^ c b : Circle) : ℂ)

theorem upperData_mk_assemble (pA : M.Bd k → ℝ) (xA yA : M.Up k → ℝ) (ξA : M.Ct k → ℝ)
    (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ) (ξz : M.Ct (k + 1) → ℤ)
    (hz : coboundary e (k + 1) (M.assemble pz xz yz ξz) = 0) :
    upperData M (mkU e r k (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) =
      upData M r (pA, pz) (xA, xz) := by
  rw [mkU_of_closed (p := (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) hz]
  refine Prod.ext (funext fun b ↦ ?_) (funext fun σ ↦ ?_)
  · simp only [upperData, upData, phase_mk]
    rcases b.2 with h | h
    · rw [show (b : CubicalCell X ι k) = ((⟨b, h⟩ : M.Up k) : CubicalCell X ι k) from rfl,
        M.assemble_upper, M.assemble_upper]
    · rw [show (b : CubicalCell X ι k) = ((⟨b, h⟩ : M.Bd k) : CubicalCell X ι k) from rfl,
        M.assemble_boundary, M.assemble_boundary]
  · simp only [upperData, upData, fieldStrength_mk]
    exact field_assemble_upper M pA xA yA ξA pz xz yz ξz σ.2

theorem upperData_reflect_mk_assemble (pA : M.Bd k → ℝ) (xA yA : M.Up k → ℝ) (ξA : M.Ct k → ℝ)
    (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ) (ξz : M.Ct (k + 1) → ℤ)
    (hz : coboundary e (k + 1) (M.assemble pz xz yz ξz) = 0) :
    upperData M (reflect M.toLatticeReflection r k
      (mkU e r k (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz))) =
      upData M r (pA, pz) (yA, yz) := by
  have hz' : coboundary e (k + 1) (M.assemble pz yz xz (-ξz)) = 0 := by
    rw [← M.pullback_assemble, M.coboundary_pullback, hz, map_zero]
  have h : reflect M.toLatticeReflection r k
      (mkU e r k (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) =
        mkU e r k (M.assemble pA yA xA (-ξA), M.assemble pz yz xz (-ξz)) := by
    rw [mkU_of_closed (p := (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) hz,
      mkU_of_closed (p := (M.assemble pA yA xA (-ξA), M.assemble pz yz xz (-ξz))) hz',
      reflect_mk]
    exact congrArg (fun q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
      (q : Configuration e r k)) (Prod.ext (M.pullback_assemble _ _ _ _)
        (Subtype.ext (M.pullback_assemble _ _ _ _)))
  rw [h, upperData_mk_assemble M pA yA xA (-ξA) pz yz xz (-ξz) hz']

theorem cutCharge_mk_assemble (c : M.Ct k → ℤ) (pA : M.Bd k → ℝ) (xA yA : M.Up k → ℝ)
    (ξA : M.Ct k → ℝ) (pz : M.Bd (k + 1) → ℤ) (xz yz : M.Up (k + 1) → ℤ)
    (ξz : M.Ct (k + 1) → ℤ) (hz : coboundary e (k + 1) (M.assemble pz xz yz ξz) = 0) :
    cutCharge M c (mkU e r k (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) =
      (Circle.exp (2 * π / r * ∑ b, c b * ξA b) : ℂ) := by
  rw [mkU_of_closed (p := (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) hz, cutCharge]
  congr 1
  simp only [phase_mk, M.assemble_cut, AddCircle.toCircle_apply_mk, ← Circle.exp_intCast_mul,
    Finset.mul_sum, Circle.exp_sum]
  exact Finset.prod_congr rfl fun b _ ↦ congrArg Circle.exp (by ring)

/-! ### The integrand in split coordinates -/

open Classical in
/-- **The weight of the boundary block** `W₀`: the Gaussian of the boundary plaquettes and the
closedness of the boundary cubes. -/
noncomputable def weightBd (r : ℝ) (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) : ℝ :=
  exp (-(∑ σ : M.Bd (k + 1), fieldUp M r p 0 σ ^ 2) / 2) * if ClosedBd M p.2 then 1 else 0

open Classical in
/-- **The weight of one half** `W₊`: the Gaussian of its upper plaquettes and the closedness of
its upper cubes ([Q] (2.36), [M] Definition 4.6). -/
noncomputable def weightUp (r : ℝ) (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ))
    (x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) : ℝ :=
  exp (-(∑ σ : M.Up (k + 1), fieldUp M r p x σ ^ 2) / 2) * if ClosedUp M p.2 x.2 then 1 else 0

open Classical in
/-- **The weight of the cut cells**: the charge of the cut links, the closedness of the cut cubes
and the Gaussian of the cut plaquettes, whose field strength is
`h (x) - h (y) + D₁ a + r z` ([Q] (2.35)). -/
noncomputable def cutWeight (r : ℝ) (c : M.Ct k → ℤ) (x y : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ))
    (ξ : (M.Ct k → ℝ) × (M.Ct (k + 1) → ℤ)) : ℂ :=
  (Circle.exp (2 * π / r * ∑ b, c b * ξ.1 b) : ℂ) *
    ((if cutFlux M x.2 - cutFlux M y.2 + cutIncidence M (k + 1) *ᵥ ξ.2 = 0 then
      exp (-(∑ σ, (cutField M x.1 σ - cutField M y.1 σ +
        ((cutIncidence M k).map (Int.cast : ℤ → ℝ) *ᵥ ξ.1) σ + r * ξ.2 σ) ^ 2) / 2) else 0 : ℝ) :
      ℂ)

/-- **The reflected integrand** of the photon measure with a charge on the cut links:
`conj (G (θ c)) G (c) ∏_b u_b ^ c_b exp (-‖F‖² / 2)`, `G = Φ ∘ upperData`. -/
noncomputable def rpIntegrand
    (Φ : (ClosedUpper M k → AddCircle r) × (ClosedUpper M (k + 1) → ℝ) → ℂ)
    (c : M.Ct k → ℤ) (conf : Configuration e r k) : ℂ :=
  (starRingEnd ℂ) (Φ (upperData M (reflect M.toLatticeReflection r k conf))) *
    Φ (upperData M conf) * cutCharge M c conf *
      (exp (-(∑ σ, fieldStrength e r k conf σ ^ 2) / 2) : ℂ)

/-- **The integrand factorizes in split coordinates** ([Q] (2.33), (2.36)–(2.39),
[M] (4.6)): on the closed integer cochains it is `conj (Φ (y)) Φ (x) W₀ W₊ (x) W₊ (y)` times the
weight of the cut cells, and both sides vanish off them. -/
theorem indicator_rpIntegrand_splitRep_symm
    (Φ : (ClosedUpper M k → AddCircle r) × (ClosedUpper M (k + 1) → ℝ) → ℂ)
    (c : M.Ct k → ℤ)
    (q : (((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) × (((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)))) × ((M.Ct k → ℝ) × (M.Ct (k + 1) → ℤ))) :
    {p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) |
      coboundary e (k + 1) p.2 = 0}.indicator (fun p ↦ rpIntegrand M Φ c (mkU e r k p))
        ((splitRep M k).symm q) =
      (starRingEnd ℂ) (Φ (upData M r q.1.1 q.1.2.2)) * Φ (upData M r q.1.1 q.1.2.1) *
        ((weightBd M r q.1.1 * weightUp M r q.1.1 q.1.2.1 * weightUp M r q.1.1 q.1.2.2 : ℝ) :
          ℂ) * cutWeight M r c q.1.2.1 q.1.2.2 q.2 := by
  classical
  obtain ⟨⟨⟨pA, pz⟩, ⟨xA, xz⟩, ⟨yA, yz⟩⟩, ⟨ξA, ξz⟩⟩ := q
  rw [splitRep_symm_apply]
  simp only
  by_cases hz : coboundary e (k + 1) (M.assemble pz xz yz ξz) = 0
  · rw [indicator_of_mem (show (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz) ∈
      {p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) |
        coboundary e (k + 1) p.2 = 0} from hz)]
    obtain ⟨hb, hx, hy, hc⟩ := (coboundary_assemble_eq_zero_iff M pz xz yz ξz).1 hz
    have hF : fieldStrength e r k (mkU e r k (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) =
        coboundary e k (M.assemble pA xA yA ξA) +
          fun σ ↦ r * ((M.assemble pz xz yz ξz σ : ℤ) : ℝ) := by
      rw [mkU_of_closed (p := (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz)) hz,
        fieldStrength_mk]
    rw [rpIntegrand, upperData_reflect_mk_assemble M pA xA yA ξA pz xz yz ξz hz,
      upperData_mk_assemble M pA xA yA ξA pz xz yz ξz hz,
      cutCharge_mk_assemble M c pA xA yA ξA pz xz yz ξz hz, hF,
      sum_sq_field_assemble M pA xA yA ξA pz xz yz ξz]
    simp only [weightBd, weightUp, cutWeight, hb, hx, hy, hc, ite_true, mul_one]
    rw [show (-(∑ σ : M.Bd (k + 1), fieldUp M r (pA, pz) 0 σ ^ 2 +
        ∑ σ : M.Up (k + 1), fieldUp M r (pA, pz) (xA, xz) σ ^ 2 +
        ∑ σ : M.Up (k + 1), fieldUp M r (pA, pz) (yA, yz) σ ^ 2 +
        ∑ σ : M.Ct (k + 1), (cutField M xA σ - cutField M yA σ +
          ((cutIncidence M k).map (Int.cast : ℤ → ℝ) *ᵥ ξA) σ + r * ξz σ) ^ 2) / 2) =
        -(∑ σ : M.Bd (k + 1), fieldUp M r (pA, pz) 0 σ ^ 2) / 2 +
          -(∑ σ : M.Up (k + 1), fieldUp M r (pA, pz) (xA, xz) σ ^ 2) / 2 +
          -(∑ σ : M.Up (k + 1), fieldUp M r (pA, pz) (yA, yz) σ ^ 2) / 2 +
          -(∑ σ : M.Ct (k + 1), (cutField M xA σ - cutField M yA σ +
            ((cutIncidence M k).map (Int.cast : ℤ → ℝ) *ᵥ ξA) σ + r * ξz σ) ^ 2) / 2 by ring,
      exp_add, exp_add, exp_add]
    push_cast
    ring
  · rw [indicator_of_notMem (show (M.assemble pA xA yA ξA, M.assemble pz xz yz ξz) ∉
      {p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) |
        coboundary e (k + 1) p.2 = 0} from hz)]
    have h := (coboundary_assemble_eq_zero_iff M pz xz yz ξz).not.1 hz
    simp only [not_and_or] at h
    rcases h with h | h | h | h <;> simp [weightBd, weightUp, cutWeight, h]

/-! ### Integrating out the cut cells -/

/-- **`D₂ D₁ = 0` for the cut incidence matrices**: a cell with a cut face is cut, so the product
of the incidences among cut cells is the full `d ∘ d = 0`. -/
theorem cutIncidence_mul_cutIncidence (n : ℕ) :
    cutIncidence M (n + 1) * cutIncidence M n = 0 := by
  classical
  ext Q b
  have h := congrFun (coboundary_coboundary (e := e)
    (Pi.single (b : CubicalCell X ι n) 1 : CubicalCell X ι n → ℤ)) Q
  rw [coboundary_apply_eq_sum] at h
  simp only [Int.cast_id, Pi.zero_apply] at h
  rw [Matrix.mul_apply, Matrix.zero_apply, ← h]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ∈ M.cut (n + 1))))
    fun σ _ hσ ↦ by
      rw [M.incidence_not_cut (by simpa using hσ) b.2, mul_zero]]
  rw [Finset.sum_subtype (Finset.univ.filter (· ∈ M.cut (n + 1))) (p := (· ∈ M.cut (n + 1)))
    (by simp)]
  rfl

/-- The weight of the cut cells as a real function of the cut variables, at fixed halves. -/
theorem norm_cutWeight (c : M.Ct k → ℤ) (x y : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ))
    (ξ : (M.Ct k → ℝ) × (M.Ct (k + 1) → ℤ)) :
    cutWeight M r c x y ξ = (Circle.exp (2 * π / r * ∑ b, c b * ξ.1 b) : ℂ) *
      ((ENNReal.toReal (if cutFlux M x.2 - cutFlux M y.2 + cutIncidence M (k + 1) *ᵥ ξ.2 = 0
        then ∏ σ, ENNReal.ofReal (exp (-((cutField M x.1 - cutField M y.1 +
          (cutIncidence M k).map (Int.cast : ℤ → ℝ) *ᵥ ξ.1) σ + r * ξ.2 σ) ^ 2 / 2))
        else 0) : ℝ) : ℂ) := by
  classical
  rw [cutWeight]
  congr 2
  split_ifs
  · rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (exp_pos _).le, ← Real.exp_sum,
      ENNReal.toReal_ofReal (exp_pos _).le]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply, neg_div]
  · simp

theorem boxPi_eq (L : Type*) [Fintype L] :
    boxPi r L = volume.restrict (univ.pi fun _ : L ↦ Ioc (-(r / 2)) (-(r / 2) + r)) := by
  rw [show -(r / 2) + r = r / 2 by ring, volume_pi, Measure.restrict_pi_pi]

omit [DecidableEq X] in
theorem boxPi_univ_lt_top (L : Type*) [Fintype L] : boxPi r L univ < ∞ := by
  rw [boxPi, Measure.pi_univ]
  exact ENNReal.prod_lt_top fun _ _ ↦ by simp

/-- **Integrating out the cut cells** ([Q] (2.39)–(2.40), [M] Lemmas 4.7–4.8): the weight of the
cut cells integrates to the charged crossing kernel at the differences of the two halves. -/
theorem integral_cutWeight (hr : 0 < r) (c : M.Ct k → ℤ)
    (x y : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) :
    ∫ ξ, cutWeight M r c x y ξ ∂(blockMeasure r (M.Ct k) (M.Ct (k + 1))) =
      chargedCrossing r (cutIncidence M k) (cutIncidence M (k + 1)) c
        (cutField M x.1 - cutField M y.1) (cutFlux M x.2 - cutFlux M y.2) := by
  classical
  set D₁ := cutIncidence M k
  set D₂ := cutIncidence M (k + 1)
  set t := cutField M x.1 - cutField M y.1
  set κ := cutFlux M x.2 - cutFlux M y.2
  set χ : (M.Ct k → ℝ) → ℂ := fun a ↦ (Circle.exp (2 * π / r * ∑ b, c b * a b) : ℂ)
  set g : (M.Ct k → ℝ) × (M.Ct (k + 1) → ℤ) → ℝ≥0∞ := fun ξ ↦
    if κ + D₂ *ᵥ ξ.2 = 0 then ∏ σ, ENNReal.ofReal (exp (-((t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ ξ.1) σ +
      r * ξ.2 σ) ^ 2 / 2)) else 0 with hg
  have hcw (ξ : (M.Ct k → ℝ) × (M.Ct (k + 1) → ℤ)) :
      cutWeight M r c x y ξ = χ ξ.1 * ((g ξ).toReal : ℂ) :=
    norm_cutWeight M c x y ξ
  have hgm : Measurable g := by
    refine measurable_from_prod_countable_left fun z ↦ ?_
    simp only [hg]
    refine Measurable.ite (MeasurableSet.const _) (Finset.measurable_prod _ fun σ _ ↦ ?_)
      measurable_const
    have hc : Continuous fun a : M.Ct k → ℝ ↦ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) σ :=
      (continuous_apply σ).comp (continuous_const.add (continuous_const.matrix_mulVec
        continuous_id))
    exact ENNReal.measurable_ofReal.comp (measurable_exp.comp
      (((hc.measurable.add measurable_const).pow_const 2).neg.div_const 2))
  have hsum (a : M.Ct k → ℝ) : ∑' z, g (a, z) =
      crossingWeight r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) κ := rfl
  have hfin : ∫⁻ ξ, g ξ ∂(blockMeasure r (M.Ct k) (M.Ct (k + 1))) ≠ ∞ := by
    rw [blockMeasure, lintegral_prod _ hgm.aemeasurable]
    simp_rw [lintegral_count, hsum]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 + √(2 * π) / r) ^
      Fintype.card (M.Ct (k + 1)) * boxPi r (M.Ct k) univ)
      (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
        (boxPi_univ_lt_top (r := r) (M.Ct k)).ne) ?_
    calc ∫⁻ a, crossingWeight r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) κ ∂boxPi r (M.Ct k)
        ≤ ∫⁻ _, ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card (M.Ct (k + 1))
            ∂boxPi r (M.Ct k) := lintegral_mono fun a ↦ crossingWeight_le hr _ _ _
      _ = _ := by rw [lintegral_const]
  have hint : Integrable (fun ξ ↦ cutWeight M r c x y ξ)
      (blockMeasure r (M.Ct k) (M.Ct (k + 1))) := by
    refine (integrable_toReal_of_lintegral_ne_top hgm.aemeasurable hfin).mono'
      ?_ (ae_of_all _ fun ξ ↦ ?_)
    · simp_rw [hcw]
      exact ((Continuous.measurable (by fun_prop : Continuous χ)).comp measurable_fst).mul
        (Complex.measurable_ofReal.comp hgm.ennreal_toReal) |>.aestronglyMeasurable
    · rw [hcw, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg]
  rw [blockMeasure, integral_prod _ hint]
  have hin (a : M.Ct k → ℝ) : ∫ z, cutWeight M r c x y (a, z) ∂Measure.count =
      χ a * ((crossingWeight r D₂ (t + D₁.map (Int.cast : ℤ → ℝ) *ᵥ a) κ).toReal : ℂ) := by
    simp_rw [hcw]
    rw [integral_const_mul, integral_complex_ofReal,
      integral_toReal (f := fun z ↦ g (a, z)) (hgm.comp measurable_prodMk_left).aemeasurable
        (ae_of_all _ fun z ↦ ?_), lintegral_count, hsum]
    refine lt_of_le_of_lt (ENNReal.le_tsum (f := fun z ↦ g (a, z)) z) ?_
    rw [hsum]
    exact crossingWeight_lt_top hr _ _ _
  simp_rw [hin]
  rw [chargedCrossing, boxPi_eq]

/-! ### Measurability -/

omit [Fintype X] [DecidableEq X] in
theorem measurable_phase : Measurable (phase e r k (X := X) (ι := ι)) := by
  refine measurable_from_quotient.2 ?_
  change Measurable fun q : (CubicalCell X ι k → ℝ) × cocycles ℤ e (k + 1) ↦
    fun b ↦ ((q.1 b : ℝ) : AddCircle r)
  exact Measurable.of_eval fun b ↦ AddCircle.measurable_mk'.comp
    ((measurable_pi_apply b).comp measurable_fst)

theorem measurable_upperData :
    Measurable (upperData M : Configuration e r k → _) := by
  unfold upperData
  exact (Measurable.of_eval fun b : ClosedUpper M k ↦
    (measurable_pi_apply (b : CubicalCell X ι k)).comp measurable_phase).prodMk
      (Measurable.of_eval fun σ : ClosedUpper M (k + 1) ↦
        (measurable_pi_apply (σ : CubicalCell X ι (k + 1))).comp measurable_fieldStrength)

theorem measurable_cutCharge (c : M.Ct k → ℤ) :
    Measurable (cutCharge M c : Configuration e r k → ℂ) := by
  have h1 : Continuous fun u : M.Ct k → AddCircle r ↦ (∏ b, (u b).toCircle ^ c b : Circle) :=
    continuous_finsetProd _ fun b _ ↦
      (AddCircle.continuous_toCircle.comp (continuous_apply b)).zpow (c b)
  have h : Continuous fun u : M.Ct k → AddCircle r ↦
      ((∏ b, (u b).toCircle ^ c b : Circle) : ℂ) :=
    continuous_induced_dom.comp h1
  exact h.measurable.comp (Measurable.of_eval fun b ↦
    (measurable_pi_apply (b : CubicalCell X ι k)).comp measurable_phase)

theorem measurable_rpIntegrand (hr : 0 < r)
    {Φ : (ClosedUpper M k → AddCircle r) × (ClosedUpper M (k + 1) → ℝ) → ℂ} (hΦ : Measurable Φ)
    (c : M.Ct k → ℤ) : Measurable (rpIntegrand M Φ c) := by
  have hF : Measurable fun conf : Configuration e r k ↦
      ((exp (-(∑ σ, fieldStrength e r k conf σ ^ 2) / 2) : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_exp.comp ((Finset.measurable_sum _ fun σ _ ↦
      ((measurable_pi_apply σ).comp measurable_fieldStrength).pow_const 2).neg.div_const 2))
  exact (((RCLike.continuous_conj.measurable.comp (hΦ.comp ((measurable_upperData M).comp
    (measurePreserving_reflect M.toLatticeReflection hr).measurable))).mul
      (hΦ.comp (measurable_upperData M))).mul (measurable_cutCharge M c)).mul hF

/-- The reflected integrand is integrable: it is bounded by a constant times the Gaussian weight
of the field strength ([Q] (2.6)). -/
theorem integrable_rpIntegrand (hr : 0 < r)
    {Φ : (ClosedUpper M k → AddCircle r) × (ClosedUpper M (k + 1) → ℝ) → ℂ} (hΦ : Measurable Φ)
    {C : ℝ} (hC : ∀ q, ‖Φ q‖ ≤ C) (c : M.Ct k → ℤ) :
    Integrable (rpIntegrand M Φ c) := by
  refine ((integrable_exp_neg_sum_sq_fieldStrength hr).const_mul (C * C)).mono'
    (measurable_rpIntegrand M hr hΦ c).aestronglyMeasurable (ae_of_all _ fun conf ↦ ?_)
  have h1 : ‖cutCharge M c conf‖ = 1 := Circle.norm_coe _
  rw [rpIntegrand, norm_mul, norm_mul, norm_mul, RCLike.norm_conj, h1, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (hC _) (hC _) (norm_nonneg _)
    ((norm_nonneg _).trans (hC (upperData M (reflect M.toLatticeReflection r k conf)))))
    (exp_pos _).le

/-! ### Integrability of the half weights -/

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] [Fintype X] [DecidableEq X] in
/-- `∑_{z : S → ℤ} exp (-∑_σ (a σ + r z σ)² / 2) ≤ (2 + √(2π) / r)^{#S}`, uniformly in `a`. -/
theorem tsum_ofReal_exp_neg_sum_sq_le (hr : 0 < r) {S : Type*} [Fintype S] (a : S → ℝ) :
    ∑' z : S → ℤ, ENNReal.ofReal (exp (-(∑ σ, (a σ + r * z σ) ^ 2) / 2)) ≤
      ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card S := by
  refine (tsum_ofReal_exp_neg_sum_add_mul_sq_le (r := r) a (v := id)
    Function.injective_id).trans ?_
  gcongr
  refine iSup_le fun y ↦ ?_
  have h := ENNReal.tsum_ofReal_exp_neg_mul_add_mul_intCast_sq_le one_half_pos hr y
  have h2 : π / (1 / 2) = 2 * π := by ring
  have h3 : ∀ j : ℤ, -(1 / 2) * (y + r * j) ^ 2 = -(y + r * j) ^ 2 / 2 := fun j ↦ by ring
  simpa only [h2, h3] using h

omit [AddCommGroup X] [LinearOrder ι] [Fintype ι] [Fintype X] [DecidableEq X] in
theorem measurable_extend_val {n : ℕ} {S : Set (CubicalCell X ι n)} :
    Measurable fun f : S → ℝ ↦ Function.extend Subtype.val f 0 := by
  refine Measurable.of_eval fun c ↦ ?_
  by_cases hc : c ∈ S
  · have h : (fun f : S → ℝ ↦ Function.extend Subtype.val f 0 c) = fun f ↦ f ⟨c, hc⟩ :=
      funext fun f ↦ SplitReflection.extend_val_apply_val f ⟨c, hc⟩
    rw [h]
    exact measurable_pi_apply _
  · simp only [SplitReflection.extend_val_apply_of_not_mem _ hc]
    exact measurable_const

omit [Fintype X] in
theorem measurable_assemble_real {n : ℕ} :
    Measurable fun q : (M.Bd n → ℝ) × (M.Up n → ℝ) ↦ M.assemble q.1 q.2 0 0 := by
  have h : (fun q : (M.Bd n → ℝ) × (M.Up n → ℝ) ↦ M.assemble q.1 q.2 0 0) =
      fun q ↦ Function.extend Subtype.val q.1 (0 : CubicalCell X ι n → ℝ) +
        Function.extend Subtype.val q.2 (0 : CubicalCell X ι n → ℝ) := by
    funext q
    simp [SplitReflection.assemble]
  rw [h]
  exact (measurable_extend_val.comp measurable_fst).add (measurable_extend_val.comp measurable_snd)

omit [DecidableEq X] in
theorem measurable_coboundary_apply {n : ℕ} (σ : CubicalCell X ι (n + 1)) :
    Measurable fun A : CubicalCell X ι n → ℝ ↦ coboundary e n A σ :=
  (measurable_pi_apply σ).comp
    (coboundary (R := ℝ) e n).continuous_of_finiteDimensional.measurable

theorem measurable_fieldUp_apply (σ : CubicalCell X ι (k + 1)) :
    Measurable fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ fieldUp M r q.1 q.2 σ := by
  have h1 : Measurable fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ coboundary e k (M.assemble q.1.1 q.2.1 0 0) σ :=
    (measurable_coboundary_apply σ).comp ((measurable_assemble_real M).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)))
  have h2 : Measurable fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦
        ((M.assemble q.1.2 q.2.2 0 0 σ : ℤ) : ℝ) :=
    (measurable_of_countable (fun w : (M.Bd (k + 1) → ℤ) × (M.Up (k + 1) → ℤ) ↦
      ((M.assemble w.1 w.2 0 0 σ : ℤ) : ℝ))).comp
        (f := fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
          ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ (q.1.2, q.2.2))
        ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  simp only [fieldUp, Pi.add_apply]
  exact h1.add (measurable_const.mul h2)

theorem measurable_upData : Measurable fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
    ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ upData M r q.1 q.2 := by
  unfold upData
  refine Measurable.prodMk (Measurable.of_eval fun b : ClosedUpper M k ↦ ?_)
    (Measurable.of_eval fun σ : ClosedUpper M (k + 1) ↦
      measurable_fieldUp_apply M (σ : CubicalCell X ι (k + 1)))
  exact AddCircle.measurable_mk'.comp ((measurable_pi_apply (b : CubicalCell X ι k)).comp
    ((measurable_assemble_real M).comp
      ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))))

theorem measurable_weightBd : Measurable fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
    ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ weightBd M r q.1 := by
  classical
  have h1 : Measurable fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ (q.1, (0 : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ))) :=
    measurable_fst.prodMk measurable_const
  simp only [weightBd]
  refine (measurable_exp.comp ((Finset.measurable_sum Finset.univ fun (σ : M.Bd (k + 1)) _ ↦
    (((measurable_fieldUp_apply M (σ : CubicalCell X ι (k + 1))).comp h1).pow_const
      2)).neg.div_const 2)).mul ?_
  exact (measurable_of_countable (fun w : M.Bd (k + 1) → ℤ ↦
    if ClosedBd M w then (1 : ℝ) else 0)).comp (measurable_snd.comp measurable_fst)

theorem measurable_weightUp : Measurable fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
    ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ weightUp M r q.1 q.2 := by
  classical
  simp only [weightUp]
  refine (measurable_exp.comp ((Finset.measurable_sum Finset.univ fun (σ : M.Up (k + 1)) _ ↦
    ((measurable_fieldUp_apply M (σ : CubicalCell X ι (k + 1))).pow_const 2)).neg.div_const
      2)).mul ?_
  have h : Measurable (fun w : (M.Bd (k + 1) → ℤ) × (M.Up (k + 1) → ℤ) ↦
      if ClosedUp M w.1 w.2 then (1 : ℝ) else 0) := measurable_of_countable _
  exact h.comp
    (f := fun q : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ↦ (q.1.2, q.2.2))
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

/-! ### Reflection positivity -/

theorem weightBd_nonneg (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) : 0 ≤ weightBd M r p := by
  classical
  unfold weightBd
  split_ifs <;> positivity

theorem weightUp_nonneg (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ))
    (x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) : 0 ≤ weightUp M r p x := by
  classical
  unfold weightUp
  split_ifs <;> positivity

/-- The half weight is bounded by one. -/
theorem weightUp_le_one (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ))
    (x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) : weightUp M r p x ≤ 1 := by
  classical
  unfold weightUp
  split_ifs
  · rw [mul_one, exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)
  · simp

/-- At every boundary value the half weight is integrable: summing the integer fluxes has
an upper bound independent of the real cochain, which ranges over a finite-volume box. -/
theorem integrable_weightUp (hr : 0 < r)
    (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) :
    Integrable (weightUp M r p) (blockMeasure r (M.Up k) (M.Up (k + 1))) := by
  classical
  have hm : Measurable (weightUp M r p) :=
    (measurable_weightUp M (r := r) (k := k)).comp
    (f := fun x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ) ↦ (p, x))
    ((measurable_const (a := p)).prodMk measurable_id)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (weightUp_nonneg M p))]
  rw [blockMeasure, lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [lintegral_count]
  refine lt_of_le_of_lt (lintegral_mono fun A ↦ ?_)
    (show (∫⁻ _ : M.Up k → ℝ,
      ENNReal.ofReal (2 + √(2 * π) / r) ^ Fintype.card (M.Up (k + 1))
        ∂boxPi r (M.Up k)) < ∞ from ?_)
  · refine (ENNReal.tsum_le_tsum fun z ↦ ?_).trans
      (tsum_ofReal_exp_neg_sum_sq_le hr
        (fun σ : M.Up (k + 1) ↦ coboundary e k (M.assemble p.1 A 0 0) σ))
    apply ENNReal.ofReal_le_ofReal
    simp only [weightUp, fieldUp, Pi.add_apply, SplitReflection.assemble_upper]
    split_ifs <;> simp [le_of_lt (exp_pos _)]
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (boxPi_univ_lt_top (r := r) (M.Up k))

/-- **The reflected kernel at fixed boundary data**: `W₀ W₊ (x) W₊ (y)` times the charged crossing
kernel at the differences of the two halves. -/
noncomputable def rpKernel (r : ℝ) (c : M.Ct k → ℤ) (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) :
    Matrix ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ℂ :=
  Matrix.of fun x y ↦ ((weightBd M r p * weightUp M r p x * weightUp M r p y : ℝ) : ℂ) *
    chargedCrossing r (cutIncidence M k) (cutIncidence M (k + 1)) c
      (cutField M x.1 - cutField M y.1) (cutFlux M x.2 - cutFlux M y.2)

/-- **The reflected kernel is positive semidefinite** ([Q] Theorem 2.5, the positive measure
(2.44)): a nonnegative multiple of the Schur product of the rank-one kernel `W₊ (x) W₊ (y)` and
the charged crossing kernel (`posSemidef_chargedCrossing`). -/
theorem posSemidef_rpKernel (hr : 0 < r) (c : M.Ct k → ℤ)
    (p : (M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) : (rpKernel M r c p).PosSemidef := by
  have h1 := (posSemidef_vecMulVec_self_star' fun x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ) ↦
    ((weightUp M r p x : ℝ) : ℂ)).hadamard (posSemidef_chargedCrossing hr
      (cutIncidence_mul_cutIncidence M k) c (fun x ↦ cutField M x.1) fun x ↦ cutFlux M x.2)
  have h2 := h1.smul (a := weightBd M r p) (weightBd_nonneg M p)
  convert h2 using 1
  ext x y
  simp only [rpKernel, Matrix.of_apply, Matrix.smul_apply, Matrix.hadamard_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [Complex.real_smul]
  push_cast
  ring

/-- **Reflection positivity of the photon measure across a mirror, with charges on the cut
links** ([Q] Theorem 2.5, [M] Theorem 4.10, photon part): for every bounded measurable observable
`G = Φ ∘ upperData` of the closed upper half and every integer charge `c` on the cut links,
`0 ≤ ∫ conj (G (θ conf)) G (conf) ∏_b u_b ^ c_b exp (-‖F‖² / 2)`. -/
theorem integral_rpIntegrand_nonneg (hr : 0 < r)
    {Φ : (ClosedUpper M k → AddCircle r) × (ClosedUpper M (k + 1) → ℝ) → ℂ} (hΦ : Measurable Φ)
    {C : ℝ} (hC : ∀ q, ‖Φ q‖ ≤ C) (c : M.Ct k → ℤ) :
    0 ≤ ∫ conf, rpIntegrand M Φ c conf := by
  have hI := integrable_rpIntegrand M hr hΦ hC c
  have hClosed : MeasurableSet {p : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) |
      coboundary e (k + 1) p.2 = 0} :=
    measurable_snd (MeasurableSet.of_discrete (s := {z : CubicalCell X ι (k + 1) → ℤ |
      coboundary e (k + 1) z = 0}))
  have hvol := volume_eq_map_boxMeasure (e := e) (k := k) hr (-(r / 2))
  -- the integrand on the representatives over the box, and on the split coordinates
  set f : (CubicalCell X ι k → ℝ) × (CubicalCell X ι (k + 1) → ℤ) → ℂ :=
    {p | coboundary e (k + 1) p.2 = 0}.indicator fun p ↦ rpIntegrand M Φ c (mkU e r k p)
  have hf : Integrable f (boxMeasure X ι r k (-(r / 2))) := by
    refine (integrable_indicator_iff hClosed).2 ?_
    rw [hvol] at hI
    exact hI.comp_measurable measurable_mkU
  have hsplit := (measurePreserving_splitRep M (r := r) (k := k)).symm
  have hJ := hsplit.integrable_comp_emb (splitRep M k).symm.measurableEmbedding |>.2 hf
  rw [hvol, integral_map measurable_mkU.aemeasurable
    (measurable_rpIntegrand M hr hΦ c).aestronglyMeasurable, ← integral_indicator hClosed,
    ← hsplit.integral_comp' f]
  simp only [f, Function.comp_def, indicator_rpIntegrand_splitRep_symm] at hJ ⊢
  rw [integral_prod _ hJ]
  have hinner (w : ((M.Bd k → ℝ) × (M.Bd (k + 1) → ℤ)) × (((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)) ×
      ((M.Up k → ℝ) × (M.Up (k + 1) → ℤ)))) :
      ∫ ξ, (starRingEnd ℂ) (Φ (upData M r w.1 w.2.2)) * Φ (upData M r w.1 w.2.1) *
        ((weightBd M r w.1 * weightUp M r w.1 w.2.1 * weightUp M r w.1 w.2.2 : ℝ) : ℂ) *
          cutWeight M r c w.2.1 w.2.2 ξ ∂blockMeasure r (M.Ct k) (M.Ct (k + 1)) =
        (starRingEnd ℂ) (Φ (upData M r w.1 w.2.2)) * Φ (upData M r w.1 w.2.1) *
          rpKernel M r c w.1 w.2.1 w.2.2 := by
    rw [integral_const_mul, integral_cutWeight M hr c, rpKernel, Matrix.of_apply]
    ring
  simp only [hinner]
  have hg := hJ.integral_prod_left
  simp only [hinner] at hg
  rw [integral_prod _ hg]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hg.prod_right_ae] with p hp
  refine integral_conj_mul_mul_nonneg_of_posSemidef
    (f := fun x ↦ Φ (upData M r p x)) (posSemidef_rpKernel M hr c p) hp ?_
  have hmW := (measurable_weightUp M (r := r) (k := k)).comp
    (f := fun x : (M.Up k → ℝ) × (M.Up (k + 1) → ℤ) ↦ (p, x))
    ((measurable_const (a := p)).prodMk measurable_id)
  have hmΦ := hΦ.comp ((measurable_upData M (r := r) (k := k)).comp
    ((measurable_const (a := p)).prodMk measurable_id))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (upData M r p 0))
  let K := chargedCrossing r (cutIncidence M k) (cutIncidence M (k + 1)) c 0 0
  refine ((integrable_weightUp M hr p).const_mul (C * C * weightBd M r p * ‖K‖)).mono' ?_
    (ae_of_all _ fun x ↦ ?_)
  · simp only [rpKernel, Matrix.of_apply, sub_self]
    exact (((RCLike.continuous_conj.measurable.comp hmΦ).mul hmΦ).mul
      ((Complex.measurable_ofReal.comp
        ((measurable_const.mul hmW).mul hmW)).mul measurable_const)).aestronglyMeasurable
  · calc
      ‖(starRingEnd ℂ) (Φ (upData M r p x)) * Φ (upData M r p x) *
          rpKernel M r c p x x‖ =
          ‖Φ (upData M r p x)‖ * ‖Φ (upData M r p x)‖ *
            (weightBd M r p * weightUp M r p x * weightUp M r p x) * ‖K‖ := by
        simp [rpKernel, K, abs_of_nonneg, weightBd_nonneg, weightUp_nonneg, mul_assoc]
      _ ≤ C * C * (weightBd M r p * weightUp M r p x * 1) * ‖K‖ := by
        have hB := weightBd_nonneg M (r := r) p
        have hW := weightUp_nonneg M (r := r) p x
        gcongr <;> first | exact hC _ | exact weightUp_le_one M p x
      _ = C * C * weightBd M r p * ‖K‖ * weightUp M r p x := by ring

end Split

end AbelianGauge
