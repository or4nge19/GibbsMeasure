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

WIP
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

instance (S T : Type*) [Fintype S] [Finite T] : SFinite (blockMeasure r S T) := by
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

end Split

end AbelianGauge
