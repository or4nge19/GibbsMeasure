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

open MeasureTheory CubicalCochain Set Real
open scoped ENNReal ComplexConjugate ComplexOrder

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

noncomputable instance (n : ℕ) : Fintype (M.Bd n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (M.Up n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (M.Ct n) := Fintype.ofFinite _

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

end Split

end AbelianGauge
