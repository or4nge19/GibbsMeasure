/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceMixedTraceBoundary
public import GibbsMeasure.Model.AbelianGauge.SliceVarianceProduct
public import GibbsMeasure.Model.AbelianGauge.SliceBoundaryCycle
public import GibbsMeasure.Model.AbelianGauge.SliceSpinFrame
public import GibbsMeasure.Model.AbelianGauge.CrossingSpinFrame

/-!
# Coordinate estimates on the source slice boundaries

The original Pauli mixed trace, local realization norms, curvature characters,
and positive-law Schatten estimates combine on the original rectangular fibres.
The geometric transport of arbitrary box placements remains the P5 item recorded
in the CX7 lane report; it is not asserted by this analytic estimate.
-/

@[expose] public section

noncomputable section
open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm Complex
  BoundedContinuousFunction RandomField
open scoped ENNReal InnerProductSpace Kronecker
namespace AbelianGauge
local notation "spin" => (Fin 2 ⊕ Fin 2)

variable
    {T α : Type*} [AddCommGroup T] [DecidableEq T] [Fintype T]
    [Fintype α]
    (τ : T) (m : Fin 2 → ℕ) [∀ i, NeZero (m i)] {r q : ℝ} [Fact (0 < r)]
    (hrq : r * q = 2 * Real.pi) (t₀ : T) {steps : ℕ}
    (e : Fin (steps + 2) ≃ T) (he : ∀ i, e (finRotate (steps + 2) i) + τ = e i)
    (χ : Set.powersetCard (Fin 2) 1 → ℤ)
    (w : Fin 4 → ℝ) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3))
    (ρ mass : ℝ) (hρ : |ρ| ≤ 1)
    [LinearOrder (((T × (∀ i, ZMod (m i))) × SignedPerm (Fin 3)) × spin)]
    {J S : α → Type*} [∀ a, Fintype (J a)] [∀ a, Fintype (S a)]
    [∀ a, DecidableEq (S a)]
    [∀ a, LinearOrder (J a × Fin 2 × spin)]
    (timeOf : α → T) (primed : α → Prop) [DecidablePred primed]
    (cl : ∀ a, J a ↪ SlabLabel 2 (∀ i : Fin 2, ZMod (m i)))
    (hc : ∀ a j, (cl a j).2.1.right⁻¹ 0 = 0)
    (hdcl : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ x y, cl a x ≠ cl b y)
    (yJ : ∀ a, J a → Fin 2 → ℤ)
    (hcl : ∀ a j, (cl a j).1 = Fintype.linearCombination ℤ (torusSteps m) (yJ a j))
    (L : ∀ a, S a → (Fin 2 → ℤ) × Fin 2)
    (hL : ∀ a, Function.Injective fun σ ↦ (linkEquiv
      (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1))
    (hdL : ∀ a b, timeOf a = timeOf b → a ≠ b → ∀ σ υ,
      (linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L a σ).1, (L a σ).2) :
        CubicalCell (∀ i : Fin 2, ZMod (m i)) (Fin 2) 1) ≠
      linkEquiv (Fintype.linearCombination ℤ (torusSteps m) (L b υ).1, (L b υ).2))
    (lo hi : α → Fin 2 → ℤ)
    (hfree : ∀ time, ∃ σ₀ : CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2,
      ∀ a, timeOf a = time → ∀ σ ∈ boxCells coordFrame (lo a) (hi a) 2,
        (⟨Fintype.linearCombination ℤ (torusSteps m) σ.site, σ.dirs⟩ :
          CubicalCell (∀ i, ZMod (m i)) (Fin 2) 2) ≠ σ₀)
    (x : ∀ a, Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))))
    (hx : ∀ a, x a ∈ localWeylAlgebra 0 q
      (fun v : J a × Fin 2 × spin ↦ vertexEquiv (yJ a v.1)) modeCharge
      (fun σ ↦ linkEquiv (L a σ)))
    (β : CubicalCell (T × (∀ i : Fin 2, ZMod (m i))) (Fin 3) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass
      (Finset (SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2))]
    [∀ j : Fin 3, MeasurableSpace (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]
    [∀ j : Fin 3, MeasurableSingletonClass (Finset
      {z : SlabIndex spin 2 (∀ i : Fin 2, ZMod (m i)) ×ₗ Fin 2 //
        (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = j})]


include τ m hrq t₀ e he χ w hw0 hwl ρ mass hρ
  timeOf primed cl hc hdcl yJ hcl L hL hdL lo hi hfree x hx β

/-- The analytic insertion estimate with the source local operators and curvature
characters on the original Pauli link-crossing space. The support premises are
geometric data, with the same local lifts as the mixed trace. -/
theorem norm_integral_mixedTrace_pauli_boundary_le :
    let ev : spin → ℝ := Sum.elim
      (fun i ↦ if i = 0 then 1 else -1) (fun i ↦ if i = 0 then -1 else 1)
    let t' := fun time ↦ ((e.symm 0).val : ℤ) - (e.symm time).val
    let l := fun time ↦ (Finset.univ : Finset {a // timeOf a = time}).toList.map Subtype.val
    let t := fun a ↦ if primed a then (1 / 8 : ℝ) else 1 / 4
    let hr : 0 < r := Fact.out
    let εspin : spin → ℤˣ := fun σ ↦ if ev σ = 1 then 1 else -1
    let hq : q ≠ 0 := by
      intro h
      exact (mul_ne_zero two_ne_zero Real.pi_ne_zero) (hrq.symm.trans (by rw [h, mul_zero]))
    let background := exists_linkField_eq_slabBackground_cubicBackground
      (T := T) (n := 1) (r := r) τ m hr.ne' t₀ χ
    let β₀ : Configuration (timeSteps τ (torusSteps m)) r 1 := background.choose
    let ht : ∀ a, 0 < t a := by
      intro a
      dsimp [t]
      split_ifs <;> norm_num
    let family := exists_regularizedKernels_localWeylFamily
      (J := J) (S := S) (n := 2) (q := q) hq yJ L t ht x hx
    let kr := family.choose
    let SourceSupport : Prop :=
      (∀ time a σ,
        let low := Fin.cons (2 * t' time - 1) (lo a)
        let high := Fin.cons (2 * t' time + 3) (hi a)
        linkEquiv (Fin.cons (t' time + 1) (L a σ).1, (L a σ).2.succ) ∈
          boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) (L a σ).1, (L a σ).2.succ) ∈
          boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) (L a σ).1, 0) ∈ boxCells coordFrame low high 1 ∧
      linkEquiv (Fin.cons (t' time) ((L a σ).1 + Pi.single (L a σ).2 1), 0) ∈
          boxCells coordFrame low high 1) ∧
      (∀ time a j, linkEquiv (Fin.cons (t' time) (yJ a j), 0) ∈
      boxCells coordFrame (Fin.cons (2 * t' time - 1) (lo a))
        (Fin.cons (2 * t' time + 3) (hi a)) 1)
    SourceSupport →
    ‖∫ c : Configuration (timeSteps τ (torusSteps m)) r 1,
      (Real.exp (-(∑ σ, fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ ^ 2) / 2) : ℂ) *
        Complex.exp ((∑ σ, β σ *
          fieldStrength (timeSteps τ (torusSteps m)) r 1 c σ : ℝ) * Complex.I) *
        berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
          (chamberDirac (timeHom τ (torusSteps m))
            (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ mass
            (slabBackground (cubicBackground m χ) t₀ * linkField c))) *
          (List.ofFn fun i ↦ ((l (e i)).map fun a ↦ liftRead (timeHom τ (torusSteps m))
            (latticeInsKernel (timeHom τ (torusSteps m)) (fun j ↦ lowerChamber (e i) (cl a j))
              (fun _ ↦ Fin.last 3)
              (hadamardUnitaryDouble : Matrix spin spin ℂ) εspin w ρ q
                (t' (e i)) (L a) (yJ a) (kr a))
                (c + β₀)).prod).prod)‖ ≤
      (2 : ℝ) ^ ((∑ a ∈ Finset.univ.filter primed, Fintype.card (S a) : ℕ) / 2 : ℝ) *
        (∏ a, ‖x a‖) *
          ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
            (slabBackground (cubicBackground m χ) t₀) c := by
  intro ev t' l t hr εspin hq background β₀ ht family kr SourceSupport hsupport
  let γ : Fin 3 → Matrix spin spin ℂ :=
    fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)
  let hev : ∀ σ, ev σ = 1 ∨ ev σ = -1 := by
    rintro (i | i) <;> fin_cases i <;> simp [ev]
  let Y := ∀ i : Fin 2, ZMod (m i)
  let φ := Fintype.linearCombination ℤ (torusSteps m)
  let links := fun a σ ↦ (linkEquiv (φ (L a σ).1, (L a σ).2) :
    CubicalCell Y (Fin 2) (0 + 1))
  let Sprim := fun time ↦ Finset.univ.filter fun b ↦
    ∃ a, timeOf a = time ∧ primed a ∧ ∃ σ, links a σ = b
  let d := fun z : SlabIndex spin 2 Y ×ₗ Fin 2 ↦
    I * (ev (slabLabel (ofLex z).1).2 : ℂ)
  let Nbase : Configuration (torusSteps m) r (0 + 1) →
      Matrix (Finset (SlabIndex spin 2 Y ×ₗ Fin 2))
        (Finset (SlabIndex spin 2 Y ×ₗ Fin 2)) ℂ :=
    slabMatrix τ (torusSteps m) γ w ρ mass ev 1
  let N₀ := fun c : Configuration (torusSteps m) r (0 + 1) ↦
    (fockWeight d)ᴴ * Nbase c
  let hev2 : ∀ σ, ev σ ^ 2 = 1 := by
    intro σ
    rcases hev σ with h | h <;> rw [h] <;> norm_num
  let hd : ∀ z, d z ∈ unitary ℂ := fun _ ↦ crossingPhase_mem_unitary hev2 _
  let hNbase : ∀ i j, Measurable fun c : Configuration (torusSteps m) r (0 + 1) ↦
      Nbase c i j := by
    with_reducible_and_instances
      exact measurable_slabMatrix_apply (r := r) τ (torusSteps m) γ w ρ mass ev 1
  let hNCbase := (exists_norm_slabMatrix_le (r := r) τ (torusSteps m)
    γ w ρ mass ev 1).choose_spec
  let hN₀ : ∀ i j, Measurable fun c ↦ N₀ c i j := by
    intro i j
    simp only [N₀, conjTranspose_fockWeight]
    simp only [fockWeight, Matrix.diagonal_mul]
    exact (hNbase i j).const_mul _
  let hNC₀ : ∀ c i j, ‖N₀ c i j‖ ≤
      (exists_norm_slabMatrix_le (r := r) τ (torusSteps m) γ w ρ mass ev 1).choose := by
    intro c i j
    have hprod : ‖∏ z ∈ i, star (d z)‖ = 1 := by
      rw [norm_prod]
      simp only [norm_star, CStarRing.norm_of_mem_unitary (hd _), Finset.prod_const_one]
    simp only [N₀, conjTranspose_fockWeight]
    simpa only [fockWeight, Matrix.diagonal_mul, Pi.star_apply, norm_mul,
      hprod, one_mul] using hNCbase c i j
  let Modes := SlabIndex spin 2 Y ×ₗ Fin 2
  let PL := fun z : Modes ↦ (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = 0
  let PS := fun z : Modes ↦ (slabLabel (ofLex z).1).1.2.1.right⁻¹ 0 = Fin.last 2
  let JL := Finset {z // PL z}
  let JS := Finset {z // PS z}
  let embL := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (0 : Fin 3)
  let embS := slabBoundaryOccupationEmbedding (s := spin) (Y := Y) (Fin.last 2)
  let emb := fun a ↦ Function.Embedding.codRestrict {z | PL z}
    (revLinkModeEmb (s := spin) (cl a)) (revLinkModeEmb_mem_link_boundary (cl a) (hc a))
  let H := ↥(Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JL))
  let HS := ↥(Lp ℂ 2 (sliceMeasure (torusSteps m) r (0 + 1) JS))
  let Op := H →L[ℂ] H
  let M₀ : HS →L[ℂ] H := sliceMagneticOp (k := 0) Fact.out 0
    (fun i j ↦ hN₀ (embL i) (embS j)) (fun c i j ↦ hNC₀ c (embL i) (embS j))
  let R := fun time a (z :
    Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin))) 2
        (volume : Measure (EuclideanSpace ℝ (S a)))) ↦
    show Op from sliceRealisation (k := 0) (torusSteps m)
    {z // PL z} Fact.out φ (fun σ ↦ linkEquiv (L a σ))
    (emb a) q
    (Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin)))
      (linkRead 1 (fun σ ↦ linkEquiv (L a σ)) fun b ↦ temporalSlice time β ⟨φ b.site, b.dirs⟩) *
      z * Lp.weyl (EuclideanSpace ℂ (Finset (J a × Fin 2 × spin)))
        (-linkRead 1 (fun σ ↦ linkEquiv (L a σ)) fun b ↦
          temporalSlice time β ⟨φ b.site, b.dirs⟩))
  let covariance' := fun time ↦ Matrix.diagonal fun b ↦
    if b ∈ Sprim time then (1 / 4 : ℝ) else 1 / 2
  let root : T → Op := fun time ↦ sliceGaussianRoot Fact.out (covariance' time)
    (WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * temporalSlice time β b)
    (slabCharge spin ∘ embL)
  let B : T → Op := fun time ↦ ((l time).map fun a ↦ R time a (x a)).prod
  let U : T → HS →L[ℂ] HS := fun time ↦ Lp.mulOfMemLpTop 2
    (sliceMeasure (torusSteps m) r (0 + 1) JS)
    (fun p ↦ char (Finsupp.equivFunOnFinite.symm (spatialSlice time β))
      (fieldStrength (torusSteps m) r (0 + 1) p.1))
    (memLp_top_char_fieldStrength _ _)
  obtain ⟨η, _, ⟨vI⟩⟩ := exists_countable_hilbertBasis_slice
    (e := torusSteps m) (k := 0 + 1) (I := JL) hr
  obtain ⟨ν, _, ⟨vS⟩⟩ := exists_countable_hilbertBasis_slice
    (e := torusSteps m) (k := 0 + 1) (I := JS) hr
  have htrace := integral_mixedTrace_pauli_boundary τ m hrq t₀ e he χ w hw0 hwl
    ρ mass hρ timeOf primed cl hc hdcl yJ hcl L hL hdL lo hi hfree x hx β vI hsupport
  have hφ : ∀ z i, φ (z + Pi.single i 1) = φ z + torusSteps m i := by
    intro z i
    simp only [φ, map_add, Fintype.linearCombination_apply_single, one_smul]
  have hB (time : T) : ‖B time‖ ≤ ∏ a : {a // timeOf a = time}, ‖x a.val‖ := by
    have hb := norm_list_prod_sliceRealisation_conj_le (e := torusSteps m) (k := 0)
      (K := {z : Modes // PL z})
      hr φ hφ hrq (fun a σ ↦ linkEquiv (L a σ)) hL emb
      (fun a v ↦ vertexEquiv (yJ a v.1)) (fun _ ↦ modeCharge) x hx
      (fun a ↦ linkRead 1 (fun σ ↦ linkEquiv (L a σ)) fun b ↦
        temporalSlice time β ⟨φ b.site, b.dirs⟩) (l time)
    simpa only [B, R, l, List.map_map, Function.comp_def, Finset.prod_map_toList] using hb
  have hU (time : T) : ‖U time‖ ≤ 1 :=
    Lp.norm_mulOfMemLpTop_le (memLp_top_char_fieldStrength _ _) zero_le_one
      (ae_of_all _ fun _ ↦ (RandomField.norm_char_apply _ _).le)
  have hcov (time : T) : (covariance' time).PosDef :=
    Matrix.PosDef.diagonal fun _ ↦ by split_ifs <;> norm_num
  have hcycle := norm_tsum_inner_sliceGaussianRoot_cycle_le
    (e := torusSteps m) (k := 0) hr (fun i ↦ covariance' (e i)) (fun i ↦ hcov (e i))
    (fun i ↦ WithLp.toLp 2 fun b ↦ -(2 * Real.pi)⁻¹ * temporalSlice (e i) β b)
    (slabCharge spin ∘ embL) 0
    (fun i j ↦ hN₀ (embL i) (embS j)) (fun c i j ↦ hNC₀ c (embL i) (embS j))
    (fun i ↦ B (e i)) (fun i ↦ U (e i)) vI vS
  have hletters : (∏ i, (‖B (e i)‖ * ‖U (e i)‖)) ≤ ∏ a, ‖x a‖ := by
    calc
      _ ≤ ∏ i, ∏ a : {a // timeOf a = e i}, ‖x a.val‖ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
          fun i _ ↦ (mul_le_mul_of_nonneg_left (hU _) (norm_nonneg _)).trans
            (by simpa only [mul_one] using hB (e i))
      _ = ∏ time, ∏ a : {a // timeOf a = time}, ‖x a.val‖ :=
        e.prod_comp (fun time ↦ ∏ a : {a // timeOf a = time}, ‖x a.val‖)
      _ = _ := Fintype.prod_fiberwise timeOf fun a ↦ ‖x a‖
  have hcard (time : T) :
      (Sprim time).card = ∑ a ∈ Finset.univ.filter
        (fun a ↦ timeOf a = time ∧ primed a), Fintype.card (S a) := by
    classical
    let selected := Finset.univ.filter fun a ↦ timeOf a = time ∧ primed a
    have hset : Sprim time = selected.biUnion
        (fun a ↦ Finset.univ.image (links a)) := by
      ext b
      simp only [Sprim, selected, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨a, ha, hp, σ, hσ⟩
        exact ⟨a, ⟨ha, hp⟩, σ, hσ⟩
      · rintro ⟨a, ⟨ha, hp⟩, σ, hσ⟩
        exact ⟨a, ha, hp, σ, hσ⟩
    have hdis : (selected : Set α).PairwiseDisjoint
        (fun a ↦ Finset.univ.image (links a)) := by
      intro a ha b hb hab
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨σ, _, hσ⟩ := Finset.mem_image.mp hz
      obtain ⟨υ, _, hυ⟩ := Finset.mem_image.mp hz'
      exact hdL a b ((Finset.mem_filter.mp ha).2.1.trans
        (Finset.mem_filter.mp hb).2.1.symm) hab σ υ (hσ.trans hυ.symm)
    rw [hset, Finset.card_biUnion hdis]
    exact Finset.sum_congr rfl fun a _ ↦
      (Finset.card_image_of_injective _ (hL a)).trans (Finset.card_univ)
  have hcards : (∑ i, (Sprim (e i)).card) =
      ∑ a ∈ Finset.univ.filter primed, Fintype.card (S a) := by
    rw [e.sum_comp (fun time ↦ (Sprim time).card)]
    simp_rw [hcard, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    by_cases hp : primed a
    · simp only [hp, and_true, ite_true]
      simpa only [ite_eq_left rfl, ite_true] using
        (Finset.sum_eq_single (f := fun time ↦
          if timeOf a = time then Fintype.card (S a) else 0) (timeOf a)
          (fun time _ ht ↦ by rw [ite_eq_right (Ne.symm ht)]) (by simp))
    · simp only [hp, and_false, ite_false, Finset.sum_const_zero]
  have hproduct := prod_schattenNorm_varianceTransfer_pauli_boundary_le
    τ m hr t₀ e he χ w hw0 hwl ρ mass hρ (fun i ↦ Sprim (e i))
    (fun i ↦ temporalSlice (e i) β)
  dsimp only at hcycle hproduct
  have hword := hcycle.trans (mul_le_mul_of_nonneg_right hletters
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
  have hbound := hword.trans (mul_le_mul_of_nonneg_left hproduct
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  have hbound' := hbound.trans_eq (congrArg (fun N : ℕ ↦
    (∏ a, ‖x a‖) * ((2 : ℝ) ^ ((N : ℝ) / 2) *
      ((2 * Real.pi) ^ Fintype.card (T × Y))⁻¹ *
        ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
          (slabBackground (cubicBackground m χ) t₀) c)) hcards)
  let V : ℝ := (2 * Real.pi) ^ Fintype.card (T × Y)
  let P : ℝ := ∏ a, ‖x a‖
  let C : ℝ := (2 : ℝ) ^
    ((∑ a ∈ Finset.univ.filter primed, Fintype.card (S a) : ℕ) / 2 : ℝ)
  let Z : ℝ := ∫ c, photonFermionWeight (r := r) (timeHom τ (torusSteps m)) pauli w ρ mass
    (slabBackground (cubicBackground m χ) t₀) c
  have hV0 : 0 ≤ V := pow_nonneg Real.two_pi_pos.le _
  have hV : V ≠ 0 := pow_ne_zero _ Real.two_pi_pos.ne'
  have hscalar : V * (P * (C * V⁻¹ * Z)) = C * P * Z := by
    calc
      _ = (V * V⁻¹) * (C * P * Z) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hV, one_mul]
  have hscaled := (mul_le_mul_of_nonneg_left hbound' hV0).trans_eq hscalar
  have hnorm_mul (z : ℂ) : ‖(V : ℂ) * z‖ = V * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hV0]
  refine (congrArg norm htrace).le.trans ?_
  with_reducible_and_instances
    exact (hnorm_mul _).le.trans hscaled

end AbelianGauge
