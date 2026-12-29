/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionLevel
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionKernel
public import GibbsMeasure.Model.LatticeGauge.BlockSumAverage
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColour

/-!
# The linear part of the averages of gauge transformations on every level

T. Bałaban, CMP 98 (1985), (211)–(213); CMP 99 (1985), 389, (3.19): the restrictions CMP 99a
(1.29) constrain the averages `(R₀u)‾^j` of a gauge transformation one level at a time
(`finestGaugeTransformAverage`). Their linear part at the trivial gauge transformation is, on the
level `i ≤ K` of the tower with finest level `K`,

  `Q′_{K-i}(V) = q(V (i + 1)) ∘ ⋯ ∘ q(V K)` (`finestGaugeAverageLinear`),

`q = gaugeAverageLinear` the linear average of CMP 98 (211) at the background of its level.

* `hasFDerivAt_finestGaugeTransformAverage_of_eq_one`: if `w_{e₀} = 1` and `e ↦ w_e` has
  derivative `D` at `e₀`, the average on level `i` has derivative `Q′_{K-i}(V) D`;
* `finestGaugeAverageLinear_zero_eq_iterGaugeAverageLinear`: at the backgrounds of the averaged
  fields of a unitary field `U` (`levelField`), on level `0` it is `iterGaugeAverageLinear`;
* `finestGaugeAverageLinear_axialWord_apply`: with Bałaban's contours `F_n = {axialWord o n}`, at
  those backgrounds, on every level `i ≤ K`,
  `(Q′_{K-i} μ)(z) = ∑_{x ∈ B^{K-i}(z)} L^{-(K-i) d} U(Γ^{(K-i)}_{z,x}) μ(x) U(Γ^{(K-i)}_{z,x})⋆`,
  `U(Γ^{(K-i)}_{z,x}) = averageFrame A L N K o U (K - i) x` the contour variable of depth `K - i`
  of a background that need not be flat;
* `Multiscale.finestGaugeAverageLinear_layer_apply`: on the level `K - j` of a cell `c` of layer
  `j`, that kernel is `Multiscale.gaugeAverageKernel … c x`.

For every contour family, `towerGaugeAverage_toLp_eq_sum_contourFrame` identifies the physical
self-adjoint average in trace-orthonormal coordinates. The adjoint representation acts on the
transports of the original background tower before the contour mean is taken.
`Multiscale.towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec` gives the exact cell row and
its mean normalization, without commuting the adjoint representation with nonlinear averaging.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {F : (ι → ℤ) → Finset (List (ι × Bool))} {L N : ℕ} [NeZero L] [NeZero N]

/-! ### The linear average from the finest level -/

section Linear

variable {K : ℕ}

variable (F L N K) in
/-- **The linear average of gauge transformations from the finest level `K` to the level `i`**
(CMP 98 (211)–(212)) at the backgrounds `V j` of the levels: the identity on the finest level,
below it the linear average `gaugeAverageLinear` at the background `V (i + 1)` of the linear
average on the level `i + 1`; `0` above the finest level. -/
noncomputable def finestGaugeAverageLinear
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ) (i : ℕ) :
    ((ι → ZMod (towerSize L N K)) → A) →L[ℂ] ((ι → ZMod (towerSize L N i)) → A) :=
  if i < K then
    (gaugeAverageLinear F L (towerSize L N i) (V (i + 1))).comp
      (finestGaugeAverageLinear V (i + 1))
  else if h : K = i then
    cast (congrArg (fun a ↦ ((ι → ZMod (towerSize L N K)) → A) →L[ℂ]
      ((ι → ZMod (towerSize L N a)) → A)) h) (ContinuousLinearMap.id ℂ _)
  else 0
termination_by K - i
decreasing_by omega

variable (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ)

/-- **On the finest level the linear average is the identity.** -/
@[simp]
theorem finestGaugeAverageLinear_self :
    finestGaugeAverageLinear F L N K V K = ContinuousLinearMap.id ℂ _ := by
  rw [finestGaugeAverageLinear, ite_eq_right (lt_irrefl K), dite_eq_left rfl]
  rfl

/-- **The linear averages are consistent along the tower** (CMP 98 (212)): below the finest
level, the linear average on the level `i` is the linear average at the background `V (i + 1)`
of the linear average on the level `i + 1`. -/
theorem finestGaugeAverageLinear_succ {i : ℕ} (hi : i + 1 ≤ K) :
    finestGaugeAverageLinear F L N K V i =
      (gaugeAverageLinear F L (towerSize L N i) (V (i + 1))).comp
        (finestGaugeAverageLinear F L N K V (i + 1)) := by
  rw [finestGaugeAverageLinear, ite_eq_left (by omega)]

/-- Above the finest level the linear average is `0`. -/
theorem finestGaugeAverageLinear_of_lt {i : ℕ} (hi : K < i) :
    finestGaugeAverageLinear F L N K V i = 0 := by
  rw [finestGaugeAverageLinear, ite_eq_right (by omega), dite_eq_right (by omega)]

/-- **The finest step innermost**: for the tower with finest level `K + 1`, the linear average on
a level `i ≤ K` is that of the tower with finest level `K` after the linear average at the
background `V (K + 1)`. -/
theorem finestGaugeAverageLinear_succ_finest {i : ℕ} (hi : i ≤ K) :
    finestGaugeAverageLinear F L N (K + 1) V i =
      (finestGaugeAverageLinear F L N K V i).comp
        (gaugeAverageLinear F L (towerSize L N K) (V (K + 1))) := by
  obtain ⟨m, hm⟩ : ∃ m, i + m = K := ⟨K - i, by omega⟩
  clear hi
  induction m generalizing i with
  | zero =>
    obtain rfl : i = K := by omega
    rw [finestGaugeAverageLinear_succ V (le_refl _), finestGaugeAverageLinear_self,
      finestGaugeAverageLinear_self]
    exact ContinuousLinearMap.ext fun _ ↦ rfl
  | succ m ih =>
    rw [finestGaugeAverageLinear_succ V (by omega : i + 1 ≤ K + 1), ih (by omega),
      finestGaugeAverageLinear_succ V (by omega : i + 1 ≤ K)]
    rfl

/-- **The derivative of the averages on every level at the trivial gauge transformation**
(CMP 98 (211)–(212)): if `w_{e₀} = 1` and `e ↦ w_e` has derivative `D` at `e₀`, then the average
of `w_e` on the level `i` has derivative `Q′_{K-i}(V) D` at `e₀`. -/
theorem hasFDerivAt_finestGaugeTransformAverage_of_eq_one (hF : IsContourChoice F)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {w : E → (ι → ZMod (towerSize L N K)) → Aˣ} {e₀ : E} (hw1 : w e₀ = 1)
    {D : E →L[ℂ] ((ι → ZMod (towerSize L N K)) → A)}
    (hw : HasFDerivAt (fun e x ↦ (w e x : A)) D e₀) (i : ℕ) :
    HasFDerivAt (fun e z ↦ (finestGaugeTransformAverage F L N K V i (w e) z : A))
      ((finestGaugeAverageLinear F L N K V i).comp D) e₀ := by
  rcases lt_or_ge K i with hKi | hiK
  · have hc : (fun e z ↦ (finestGaugeTransformAverage F L N K V i (w e) z : A)) =
        fun _ _ ↦ 1 := by
      funext e z
      rw [finestGaugeTransformAverage, dite_eq_right (by omega)]
      rfl
    rw [hc, finestGaugeAverageLinear_of_lt V hKi, ContinuousLinearMap.zero_comp]
    exact hasFDerivAt_const _ _
  · obtain ⟨m, hm⟩ : ∃ m, i + m = K := ⟨K - i, by omega⟩
    clear hiK
    induction m generalizing i with
    | zero =>
      obtain rfl : i = K := by omega
      simp only [finestGaugeTransformAverage_self, finestGaugeAverageLinear_self,
        ContinuousLinearMap.id_comp]
      exact hw
    | succ m ih =>
      have h1 : finestGaugeTransformAverage F L N K V (i + 1) (w e₀) = 1 := by
        rw [hw1, finestGaugeTransformAverage_one]
      have h₂ := hasFDerivAt_gaugeTransformAverage_of_eq_one (F := F) (L := L)
        (N := towerSize L N i) (e₀ := e₀)
        (w := fun e ↦ finestGaugeTransformAverage F L N K V (i + 1) (w e)) hF (V (i + 1)) h1
        (ih (i + 1) (by omega))
      simp only [finestGaugeTransformAverage_succ V (by omega : i + 1 ≤ K),
        finestGaugeAverageLinear_succ V (by omega : i + 1 ≤ K)]
      exact h₂.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

end Linear

/-! ### The identification with the tower of CMP 98 Proposition 10 -/

section Identification

omit [NeZero L] [NeZero N] in
/-- **The witness of the backgrounds of the averaged fields**: on a level `j ≤ K` the averaged
field indexed by a natural number is `levelField`, so `V j = Unitary.toUnits ∘ levelFieldN A L N K
U j` satisfies the hypothesis on `V` of the identifications below. -/
theorem levelFieldN_val {K : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (j : Fin (K + 1)) : levelFieldN A L N K U j = levelField A L N K U j := by
  rw [levelFieldN, dite_eq_left j.isLt]

/-- **On the level `0` the linear average is `iterGaugeAverageLinear`** at the backgrounds of
the averaged fields of a unitary field `U` on the finest level `K` (`levelField`): the linear part
of the tower of CMP 98 Proposition 10 (`hasFDerivAt_iterGaugeTransformAverage_of_eq_one`). -/
theorem finestGaugeAverageLinear_zero_eq_iterGaugeAverageLinear :
    ∀ {K : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ),
      (∀ j : Fin (K + 1), V j = Unitary.toUnits ∘ levelField A L N K U j) →
      finestGaugeAverageLinear F L N K V 0 = iterGaugeAverageLinear A F L N K U
  | 0, _, V, _ => finestGaugeAverageLinear_self V
  | K + 1, U, V, hV => by
    have hU : V (K + 1) = Unitary.toUnits ∘ U := by
      have h := hV (Fin.last (K + 1))
      rw [levelField_last] at h
      exact h
    rw [finestGaugeAverageLinear_succ_finest V (Nat.zero_le K), hU,
      finestGaugeAverageLinear_zero_eq_iterGaugeAverageLinear
        (torusBlockAverageMap L (towerSize L N K) U) V fun j ↦ (hV j.castSucc).trans
          (congrArg (Unitary.toUnits ∘ ·) (levelField_succ_castSucc K U j))]
    rfl

end Identification

/-! ### The kernel on every level -/

section Kernel

variable (o : List ι)

/-- The sum over the sites of the finest level whose site of the finest level is `z`. -/
theorem sum_filter_towerIndex_self {M : Type*} [AddCommMonoid M] {K : ℕ}
    (f : (ι → ZMod (towerSize L N K)) → M) (z : ι → ZMod (towerSize L N K)) :
    ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K K x = z), f x = f z := by
  rw [sum_filter]
  simp [towerIndex_self]

/-- **The linear average on every level is the gauge-average kernel** (CMP 98 (212)–(213),
CMP 99 (3.19)): with Bałaban's contours `F_n = {axialWord o n}`, at the backgrounds of the
averaged fields of a unitary field `U` on the finest level `K`, on the level `i ≤ K`
`(Q′_{K-i} μ)(z) = ∑_{x ∈ B^{K-i}(z)} L^{-(K-i) d} U(Γ^{(K-i)}_{z,x}) μ(x) U(Γ^{(K-i)}_{z,x})⋆`,
`U(Γ^{(K-i)}_{z,x}) = averageFrame A L N K o U (K - i) x` the contour variable of depth `K - i`,
`B^{K-i}(z)` the sites of the finest level whose site of the level `i` is `z`. -/
theorem finestGaugeAverageLinear_axialWord_apply (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) :
    ∀ {K : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → Aˣ),
      (∀ j : Fin (K + 1), V j = Unitary.toUnits ∘ levelField A L N K U j) →
      ∀ {i : ℕ}, i ≤ K → ∀ (μ : (ι → ZMod (towerSize L N K)) → A)
        (z : ι → ZMod (towerSize L N i)),
        finestGaugeAverageLinear (fun n ↦ ({axialWord o n} : Finset (List (ι × Bool)))) L N K
            V i μ z =
          ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K i x = z),
            ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ •
              ((averageFrame A L N K o U (K - i) x : A) * μ x *
                star (averageFrame A L N K o U (K - i) x : A)) := by
  intro K
  induction K with
  | zero =>
    intro U V _ i hi μ z
    obtain rfl : i = 0 := by omega
    rw [finestGaugeAverageLinear_self, sum_filter_towerIndex_self]
    simp only [Nat.sub_self, mul_zero, pow_zero, inv_one, one_smul, averageFrame_zero,
      OneMemClass.coe_one, one_mul, mul_one, star_one]
    rfl
  | succ K ih =>
    intro U V hV i hi μ z
    rcases Nat.lt_or_ge K i with hKi | hiK
    · obtain rfl : i = K + 1 := by omega
      rw [finestGaugeAverageLinear_self, sum_filter_towerIndex_self]
      simp only [Nat.sub_self, mul_zero, pow_zero, inv_one, one_smul, averageFrame_zero,
        OneMemClass.coe_one, one_mul, mul_one, star_one]
      rfl
    have hU : V (K + 1) = Unitary.toUnits ∘ U := by
      have h := hV (Fin.last (K + 1))
      rw [levelField_last] at h
      exact h
    set U' := torusBlockAverageMap L (towerSize L N K) U with hU'
    rw [finestGaugeAverageLinear_succ_finest V hiK, hU]
    change finestGaugeAverageLinear _ L N K V i (gaugeAverageLinear
      (fun n ↦ ({axialWord o n} : Finset (List (ι × Bool)))) L (towerSize L N K)
        (Unitary.toUnits ∘ U) μ) z = _
    rw [ih U' V (fun j ↦ (hV j.castSucc).trans
        (congrArg (Unitary.toUnits ∘ ·) (levelField_succ_castSucc K U j))) hiK]
    refine (sum_gaugeAverageLinear_axialWord_eq o ho ho' (M := towerSize L N K) U μ
      (averageFrame A L N K o U' (K - i)) (fun x' ↦ towerIndex L N K i x' = z) _).trans ?_
    have hw : ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * ((L : ℝ) ^ Fintype.card ι)⁻¹ =
        ((L : ℝ) ^ (Fintype.card ι * (K + 1 - i)))⁻¹ := by
      rw [← mul_inv, ← pow_add, show K + 1 - i = K - i + 1 by omega, mul_add, mul_one]
    have hfil : univ.filter (fun x : ι → ZMod (towerSize L N (K + 1)) ↦
          towerIndex L N K i (torusBlockIndex L (towerSize L N K) x) = z) =
        univ.filter (fun x ↦ towerIndex L N (K + 1) i x = z) :=
      filter_congr fun x _ ↦ by rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hiK x]
    refine sum_congr hfil fun x _ ↦ ?_
    · rw [hw, show K + 1 - i = K - i + 1 by omega,
        averageFrame_succ_tower o K U (Nat.sub_le K i) x, averageStep_succ_self o K U x]
      rfl

end Kernel

section Physical

variable {K : ℕ}

/-- The real physical tower average is the restriction of the complex linear average at every
level, for every contour family. Both use the original background tower. -/
theorem coe_towerGaugeAverage
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i ≤ K) (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (z : ι → ZMod (towerSize L N i)) :
    (towerGaugeAverage F U i ω z : A) =
      finestGaugeAverageLinear F L N K
        (fun j ↦ Unitary.toUnits ∘ levelFieldN A L N K U j) i (fun x ↦ (ω x : A)) z := by
  induction hi using Nat.decreasingInduction with
  | self => rw [towerGaugeAverage_self, finestGaugeAverageLinear_self]; rfl
  | of_succ i hi ih =>
    rw [towerGaugeAverage_apply_of_lt F U hi, finestGaugeAverageLinear_succ _ (by omega)]
    refine (coe_stepGaugeAverage F _ _ z).trans ?_
    change gaugeAverageLinear F L (towerSize L N i)
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) _ z =
      gaugeAverageLinear F L (towerSize L N i)
        (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) _ z
    exact congrArg (fun f ↦ gaugeAverageLinear F L (towerSize L N i)
      (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1)) f z) (funext ih)




section Representation

variable {B : Type*} [CStarAlgebra B] (ρ : unitary A → unitary B)

/-- Re-rooting a represented contour step keeps the original averaged background. -/
theorem contourStep_succ_of_lt (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A) {i : ℕ}
    (hi : i + 1 ≤ k) (x : ι → ZMod (towerSize L N (k + 1))) :
    contourStep B L N (k + 1) F U i x ρ =
      contourStep B L N k F (torusBlockAverageMap L (towerSize L N k) U) i
        (torusBlockIndex L (towerSize L N k) x) ρ := by
  simp only [contourStep, levelFieldN_succ_of_le k U hi,
    towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_of_succ_le hi) x,
    towerIndex_succ_eq_towerIndex_torusBlockIndex hi x]

/-- The finest represented step averages the transports of the original finest field. -/
theorem contourStep_succ_self (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A)
    (x : ι → ZMod (towerSize L N (k + 1))) :
    contourStep B L N (k + 1) F U k x ρ =
      ((#(F (torusBlockOffset L (towerSize L N k) x)) : ℝ))⁻¹ •
        ∑ Γ ∈ F (torusBlockOffset L (towerSize L N k) x),
          ((ρ (pathHolonomy (Pi.single · 1) U
            (torusBlockCenter L (towerSize L N k)
              (torusBlockIndex L (towerSize L N k) x)) Γ) : unitary B) : B) := by
  simp only [contourStep, levelFieldN_self, towerIndex_self,
    towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl x]

/-- Re-rooting a represented contour frame peels off its finest averaged step. -/
theorem contourFrame_succ_tower (k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → unitary A) {m : ℕ} (hm : m ≤ k)
    (x : ι → ZMod (towerSize L N (k + 1))) :
    contourFrame B L N (k + 1) F U (m + 1) x ρ =
      contourFrame B L N k F (torusBlockAverageMap L (towerSize L N k) U) m
          (torusBlockIndex L (towerSize L N k) x) ρ *
        contourStep B L N (k + 1) F U k x ρ := by
  induction m with
  | zero =>
    rw [contourFrame_succ, contourFrame_zero, contourFrame_zero, mul_one, one_mul]
    congr 1
  | succ m ih =>
    rw [contourFrame_succ, ih (by omega), contourFrame_succ, ← mul_assoc]
    congr 1
    have e : k + 1 - (m + 1 + 1) = k - (m + 1) := by omega
    rw [e]
    exact congrArg (· * _) (contourStep_succ_of_lt ρ k U (by omega) x)

end Representation

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ρ : unitary A → unitary (E →L[ℂ] E)) (f : A →ₗ[ℝ] E)
  (hf : ∀ (u : unitary A) (z : selfAdjoint A),
    f (unitaryConj u z) = (ρ u : E →L[ℂ] E) (f (z : A)))

include hf

/-- Summing a represented coarse field after one physical gauge average combines the two
block sums. The representation is applied to each original transport before averaging. -/
theorem sum_stepGaugeAverage_eq_contourStep (hF : IsContourChoice F) {M : ℕ} [NeZero M]
    (U : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (ω : (ι → ZMod (L * M)) → selfAdjoint A)
    (H : (ι → ZMod M) → E →L[ℂ] E) (P : (ι → ZMod M) → Prop) [DecidablePred P] (w : ℝ) :
    ∑ x' ∈ univ.filter P, w • H x' (f (stepGaugeAverage F L M U ω x' : A)) =
      ∑ x ∈ univ.filter (fun x ↦ P (torusBlockIndex L M x)),
        (w * ((L : ℝ) ^ Fintype.card ι)⁻¹) • H (torusBlockIndex L M x)
          (((#(F (torusBlockOffset L M x)) : ℝ))⁻¹ •
            ∑ Γ ∈ F (torusBlockOffset L M x),
              (ρ (pathHolonomy (Pi.single · 1) U
                (torusBlockCenter L M (torusBlockIndex L M x)) Γ) : E →L[ℂ] E)
                  (f (ω x : A))) := by
  classical
  let G : (ι → ZMod (L * M)) → E := fun x ↦
    if P (torusBlockIndex L M x) then
      (w * ((L : ℝ) ^ Fintype.card ι)⁻¹) • H (torusBlockIndex L M x)
        (((#(F (torusBlockOffset L M x)) : ℝ))⁻¹ •
          ∑ Γ ∈ F (torusBlockOffset L M x),
            (ρ (pathHolonomy (Pi.single · 1) U
              (torusBlockCenter L M (torusBlockIndex L M x)) Γ) : E →L[ℂ] E)
                (f (ω x : A)))
    else 0
  rw [sum_filter, sum_filter, ← Abelian.sum_sum_blockOffsets_torusBlockCenter_add]
  refine sum_congr rfl fun x' _ ↦ ?_
  split_ifs with hx'
  · change _ = ∑ n ∈ blockOffsets L, G (torusBlockCenter L M x' + ∑ ν, n ν • Pi.single ν 1)
    change w • H x' (f (contourAverage F L _)) = _
    simp only [contourAverage, map_sum, map_smul, smul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hbox := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) x'
      (mem_blockOffsets.1 hn)
    rw [sum_zsmul_single_one]
    simp only [G, hbox.1, hbox.2, hx', ↓reduceIte]
    simp only [map_sum, ContinuousLinearMap.map_smul_of_tower, smul_sum, smul_smul, mul_assoc]
    refine sum_congr rfl fun Γ hΓ ↦ ?_
    rw [hf, pathEnd_of_mem_contourFamily ((hF n).2 hΓ), sum_zsmul_single_one]
  · refine (sum_eq_zero fun n hn ↦ ?_).symm
    have hbox := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) x'
      (mem_blockOffsets.1 hn)
    rw [sum_zsmul_single_one]
    change G _ = 0
    simp only [G, hbox.1, hx', ↓reduceIte]

end Coordinates

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (ρ : unitary A → unitary (E →L[ℂ] E)) (f : A →ₗ[ℝ] E)
  (hf : ∀ (u : unitary A) (z : selfAdjoint A),
    f (unitaryConj u z) = (ρ u : E →L[ℂ] E) (f (z : A)))

include hf

/-- The physical tower average, after an intertwining linear map, has the represented
contour frame as its coefficient kernel, for every choice of contours. -/
theorem towerGaugeAverage_eq_sum_contourFrame (hF : IsContourChoice F) :
    ∀ {K : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      {i : ℕ}, i ≤ K → ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
        (z : ι → ZMod (towerSize L N i)),
      f (towerGaugeAverage F U i ω z : A) =
        ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K i x = z),
          ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ •
            contourFrame (E →L[ℂ] E) L N K F U (K - i) x ρ (f (ω x : A)) := by
  intro K
  induction K with
  | zero =>
    intro U i hi ω z
    obtain rfl : i = 0 := by omega
    rw [towerGaugeAverage_self, sum_filter_towerIndex_self]
    simp only [Nat.sub_self, mul_zero, pow_zero, inv_one, one_smul, contourFrame_zero,
      one_apply_eq_self, LinearMap.id_apply]
  | succ K ih =>
    intro U i hi ω z
    rcases Nat.lt_or_ge K i with hKi | hiK
    · obtain rfl : i = K + 1 := by omega
      rw [towerGaugeAverage_self, sum_filter_towerIndex_self]
      simp only [Nat.sub_self, mul_zero, pow_zero, inv_one, one_smul, contourFrame_zero,
        one_apply_eq_self, LinearMap.id_apply]
    rw [towerGaugeAverage_succ_eq F K U hiK, ih _ hiK]
    refine (sum_stepGaugeAverage_eq_contourStep ρ f hf hF U ω
      (contourFrame (E →L[ℂ] E) L N K F (torusBlockAverageMap L (towerSize L N K) U) (K - i) · ρ)
      (fun x' ↦ towerIndex L N K i x' = z) _).trans ?_
    have hw : ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * ((L : ℝ) ^ Fintype.card ι)⁻¹ =
        ((L : ℝ) ^ (Fintype.card ι * (K + 1 - i)))⁻¹ := by
      rw [← mul_inv, ← pow_add, show K + 1 - i = K - i + 1 by omega, mul_add, mul_one]
    have hfil : univ.filter (fun x : ι → ZMod (towerSize L N (K + 1)) ↦
          towerIndex L N K i (torusBlockIndex L (towerSize L N K) x) = z) =
        univ.filter (fun x ↦ towerIndex L N (K + 1) i x = z) :=
      filter_congr fun x _ ↦ by rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hiK x]
    refine sum_congr hfil fun x _ ↦ ?_
    rw [hw, show K + 1 - i = K - i + 1 by omega,
      contourFrame_succ_tower ρ K U (Nat.sub_le K i) x, contourStep_succ_self ρ K U x]
    simp only [mul_apply_eq_comp, _root_.smul_apply, _root_.sum_apply]
    rfl

end Coordinates

section AdjointCoordinates

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)

/-- In trace-orthonormal coordinates the physical average uses the adjoint representation
of the original tower's transports, for every contour family and at every level. -/
theorem towerGaugeAverage_toLp_eq_sum_contourFrame (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (hi : i ≤ K) (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (z : ι → ZMod (towerSize L N i)) :
    WithLp.toLp 2 (fun a ↦ (b.repr (towerGaugeAverage F U i ω z) a : ℂ)) =
      ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K i x = z),
        ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ •
          contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U (K - i) x
            (selfAdjoint.adjointColour b τ hτ hb)
              (WithLp.toLp 2 (fun a ↦ (b.repr (ω x) a : ℂ))) := by
  obtain ⟨f, -, -, hcoord⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr b (τ := τ) hb
  have hf (u : unitary A) (z : selfAdjoint A) :
      f (unitaryConj u z) =
        (selfAdjoint.adjointColour b τ hτ hb u :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (f (z : A)) := by
    change f (selfAdjoint.unitaryConjLinear u z : A) = _
    rw [hcoord, hcoord, selfAdjoint.adjointColour_toLp]
  have h := towerGaugeAverage_eq_sum_contourFrame (selfAdjoint.adjointColour b τ hτ hb)
    f.toLinearMap hf hF U hi ω z
  simpa only [ContinuousLinearMap.coe_coe, hcoord] using h

end AdjointCoordinates

end Physical

namespace Multiscale

variable {κ : Type*} [Fintype κ] {K k : ℕ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  (o : List ι)

/-- **The linear average on the level of a cell is the gauge-average kernel of the cell**
(CMP 98 (212)–(213), CMP 99 (3.19)): with Bałaban's contours, at the backgrounds of the averaged
fields of a unitary field `U` on the finest level `K`, on the level `K - j` of a cell `c` of
layer `j = layer k Ω c ≤ K` the linear average has the kernel `gaugeAverageKernel … c x`. -/
theorem finestGaugeAverageLinear_layer_apply (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (V : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι →
      (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)ˣ)
    (hV : ∀ j : Fin (K + 1), V j = Unitary.toUnits ∘ levelField _ L N K U j)
    {c : ι → ZMod (towerSize L N K)} (hc : layer k Ω c ≤ K)
    (μ : (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (z : ι → ZMod (towerSize L N (K - layer k Ω c))) :
    finestGaugeAverageLinear (fun n ↦ ({axialWord o n} : Finset (List (ι × Bool)))) L N K V
        (K - layer k Ω c) μ z =
      ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K (K - layer k Ω c) x = z),
        ((L : ℝ) ^ (Fintype.card ι * layer k Ω c))⁻¹ •
          (gaugeAverageKernel L N K (fun n ↦ {axialWord o n}) k Ω U c x * μ x *
            star (gaugeAverageKernel L N K (fun n ↦ {axialWord o n}) k Ω U c x)) := by
  rw [finestGaugeAverageLinear_axialWord_apply o ho ho' U V hV (Nat.sub_le K _),
    Nat.sub_sub_self hc]
  simp only [gaugeAverageKernel_axialWord]

/-- The cell matrix supplied to the scalar operator is exactly the physical tower average
in trace-orthonormal coordinates, after the displayed conversion from sum to mean. -/
theorem towerGaugeAverage_toLp_eq_cellKernelMatrix_mulVec
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {c : ι → ZMod (towerSize L N K)} (hc : layerCorner L k Ω c = c)
    (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) :
    WithLp.toLp 2 (fun a ↦
      (b.repr (towerGaugeAverage F U (K - layer k Ω c) ω
        (towerIndex L N K (K - layer k Ω c) c)) a : ℂ)) =
      ((L : ℝ) ^ (Fintype.card ι * layer k Ω c))⁻¹ •
        euclideanField (cellKernelMatrix L k Ω
          (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x
            (selfAdjoint.adjointColour b τ hτ hb)) *ᵥ
              (fun p ↦ (b.repr (ω p.1) p.2 : ℂ))) c := by
  have hjK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
  have hcell (x : ι → ZMod (towerSize L N K)) :
      layerCorner L k Ω x = c ↔
        towerIndex L N K (K - layer k Ω c) x = towerIndex L N K (K - layer k Ω c) c := by
    rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc,
      towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self hjK]
  have h := towerGaugeAverage_toLp_eq_sum_contourFrame b τ hτ hb hF U
    (Nat.sub_le K (layer k Ω c)) ω (towerIndex L N K (K - layer k Ω c) c)
  rw [Nat.sub_sub_self hjK, ← smul_sum] at h
  refine h.trans (congrArg
    (fun v : EuclideanSpace ℂ κ ↦ ((L : ℝ) ^ (Fintype.card ι * layer k Ω c))⁻¹ • v) ?_)
  ext a
  change _ = (cellKernelMatrix L k Ω
    (fun c x ↦ gaugeAverageKernel L N K F k Ω U c x
      (selfAdjoint.adjointColour b τ hτ hb)) *ᵥ
        (fun p ↦ (b.repr (ω p.1) p.2 : ℂ))) (c, a)
  rw [cellKernelMatrix_mulVec]
  apply congrArg (fun v : EuclideanSpace ℂ κ ↦ v a)
  refine sum_congr (filter_congr fun x _ ↦ (hcell x).symm) fun x _ ↦ ?_
  rfl

end Multiscale

end LatticeGauge
