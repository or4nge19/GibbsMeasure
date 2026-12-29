/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataUnitary
public import GibbsMeasure.Model.LatticeGauge.LargeField.SeamDomain
public import GibbsMeasure.Model.LatticeGauge.TowerFaceInverse
public import GibbsMeasure.Model.LatticeGauge.SeamLinearisation

/-!
# The mixed data are a submersion on the small-field profile

The exponential perturbation of an `SU(n)` field agrees with the twisted `U(n)` field.
On a cone with small loops their averages agree as well. This identifies the derivative
along an iterated seam with the corresponding row of the unitary tower. The tower uses
`-i D M⋆` and the data chart uses `-i M⋆ D`. Both detect whether the tangent vector vanishes.

* `exists_single_mixedData_deriv_of_mem_retainedBonds` isolates a diagonal block using one
  finest link per retained bond.
* `exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective` gives a uniform
  small-field threshold for surjectivity of the logarithmic differential.
* `exists_hasStrictFDerivAt_tracelessPart_seriesLog_mixedData_surjective` states the result
  directly for the logarithmic chart at the data of the initial field.
-/

@[expose] public section

open Complex Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

section Generic

/-- **A coordinate of a derivative along a line**: if `F` has the derivative `D` at `0` and `π` is
a continuous linear map, then `t ↦ π (F (t x))` has the derivative `π (D x)` at `0`. -/
theorem hasDerivAt_clm_apply_smul_of_hasFDerivAt {E G' G : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G'] [NormedSpace ℝ G'] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → G'} {D : E →L[ℝ] G'} (hF : HasFDerivAt F D 0) (π : G' →L[ℝ] G)
    (x : E) : HasDerivAt (fun t : ℝ ↦ π (F (t • x))) (π (D x)) 0 := by
  have hl : HasDerivAt (fun t : ℝ ↦ t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hF' : HasFDerivAt F D ((0 : ℝ) • x) := by rwa [zero_smul]
  exact π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hF'.comp_hasDerivAt (0 : ℝ) hl)

/-- **Block-triangular surjectivity**: an additive map into a product over `Fin (K + 1)` is onto
if every target on one level `j` is reached by an element that vanishes on the levels above `j`
(downward induction on the levels). -/
theorem _root_.AddMonoidHom.surjective_of_forall_exists_eq_of_lt {V : Type*} [AddCommGroup V]
    {K : ℕ} {W : Fin (K + 1) → Type*} [∀ i, AddCommGroup (W i)] (f : V →+ (i : Fin (K + 1)) → W i)
    (h : ∀ j (w : W j), ∃ x, f x j = w ∧ ∀ i, j < i → f x i = 0) : Function.Surjective f := by
  intro y
  suffices key : ∀ m : ℕ, m ≤ K + 1 →
      ∃ x, ∀ i : Fin (K + 1), K + 1 - m ≤ (i : ℕ) → f x i = y i by
    obtain ⟨x, hx⟩ := key (K + 1) le_rfl
    exact ⟨x, funext fun i ↦ hx i (by omega)⟩
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨0, fun i hi ↦ absurd hi (by have := i.isLt; omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨x₀, hx₀⟩ := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin (K + 1), (j : ℕ) = K - m := ⟨⟨K - m, by omega⟩, rfl⟩
    obtain ⟨x₁, hx₁, hx₁'⟩ := h j (y j - f x₀ j)
    refine ⟨x₀ + x₁, fun i hi ↦ ?_⟩
    rw [map_add, Pi.add_apply]
    by_cases hij : i = j
    · subst hij
      rw [hx₁]
      abel
    · have hne : (i : ℕ) ≠ K - m := fun h' ↦ hij (Fin.ext (h'.trans hj.symm))
      rw [hx₀ i (by omega), hx₁' i (Fin.lt_def.2 (by omega)), add_zero]

end Generic

section Arg

variable {A : Type*} [CStarAlgebra A]

/-- **The derivative of the argument of a curve of unitaries relative to its value at `0`**: if
`M` has the derivative `D` at `0` and `t ↦ arg (M(t) M(0)⁻¹)` has the derivative `q` there, then
`q = -i D M(0)⋆` (`arg = -i log` near `1`, `exists_log_fderiv`). -/
theorem eq_neg_I_smul_mul_star_of_hasDerivAt_argSelfAdjoint {M : ℝ → unitary A} {D q : A}
    (hM : HasDerivAt (fun t ↦ (M t : A)) D 0)
    (hq : HasDerivAt (fun t ↦ (Unitary.argSelfAdjoint (M t * (M 0)⁻¹) : A)) q 0) :
    q = -(I • (D * star (M 0 : A))) := by
  obtain ⟨ℓ, r, C, hr, hℓ, hℓ1, harg⟩ := exists_log_fderiv (A := A)
  have hinv (t : ℝ) : ((M t * (M 0)⁻¹ : unitary A) : A) = (M t : A) * star (M 0 : A) := by
    rw [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  have h1 : (M 0 : A) * star (M 0 : A) = 1 := Unitary.mul_star_self_of_mem (M 0).2
  have hg : HasDerivAt (fun t ↦ (M t : A) * star (M 0 : A)) (D * star (M 0 : A)) 0 :=
    hM.mul_const _
  have hℓd : HasFDerivAt ℓ (ContinuousLinearMap.id ℝ A) ((M 0 : A) * star (M 0 : A)) := by
    rw [h1, ← hℓ1]
    exact (hℓ 1 (by simpa using hr)).1.differentiableAt.hasFDerivAt
  have hc := ((hℓd.comp_hasDerivAt (0 : ℝ) hg).const_smul I).neg
  have hcont : ContinuousAt (fun t ↦ ‖(M t : A) * star (M 0 : A) - 1‖) 0 :=
    (hg.continuousAt.sub continuousAt_const).norm
  have h0 : ‖(M 0 : A) * star (M 0 : A) - 1‖ < r := by
    rw [h1, sub_self, norm_zero]
    exact hr
  have hev := hcont.eventually_lt continuousAt_const h0
  have hq' : HasDerivAt (fun t ↦ (Unitary.argSelfAdjoint (M t * (M 0)⁻¹) : A))
      (-(I • (D * star (M 0 : A)))) 0 := by
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [hev] with t ht
    exact (harg _ (by rw [hinv]; exact ht)).trans (congrArg (fun z ↦ -(I • ℓ z)) (hinv t))
  exact hq.unique hq'

end Arg

section Tower

variable {A : Type*} [CStarAlgebra A]

/-- **The derivative of a coordinate of level `i` along a line**: where the coordinate of `c` is
differentiable at `0`, `d/dτ levelCoord U i (τ Y) c |₀ = Q_i(U) Y (c)`. -/
theorem hasDerivAt_coe_levelCoord_smul (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {i : ℕ} (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hU : DifferentiableAt ℝ (fun Y ↦ levelCoord U i Y c) 0) (Y : FineField ι A L N K) :
    HasDerivAt (fun τ : ℝ ↦ ((levelCoord U i (τ • Y) c : selfAdjoint A) : A))
      ((towerAverageDeriv U i Y c : selfAdjoint A) : A) 0 := by
  have hs : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have hB : HasFDerivAt (fun Y ↦ levelCoord U i Y c) (fderiv ℝ (fun Y ↦ levelCoord U i Y c) 0)
      ((0 : ℝ) • Y) := by
    rw [zero_smul]
    exact hU.hasFDerivAt
  have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FineField ι A L N K)
    (E := selfAdjoint A) (0 : ℝ) hB hs
  exact ((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hc

/-- **The linearised average of level `i` is the right-trivialised derivative of the averaged
field**: if `τ ↦ Ū^i(exp (i τ Y) U)_c` has the derivative `D` at `0` and the coordinate of `c` is
differentiable, then `Q_i(U) Y (c) = -i D Ū^i(U)_c⋆`. -/
theorem coe_towerAverageDeriv_eq_neg_I_smul_mul_star
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hU : DifferentiableAt ℝ (fun Y ↦ levelCoord U i Y c) 0) (Y : FineField ι A L N K) {D : A}
    (hD : HasDerivAt (fun τ : ℝ ↦ (levelFieldN A L N K (twistField U (τ • Y)) i c : A)) D 0) :
    (towerAverageDeriv U i Y c : A) = -(I • (D * star (levelFieldN A L N K U i c : A))) := by
  have h0 : levelFieldN A L N K (twistField U ((0 : ℝ) • Y)) i c = levelFieldN A L N K U i c := by
    rw [zero_smul, twistField_zero]
  have hq := hasDerivAt_coe_levelCoord_smul U c hU Y
  have key := eq_neg_I_smul_mul_star_of_hasDerivAt_argSelfAdjoint
    (M := fun τ : ℝ ↦ levelFieldN A L N K (twistField U (τ • Y)) i c)
    (q := ((towerAverageDeriv U i Y c : selfAdjoint A) : A)) hD (by
      simp only [h0]
      exact hq)
  simpa only [h0] using key

end Tower

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The exponential chart of an `SU(n)` field is the twisted `U(n)` field**:
`exp (i x l) U(l) = exp (i x l) U(l)` read in `U(n)`. -/
theorem toUnitaryLevelField_expTracelessPart_mul (U : LevelField ι n L N K)
    (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) :
    toUnitaryLevelField (fun l ↦ Matrix.specialUnitaryGroup.expTracelessPart
        (Matrix.tracelessToSelfAdjoint n (x l)) * U l) =
      twistField (toUnitaryLevelField U) fun l ↦ Matrix.tracelessToSelfAdjoint n (x l) := by
  funext l
  simp only [toUnitaryLevelField, twistField, map_mul,
    Matrix.specialUnitaryGroup.toUnitary_expTracelessPart,
    Matrix.tracelessPart_tracelessToSelfAdjoint]

omit [NeZero L] [NeZero N] in
/-- **On a read cone with small `SU(n)` loops the `SU(n)` averages are the `U(n)` averaged
fields**: for sets `S ℓ` of links closed under reading from level `i` on, if the loops of the
`SU(n)` averages of level `ℓ + 1` on the rows of `S ℓ` are within `2 / n` of `1`, then on `S j`,
`i ≤ j ≤ K`, `toUnitary (Ū^{K-j}_{SU(n)}(U)) = Ū^{K-j}(U)` (`toUnitary_finestAverage_eq_levelFieldN`
with the hypothesis on the `SU(n)` side). -/
theorem toUnitary_finestAverage_eq_levelFieldN_of_cone (U : LevelField ι n L N K) {i : ℕ}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ,
      ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (hloops : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1)
        (toUnitaryField (L := L) (N := towerSize L N ℓ) fun l ↦ finestAverage L N (ℓ + 1) U l)
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 / Fintype.card n) :
    ∀ j, i ≤ j → j ≤ K → ∀ c ∈ S j, Matrix.specialUnitaryGroup.toUnitary
      (finestAverage L N j U c) = levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) j c := by
  suffices key : ∀ j (_ : j ≤ K), i ≤ j → ∀ c ∈ S j, Matrix.specialUnitaryGroup.toUnitary
      (finestAverage L N j U c) = levelFieldN (Matrix n n ℂ) L N K (toUnitaryLevelField U) j c from
    fun j hij hjK ↦ key j hjK hij
  intro j hjK
  induction hjK using Nat.decreasingInduction with
  | self =>
    intro _ c _
    rw [finestAverage_self_apply, levelFieldN_self]
    rfl
  | of_succ j hjK ih =>
    intro hij c hc
    have hsucc : finestAverage L N j U c = torusSpecialUnitaryBlockAverageMap L (towerSize L N j)
        (fun l ↦ finestAverage L N (j + 1) U l) c :=
      congrFun (finestAverage_succ (by omega) U) c
    rw [hsucc, toUnitary_torusSpecialUnitaryBlockAverageMap_of_loops _ c (hloops j hij hjK c hc),
      levelFieldN_succ _ hjK]
    exact torusBlockAverageMap_apply_congr fun l hl ↦ ih (by omega) l (hS j hij hjK c hc l hl)

open scoped Matrix.Norms.L2Operator in
/-- **The seam chain of a link of a read cone**: for sets `S ℓ` of links closed under reading on
which the rows of the `U(n)` tower of a field `V` satisfy the chain rule (`H`) and the seam row
is injective (`hq`), every link `c ∈ S j` has a finest link `l_f` (the iterated seam of `c`) such
that for `x` supported on `l_f` the `SU(n)` averages of `F x` (a field equal to `U` where `x`
vanishes) differ from those of `U`, on every level `j' ≥ j`, on one link lying in order over `c`
at most (on level `j`, on `c` itself), the rows of `Q_j(V)` on `S j` other than `c` vanish in the
direction `x`, and the row of `c` does not vanish if `x` does not. -/
theorem exists_seamChain (U : LevelField ι n L N K)
    (F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) →
      LevelField ι n L N K) (hF : ∀ x l, x l = 0 → F x l = U l)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) {i : ℕ}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ,
      ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (H : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ Y : FineField ι (Matrix n n ℂ) L N K,
      towerAverageDeriv V ℓ Y c = stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN (Matrix n n ℂ) L N K V (ℓ + 1))
        (towerAverageDeriv V (ℓ + 1) Y) c)
    (hq : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ X : selfAdjoint (Matrix n n ℂ), X ≠ 0 →
      stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN (Matrix n n ℂ) L N K V (ℓ + 1))
        (Pi.single (seamLink L (towerSize L N ℓ) c) X) c ≠ 0) :
    ∀ j, j ≤ K → i ≤ j → ∀ c ∈ S j, ∃ lf : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (∀ x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n,
        (∀ l, l ≠ lf → x l = 0) → ∀ l, l ≠ c →
          finestAverage L N j (F x) l = finestAverage L N j U l) ∧
      (∀ j', j < j' → j' ≤ K → ∃ c' : LatticeLink (ι → ZMod (towerSize L N j')) ι,
        towerIndex L N j' j c'.site = c.site ∧
        towerIndex L N j' j (c'.site + Pi.single c'.dir 1) = c.site + Pi.single c.dir 1 ∧
        ∀ x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n,
          (∀ l, l ≠ lf → x l = 0) → ∀ l, l ≠ c' →
            finestAverage L N j' (F x) l = finestAverage L N j' U l) ∧
      ∀ v : Matrix.tracelessSelfAdjoint n,
        (∀ l ∈ S j, l ≠ c → towerAverageDeriv V j
          (fun l ↦ Matrix.tracelessToSelfAdjoint n
            (Pi.single (M := fun _ ↦ Matrix.tracelessSelfAdjoint n) lf v l)) l = 0) ∧
        (v ≠ 0 → towerAverageDeriv V j
          (fun l ↦ Matrix.tracelessToSelfAdjoint n
            (Pi.single (M := fun _ ↦ Matrix.tracelessSelfAdjoint n) lf v l)) c ≠ 0) := by
  intro j hjK
  induction hjK using Nat.decreasingInduction with
  | self =>
    intro _ c _
    refine ⟨c, fun x hx l hl ↦ ?_, fun j' h1 h2 ↦ absurd (h1.trans_le h2) (lt_irrefl _),
      fun v ↦ ⟨fun l _ hl ↦ ?_, fun hv ↦ ?_⟩⟩
    · rw [finestAverage_self_apply, finestAverage_self_apply]
      exact hF x l (hx l hl)
    · simp only [towerAverageDeriv_self, ContinuousLinearMap.id_apply]
      rw [Pi.single_eq_of_ne (M := fun _ ↦ Matrix.tracelessSelfAdjoint n) hl, map_zero]
    · simp only [towerAverageDeriv_self, ContinuousLinearMap.id_apply, Pi.single_eq_same]
      exact fun h ↦ hv ((map_eq_zero_iff _ (Matrix.tracelessToSelfAdjoint n).injective).1 h)
  | of_succ j hjK ih =>
    intro hij c hc
    have hsread : seamLink L (towerSize L N j) c ∈ blockAverageReadLinks L (towerSize L N j) c :=
      Or.inl (List.count_pos_iff.1 (by rw [count_seamLink_pathLinks_replicate]; exact Nat.one_pos))
    have hs : seamLink L (towerSize L N j) c ∈ S (j + 1) := hS j hij hjK c hc _ hsread
    obtain ⟨lf, h1, h2, h3⟩ := ih (by omega) _ hs
    refine ⟨lf, fun x hx l hl ↦ ?_, fun j' hj' hj'K ↦ ?_, fun v ↦ ⟨fun l hl hlc ↦ ?_, fun hv ↦ ?_⟩⟩
    · have e1 : finestAverage L N j (F x) l = torusSpecialUnitaryBlockAverageMap L
          (towerSize L N j) (fun l' ↦ finestAverage L N (j + 1) (F x) l') l :=
        congrFun (finestAverage_succ (by omega) (F x)) l
      have e2 : finestAverage L N j U l = torusSpecialUnitaryBlockAverageMap L (towerSize L N j)
          (fun l' ↦ finestAverage L N (j + 1) U l') l :=
        congrFun (finestAverage_succ (by omega) U) l
      rw [e1, e2]
      refine torusSpecialUnitaryBlockAverageMap_apply_congr fun l' hl' ↦ h1 x hx l' ?_
      intro h
      rw [h] at hl'
      exact seamLink_notMem_blockAverageReadLinks hl hl'
    · rcases Nat.lt_or_ge (j + 1) j' with hlt | hle
      · obtain ⟨c', hc'1, hc'2, hc'3⟩ := h2 j' hlt hj'K
        refine ⟨c', ?_, ?_, hc'3⟩
        · rw [← LargeField.towerIndex_towerIndex (Nat.le_succ j) hlt.le, hc'1,
            towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self,
            torusBlockIndex_seamLink_site]
        · rw [← LargeField.towerIndex_towerIndex (Nat.le_succ j) hlt.le, hc'2,
            towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
          exact torusBlockIndex_seamLink_target c
      · obtain rfl : j' = j + 1 := by omega
        refine ⟨seamLink L (towerSize L N j) c, ?_, ?_, h1⟩
        · rw [towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self,
            torusBlockIndex_seamLink_site]
        · rw [towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl, towerIndex_self]
          exact torusBlockIndex_seamLink_target c
    · rw [H j hij hjK l hl]
      refine stepAverageDeriv_apply_eq_zero_of_readLinks fun l' hl' ↦
        (h3 v).1 l' (hS j hij hjK l hl l' hl') ?_
      intro h
      rw [h] at hl'
      exact seamLink_notMem_blockAverageReadLinks hlc hl'
    · rw [H j hij hjK c hc]
      have e : stepAverageDeriv L (towerSize L N j)
          (levelFieldN (Matrix n n ℂ) L N K V (j + 1))
          (towerAverageDeriv V (j + 1)
            (fun l ↦ Matrix.tracelessToSelfAdjoint n
              (Pi.single (M := fun _ ↦ Matrix.tracelessSelfAdjoint n) lf v l))) c =
          stepAverageDeriv L (towerSize L N j)
            (levelFieldN (Matrix n n ℂ) L N K V (j + 1))
            (Pi.single (seamLink L (towerSize L N j) c) (towerAverageDeriv
              V (j + 1)
              (fun l ↦ Matrix.tracelessToSelfAdjoint n
                (Pi.single (M := fun _ ↦ Matrix.tracelessSelfAdjoint n) lf v l))
              (seamLink L (towerSize L N j) c))) c :=
        stepAverageDeriv_apply_congr_of_readLinks fun l' hl' ↦ by
          by_cases h : l' = seamLink L (towerSize L N j) c
          · rw [h, Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint (Matrix n n ℂ)) h]
            exact (h3 v).1 l' (hS j hij hjK c hc l' hl') h
      rw [e]
      exact hq j hij hjK c hc _ ((h3 v).2 hv)

/-- **The loops of the averages on a read cone stay near `1` near a parameter**: for an analytic
family `F` of finest fields, if the loops of the rows of `S ℓ` are within `min r δ` of `1` at `p₀`
(`r` the radius of `harg`), they are within `δ` of `1` for all `p` near `p₀`. -/
theorem eventually_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] (F : P → LevelField ι n L N K) {p₀ : P}
    (hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : Matrix n n ℂ)) p₀) {i : ℕ}
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ,
      ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1)) {r δ : ℝ}
    (harg : ∀ {f : P → unitary (Matrix n n ℂ)} {p₀ : P},
      AnalyticAt ℝ (fun p ↦ (f p : Matrix n n ℂ)) p₀ → ‖(f p₀ : Matrix n n ℂ) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : Matrix n n ℂ)) p₀)
    (hloops : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1)
        (toUnitaryField (L := L) (N := towerSize L N ℓ) fun l ↦ finestAverage L N (ℓ + 1) (F p₀) l)
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < min r δ) :
    ∀ᶠ p in 𝓝 p₀, ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ t ∈ loopIndex (ι := ι) L,
      ‖((pathHolonomy (Pi.single · 1)
        (toUnitaryField (L := L) (N := towerSize L N ℓ) fun l ↦ finestAverage L N (ℓ + 1) (F p) l)
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < δ := by
  have hfin : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c,
      AnalyticAt ℝ (fun p ↦ (finestAverage L N (ℓ + 1) (F p) l : Matrix n n ℂ)) p₀ :=
    fun ℓ hiℓ hℓK c hc l hl ↦ analyticAt_coe_finestAverage_of_cone harg (F := F) (p₀ := p₀)
      (i := ℓ + 1) (by omega) S (fun ℓ' h1 h2 c' hc' l' hl' ↦ hS ℓ' (by omega) h2 c' hc' l' hl')
      (fun l _ ↦ hF l)
      (fun ℓ' h1 h2 c' hc' t ht ↦ (hloops ℓ' (by omega) h2 c' hc' t ht).trans_le
        (min_le_left _ _)) l (hS ℓ hiℓ hℓK c hc l hl)
  have hev : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ t ∈ loopIndex (ι := ι) L, ∀ᶠ p in 𝓝 p₀,
      ‖((pathHolonomy (Pi.single · 1)
        (toUnitaryField (L := L) (N := towerSize L N ℓ) fun l ↦ finestAverage L N (ℓ + 1) (F p) l)
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < δ := fun ℓ hiℓ hℓK c hc t ht ↦ by
    have han := analyticAt_coe_pathHolonomy_of_mem_pathLinks (Pi.single · 1)
      (F := fun p ↦ toUnitaryField (L := L) (N := towerSize L N ℓ)
        fun l ↦ finestAverage L N (ℓ + 1) (F p) l) (p₀ := p₀)
      (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2)
      fun l hl ↦ hfin ℓ hiℓ hℓK c hc l (Or.inr ⟨t, ht, hl⟩)
    exact (han.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const
      ((hloops ℓ hiℓ hℓK c hc t ht).trans_le (min_le_right _ _))
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ ℓ ∈ Finset.range K, ∀ c : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι,
      ∀ t ∈ loopIndex (ι := ι) L, i ≤ ℓ → c ∈ S ℓ →
        ‖((pathHolonomy (Pi.single · 1) (toUnitaryField (L := L) (N := towerSize L N ℓ)
          fun l ↦ finestAverage L N (ℓ + 1) (F p) l)
          (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < δ := by
    refine (Filter.eventually_all_finset _).2 fun ℓ hℓ ↦ Filter.eventually_all.2 fun c ↦
      (Filter.eventually_all_finset _).2 fun t ht ↦ ?_
    by_cases h : i ≤ ℓ ∧ c ∈ S ℓ
    · exact (hev ℓ h.1 (Finset.mem_range.1 hℓ) c h.2 t ht).mono fun p hp _ _ ↦ hp
    · exact Filter.Eventually.of_forall fun p h1 h2 ↦ absurd ⟨h1, h2⟩ h
  exact h1.mono fun p hp ℓ hiℓ hℓK c hc t ht ↦ hp ℓ (Finset.mem_range.2 hℓK) c t ht hiℓ hc

open Matrix.specialUnitaryGroup in
/-- On a cone with small loops, each bond admits a finest link along which the row of the
average has injective differential. The nonlinear locality on all finer levels holds for
arbitrary perturbations supported on this link. The radius is independent of depth and volume. -/
theorem exists_seamChain_of_small_loops :
    ∃ r > 0, ∀ (N : ℕ) [NeZero N] {K : ℕ} (U : LevelField ι n L N K)
      (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι)),
      (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1)) →
      (∀ ℓ < K, ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
        ‖((pathHolonomy (Pi.single · 1)
          (toUnitaryField (L := L) (N := towerSize L N ℓ) fun l ↦ finestAverage L N (ℓ + 1) U l)
          (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r) →
      ∀ i, i ≤ K → ∀ b ∈ S i,
      let F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) →
          LevelField ι n L N K := fun x l ↦ expTracelessPart
            (Matrix.tracelessToSelfAdjoint n (x l)) * U l
      ∃ lf : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (∀ x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n,
          (∀ l, l ≠ lf → x l = 0) → ∀ l, l ≠ b →
            finestAverage L N i (F x) l = finestAverage L N i U l) ∧
        (∀ j, i < j → j ≤ K → ∃ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
          towerIndex L N j i c.site = b.site ∧
          towerIndex L N j i (c.site + Pi.single c.dir 1) = b.site + Pi.single b.dir 1 ∧
          ∀ x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n,
            (∀ l, l ≠ lf → x l = 0) → ∀ l, l ≠ c →
              finestAverage L N j (F x) l = finestAverage L N j U l) ∧
        ∀ v : Matrix.tracelessSelfAdjoint n,
          HasDerivAt (fun t : ℝ ↦ (finestAverage L N i (F (t • Pi.single lf v)) b :
            Matrix n n ℂ)) 0 0 → v = 0 := by
  rcases isEmpty_or_nonempty n with h | h
  · refine ⟨1, one_pos, ?_⟩
    intro N _ K U S hS _ i hi b hb F
    obtain ⟨lf, h₁, h₂, -⟩ := exists_seamChain U F (fun _ _ _ ↦ Subsingleton.elim _ _)
      (toUnitaryLevelField U) (i := 0) S (fun ℓ _ ↦ hS ℓ)
      (fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _)
      (fun _ _ _ _ _ _ hX ↦ absurd (Subsingleton.elim _ _) hX) i hi (Nat.zero_le _) b hb
    exact ⟨lf, h₁, h₂, fun _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨a, ha, harg⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := Matrix n n ℂ)
  obtain ⟨u, hu, htower⟩ := exists_towerAverageDeriv_apply_eq_of_cone
    (ι := ι) (A := Matrix n n ℂ) (L := L)
  obtain ⟨κ, ρ, hκ, hρ, hseam⟩ := exists_mul_norm_le_norm_stepAverageDeriv_seamLink
    (ι := ι) (A := Matrix n n ℂ) (L := L)
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  refine ⟨min (min a (2 / Fintype.card n)) (min u (ρ / 2)), by positivity, ?_⟩
  intro N _ K U S hS hloop i hi b hb F
  obtain ⟨V, hV⟩ : ∃ V, V = toUnitaryLevelField U := ⟨_, rfl⟩
  have hSU := toUnitary_finestAverage_eq_levelFieldN_of_cone U (i := 0) S
    (fun ℓ _ ↦ hS ℓ) fun ℓ _ hℓ c hc t ht ↦
      (lt_min_iff.mp (lt_min_iff.mp (hloop ℓ hℓ c hc t ht)).1).2
  have hloop' (ℓ : ℕ) (hℓ : ℓ < K) (c) (hc : c ∈ S ℓ) (t) (ht : t ∈ loopIndex (ι := ι) L) :
      ‖((pathHolonomy (Pi.single · 1) (levelFieldN (Matrix n n ℂ) L N K V (ℓ + 1))
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < min u (ρ / 2) := by
    erw [hV, ← pathHolonomy_congr (U := toUnitaryField (L := L) (N := towerSize L N ℓ)
      fun l ↦ finestAverage L N (ℓ + 1) U l) fun l hl ↦
        hSU (ℓ + 1) (Nat.zero_le _) hℓ l (hS ℓ hℓ c hc l (Or.inr ⟨t, ht, hl⟩))]
    exact (lt_min_iff.mp (hloop ℓ hℓ c hc t ht)).2
  obtain ⟨han, H⟩ := htower N V S hS fun ℓ hℓ c hc t ht ↦
    (lt_min_iff.mp (hloop' ℓ hℓ c hc t ht)).1
  have hF (x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n)
      (l) (hl : x l = 0) : F x l = U l := by
    simp only [F, hl, map_zero, expTracelessPart_zero, one_mul]
  have hq (ℓ : ℕ) (hℓ : ℓ < K) (c) (hc : c ∈ S ℓ) (X : selfAdjoint (Matrix n n ℂ))
      (hX : X ≠ 0) : stepAverageDeriv L (towerSize L N ℓ)
        (levelFieldN (Matrix n n ℂ) L N K V (ℓ + 1))
        (Pi.single (seamLink L (towerSize L N ℓ) c) X) c ≠ 0 := by
    have h := (hseam (towerSize L N ℓ) (levelFieldN (Matrix n n ℂ) L N K V (ℓ + 1)) c
      (half_pos hρ).le (half_lt_self hρ) fun t ht ↦
        (lt_min_iff.mp (hloop' ℓ hℓ c hc t ht)).2.le).2 X
    intro heq
    rw [heq, show ((0 : selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ) = 0 from rfl, norm_zero] at h
    exact (mul_pos hκ (norm_pos_iff.mpr hX)).not_ge h
  obtain ⟨lf, h₁, h₂, h₃⟩ := exists_seamChain U F hF V (i := 0) S (fun ℓ _ ↦ hS ℓ)
    (fun _ _ hℓ ↦ H hℓ) (fun ℓ _ ↦ hq ℓ) i hi (Nat.zero_le _) b hb
  refine ⟨lf, h₁, h₂, fun v hD ↦ ?_⟩
  let x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n :=
    Pi.single lf v
  let Y : FineField ι (Matrix n n ℂ) L N K := fun l ↦ Matrix.tracelessToSelfAdjoint n (x l)
  have hF0 : F 0 = U := funext fun l ↦ hF 0 l rfl
  have hev := eventually_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt F (p₀ := 0)
    (fun l ↦ analyticAt_coe_expTracelessPart_mul_apply U l 0) (i := 0) S (fun ℓ _ ↦ hS ℓ)
    (r := a) (δ := 2 / Fintype.card n) (fun hf h ↦ harg hf h) fun ℓ _ hℓ c hc t ht ↦ by
      rw [hF0]
      exact (lt_min_iff.mp (hloop ℓ hℓ c hc t ht)).1
  have hline : Tendsto (fun t : ℝ ↦ t • x) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show ContinuousAt (fun t : ℝ ↦ t • x) 0 from
      continuousAt_id.smul continuousAt_const).tendsto
  have hD' : HasDerivAt (fun t : ℝ ↦
      (levelFieldN (Matrix n n ℂ) L N K (twistField V (t • Y)) i b : Matrix n n ℂ)) 0 0 := by
    refine hD.congr_of_eventuallyEq ?_
    filter_upwards [hline.eventually hev] with t ht
    have he := toUnitary_finestAverage_eq_levelFieldN_of_cone (F (t • x)) (i := 0) S
      (fun ℓ _ ↦ hS ℓ) ht i (Nat.zero_le _) hi b hb
    have he' : toUnitaryLevelField (F (t • x)) = twistField V (t • Y) := by
      unfold F
      rw [hV, toUnitaryLevelField_expTracelessPart_mul]
      simp only [Pi.smul_apply, map_smul, Y]
      rfl
    rw [he'] at he
    exact congrArg (fun z : unitary (Matrix n n ℂ) ↦ (z : Matrix n n ℂ)) he.symm
  have hz := coe_towerAverageDeriv_eq_neg_I_smul_mul_star V b
    (han hi b hb).differentiableAt Y hD'
  by_contra hv
  apply (h₃ v).2 hv
  exact Subtype.ext (hz.trans (by simp))

open Matrix.specialUnitaryGroup in
/-- Each retained bond has a finest link with an injective diagonal block of the logarithmic
differential. Its whole matrix differential vanishes at the other bonds of this level and
at all finer retained bonds. Only loops over the two endpoints have to be small. -/
theorem exists_single_mixedData_deriv_of_mem_retainedBonds :
    ∃ r > 0, ∀ (N : ℕ) [NeZero N] {K M : ℕ} {ϱ : ℝ}
      {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}, IsDomainSequence L N K M ϱ Ω →
      ∀ (U : LevelField ι n L N K)
        (D : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
          ((i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix n n ℂ)),
      HasFDerivAt (fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
          Matrix.tracelessSelfAdjoint n) i b ↦
        (mixedData Ω (fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l)
          i b : Matrix n n ℂ)) D 0 →
      ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      (∀ ℓ, (i : ℕ) ≤ ℓ → ℓ < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N ℓ)) ι,
        (towerIndex L N ℓ i c.site = b.1.site ∨
          towerIndex L N ℓ i c.site = b.1.site + Pi.single b.1.dir 1) →
        (towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.1.site ∨
          towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1) →
        ∀ t ∈ loopIndex L,
          ‖((pathHolonomy (Pi.single · 1)
            (toUnitaryField (L := L) (N := towerSize L N ℓ) fun l ↦ finestAverage L N (ℓ + 1) U l)
            (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
              unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r) →
      ∃ lf : LatticeLink (ι → ZMod (towerSize L N K)) ι, ∀ v : Matrix.tracelessSelfAdjoint n,
        (∀ c, c ≠ b → D (Pi.single lf v) i c = 0) ∧
        (∀ j, i < j → ∀ c, D (Pi.single lf v) j c = 0) ∧
        (Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-I) •
          (star (mixedData Ω U i b : Matrix n n ℂ) * D (Pi.single lf v) i b))) = 0 → v = 0) := by
  obtain ⟨r, hr, H⟩ := exists_seamChain_of_small_loops (ι := ι) (n := n) (L := L)
  refine ⟨r, hr, ?_⟩
  intro N _ K M ϱ Ω hΩ U D hD i b hloop
  let S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι) := fun ℓ ↦ {c |
    (i : ℕ) ≤ ℓ ∧
    (towerIndex L N ℓ i c.site = b.1.site ∨
      towerIndex L N ℓ i c.site = b.1.site + Pi.single b.1.dir 1) ∧
    (towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.1.site ∨
      towerIndex L N ℓ i (c.site + Pi.single c.dir 1) = b.1.site + Pi.single b.1.dir 1)}
  have hS (ℓ : ℕ) (_ : ℓ < K) (c) (hc : c ∈ S ℓ) (l)
      (hl : l ∈ blockAverageReadLinks L (towerSize L N ℓ) c) : l ∈ S (ℓ + 1) := by
    obtain ⟨hi, h₁, h₂⟩ := hc
    exact ⟨Nat.le_succ_of_le hi, towerIndex_mem_pair_of_mem_blockAverageReadLinks hi h₁ h₂ hl⟩
  have hb : b.1 ∈ S i := ⟨le_rfl, Or.inl (towerIndex_self _), Or.inr (towerIndex_self _)⟩
  obtain ⟨lf, h₁, h₂, h₃⟩ := H N U S hS (fun ℓ hℓ c hc ↦
    hloop ℓ hc.1 hℓ c hc.2.1 hc.2.2) i i.is_le b.1 hb
  refine ⟨lf, fun v ↦ ?_⟩
  let x : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n :=
    Pi.single lf v
  let F : ℝ → LevelField ι n L N K := fun t l ↦
    expTracelessPart (Matrix.tracelessToSelfAdjoint n ((t • x) l)) * U l
  have hx (t : ℝ) (l) (hl : l ≠ lf) : (t • x) l = 0 := by
    simp only [x, Pi.smul_apply, Pi.single_eq_of_ne hl, smul_zero]
  have hline (j : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω j)) :
      HasDerivAt (fun t ↦ (mixedData Ω (F t) j c : Matrix n n ℂ)) (D x j c) 0 :=
    hasDerivAt_clm_apply_smul_of_hasFDerivAt hD
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : ↥(retainedBonds L N K Ω j) ↦ Matrix n n ℂ) c).comp
          (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun i ↦ ↥(retainedBonds L N K Ω i) → Matrix n n ℂ) j)) x
  have hz (j : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω j))
      (h : ∀ t, mixedData Ω (F t) j c = mixedData Ω U j c) : D x j c = 0 := by
    apply (hline j c).unique
    simp only [h]
    exact hasDerivAt_const _ _
  refine ⟨fun c hc ↦ hz i c fun t ↦ h₁ _ (hx t) c.1 (fun e ↦ hc (Subtype.ext e)),
    fun j hij c ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨l, hs, ht, hl⟩ := h₂ j (Fin.lt_def.mp hij) j.is_le
    have hn := notMem_retainedBonds_of_towerIndex_eq hΩ (Fin.lt_def.mp hij) b.2 hs ht
    exact hz j c fun t ↦ hl _ (hx t) c.1 fun e ↦ hn (e ▸ c.2)
  · have hF0 : F 0 = U := by
      funext l
      simp only [F, zero_smul, Pi.zero_apply, map_zero, expTracelessPart_zero, one_mul]
    have hd := eq_zero_of_hasDerivAt_of_tracelessPart_eq_zero
      (γ := fun t ↦ mixedData Ω (F t) i b) (hline i b) (by rw [hF0]; exact h)
    apply h₃ v
    exact hd ▸ hline i b

/-- For a linear map with finite-dimensional blocks, suppose that each row has a column
injective on that row and zero on the other rows of its level and on all higher levels.
Then the map is onto. No choice of a global ordering within each level is needed. -/
theorem _root_.LinearMap.surjective_of_forall_single_of_lt {𝕜 V α : Type*} [DivisionRing 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] [DecidableEq α]
    {K : ℕ} {β : Fin (K + 1) → Type*} [∀ i, Finite (β i)]
    (f : (α → V) →ₗ[𝕜] ((i : Fin (K + 1)) → β i → V))
    (h : ∀ i (b : β i), ∃ l : α, ∀ v : V,
      (∀ c, c ≠ b → f (Pi.single l v) i c = 0) ∧
      (∀ j, i < j → ∀ c, f (Pi.single l v) j c = 0) ∧
      (f (Pi.single l v) i b = 0 → v = 0)) : Function.Surjective f := by
  classical
  refine AddMonoidHom.surjective_of_forall_exists_eq_of_lt f.toAddMonoidHom ?_
  intro i w
  let := Fintype.ofFinite (β i)
  choose l hl using h i
  have hdiag (b : β i) : ∃ v : V, f (Pi.single (l b) v) i b = w b := by
    let d : V →ₗ[𝕜] V := (LinearMap.proj (φ := fun _ : β i ↦ V) b).comp
      ((LinearMap.proj (φ := fun j ↦ β j → V) i).comp
        (f.comp (LinearMap.single 𝕜 (fun _ : α ↦ V) (l b))))
    have hd : Function.Injective d :=
      LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun v ↦ (hl b v).2.2)
    exact LinearMap.surjective_of_injective hd (w b)
  choose v hv using hdiag
  change ∃ x, f x i = w ∧ ∀ j, i < j → f x j = 0
  refine ⟨∑ b, Pi.single (l b) (v b), ?_, fun j hij ↦ ?_⟩
  · funext b
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single b]
    · exact hv b
    · exact fun c _ hcb ↦ (hl c (v c)).1 b hcb.symm
    · exact fun hb ↦ absurd (Finset.mem_univ b) hb
  · funext c
    rw [map_sum, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun b _ ↦ (hl b (v b)).2.1 j hij c

open Matrix.specialUnitaryGroup in
/-- The mixed data in the exponential chart have a strict derivative with surjective
logarithmic part. One threshold works for all positive periods and depths. Each retained
row supplies a column supported on its iterated seam, and the finer retained rows vanish
on that column, so the system can be solved from the finest level down. -/
theorem exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective (hL : 2 ≤ L) :
    ∃ e₀ > 0, ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → e ≤ e₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      ∃ D₀ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
          ((i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix n n ℂ),
        HasStrictFDerivAt (fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            Matrix.tracelessSelfAdjoint n) i b ↦
          (mixedData Ω (fun l ↦ expTracelessPart (Matrix.tracelessToSelfAdjoint n (x l)) * U l)
            i b : Matrix n n ℂ)) D₀ 0 ∧
        Function.Surjective fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            Matrix.tracelessSelfAdjoint n) (i : Fin (K + 1)) b ↦
          Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-I) •
            (star (mixedData Ω U i b : Matrix n n ℂ) * D₀ x i b))) := by
  obtain ⟨r, hr, hsingle⟩ :=
    exists_single_mixedData_deriv_of_mem_retainedBonds (ι := ι) (n := n) (L := L)
  obtain ⟨e₁, he₁, hloop⟩ :=
    exists_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt_of_mem_retainedBonds
      (ι := ι) (n := n) hL hr
  obtain ⟨e₂, he₂, hdiff⟩ :=
    exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul (ι := ι) (n := n) hL
  refine ⟨min e₁ e₂, lt_min he₁ he₂, fun N _ K M ϱ Ω hΩ hϱ U e he he₀ hU ↦ ?_⟩
  obtain ⟨D₀, hD⟩ := hdiff N K M ϱ Ω hΩ hϱ U e he (le_min_iff.mp he₀).2 hU
  obtain ⟨G, hG, -⟩ := hD.exists_tracelessPart_selfAdjointPartL_seriesLog_star_mul_pi
    (V := fun i b ↦ mixedData Ω U i b) fun i b ↦ by
      simp only [Pi.zero_apply, map_zero, expTracelessPart_zero, one_mul]
  refine ⟨D₀, hD, ?_⟩
  suffices hs : Function.Surjective G by
    intro w
    obtain ⟨x, rfl⟩ := hs w
    exact ⟨x, funext fun i ↦ funext fun b ↦ (hG x i b).symm⟩
  refine LinearMap.surjective_of_forall_single_of_lt G.toLinearMap ?_
  intro i b
  obtain ⟨lf, hlf⟩ := hsingle N hΩ U D₀ hD.hasFDerivAt i b
    (hloop N K M ϱ Ω hΩ hϱ U e he (le_min_iff.mp he₀).1 hU i b)
  refine ⟨lf, fun v ↦ ?_⟩
  obtain ⟨hc, hj, hv⟩ := hlf v
  change (∀ c, c ≠ b → G (Pi.single lf v) i c = 0) ∧
    (∀ j, i < j → ∀ c, G (Pi.single lf v) j c = 0) ∧ (G (Pi.single lf v) i b = 0 → v = 0)
  refine ⟨fun c h ↦ ?_, fun j h c ↦ ?_, fun h ↦ hv ((hG _ i b).symm.trans h)⟩
  · rw [hG, hc c h, mul_zero, smul_zero, map_zero, map_zero]
  · rw [hG, hj j h c, mul_zero, smul_zero, map_zero, map_zero]

open Matrix.specialUnitaryGroup in
/-- In logarithmic coordinates at the data of `U`, the mixed data map itself has a
surjective strict derivative. The logarithm is taken after left multiplication by the
inverse datum, whereas the exponential perturbation multiplies each field value on the left. -/
theorem exists_hasStrictFDerivAt_tracelessPart_seriesLog_mixedData_surjective (hL : 2 ≤ L) :
    ∃ e₀ > 0, ∀ (N : ℕ) [NeZero N] (K M : ℕ) (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      2 * (Fintype.card ι : ℝ) * L ≤ ϱ →
      ∀ (U : LevelField ι n L N K) (e : ℝ), 0 ≤ e → e ≤ e₀ →
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ e * levelSpacing L (plaquetteLayer (Pi.single · 1) K Ω q) ^ 2) →
      ∃ G : (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix.tracelessSelfAdjoint n) →L[ℝ]
          ((i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → Matrix.tracelessSelfAdjoint n),
        HasStrictFDerivAt (fun (x : LatticeLink (ι → ZMod (towerSize L N K)) ι →
            Matrix.tracelessSelfAdjoint n) i b ↦
          Matrix.tracelessPart n (selfAdjointPartL ℝ (Matrix n n ℂ) ((-I) •
            NormedSpace.seriesLog ℂ (star (mixedData Ω U i b : Matrix n n ℂ) *
              (mixedData Ω (fun l ↦ expTracelessPart
                (Matrix.tracelessToSelfAdjoint n (x l)) * U l) i b : Matrix n n ℂ)))))
          G 0 ∧ Function.Surjective G := by
  obtain ⟨e₀, he₀, H⟩ :=
    exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective (ι := ι) (n := n) hL
  refine ⟨e₀, he₀, fun N _ K M ϱ Ω hΩ hϱ U e he he' hU ↦ ?_⟩
  obtain ⟨D, hD, hs⟩ := H N K M ϱ Ω hΩ hϱ U e he he' hU
  obtain ⟨G, hG, hd⟩ := hD.exists_tracelessPart_selfAdjointPartL_seriesLog_star_mul_pi
    (V := fun i b ↦ mixedData Ω U i b) fun i b ↦ by
      simp only [Pi.zero_apply, map_zero, expTracelessPart_zero, one_mul]
  refine ⟨G, hd, fun w ↦ ?_⟩
  obtain ⟨x, hx⟩ := hs w
  exact ⟨x, (funext fun i ↦ funext fun b ↦ hG x i b).trans hx⟩

end LatticeGauge


/-! ### Axiom guards -/

/-- info:
'LatticeGauge.eq_neg_I_smul_mul_star_of_hasDerivAt_argSelfAdjoint'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_neg_I_smul_mul_star_of_hasDerivAt_argSelfAdjoint

/-- info:
'LatticeGauge.hasDerivAt_coe_levelCoord_smul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_coe_levelCoord_smul

/-- info:
'LatticeGauge.coe_towerAverageDeriv_eq_neg_I_smul_mul_star'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_towerAverageDeriv_eq_neg_I_smul_mul_star

/-- info:
'LatticeGauge.toUnitaryLevelField_expTracelessPart_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toUnitaryLevelField_expTracelessPart_mul

/-- info:
'LatticeGauge.toUnitary_finestAverage_eq_levelFieldN_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toUnitary_finestAverage_eq_levelFieldN_of_cone

/-- info:
'LatticeGauge.exists_seamChain'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_seamChain

/-- info:
'LatticeGauge.hasDerivAt_clm_apply_smul_of_hasFDerivAt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.hasDerivAt_clm_apply_smul_of_hasFDerivAt

/-- info:
'AddMonoidHom.surjective_of_forall_exists_eq_of_lt'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AddMonoidHom.surjective_of_forall_exists_eq_of_lt

/-- info:
'LatticeGauge.eventually_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventually_norm_pathHolonomy_blockLoopWord_finestAverage_sub_one_lt

/-- info:
'LatticeGauge.exists_seamChain_of_small_loops'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_seamChain_of_small_loops

/-- info:
'LatticeGauge.exists_single_mixedData_deriv_of_mem_retainedBonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_single_mixedData_deriv_of_mem_retainedBonds

/-- info:
'LinearMap.surjective_of_forall_single_of_lt'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LinearMap.surjective_of_forall_single_of_lt

/-- info:
'LatticeGauge.exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasStrictFDerivAt_mixedData_expTracelessPart_mul_surjective

/-- info:
'LatticeGauge.exists_hasStrictFDerivAt_tracelessPart_seriesLog_mixedData_surjective'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_hasStrictFDerivAt_tracelessPart_seriesLog_mixedData_surjective
