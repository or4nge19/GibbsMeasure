/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoordinateNormalization
public import GibbsMeasure.Model.AbelianGauge.LocalOperatorCoordinateImages
public import GibbsMeasure.Model.AbelianGauge.SliceCoordinatePlacement

/-!
# The coordinate bound of the local operator insertions

QED3.tex (31a47c5):3109–3116, prop:diag-coordinate-insertions: "The insertion `G_X` satisfies
eq:diag-coordinate-bound with `C = ‖X‖`. The insertion `G'_X` satisfies it with
`C = 2^{|S|/2}‖X‖`." The proof (:3118–3211) puts the images `G_a` of the insertion in one slice
trace with the first coordinate as time and bounds the trace by Schatten Hölder and the positive
bosonic law.

* **Time representatives** (`liftRead_latticeInsKernel_eq_of_period`): the reading of an inserted
  kernel at a link plane `t + ½` on a torus depends on `t` only modulo the time period.
* **The order of the slices** (`list_prod_ofFn_fiber_eq`, `exists_timeOrder`): the ordered product
  over the insertions equals the product over the time slices in the descending order of the slice
  trace, the insertions of each slice in any order (they are even and commute).
* **The slab functional as the slice integral** (`chamberFunctional_slab_eq_integral_lowerChamber`):
  the slab functional of the readings of the covering insertions `G[k_a]` is the Maxwell–Berezin
  integral of the inserted kernels at the lower chamber sites of their slices, with the time
  representatives of the slice trace (the integrand of
  `norm_integral_mixedTrace_pauli_boundary_of_placement_le`, applied in
  `norm_integral_lowerChamber_le`); `Z_T[1]` is the partition function of the slab
  (`chamberFunctional_one_eq_integral_photonFermionWeight_slab`).
* **prop:diag-coordinate-insertions, operator clauses**
  (`IsWeylInsertion.coordinateBound`, `IsWeylInsertion.coordinateBound_primed`, both from
  `IsWeylInsertion.coordinateBound_of_heat`): every Weyl insertion `G_X` (heat parameter `1/4`)
  satisfies the coordinate bound `C = ‖X‖`, every `G'_X` (heat parameter `1/8`) the coordinate
  bound `C = 2^{|S|/2}‖X‖`, in its cube `B♯`, at the source objects of eq:diag-coordinate-bound
  (every `C(L)`, `L_μ ≥ 4`, every covering presentation with the characters `-1`, every placement,
  every real `β`), under the source's standing assumptions (QED3.tex 31a47c5:516, :560).

* **Closure under the coordinate group** (`CoordinateBound.coordWordObs`): the coordinate bound of
  `G` in `B` gives that of every image of `G` under translations and signed coordinate reflections
  in the image box (the part of the transport clause :3114–3115, 3217–3219 carried by `W_c`,
  including every diagonal signed permutation).

The scalar clause, box enlargement and curvature characters are in `CoordinateBound`; the transport
by a signed permutation of the coordinates (:3114–3115, 3217–3219) and the insertions in another
time direction (:3213–3214) are `CoordinateBound.signedPerm` and
`IsWeylInsertion.coordinateBound_obsIsometry` (CoordinatePermutation).

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), L3084–3101,
  L3109–3220.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra
open scoped Pointwise

namespace AbelianGauge

/-! ### Time representatives and the order of the slices -/

section Slices

/-- **The reading of a configuration does not see a change of the edge vectors of its type.** -/
theorem liftRead_configurationCongr {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι]
    {e₁ e₂ : ι → X} {r : ℝ} {k : ℕ} (h : e₁ = e₂) {E : Type*} (φ : (ι → ℤ) → X)
    (G : (CubicalCell (ι → ℤ) ι k → ℝ) → E) (c : Configuration e₁ r k) :
    liftRead φ G (configurationCongr r k h c) = liftRead φ G c := by
  subst h
  rfl

/-- The curvature of the inverse of a change of edge vectors. -/
theorem fieldStrength_configurationCongr_symm {X ι : Type*} [AddCommGroup X] [LinearOrder ι]
    [Fintype ι] {e₁ e₂ : ι → X} {r : ℝ} {k : ℕ} (h : e₁ = e₂) (c : Configuration e₂ r k) :
    fieldStrength e₁ r k ((configurationCongr r k h).symm c) = fieldStrength e₂ r k c := by
  subst h
  rfl

/-- The link field of the inverse of a change of edge vectors. -/
theorem linkField_configurationCongr_symm {X ι : Type*} [AddCommGroup X] [LinearOrder ι]
    [Fintype ι] {e₁ e₂ : ι → X} {r : ℝ} (h : e₁ = e₂) (c : Configuration e₂ r 1) :
    linkField ((configurationCongr r 1 h).symm c) = linkField c := by
  subst h
  rfl

/-- A time translation of the cover moves the time coordinate of a site. -/
theorem cons_add_smul_single_zero {n : ℕ} (t t' : ℤ) (y : Fin n → ℤ) :
    (Fin.cons t y : Fin (n + 1) → ℤ) + (t' - t) • Pi.single 0 1 = Fin.cons t' y := by
  funext i
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · simp
  · simp [Fin.succ_ne_zero]

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [Fintype s]
  [DecidableEq s] {J : Type*} [Fintype J] [LinearOrder (J × Fin 2 × s)] {S : Type*} [Fintype S]

/-- **The reading of an inserted kernel depends on its time modulo the time period** (QED3.tex
31a47c5 L3118–3123, the insertions "are at link planes `j + ½`" of the slice trace): if
`p ((t' - t) e₀) = 0`, then `G[k]` at the link plane `t + ½` and at `t' + ½` have one reading on
the torus, for a gauge covariant kernel and `r q = 2π` (a lift translated by a period is a lift,
`latticeInsKernel_add_mul_coboundary`). -/
theorem liftRead_latticeInsKernel_eq_of_period (p : (Fin (n + 1) → ℤ) →+ X)
    (x : J → X × SignedPerm (Fin (n + 1))) (b : J → Fin (n + 2)) (V : Matrix s s ℂ)
    (ε : s → ℤˣ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {q r : ℝ} (hr : r ≠ 0)
    (hrq : r * q = 2 * Real.pi) {t t' : ℤ} (htt : p ((t' - t) • Pi.single 0 1) = 0)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s)) (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) = fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    liftRead p (latticeInsKernel p x b V ε w ρ q t L yJ k) c =
      liftRead p (latticeInsKernel p x b V ε w ρ q t' L yJ k) c := by
  obtain ⟨Â, hÂ⟩ := exists_isLiftOn_univ (fun x i ↦ map_add p x (Pi.single i 1)) c
  have hp : ∀ y : Fin (n + 1) → ℤ, p (y + (t' - t) • Pi.single 0 1) = p y := fun y ↦ by
    rw [map_add, htt, add_zero]
  have hÂ' : IsLiftOn p c Set.univ Set.univ
      (fun b ↦ Â ⟨b.site + (t' - t) • Pi.single 0 1, b.dirs⟩) := by
    refine ⟨fun b _ ↦ ?_, fun σ _ ↦ ?_⟩
    · rw [hÂ.1 _ (Set.mem_univ _)]
      exact congrArg _ (CubicalCell.ext (hp b.site) rfl)
    · rw [coboundary_translate]
      exact (hÂ.2 _ (Set.mem_univ _)).trans (congrArg _ (CubicalCell.ext (hp σ.site) rfl))
  rw [liftRead_eq hr (fun Â l ↦ latticeInsKernel_add_mul_coboundary V ε w ρ hrq t L yJ hk Â l) hÂ',
    liftRead_eq hr (fun Â l ↦ latticeInsKernel_add_mul_coboundary V ε w ρ hrq t' L yJ hk Â l) hÂ]
  unfold latticeInsKernel
  congr 1
  · funext σ
    change Â ⟨Fin.cons (t + 1) (L σ).1 + (t' - t) • Pi.single 0 1, _⟩ = _
    rw [show t' - t = t' + 1 - (t + 1) by ring, cons_add_smul_single_zero]
    rfl
  · funext σ
    change Â ⟨Fin.cons t (L σ).1 + (t' - t) • Pi.single 0 1, _⟩ = _
    rw [cons_add_smul_single_zero]
    rfl
  · funext y
    change Â ⟨Fin.cons t y + (t' - t) • Pi.single 0 1, _⟩ = _
    rw [cons_add_smul_single_zero]
    rfl

end Slices

/-- **The product over the slices in the order of the slice trace**: for commuting factors, the
product over the times `e 0, e 1, …` of the products over the factors of each time is the product
over all factors (each factor has exactly one time). -/
theorem list_prod_ofFn_fiber_eq {M : Type*} [CommMonoid M] {k steps : ℕ} {T : Type*}
    [DecidableEq T] (time : Fin k → T) (e : Fin steps ≃ T) (f : Fin k → M) :
    (List.ofFn fun i ↦ (((Finset.univ : Finset {a // time a = e i}).toList.map
      Subtype.val).map f).prod).prod = (List.ofFn f).prod := by
  let _ : Fintype T := Fintype.ofEquiv _ e
  rw [List.prod_ofFn, List.prod_ofFn]
  simp only [List.map_map, Finset.prod_map_toList, Function.comp_apply]
  rw [Equiv.prod_comp e (fun t ↦ ∏ a : {a // time a = t}, f a.1), Fintype.prod_fiberwise]

/-- **The product over the slices of even factors** (`list_prod_ofFn_fiber_eq` in the commutative
even subalgebra). -/
theorem list_prod_ofFn_fiber_eq_of_mem_even {V : Type*} [AddCommGroup V] [Module ℂ V]
    {k steps : ℕ} {T : Type*} [DecidableEq T] (time : Fin k → T) (e : Fin steps ≃ T)
    (f : Fin k → ExteriorAlgebra ℂ V)
    (hf : ∀ a, f a ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ V)) :
    (List.ofFn fun i ↦ (((Finset.univ : Finset {a // time a = e i}).toList.map
      Subtype.val).map f).prod).prod = (List.ofFn f).prod := by
  have hv : ∀ l : List (CliffordAlgebra.even (0 : QuadraticForm ℂ V)),
      ((l.prod : CliffordAlgebra.even (0 : QuadraticForm ℂ V)) : ExteriorAlgebra ℂ V) =
        (l.map (↑)).prod := fun l ↦ map_list_prod (CliffordAlgebra.even _).val l
  have key := congrArg (fun y : CliffordAlgebra.even (0 : QuadraticForm ℂ V) ↦
    (y : ExteriorAlgebra ℂ V)) (list_prod_ofFn_fiber_eq time e
      fun a ↦ (⟨f a, hf a⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ V)))
  simpa only [hv, List.map_ofFn, List.map_map, Function.comp_def] using key

/-- **A descending order of the times of `ℤ/N`** for the slice trace: `e i = -i`, so
`e (i + 1) + 1 = e i`, and the representative `e⁻¹ 0 - e⁻¹ t` of the slice trace is `t`. -/
theorem exists_timeOrder (N : ℕ) [NeZero N] (h2 : 2 ≤ N) :
    ∃ e : Fin (N - 2 + 2) ≃ ZMod N, (∀ i, e (finRotate (N - 2 + 2) i) + 1 = e i) ∧
      ∀ i, ((((e.symm 0).val : ℤ) - (e.symm (e i)).val : ℤ) : ZMod N) = e i := by
  have hN : N - 2 + 2 = N := by omega
  have hinj : Function.Injective fun i : Fin (N - 2 + 2) ↦ -((i : ℕ) : ZMod N) := by
    intro i j hij
    have h := neg_inj.1 hij
    rw [ZMod.natCast_eq_natCast_iff'] at h
    have hi : (i : ℕ) < N := lt_of_lt_of_eq i.isLt hN
    have hj : (j : ℕ) < N := lt_of_lt_of_eq j.isLt hN
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h
    exact Fin.ext h
  have hcard : Fintype.card (Fin (N - 2 + 2)) = Fintype.card (ZMod N) := by
    rw [Fintype.card_fin, ZMod.card, hN]
  refine ⟨Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩),
    fun i ↦ ?_, fun i ↦ ?_⟩
  swap
  · have h0 : (Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).2
        ⟨hinj, hcard⟩)).symm 0 = (0 : Fin (N - 2 + 2)) := by
      rw [Equiv.symm_apply_eq, Equiv.ofBijective_apply]
      simp
    rw [h0, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
    simp
  have hmod : ∀ a : ℕ, ((a % (N - 2 + 2) : ℕ) : ZMod N) = (a : ZMod N) := fun a ↦ by
    conv_rhs => rw [← Nat.mod_add_div a (N - 2 + 2)]
    rw [Nat.cast_add, Nat.cast_mul,
      show ((N - 2 + 2 : ℕ) : ZMod N) = 0 by rw [hN, ZMod.natCast_self], zero_mul, add_zero]
  simp only [Equiv.ofBijective_apply, finRotate_apply, Fin.val_add, Fin.val_one, hmod]
  push_cast
  ring

/-- The source's crossing signs `ε = (1, -1; -1, 1)` of the Hadamard frame, in the form of the slice
trace (`sign ∘ ev`). -/
theorem sumElim_crossingSign_eq :
    (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1) :
      (Fin 2 ⊕ Fin 2) → ℤˣ) = fun σ ↦ if (Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else -1)
        (fun i ↦ if i = 0 then -1 else 1) : (Fin 2 ⊕ Fin 2) → ℝ) σ = 1 then 1 else -1 := by
  funext σ
  rcases σ with i | i <;> fin_cases i <;> norm_num

/-- **The slab torus of the first coordinate and `C(L)` have the same periods**:
`ker (timeHom 1 (sliceSteps L 0)) = ker (cubicProjHom L)` (`sliceIsometry_toFun_timeHom`). -/
theorem ker_timeHom_sliceSteps {n : ℕ} (L : Fin (n + 1) → ℕ) :
    (timeHom (1 : ZMod (L 0)) (sliceSteps L 0)).ker = (cubicProjHom L).ker := by
  have h0 : (sliceIsometry L 0).toFun 0 = 0 := by
    have h := sliceIsometry_toFun_timeHom L 0
    rwa [map_zero, map_zero] at h
  ext v
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← sliceIsometry_toFun_timeHom L v, ← h0]
  exact (sliceIsometry L 0).toEquiv.injective.eq_iff.symm

/-! ### The slab functional as the slice integral -/

section SliceIntegral

variable {n : ℕ} {X spin : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  [Fintype spin] [DecidableEq spin] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × spin)]
  [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × spin)]
  {J S : Type*} [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × spin)]

/-- **The functional of covering insertions, the factors grouped by their times** (QED3.tex
31a47c5 L3123–3127, "At a fixed step `j` their spatial supports and modes are disjoint"): the
factors are even, so their product may be taken over the times `e 0, e 1, …` and, inside a time,
in any order; the functional is then the Maxwell–Berezin integral of the inserted kernels
(`chamberFunctional_quotRead_coverLatticeInsKernel`), each read as `F' i a` on its time slice
`e i` (any `F'` equal to the reading of the kernel of `a` when `a` has the time `e i`). -/
theorem chamberFunctional_ofFn_quotRead_eq_integral_fiber (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix spin spin ℂ) (w : Fin (n + 2) → ℝ) (ρ mass : ℝ)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ} (q : ℝ) {k steps : ℕ} {T : Type*}
    [DecidableEq T] (timeOf : Fin k → T) (e : Fin steps ≃ T)
    (x : Fin k → J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : Fin k → J → Fin (n + 2)) (V : Fin k → Matrix spin spin ℂ) (ε : Fin k → spin → ℤˣ)
    (time : Fin k → ℤ) (L : Fin k → S → (Fin n → ℤ) × Fin n) (yJ : Fin k → J → Fin n → ℤ)
    (kr : Fin k → (S → ℝ) → (S → ℝ) →
      Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Fin k → Set (Fin (n + 1) → ℝ)}
    (hF : ∀ a, coverLatticeInsKernel (x a) (b a) (V a) (ε a) w ρ q (time a) (L a) (yJ a) (kr a) ∈
      admissible spin r Γ (U a))
    (η : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    (ζ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ)
    (F' : Fin steps → Fin k → Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × spin) ×ₗ Fin 2 → ℂ))
    (hF' : ∀ i a, timeOf a = e i → ∀ c, liftRead p (latticeInsKernel p
      (fun j ↦ (p (x a j).1, (x a j).2)) (b a) (V a) (ε a) w ρ q (time a) (L a) (yJ a) (kr a)) c =
        F' i a c) :
    chamberFunctional p γ w ρ mass u r (fun c ↦ ζ c • (List.ofFn fun a ↦ quotRead p r
        (coverLatticeInsKernel (x a) (b a) (V a) (ε a) w ρ q (time a) (L a) (yJ a) (kr a))
          (c + η)).prod) =
      ∫ c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1,
        (Real.exp (-(∑ σ, fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c σ ^ 2) / 2) : ℂ) *
          ζ c * berezin (Pi.basisFun ℂ _)
            (IsNilpotent.exp (gaussianForm (chamberDirac p γ w ρ mass (u * linkField c))) *
              (List.ofFn fun i ↦ (((Finset.univ : Finset {a // timeOf a = e i}).toList.map
                Subtype.val).map fun a ↦ F' i a (c + η)).prod).prod) := by
  set lflat : List (Fin k) := (List.ofFn fun i ↦ (Finset.univ : Finset
    {a // timeOf a = e i}).toList.map Subtype.val).flatten with hlflat
  have hre : ∀ c, (List.ofFn fun a ↦ quotRead p r (coverLatticeInsKernel (x a) (b a) (V a)
      (ε a) w ρ q (time a) (L a) (yJ a) (kr a)) c).prod = (lflat.map fun a ↦ quotRead p r
        (coverLatticeInsKernel (x a) (b a) (V a) (ε a) w ρ q (time a) (L a) (yJ a) (kr a))
          c).prod := by
    intro c
    rw [← list_prod_ofFn_fiber_eq_of_mem_even timeOf e _
      (fun a ↦ quotRead_mem_even (hF a) p c), hlflat, List.map_flatten, List.prod_flatten,
      List.map_ofFn, List.map_ofFn]
    rfl
  have hint : (fun c ↦ ζ c • (List.ofFn fun a ↦ quotRead p r (coverLatticeInsKernel (x a) (b a)
      (V a) (ε a) w ρ q (time a) (L a) (yJ a) (kr a)) (c + η)).prod) = fun c ↦ ζ c •
        quotRead p r (fun Â ↦ (lflat.map fun a ↦ coverLatticeInsKernel (x a) (b a) (V a) (ε a)
          w ρ q (time a) (L a) (yJ a) (kr a) Â).prod) (c + η) := by
    funext c
    rw [hre]
    have h := quotRead_list_prod p r (lflat.map fun a ↦ coverLatticeInsKernel (x a) (b a) (V a)
      (ε a) w ρ q (time a) (L a) (yJ a) (kr a)) (c + η)
    simp only [List.map_map, Function.comp_def] at h
    rw [h]
  have hlist : ∀ c, (lflat.map fun a ↦ liftRead p (latticeInsKernel p
      (fun j ↦ (p (x a j).1, (x a j).2)) (b a) (V a) (ε a) w ρ q (time a) (L a) (yJ a) (kr a))
        c).prod = (List.ofFn fun i ↦ (((Finset.univ : Finset {a // timeOf a = e i}).toList.map
          Subtype.val).map fun a ↦ F' i a c).prod).prod := by
    intro c
    rw [hlflat, List.map_flatten, List.prod_flatten, List.map_ofFn, List.map_ofFn]
    refine congrArg List.prod (List.ofFn_inj.2 (funext fun i ↦ congrArg List.prod
      (List.map_congr_left fun a ha ↦ ?_)))
    obtain ⟨a', -, rfl⟩ := List.mem_map.1 ha
    exact hF' i a'.1 a'.2 c
  rw [hint, chamberFunctional_quotRead_coverLatticeInsKernel]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  beta_reduce
  rw [hlist]

end SliceIntegral

/-! ### The slab torus of the first coordinate -/

section Slab

variable {J S : Type*} [Fintype J] [Fintype S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]

/-- **A covering insertion read on the slab torus is the inserted kernel at the lower chamber sites
of its slice** (QED3.tex 31a47c5 L3118–3123): on `ℤ/L₀ × ∏ⱼ ℤ/L_{j+1}`, the insertion at the
crossing sites `(s₀, y_j; r_j)` reads the kernel at the lower chamber sites `(t, y_j; r_j)` of the
slice `t = s₀ mod L₀`, at any time representative `t' ≡ s₀`
(`liftRead_latticeInsKernel_eq_of_period`), with the source crossing signs in the form of the slice
trace. -/
theorem liftRead_latticeInsKernel_cons_eq_lowerChamber (L : Fin 3 → ℕ) [∀ i, NeZero (L i)]
    (w : Fin 4 → ℝ) (ρ : ℝ) {q r : ℝ} (hr : r ≠ 0) (hrq : r * q = 2 * Real.pi)
    {t : ZMod (L 0)} {s₀ t' : ℤ} (hs : s₀ • (1 : ZMod (L 0)) = t)
    (ht' : ((t' : ℤ) : ZMod (L 0)) = t)
    (yJ : J → Fin 2 → ℤ) (rJ : J → SignedPerm (Fin 3)) (hl : ∀ j, (rJ j).left 0 = 1)
    (cl : J → SlabLabel 2 (SliceSpace L 0))
    (hcl : ∀ j, cl j = (Fintype.linearCombination ℤ (sliceSteps L 0) (yJ j), ⟨rJ j, hl j⟩))
    (LS : S → (Fin 2 → ℤ) × Fin 2)
    {kr : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ}
    (hk : ∀ A' A z, kr (A' + linkGradient LS z) (A + linkGradient LS z) *
      fockWeight (modePhase q (siteEval yJ) z) = fockWeight (modePhase q (siteEval yJ) z) * kr A' A)
    (c : Configuration (fun μ ↦ timeHom (1 : ZMod (L 0)) (sliceSteps L 0) (Pi.single μ 1)) r 1) :
    liftRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
        (latticeInsKernel (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
          (fun j ↦ (timeHom (1 : ZMod (L 0)) (sliceSteps L 0) (Fin.cons s₀ (yJ j)), rJ j))
          (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
          (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
          w ρ q s₀ LS yJ kr) c =
      liftRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
        (latticeInsKernel (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
          (fun j ↦ lowerChamber t (cl j)) (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
          (fun σ ↦ if (Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else -1)
            (fun i ↦ if i = 0 then -1 else 1) : (Fin 2 ⊕ Fin 2) → ℝ) σ = 1 then 1 else -1)
          w ρ q t' LS yJ kr) c := by
  have hsites : (fun j ↦ (timeHom (1 : ZMod (L 0)) (sliceSteps L 0) (Fin.cons s₀ (yJ j)),
      rJ j)) = fun j ↦ lowerChamber t (cl j) := by
    funext j
    rw [hcl j, timeHom_apply, lowerChamber, Fintype.linearCombination_apply]
    simp only [Fin.cons_zero, Fin.cons_succ, hs]
  have htt : timeHom (1 : ZMod (L 0)) (sliceSteps L 0) ((t' - s₀) • Pi.single 0 1) = 0 := by
    rw [timeHom_apply]
    refine Prod.ext ?_ ?_
    · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Prod.fst_zero]
      rw [sub_smul, hs, zsmul_one, ht', sub_self]
    · simp [Fin.succ_ne_zero]
  rw [hsites, sumElim_crossingSign_eq, liftRead_latticeInsKernel_eq_of_period _ _ _ _ _ w ρ hr hrq
    htt LS yJ hk c]

/-- **The slab functional of the placed covering insertions is the integral of the slice trace
estimate** (QED3.tex 31a47c5 L3118–3137; the integrand of
`norm_integral_mixedTrace_pauli_boundary_of_placement_le`): on `ℤ/L₀ × ∏ⱼ ℤ/L_{j+1}` with the slab
background and the Pauli family, the functional of `ζ(⟨β, F⟩) ∏_a ι(G_a)(· + β₀)`, `G_a` the
covering insertions at the crossing sites `(s₀ a, y_j; r_j)`, is the Maxwell–Berezin integral over
the configurations of the slab with the inserted kernels at the lower chamber sites of the slices
`e 0, e 1, …` and the time representatives `(e⁻¹ 0) - (e⁻¹ t)` of the slice trace. -/
theorem chamberFunctional_slab_eq_integral_lowerChamber (L : Fin 3 → ℕ) [∀ i, NeZero (L i)]
    [LinearOrder (((ZMod (L 0) × SliceSpace L 0) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {steps : ℕ} (e : Fin steps ≃ ZMod (L 0))
    (hrep : ∀ i, ((((e.symm 0).val : ℤ) - (e.symm (e i)).val : ℤ) : ZMod (L 0)) = e i)
    (w : Fin 4 → ℝ) (ρ M : ℝ) {r q : ℝ} (hr : 0 < r) (hrq : r * q = 2 * Real.pi) {k : ℕ}
    (s₀ : Fin k → ℤ) (yJ : Fin k → J → Fin 2 → ℤ) (rJ : Fin k → J → SignedPerm (Fin 3))
    (hl : ∀ a j, (rJ a j).left 0 = 1) (cl : Fin k → J → SlabLabel 2 (SliceSpace L 0))
    (hcl : ∀ a j, cl a j =
      (Fintype.linearCombination ℤ (sliceSteps L 0) (yJ a j), ⟨rJ a j, hl a j⟩))
    (LS : Fin k → S → (Fin 2 → ℤ) × Fin 2)
    (kr : Fin k → (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))
      (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2))) ℂ)
    (hk : ∀ a A' A z, kr a (A' + linkGradient (LS a) z) (A + linkGradient (LS a) z) *
      fockWeight (modePhase q (siteEval (yJ a)) z) =
        fockWeight (modePhase q (siteEval (yJ a)) z) * kr a A' A)
    {Γ : AddSubgroup (Fin 3 → ℤ)} {U : Fin k → Set (Fin 3 → ℝ)}
    (hF : ∀ a, coverLatticeInsKernel (fun j ↦ (Fin.cons (s₀ a) (yJ a j), rJ a j))
      (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
      (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
      w ρ q (s₀ a) (LS a) (yJ a) (kr a) ∈ admissible (Fin 2 ⊕ Fin 2) r Γ (U a))
    (ζ : ℝ → ℂ) (β : CubicalCell (ZMod (L 0) × SliceSpace L 0) (Fin 3) 2 → ℝ)
    (β₀ : Configuration (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0)) r 1) :
    chamberFunctional (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (slabBackground (sliceBackground L 0) (-1)) r (fun c ↦ ζ (∑ σ, β σ * fieldStrength
          (fun i ↦ timeHom (1 : ZMod (L 0)) (sliceSteps L 0) (Pi.single i 1)) r 1 c σ) •
            (List.ofFn fun a ↦ quotRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0)) r
              (coverLatticeInsKernel (fun j ↦ (Fin.cons (s₀ a) (yJ a j), rJ a j))
                (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
                (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
                w ρ q (s₀ a) (LS a) (yJ a) (kr a))
              (c + (configurationCongr r 1 (fun_timeHom_single (1 : ZMod (L 0))
                (sliceSteps L 0))).symm β₀)).prod) =
      ∫ c : Configuration (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0)) r 1,
        (Real.exp (-(∑ σ, fieldStrength (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0)) r 1 c σ ^ 2)
          / 2) : ℂ) * ζ (∑ σ, β σ * fieldStrength (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0))
            r 1 c σ) * berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
              (chamberDirac (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
                (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
                  (slabBackground (sliceBackground L 0) (-1) * linkField c))) *
              (List.ofFn fun i ↦ (((Finset.univ : Finset
                {a // s₀ a • (1 : ZMod (L 0)) = e i}).toList.map
                  Subtype.val).map fun a ↦ liftRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
                  (latticeInsKernel (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
                    (fun j ↦ lowerChamber (e i) (cl a j)) (fun _ ↦ Fin.last 3)
                    (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
                    (fun σ ↦ if (Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else -1)
                      (fun i ↦ if i = 0 then -1 else 1) : (Fin 2 ⊕ Fin 2) → ℝ) σ = 1 then 1
                        else -1) w ρ q (((e.symm 0).val : ℤ) - (e.symm (e i)).val) (LS a) (yJ a)
                    (kr a)) (c + β₀)).prod).prod) := by
  rw [chamberFunctional_ofFn_quotRead_eq_integral_fiber _ _ w ρ M _ q
    (fun a ↦ s₀ a • (1 : ZMod (L 0))) e _ _ _ _ _ _ _ _ hF _ _
    (fun i a c ↦ liftRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
      (latticeInsKernel (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
        (fun j ↦ lowerChamber (e i) (cl a j)) (fun _ ↦ Fin.last 3) hadamardUnitaryDouble
        (fun σ ↦ if (Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else -1)
          (fun i ↦ if i = 0 then -1 else 1) : (Fin 2 ⊕ Fin 2) → ℝ) σ = 1 then 1 else -1)
        w ρ q (((e.symm 0).val : ℤ) - (e.symm (e i)).val) (LS a) (yJ a) (kr a))
          (configurationCongr r 1 (fun_timeHom_single (1 : ZMod (L 0)) (sliceSteps L 0)) c))
    (fun i a ha c ↦ (liftRead_latticeInsKernel_cons_eq_lowerChamber L w ρ hr.ne' hrq ha
      (hrep i) (yJ a) (rJ a) (hl a) (cl a) (hcl a) (LS a) (hk a) c).trans
        (liftRead_configurationCongr _ _ _ c).symm)]
  refine Eq.trans ?_
    (integral_configurationCongr (fun_timeHom_single (1 : ZMod (L 0)) (sliceSteps L 0)) _)
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only [fieldStrength_configurationCongr, linkField_configurationCongr,
    map_add (configurationCongr r 1 (fun_timeHom_single (1 : ZMod (L 0)) (sliceSteps L 0))),
    AddEquiv.apply_symm_apply]

/-- **The normalization of the coordinate bound on `C(L)`**: in every covering presentation of the
characters `-1`, the source's `Z_{C(L)}[1]` is the photon–fermion partition function of the slab
torus `ℤ/L₀ × ∏ⱼ ℤ/L_{j+1}` with the slab background
(`chamberFunctional_coverTwist_eq_cubicBackground` and `chamberFunctional_cubicBackground_eq_slab`
without insertions, `chamberFunctional_algebraMap_fromBlocks`). -/
theorem chamberFunctional_one_eq_integral_photonFermionWeight_slab (L : Fin 3 → ℕ)
    [∀ i, NeZero (L i)] [LinearOrder (((∀ i, ZMod (L i)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((ZMod (L 0) × SliceSpace L 0) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (w : Fin 4 → ℝ) (ρ M : ℝ) {r : ℝ} (hr : 0 < r)
    {τ : CubicalCell (∀ i, ZMod (L i)) (Fin 3) 1 → Circle} {b : (Fin 3 → ℤ) → Circle}
    (hτ : ∀ v ν, τ (linkEquiv (cubicProjHom L v, ν)) = (b v)⁻¹ * b (v + Pi.single ν 1))
    (hb : ∀ v μ, b (v + (L μ : ℤ) • Pi.single μ 1) = -b v) :
    chamberFunctional (cubicProjHom L) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r 1 =
      ((∫ c, photonFermionWeight (r := r) (timeHom (1 : ZMod (L 0)) (sliceSteps L 0)) pauli w ρ M
        (slabBackground (sliceBackground L 0) (-1)) c : ℝ) : ℂ) := by
  obtain ⟨β₀, hβ₀F, hβ₀⟩ := exists_fieldStrength_eq_zero_linkField_eq_cubicBackground L hr.ne' 1
  have h1 := chamberFunctional_coverTwist_eq_cubicBackground L (s := Fin 2 ⊕ Fin 2)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hr hτ hb (k := 0)
    (z := fun a ↦ a.elim0) (R := fun a ↦ a.elim0) (F := fun a ↦ a.elim0) (fun a ↦ a.elim0)
    ⟨fun a ↦ a.elim0, fun a ↦ a.elim0⟩ (fun _ ↦ 1) hβ₀F hβ₀
  have h2 := chamberFunctional_cubicBackground_eq_slab L (s := Fin 2 ⊕ Fin 2)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hr (k := 0) (Γ := ⊥)
    (U := fun a ↦ a.elim0) (F := fun a ↦ a.elim0) (fun a ↦ a.elim0) (fun _ ↦ 1) 0 hβ₀F hβ₀
    (β₀' := pullbackConfig (sliceIsometry L 0) r 1 β₀)
    (by rw [fieldStrength_pullbackConfig, hβ₀F, map_zero])
    (by rw [linkField_pullbackConfig, hβ₀, pullbackLinkField_sliceIsometry_cubicBackground L 0])
  simp only [List.ofFn_zero, List.prod_nil, one_smul] at h1 h2
  have h3 := chamberFunctional_algebraMap_fromBlocks (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
    w ρ M (slabBackground (sliceBackground L 0) (-1)) r isHermitian_pauli (fun _ ↦ 1)
  simp only [map_one, mul_one] at h3
  exact ((h1.trans h2).trans h3).trans integral_complex_ofReal

/-- **The constant of the slice trace estimate for one insertion repeated `k` times**:
`2^{(Σ_{a primed} |S|)/2} ∏_a C = (2^{|S|/2 [primed]} C)^k`. -/
theorem two_rpow_sum_filter_mul_prod_eq {k : ℕ} (P : Prop) [Decidable P] (N : ℕ) (C : ℝ) :
    (2 : ℝ) ^ ((∑ _a ∈ (Finset.univ : Finset (Fin k)).filter (fun _ ↦ P), N : ℕ) / 2 : ℝ) *
        ∏ _a : Fin k, C = ((2 : ℝ) ^ (((if P then N else 0 : ℕ) : ℝ) / 2) * C) ^ k := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, Finset.filter_const]
  by_cases hP : P
  · simp only [hP, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast
    ring_nf
  · simp [hP]

end Slab

/-! ### prop:diag-coordinate-insertions, the operator clauses -/

section Bound

open scoped ComplexOrder

variable {J S : Type*} [Fintype J] [Fintype S] [DecidableEq S]
  [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] [Nonempty J]

omit [Fintype J] [Fintype S] [DecidableEq S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))]
  [Nonempty J] in
/-- **The premises of eq:diag-coordinate-bound are satisfiable on every `C(L)`, `L_μ ≥ 4`**
(QED3.tex 31a47c5:3084–3096): a covering presentation of the source's characters `-1` exists
(`exists_coordTorus_presentation`), and the cube `cube 0 (1/4)` alone is a placement
(`isPlacement_coordWordAff_nil`). -/
theorem exists_coordinateBound_premises (L : Fin 3 → ℕ) [∀ i, NeZero (L i)]
    (hL : ∀ μ, 4 ≤ L μ) :
    ∃ (τ : CubicalCell (∀ i, ZMod (L i)) (Fin 3) 1 → Circle) (b : (Fin 3 → ℤ) → Circle),
      (∀ v ν, τ (linkEquiv (cubicProjHom L v, ν)) = (b v)⁻¹ * b (v + Pi.single ν 1)) ∧
      (∀ v μ, b (v + (L μ : ℤ) • Pi.single μ 1) = -b v) ∧
      IsPlacement (cubicProjHom L).ker (cube 0 (1 / 4))
        (fun _ : Fin 1 ↦ coordWordAff ([] : List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ)))) := by
  obtain ⟨τ, b, hτ, hb⟩ := exists_coordTorus_presentation (L := L) 0
  exact ⟨τ, b, hτ, hb, isPlacement_coordWordAff_nil L hL⟩

omit [Fintype S] [DecidableEq S] [LinearOrder (J × Fin 2 × (Fin 2 ⊕ Fin 2))] in
/-- **The insertion cube `B♯` alone is a placement on a cubic torus** (witness of the placement
premise of eq:diag-coordinate-bound, QED3.tex 31a47c5:3086–3096, at the cubes `B♯` of
prop:diag-coordinate-insertions, :2977–2984): on `C(L, L, L)` with `L = ⌈2R⌉ + 4 ≥ 4`, `R` the
radius of `B♯`, the cube (the empty word) embeds in the periods (`embeds_cube`: every nonzero
period has a coordinate `≥ L > 2R + 2`) and leaves a free column in every direction
(`exists_freeColumn` for the coordinate cells of width `L` with the half-integer walls
`⌊y_μ - R⌋ - ½ + L ℤ`, which hold the cube in one open cell). -/
theorem exists_isPlacement_insBoxSharp (t₀ : ℤ) (yJ : J → Fin 2 → ℤ) :
    ∃ L : Fin 3 → ℕ, (∀ μ, 4 ≤ L μ) ∧
      IsPlacement (cubicProjHom L).ker
        (cube (insBoxSharpCenter t₀ yJ) (insBoxSharpRadius t₀ yJ))
        (fun _ : Fin 1 ↦ coordWordAff ([] : List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ)))) := by
  set y := insBoxSharpCenter t₀ yJ
  set R := insBoxSharpRadius t₀ yJ
  have hR : 0 ≤ R :=
    mul_nonneg two_pos.le ((div_nonneg (sub_nonneg.2 (insBoxLo_le_insBoxHi t₀ yJ 0))
      two_pos.le).trans (Finset.le_sup'
        (fun μ : Fin 3 ↦ (insBoxHi t₀ yJ μ - insBoxLo t₀ yJ μ) / 2) (Finset.mem_univ 0)))
  set L₀ : ℕ := ⌈2 * R⌉₊ + 4
  have hL₀ : 2 * R + 4 ≤ (L₀ : ℝ) := by
    have := Nat.le_ceil (2 * R)
    simp only [L₀]
    push_cast
    linarith
  have hL₀' : (0 : ℤ) < L₀ := by simp only [L₀]; positivity
  have hdvd : ∀ γ ∈ (cubicProjHom fun _ : Fin 3 ↦ L₀).ker, ∀ i, (L₀ : ℤ) ∣ γ i := fun γ hγ i ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (AddMonoidHom.mem_ker.1 hγ) i)
  have hemb : Embeds (cubicProjHom fun _ : Fin 3 ↦ L₀).ker (cube y R) := by
    refine embeds_cube fun γ hγ h0 ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    refine ⟨i, ?_⟩
    have hle : (L₀ : ℤ) ≤ |γ i| := Int.le_of_dvd (abs_pos.2 hi) ((dvd_abs _ _).2 (hdvd γ hγ i))
    have h' : (L₀ : ℝ) ≤ |(γ i : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast hle
    linarith
  have hsub : cube y R ⊆ cube y R + cube 0 1 := fun x hx ↦
    ⟨x, hx, 0, fun i ↦ by simp, add_zero x⟩
  refine ⟨fun _ ↦ L₀, fun _ ↦ by simp [L₀], ⟨0⟩, inferInstance,
    fun _ ↦ (coordSubgroup (Fin 3)).one_mem, fun _ ↦ ?_, fun j j' γ hγ hne ↦ ?_, fun μ ↦ ?_⟩
  · simpa using hemb
  · have hγ0 : γ ≠ 0 := hne.resolve_left fun h ↦ h (Subsingleton.elim j j')
    simp only [coordWordAff_nil, one_smul]
    exact (hemb γ hγ hγ0).symm.mono (Set.image_mono hsub) hsub
  · refine exists_freeColumn (o := fun ν ↦ 2 * ⌊y ν - R⌋ - 1)
      (fun ν ↦ ⟨⌊y ν - R⌋ - 1, by ring⟩) hL₀' (fun γ hγ ν ↦ hdvd γ hγ ν) (fun _ ↦ ⟨0, ?_⟩) μ
    simp only [coordWordAff_nil, one_smul]
    refine cube_subset_realCell_coordFrame fun ν ↦ ⟨?_, ?_⟩
    · simp only [Pi.zero_apply, mul_zero, add_zero]
      push_cast
      linarith [Int.floor_le (y ν - R)]
    · simp only [Pi.zero_apply, zero_add, mul_one]
      push_cast
      linarith [Int.lt_floor_add_one (y ν - R)]

omit [Nonempty J] in
/-- **The slice trace estimate at the placed images of one insertion** (QED3.tex 31a47c5
L3184–3211; `norm_integral_mixedTrace_pauli_boundary_of_placement_le` at the slab torus of the
first coordinate of `C(L)`, the source's Pauli family, every insertion of norm `C` and heat
parameter `1/4` or `1/8`): the slice integral of the inserted kernels of the slab identity
(`chamberFunctional_slab_eq_integral_lowerChamber`) is bounded by `(2^{|S|/2 [P]} C)^k` times
the photon–fermion partition function of the slab. -/
theorem norm_integral_lowerChamber_le (L : Fin 3 → ℕ) [∀ i, NeZero (L i)]
    [LinearOrder (((ZMod (L 0) × SliceSpace L 0) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {steps : ℕ} (e : Fin (steps + 2) ≃ ZMod (L 0))
    (he : ∀ i, e (finRotate (steps + 2) i) + 1 = e i) (P : Prop) [Decidable P] {q r : ℝ}
    [Fact (0 < r)] (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w 3)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) {k : ℕ} (t₀ : Fin k → ℤ) (yJ : Fin k → J → Fin 2 → ℤ)
    (rJ : Fin k → J → SignedPerm (Fin 3)) (hl : ∀ a j, (rJ a j).left 0 = 1)
    (hr' : ∀ a j, (rJ a j).right⁻¹ 0 = 0)
    (hinj : ∀ a, Function.Injective fun j ↦ (yJ a j,
      (⟨rJ a j, hl a j⟩ : {r : SignedPerm (Fin 3) // r.left 0 = 1})))
    (LS : Fin k → S → (Fin 2 → ℤ) × Fin 2)
    (hLS : ∀ a, Function.Injective fun σ ↦ (linkEquiv (LS a σ) : CubicalCell (Fin 2 → ℤ) (Fin 2) 1))
    (z : Fin 3 → ℝ) (R : ℝ) (g : Fin k → AffineSignedPerm (Fin 3))
    (hp : IsPlacement (timeHom (1 : ZMod (L 0)) (sliceSteps L 0)).ker (cube z R) g)
    (hs : ∀ a, |(t₀ a : ℝ) - (g a • z) 0| ≤ R)
    (hJ : ∀ a j, vertexEquiv (Fin.cons (t₀ a) (yJ a j)) ∈ cellsIn (g a • cube z R) 0)
    (hS : ∀ a σ, linkEquiv (Fin.cons (t₀ a) (LS a σ).1, (LS a σ).2.succ) ∈
      cellsIn (g a • cube z R) 1)
    (X : Fin k → Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (J × Fin 2 × (Fin 2 ⊕ Fin 2)))) 2
        (volume : Measure (EuclideanSpace ℝ S)))
    (hx : ∀ a, X a ∈ localWeylAlgebra 0 q
      (fun m : J × Fin 2 × (Fin 2 ⊕ Fin 2) ↦ vertexEquiv (yJ a m.1)) modeCharge
      (fun σ ↦ linkEquiv (LS a σ)))
    {C : ℝ} (hC : ∀ a, ‖X a‖ = C) (ht : 0 < (if P then (1 : ℝ) / 8 else 1 / 4))
    (β : CubicalCell (ZMod (L 0) × SliceSpace L 0) (Fin 3) 2 → ℝ)
    [MeasurableSpace (Finset (SlabIndex (Fin 2 ⊕ Fin 2) 2
      (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Finset (SlabIndex (Fin 2 ⊕ Fin 2) 2
      (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2))]
    [∀ j : Fin 3, MeasurableSpace (Finset {x : SlabIndex (Fin 2 ⊕ Fin 2) 2
      (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2 //
        (slabLabel (ofLex x).1).1.2.1.right⁻¹ 0 = j})]
    [∀ j : Fin 3, MeasurableSingletonClass (Finset {x : SlabIndex (Fin 2 ⊕ Fin 2) 2
      (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2 //
        (slabLabel (ofLex x).1).1.2.1.right⁻¹ 0 = j})] :
    ‖∫ c : Configuration (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0)) r 1,
        (Real.exp (-(∑ σ, fieldStrength (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0)) r 1 c σ ^ 2)
          / 2) : ℂ) * (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) (∑ σ, β σ *
            fieldStrength (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0)) r 1 c σ) *
          berezin (Pi.basisFun ℂ _) (IsNilpotent.exp (gaussianForm
            (chamberDirac (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
                (slabBackground (cubicBackground (fun j ↦ L ((0 : Fin 3).succAbove j)) 1) (-1) *
                  linkField c))) *
            (List.ofFn fun i ↦ (((Finset.univ : Finset
              {a // t₀ a • (1 : ZMod (L 0)) = e i}).toList.map
                Subtype.val).map fun a ↦ liftRead (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
                  (latticeInsKernel (timeHom (1 : ZMod (L 0)) (sliceSteps L 0))
                    (fun j ↦ lowerChamber (e i)
                      ((hp.embedsDisjointly.exists_spatial_slabLabel_embeddings
                      t₀ (fun a ↦ ⟨fun j ↦ (yJ a j, ⟨rJ a j, hl a j⟩), hinj a⟩)
                        (fun a j ↦ vertexEquiv_mem_cellsIn_iff.1 (hJ a j))).choose a j))
                    (fun _ ↦ Fin.last 3)
                    (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)
                    (fun σ ↦ if (Sum.elim (fun i ↦ if i = 0 then (1 : ℝ) else -1)
                      (fun i ↦ if i = 0 then -1 else 1) : (Fin 2 ⊕ Fin 2) → ℝ) σ = 1 then 1
                        else -1) w ρ q (((e.symm 0).val : ℤ) - (e.symm (e i)).val) (LS a) (yJ a)
                    ((exists_regularizedKernels_localWeylFamily (J := fun _ : Fin k ↦ J)
                      (S := fun _ ↦ S) (n := 2) (q := q) (by
                        intro hq0
                        exact (mul_ne_zero two_ne_zero Real.pi_ne_zero)
                          (hrq.symm.trans (by rw [hq0, mul_zero]))) yJ LS
                      (fun _ ↦ if P then (1 : ℝ) / 8 else 1 / 4) (fun _ ↦ ht) X hx).choose a))
                  (c + (id (exists_linkField_eq_slabBackground_cubicBackground (T := ZMod (L 0))
                    (n := 1) (r := r) (1 : ZMod (L 0)) (fun j ↦ L ((0 : Fin 3).succAbove j))
                      (Fact.out : 0 < r).ne' (-1) 1).choose :
                        Configuration (timeSteps (1 : ZMod (L 0)) (sliceSteps L 0)) r
                          1))).prod).prod)‖ ≤
      ((2 : ℝ) ^ (((if P then Fintype.card S else 0 : ℕ) : ℝ) / 2) * C) ^ k *
        ∫ c, photonFermionWeight (r := r) (timeHom (1 : ZMod (L 0)) (sliceSteps L 0)) pauli w ρ M
          (slabBackground (cubicBackground (fun j ↦ L ((0 : Fin 3).succAbove j)) 1) (-1)) c := by
  have h53 := norm_integral_mixedTrace_pauli_boundary_of_placement_le (1 : ZMod (L 0))
    (fun j ↦ L ((0 : Fin 3).succAbove j)) hrq (-1) e he 1 w hw0 hw3 ρ M hρ
    (J := fun _ : Fin k ↦ J) (S := fun _ ↦ S) t₀ (fun _ ↦ P)
    (fun a ↦ ⟨fun j ↦ (yJ a j, ⟨rJ a j, hl a j⟩), hinj a⟩) hr' LS hLS z R g hp hs hJ hS X hx β
  dsimp only at h53
  refine h53.trans_eq (congrArg (· * _) ?_)
  rw [Finset.prod_congr rfl fun a _ ↦ hC a, two_rpow_sum_filter_mul_prod_eq]

/-- **The coordinate bound of a Weyl insertion** (QED3.tex 31a47c5:3110–3112, proof :3118–3213),
at the heat parameter `1/4` (`G_X`, `P` false) or `1/8` (`G'_X`, `P` true): a Weyl insertion of
norm `C` with cube `B♯ = cube z R` satisfies eq:diag-coordinate-bound (`CoordinateBound`, every
`C(L)` with `L_μ ≥ 4`, every covering presentation with the characters `-1`, every placement of
`B♯`, every real `β`) with the constant `2^{|S|/2 [P]} C`. The images under the words of the
placement are Weyl insertions of norm `C` in the image cubes (`IsWeylInsertion.coordWordObs`); the
source's functional is the slab functional of the first coordinate
(`chamberFunctional_coverTwist_eq_cubicBackground`, `chamberFunctional_cubicBackground_eq_slab`),
which is the slice integral (`chamberFunctional_slab_eq_integral_lowerChamber`) bounded by the
slice trace estimate `norm_integral_mixedTrace_pauli_boundary_of_placement_le`, and `Z_T[1]` is the
partition function of the slab (`chamberFunctional_one_eq_integral_photonFermionWeight_slab`). -/
theorem IsWeylInsertion.coordinateBound_of_heat (P : Prop) [Decidable P] {q r : ℝ} (hq : 0 < q)
    (hr : 0 < r) (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w 3)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) {C : ℝ} {z : Fin 3 → ℝ} {R : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (h : IsWeylInsertion J S q w ρ (if P then 1 / 8 else 1 / 4) C z R G) :
    CoordinateBound r w ρ M G z R
      ((2 : ℝ) ^ (((if P then Fintype.card S else 0 : ℕ) : ℝ) / 2) * C) := by
  classical
  have hC0 : 0 ≤ C := by
    obtain ⟨-, -, -, -, X, -, -, -, -, -, -, hC, -⟩ := h
    exact hC ▸ norm_nonneg X
  refine ⟨mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC0,
    fun L _ _ hL4 τ b hτ hb k W hp β ↦ ?_⟩
  let _ : LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    @LinearOrder.lift' _ _ _ (@Encodable.encode _ (Encodable.ofCountable _))
      (@Encodable.encode_injective _ (Encodable.ofCountable _))
  let _ : LinearOrder (((ZMod (L 0) × SliceSpace L 0) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have : Fact (0 < r) := ⟨hr⟩
  have ht : 0 < (if P then (1 : ℝ) / 8 else 1 / 4) := by split_ifs <;> norm_num
  have hW := fun a ↦ h.coordWordObs hq ht (W a)
  unfold IsWeylInsertion at hW
  choose t₀ yJ rJ LS X hl hr' hLS hJi hΛ hx hC hz hR hG using hW
  -- the kernels of the slice trace estimate
  have hspec := (exists_regularizedKernels_localWeylFamily (J := fun _ : Fin k ↦ J)
    (S := fun _ ↦ S) (n := 2) (q := q) hq.ne' yJ LS (fun _ ↦ if P then (1 : ℝ) / 8 else 1 / 4)
    (fun _ ↦ ht) X hx).choose_spec
  set kr := (exists_regularizedKernels_localWeylFamily (J := fun _ : Fin k ↦ J)
    (S := fun _ ↦ S) (n := 2) (q := q) hq.ne' yJ LS (fun _ ↦ if P then (1 : ℝ) / 8 else 1 / 4)
    (fun _ ↦ ht) X hx).choose with hkrdef
  obtain ⟨⟨count, δ, Q, lam, cc, Mm, u, hQ, -, -, hu, hX, hkr⟩, -, -, -, -, -, -, hk⟩ := hspec
  have hGp := fun a ↦ hG a (Fin (count a)) (δ a) (Q a) (lam a) (cc a)
    (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (Mm a z)) (u a) (hQ a) (hu a) (hX a)
  have hGa : ∀ a, AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a) G =
      coverLatticeInsKernel (fun j ↦ (Fin.cons (t₀ a) (yJ a j), rJ a j)) (fun _ ↦ Fin.last 3)
        hadamardUnitaryDouble
        (Sum.elim (fun k ↦ if k = 0 then 1 else -1) (fun k ↦ if k = 0 then -1 else 1))
        w ρ q (t₀ a) (LS a) (yJ a) (kr a) := fun a ↦
    (hGp a).trans (congrArg (coverLatticeInsKernel _ _ _ _ w ρ q _ _ _)
      (funext fun A ↦ funext fun B ↦ (hkr a A B).symm))
  have hbox : ∀ a, AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a) G ∈
      boxObsEven (Fin 2 ⊕ Fin 2) r (coordWordAff (W a) • z) R := fun a ↦ by
    rw [hGp a, ← hz a, ← hR a]
    exact coverLatticeInsKernel_localWeyl_mem_boxObsEven_sharp hrq (rJ a) (hl a) (hr' a) w ρ
      (t₀ a) (hLS a) (yJ a) (hΛ a) ht (hx a) (hQ a) (hu a) (hX a)
  have hU : EmbedsDisjointly (cubicProjHom L).ker
      fun a ↦ cube (coordWordAff (W a) • z) R := by
    simpa only [smul_cube_eq] using hp.embedsDisjointly
  have hadm : ∀ a, AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) (W a) G ∈
      admissible (Fin 2 ⊕ Fin 2) r (cubicProjHom L).ker (cube (coordWordAff (W a) • z) R) :=
    fun a ↦ mem_admissible_of_mem_boxObsEven (hbox a) subset_rfl (hU.1 a)
  -- the flat backgrounds
  obtain ⟨β₀C, hβ₀CF, hβ₀C⟩ :=
    exists_fieldStrength_eq_zero_linkField_eq_cubicBackground L hr.ne' 1
  have hbg := (exists_linkField_eq_slabBackground_cubicBackground (T := ZMod (L 0)) (n := 1)
    (r := r) (1 : ZMod (L 0)) (fun j ↦ L ((0 : Fin 3).succAbove j)) hr.ne' (-1) 1).choose_spec
  set β₀ := (exists_linkField_eq_slabBackground_cubicBackground (T := ZMod (L 0)) (n := 1)
    (r := r) (1 : ZMod (L 0)) (fun j ↦ L ((0 : Fin 3).succAbove j)) hr.ne' (-1) 1).choose
    with hβ₀def
  have hβ₀'F : fieldStrength _ r 1 ((configurationCongr r 1
      (fun_timeHom_single (1 : ZMod (L 0)) (sliceSteps L 0))).symm β₀) = 0 := by
    exact (fieldStrength_configurationCongr_symm
      (fun_timeHom_single (1 : ZMod (L 0)) (sliceSteps L 0)) β₀).trans hbg.1
  have hβ₀' : linkField ((configurationCongr r 1
      (fun_timeHom_single (1 : ZMod (L 0)) (sliceSteps L 0))).symm β₀) =
        slabBackground (sliceBackground L 0) (-1) := by
    exact (linkField_configurationCongr_symm
      (fun_timeHom_single (1 : ZMod (L 0)) (sliceSteps L 0)) β₀).trans (hbg.2.trans
        (congrArg (fun u ↦ slabBackground (T := ZMod (L 0)) u (-1))
          (sliceBackground_eq_cubicBackground L 0)).symm)
  have h12 := (chamberFunctional_coverTwist_eq_cubicBackground L (s := Fin 2 ⊕ Fin 2)
    (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M hr hτ hb hbox hU
    (fun F ↦ Complex.exp (((∑ σ, β σ * F σ : ℝ) : ℂ) * Complex.I)) hβ₀CF hβ₀C).trans
    (chamberFunctional_cubicBackground_eq_slab L (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      w ρ M hr hadm (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) β hβ₀CF hβ₀C hβ₀'F hβ₀')
  -- the placement in the slab torus
  have hp' : IsPlacement (timeHom (1 : ZMod (L 0)) (sliceSteps L 0)).ker (cube z R)
      fun a ↦ coordWordAff (W a) := by
    rw [ker_timeHom_sliceSteps]
    exact hp
  have hinj : ∀ a, Function.Injective fun j ↦ (yJ a j,
      (⟨rJ a j, hl a j⟩ : {r : SignedPerm (Fin 3) // r.left 0 = 1})) := fun a j j' hjj ↦
    hJi a (by
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at hjj ⊢
      exact hjj)
  let c' : ∀ a, J ↪ SlabLabel 2 (Fin 2 → ℤ) := fun a ↦
    ⟨fun j ↦ (yJ a j, ⟨rJ a j, hl a j⟩), hinj a⟩
  have hcube : ∀ a, coordWordAff (W a) • cube z R =
      cube (insBoxSharpCenter (t₀ a) (yJ a)) (insBoxSharpRadius (t₀ a) (yJ a)) := fun a ↦ by
    rw [smul_cube_eq, hz a, hR a]
  have hctr : ∀ a j, intVec (Fin.cons (t₀ a) (yJ a j) : Fin 3 → ℤ) ∈
      cube (insBoxSharpCenter (t₀ a) (yJ a)) (insBoxSharpRadius (t₀ a) (yJ a)) := fun a j ↦
    cube_subset_insBoxSharp (t₀ a) (yJ a) j (Or.inl rfl) (fun i ↦ by simp)
  have hJ : ∀ a j, vertexEquiv (Fin.cons (t₀ a) (c' a j).1) ∈
      cellsIn (coordWordAff (W a) • cube z R) 0 := fun a j ↦ by
    rw [hcube a]
    exact vertexEquiv_mem_cellsIn_iff.2 (hctr a j)
  have hS : ∀ a σ, linkEquiv (Fin.cons (t₀ a) (LS a σ).1, (LS a σ).2.succ) ∈
      cellsIn (coordWordAff (W a) • cube z R) 1 := fun a σ ↦ by
    rw [hcube a]
    exact ((insertion_cells_mem_insBoxSharp (t₀ a) (yJ a) (LS a) (hΛ a)).1 σ).2.1
  have hs : ∀ a, |(t₀ a : ℝ) - (coordWordAff (W a) • z) 0| ≤ R := fun a ↦ by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    have hmem := hctr a j 0
    rw [hz a, hR a] at hmem
    simpa [intVec] using hmem
  obtain ⟨e, he, hrep⟩ := exists_timeOrder (L 0) (by have := hL4 0; omega)
  have hcl := (hp'.embedsDisjointly.exists_spatial_slabLabel_embeddings t₀ c'
    (fun a j ↦ vertexEquiv_mem_cellsIn_iff.1 (hJ a j))).choose_spec.1
  have h3 := chamberFunctional_slab_eq_integral_lowerChamber L e hrep w ρ M hr hrq t₀ yJ rJ hl
    (fun a j ↦ (hp'.embedsDisjointly.exists_spatial_slabLabel_embeddings t₀ c'
      (fun a j ↦ vertexEquiv_mem_cellsIn_iff.1 (hJ a j))).choose a j) hcl LS kr
    (fun a A' A z ↦ hk a A' A z) (fun a ↦ by rw [← hGa a]; exact hadm a)
    (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I)) (slicePullback L 0 β) β₀
  simp only [← hGa] at h3
  have hEq := h12.trans h3
  -- the slice trace estimate
  let _ : MeasurableSpace (Finset (SlabIndex (Fin 2 ⊕ Fin 2) 2
    (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2)) := ⊤
  have : MeasurableSingletonClass (Finset (SlabIndex (Fin 2 ⊕ Fin 2) 2
      (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2)) :=
    ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  let _ : ∀ j : Fin 3, MeasurableSpace (Finset {x : SlabIndex (Fin 2 ⊕ Fin 2) 2
      (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2 //
        (slabLabel (ofLex x).1).1.2.1.right⁻¹ 0 = j}) := fun _ ↦ ⊤
  have : ∀ j : Fin 3, MeasurableSingletonClass (Finset {x : SlabIndex (Fin 2 ⊕ Fin 2) 2
      (∀ i : Fin 2, ZMod ((fun j ↦ L ((0 : Fin 3).succAbove j)) i)) ×ₗ Fin 2 //
        (slabLabel (ofLex x).1).1.2.1.right⁻¹ 0 = j}) :=
    fun _ ↦ ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩
  have h1 := chamberFunctional_one_eq_integral_photonFermionWeight_slab L w ρ M hr hτ hb
  rw [sliceBackground_eq_cubicBackground L 0] at hEq h1
  have hle := Complex.real_le_real.2 (norm_integral_lowerChamber_le L e he P hrq hw0 hw3 hρ M t₀
    yJ rJ hl hr' hinj LS (fun a ↦ linkEquiv.injective.comp (hLS a)) z R _ hp' hs hJ hS X hx hC ht
    (slicePullback L 0 β))
  refine (congrArg (fun x : ℂ ↦ ((‖x‖ : ℝ) : ℂ)) hEq).trans_le (hle.trans_eq ?_)
  rw [h1, Complex.ofReal_mul, Complex.ofReal_pow]

/-- **prop:diag-coordinate-insertions, the clause of `G_X`** (QED3.tex 31a47c5:3110–3111, "The
insertion `G_X` satisfies eq:diag-coordinate-bound with `C = ‖X‖`"): every Weyl insertion at the
heat parameter `1/4` (`G_X = G[k_X^{(1/4)}]`, eq:diag-operator-insertions; witness
`isWeylInsertion_coverLatticeInsKernel`) of norm `C = ‖X‖` with cube `B♯ = cube z R` satisfies the
coordinate bound `C` in `B♯`, under the source's standing assumptions (QED3.tex 31a47c5:516,
`q > 0`, `|ρ| ≤ 1`, `w₀, w₃ ≥ 0`; `r_q = 2π/q`, :560). -/
theorem IsWeylInsertion.coordinateBound {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w 3) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) {C : ℝ} {z : Fin 3 → ℝ} {R : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (h : IsWeylInsertion J S q w ρ (1 / 4) C z R G) : CoordinateBound r w ρ M G z R C := by
  have h' := IsWeylInsertion.coordinateBound_of_heat False hq hr hrq hw0 hw3 hρ M
    (show IsWeylInsertion J S q w ρ (if False then 1 / 8 else 1 / 4) C z R G by simpa using h)
  simpa using h'

/-- **prop:diag-coordinate-insertions, the clause of `G'_X`** (QED3.tex 31a47c5:3111–3112, "The
insertion `G'_X` satisfies it with `C = 2^{|S|/2}‖X‖`"): every Weyl insertion at the heat parameter
`1/8` (`G'_X = G[k_X^{(1/8)}]`) of norm `C = ‖X‖` with cube `B♯ = cube z R` satisfies the
coordinate bound `2^{|S|/2} C` in `B♯`, under the source's standing assumptions. -/
theorem IsWeylInsertion.coordinateBound_primed {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hrq : r * q = 2 * Real.pi) {w : Fin 4 → ℝ} (hw0 : 0 ≤ w 0) (hw3 : 0 ≤ w 3) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (M : ℝ) {C : ℝ} {z : Fin 3 → ℝ} {R : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (h : IsWeylInsertion J S q w ρ (1 / 8) C z R G) :
    CoordinateBound r w ρ M G z R ((2 : ℝ) ^ ((Fintype.card S : ℝ) / 2) * C) := by
  have h' := IsWeylInsertion.coordinateBound_of_heat True hq hr hrq hw0 hw3 hρ M
    (show IsWeylInsertion J S q w ρ (if True then 1 / 8 else 1 / 4) C z R G by simpa using h)
  simpa using h'

end Bound

/-! ### Closure under the coordinate group -/

section Closure

/-- The geometric element of a concatenated word is the product. -/
theorem coordWordAff_append {n : ℕ} (W W' : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ))) :
    coordWordAff (W ++ W') = coordWordAff W * coordWordAff W' := by
  simp [coordWordAff, List.prod_append]

/-- The image of an observable under a concatenated word. -/
theorem coordWordObs_append {n : ℕ} {s : Type*} [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
    (W W' : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ)))
    (G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coordWordObs γ (W ++ W') G = coordWordObs γ W (coordWordObs γ W' G) := by
  simp [coordWordObs, List.foldr_append]

/-- **Every word of the coordinate group is in `W_c`** (translations and coordinate mirrors have
trivial directions). -/
theorem coordWordAff_mem_coordSubgroup {n : ℕ}
    (W : List ((Fin (n + 1) → ℤ) ⊕ (Fin (n + 1) × ℤ))) :
    coordWordAff W ∈ coordSubgroup (Fin (n + 1)) := by
  induction W with
  | nil => exact (coordSubgroup _).one_mem
  | cons m W ih =>
    rw [coordWordAff_cons]
    refine (coordSubgroup _).mul_mem ?_ ih
    rcases m with v | ⟨μ, c⟩
    · exact mem_coordSubgroup.2 (dirs_translation v)
    · refine mem_coordSubgroup.2 ?_
      change SignedPerm.dirs (mirrorReflection (Pi.single μ 1)
        (by simp [dotProduct, Pi.single_apply]) c).right = _
      rw [right_mirrorReflection_single]
      rfl

/-- **A placement of the image `g' • B` is a placement of `B`** by the products `g a * g'`, for
`g'` in the coordinate group. -/
theorem _root_.CubicalCochain.IsPlacement.mul_right {ι : Type*} [DecidableEq ι]
    {Γ : AddSubgroup (ι → ℤ)} {B : Set (ι → ℝ)} {κ : Type*} {g : κ → AffineSignedPerm ι}
    {g' : AffineSignedPerm ι} (h : IsPlacement Γ (g' • B) g) (hg' : g' ∈ coordSubgroup ι) :
    IsPlacement Γ B fun a ↦ g a * g' := by
  refine ⟨h.nonempty, h.finite, fun a ↦ (coordSubgroup ι).mul_mem (h.mem_coordSubgroup a) hg',
    fun a ↦ ?_, fun a a' γ hγ hne ↦ ?_, fun μ ↦ ?_⟩
  · rw [mul_smul]
    exact h.embeds a
  · rw [mul_smul, mul_smul]
    exact h.disjoint a a' γ hγ hne
  · obtain ⟨σ, hσ, hfree⟩ := h.freeColumn μ
    refine ⟨σ, hσ, fun a γ hγ t ↦ ?_⟩
    rw [mul_smul]
    exact hfree a γ hγ t

/-- **The coordinate bound is invariant under the coordinate group** (QED3.tex 31a47c5:3114–3115,
3217–3219, "A signed permutation transports the torus, the free columns and the placements", for
the elements of `W_c`: translations and signed coordinate reflections, in particular every
diagonal signed permutation `x ↦ (±x₁, ±x₂, ±x₃)`): if `G` satisfies the coordinate bound `C` in
`cube y R`, its image under every word of the coordinate group satisfies it in the image cube. A
placement of the image cube is a placement of `cube y R` by the concatenated words
(`IsPlacement.mul_right`). These images are by the Grassmann reflections `Θ`; the transport
clause for every signed permutation, through the linear `W`-covariance, is
`CoordinateBound.signedPerm` (CoordinatePermutation). -/
theorem CoordinateBound.coordWordObs {r : ℝ} {w : Fin 4 → ℝ} {ρ M : ℝ}
    {G : (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    {y : Fin 3 → ℝ} {R C : ℝ} (h : CoordinateBound r w ρ M G y R C)
    (W' : List ((Fin 3 → ℤ) ⊕ (Fin 3 × ℤ))) :
    CoordinateBound r w ρ M
      (AbelianGauge.coordWordObs (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) W' G)
      (coordWordAff W' • y) R C := by
  refine ⟨h.1, fun L _ _ hL τ b hτ hb k W hp β ↦ ?_⟩
  have hp' : IsPlacement (cubicProjHom L).ker (cube y R)
      fun a ↦ coordWordAff (W a ++ W') := by
    simp only [coordWordAff_append]
    rw [← smul_cube_eq] at hp
    exact hp.mul_right (coordWordAff_mem_coordSubgroup W')
  have key := h.2 L hL τ b hτ hb k (fun a ↦ W a ++ W') hp' β
  simpa only [coordWordObs_append] using key

end Closure

end AbelianGauge
