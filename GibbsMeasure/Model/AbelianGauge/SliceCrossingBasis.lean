/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.SliceInsertionRealisation
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization.Unitary
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.HalfSlab.Phase

/-!
# Crossing phases in the slice Fock coordinates

The crossing-to-cut conversion multiplies each occupied mode by `i ev`. It acts on the
existing signed Fock localisation by unitary conjugation, retaining both reordering signs
and the unchanged complementary occupation. Constant Fock conjugation preserves the local
Weyl algebra and its norm. These are coordinate identities for C10-MT; the printed mixed
trace and the transport of its half-slab matrices are separate obligations.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory CubicalCell CubicalCochain ExteriorAlgebra Complex
  BoundedContinuousFunction
open scoped InnerProductSpace

namespace AbelianGauge

section Fock

variable {K Λ : Type*} [LinearOrder K] [Fintype K] [LinearOrder Λ] [Fintype Λ]

/-- Mode phases pass through the existing signed localisation by full Fock conjugation. -/
theorem fockLocalisation_conj_fockWeight (emb : Λ ↪ K)
    (M : Matrix (Finset Λ) (Finset Λ) ℂ) {d : K → ℂ} (hd : ∀ m, d m ∈ unitary ℂ) :
    fockLocalisation K emb (fockWeight (d ∘ emb) * M * (fockWeight (d ∘ emb))ᴴ) =
      fockWeight d * fockLocalisation K emb M * (fockWeight d)ᴴ :=
  fockTensor_fockMap_conj_fockWeight emb M hd

omit [Fintype K] in
/-- The occupation coefficients of a phase-converted local matrix, including unequal
complementary occupations. The two signs come from ordering the modes and merging them. -/
theorem fockLocalisation_conj_fockWeight_map_union (emb : Λ ↪ K)
    (M : Matrix (Finset Λ) (Finset Λ) ℂ) (d : Λ → ℂ) {b b' : Finset K}
    (hb : Disjoint b (Finset.univ.map emb)) (hb' : Disjoint b' (Finset.univ.map emb))
    (a a' : Finset Λ) :
    fockLocalisation K emb (fockWeight d * M * (fockWeight d)ᴴ)
        (a.map emb ∪ b) (a'.map emb ∪ b') =
      reorderSign (a.map emb) b * invSign emb a *
        (reorderSign (a'.map emb) b' * invSign emb a') *
        ((∏ m ∈ a, d m) * M a a' * star (∏ m ∈ a', d m)) *
        (1 : Matrix (Finset K) (Finset K) ℂ) b b' := by
  rw [fockLocalisation_map_union emb _ hb hb']
  simp only [fockWeight, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
    Matrix.mul_diagonal, Pi.star_apply]

end Fock

/-- The source spin eigenvalues give unitary crossing phases. The hypothesis is the
Clifford eigenvalue identity, stronger than the bound used for Gaussian estimates. -/
theorem crossingPhase_mem_unitary {spin : Type*} {ev : spin → ℝ}
    (hev : ∀ σ, ev σ ^ 2 = 1) (σ : spin) : I * (ev σ : ℂ) ∈ unitary ℂ := by
  have hsq : (ev σ : ℂ) * (ev σ : ℂ) = 1 := by
    exact_mod_cast (show ev σ * ev σ = 1 by simpa only [sq] using hev σ)
  constructor <;> simp only [star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal] <;> linear_combination hsq - (ev σ : ℂ) ^ 2 * Complex.I_sq

open AffineSignedPerm in
/-- The actual insertion matrix in cut coordinates is conjugated by the crossing spin
unitary. This is the basis conversion; the local matrix itself is retained. -/
theorem linkInsMatrix_eq_conj_fockLocalisation_mul_fockWeight
    {n : ℕ} {Y spin J : Type*} [Fintype Y] [Fintype spin] [Fintype J]
    [LinearOrder (J × Fin 2 × spin)] {ev : spin → ℝ}
    (hev : ∀ σ, ev σ ^ 2 = 1) (cl : J ↪ SlabLabel n Y)
    (M : Matrix (Finset (J × Fin 2 × spin)) (Finset (J × Fin 2 × spin)) ℂ)
    (θ : SlabIndex spin n Y ×ₗ Fin 2 → ℂ) :
    let d := fun m : SlabIndex spin n Y ×ₗ Fin 2 ↦
      I * (ev (slabLabel (ofLex m).1).2 : ℂ)
    linkInsMatrix ev cl M θ =
      fockWeight d * fockLocalisation (SlabIndex spin n Y ×ₗ Fin 2)
        (revLinkModeEmb cl) M * (fockWeight d)ᴴ * fockWeight θ := by
  intro d
  have hd : ∀ m, d m ∈ unitary ℂ := fun m ↦ crossingPhase_mem_unitary hev _
  have he (m : J × Fin 2 × spin) : d (revLinkModeEmb cl m) = I * (ev m.2.2 : ℂ) := by
    simp only [d, revLinkModeEmb, Function.Embedding.coeFn_mk, ofLex_toLex,
      Equiv.apply_symm_apply]
  have hstar : (fockWeight (d ∘ revLinkModeEmb cl))ᴴ =
      fockWeight (fun m : J × Fin 2 × spin ↦ -I * (ev m.2.2 : ℂ)) := by
    rw [conjTranspose_fockWeight]
    congr 1
    funext m
    simp only [Pi.star_apply, Function.comp_apply, he, star_mul,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    exact mul_comm _ _
  have hlocal := fockLocalisation_conj_fockWeight (revLinkModeEmb cl) M hd
  rw [hstar] at hlocal
  have heq : d ∘ revLinkModeEmb cl = fun m : J × Fin 2 × spin ↦ I * (ev m.2.2 : ℂ) :=
    funext he
  rw [heq] at hlocal
  exact (linkInsMatrix_eq_fockLocalisation_mul_fockWeight ev cl M θ).trans
    (congrArg (fun A ↦ A * fockWeight θ) hlocal)

section Local

variable {ι Λ S : Type*} [LinearOrder ι] [LinearOrder Λ] [Fintype Λ] [Fintype S]
  {k : ℕ} {q : ℝ} {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- A constant diagonal unitary changes Fock coordinates without changing the local Weyl
algebra or the norm of the original local operator. No normal form is assumed. -/
theorem fourierMultiplier_fockWeight_conj_mem_norm
    (d : Λ → ℂ) (hd : ∀ m, d m ∈ unitary ℂ)
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    let U := Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d)))
    U * x * star U ∈ localWeylAlgebra k q site c s ∧ ‖U * x * star U‖ = ‖x‖ := by
  intro U
  have hD : Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d) ∈ unitary _ :=
    Unitary.map_mem (Matrix.toEuclideanCLM (𝕜 := ℂ)) (fockWeight_mem_unitaryGroup hd)
  let v := const (EuclideanSpace ℝ S)
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d))
  have hv : star v * v = 1 := BoundedContinuousFunction.ext fun _ ↦ hD.1
  have hv' : v * star v = 1 := BoundedContinuousFunction.ext fun _ ↦ hD.2
  have hU : U ∈ unitary _ := by
    constructor
    · have h : star U * U = Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (star v * v) := by rw [map_mul, map_star]
      exact h.trans ((congrArg (Lp.fourierMultiplierStarAlgHom _) hv).trans (map_one _))
    · have h : U * star U = Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (v * star v) := by rw [map_mul, map_star]
      exact h.trans ((congrArg (Lp.fourierMultiplierStarAlgHom _) hv').trans (map_one _))
  have hmem : U ∈ localWeylAlgebra k q site c s :=
    fourierMultiplier_const_mem_localWeylAlgebra (toEuclideanCLM_diagonal_mem_gaugeGrading _)
  refine ⟨mul_mem (mul_mem hmem hx) (star_mem hmem), ?_⟩
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
    CStarRing.norm_mem_unitary_mul _ hU]

end Local

section Realisation

variable {X ι Λ K S : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
  [LinearOrder Λ] [Fintype Λ] [LinearOrder K] [Fintype K] [Fintype S]
  [MeasurableSpace (Finset K)] [MeasurableSingletonClass (Finset K)]
  {e : ι → X} {r q : ℝ} {k : ℕ} {φ : (ι → ℤ) → X}
  {s : S → CubicalCell (ι → ℤ) ι (k + 1)}

/-- Constant Fock operators realise as the existing signed localisation, for every matrix.
This fixes the same occupation convention on the local and quotient spaces. -/
theorem sliceRealisation_fourierMultiplier_const (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    (M : Matrix (Finset Λ) (Finset Λ) ℂ) :
    sliceRealisation e K hr φ s emb q (Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) M))) =
        Lp.fibreMatrix (fockLocalisation K emb M) := by
  have hδ : ∀ _ : Fin 1, HasIntegerCharge k q s 0 :=
    fun _ ↦ hasIntegerCharge_of_forall_eq_mul_intCast (n := 0) s fun _ ↦ by simp
  have ht : Lp.translate (EuclideanSpace ℂ (Finset Λ)) (0 : EuclideanSpace ℝ S) = 1 := by
    ext1 f
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_translate (0 : EuclideanSpace ℝ S) f] with x hx
    rw [hx, sub_zero]
    rfl
  have hrep : Lp.weylPresentation (EuclideanSpace ℂ (Finset Λ)) (fun _ : Fin 1 ↦ 0)
      (fun _ ↦ Measure.dirac (0 : EuclideanSpace ℝ S)) (fun _ _ ↦ (1 : ℂ))
      (fun _ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) M) =
        Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
          (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) M)) := by
    rw [Lp.weylPresentation, Fin.sum_univ_one, Lp.weyl_zero, one_mul,
      ContinuousLinearMap.weakIntegral_dirac, neg_zero, ht, one_smul, one_mul,
      Lp.fourierMultiplier_const]
  refine (congrArg (sliceRealisation e K hr φ s emb q) hrep.symm).trans
    ((sliceRealisation_eq emb hr hφ hs hrq (fun _ ↦ integrable_const (1 : ℂ)) hδ
      (fun _ ↦ M)).trans ?_)
  have h := Lp.weylFibre_const
    (T := sliceElectric (k := k + 1) e (Finset K) hr (linkExtension φ s))
    (W := slicePhase (k := k) e (Finset K) hr φ s)
    (sliceElectric_zero (e := e) (k := k + 1) (I := Finset K) hr)
    (slicePhase_zero (e := e) (k := k) (I := Finset K) hr) 1
    (Lp.fibreMatrix (fockLocalisation K emb M)) (0 : EuclideanSpace ℝ S)
  simpa only [map_one, one_mul] using h

/-- Changing the local Fock phases transports the quotient operator by the same signed
localisation. This holds for the original local element, independently of a normal form. -/
theorem sliceRealisation_fockWeight_conj (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
    (d : Λ → ℂ)
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) :
    let U := Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d)))
    let H := ↥(Lp ℂ 2 (sliceMeasure e r (k + 1) (Finset K)))
    let D : H →L[ℂ] H := Lp.fibreMatrix (E := ℂ)
      (μ := (volume : Measure (Configuration e r (k + 1))))
      (fockLocalisation K emb (fockWeight d))
    sliceRealisation e K hr φ s emb q (U * x * star U) =
      D * sliceRealisation e K hr φ s emb q x * star D := by
  intro U H D
  have hU : U ∈ localWeylAlgebra k q site c s :=
    fourierMultiplier_const_mem_localWeylAlgebra (toEuclideanCLM_diagonal_mem_gaugeGrading _)
  have hmul := sliceRealisation_mul emb hr hφ hs hrq (mul_mem hU hx) (star_mem hU)
  have hleft := sliceRealisation_mul emb hr hφ hs hrq hU hx
  have hstar := sliceRealisation_star emb hr hφ hs hrq hU
  have hreal := sliceRealisation_fourierMultiplier_const emb hr hφ hs hrq (fockWeight d)
  change sliceRealisation e K hr φ s emb q U = D at hreal
  exact hmul.trans (congrArg₂ (fun A B : H →L[ℂ] H ↦ A * B)
    (hleft.trans (congrArg (fun A : H →L[ℂ] H ↦ A *
      sliceRealisation e K hr φ s emb q x) hreal))
    (hstar.trans (congrArg star hreal)))

/-- Every translated quotient realisation retains the original norm bound after a unitary
change of crossing phases. In particular the spin conversion does not alter a local norm. -/
theorem norm_sliceRealisation_fockWeight_conj_le (emb : Λ ↪ K) (hr : 0 < r)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i)
    (hs : Function.Injective fun σ ↦ (⟨φ (s σ).site, (s σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (hrq : r * q = 2 * Real.pi)
    {site : Λ → CubicalCell (ι → ℤ) ι k} {c : Λ → ℤ}
    (d : Λ → ℂ) (hd : ∀ m, d m ∈ unitary ℂ)
    {x : Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S)) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset Λ)) 2 (volume : Measure (EuclideanSpace ℝ S))}
    (hx : x ∈ localWeylAlgebra k q site c s) (β : EuclideanSpace ℝ S) :
    let U := Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset Λ))
      (const (EuclideanSpace ℝ S) (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight d)))
    ‖sliceRealisation e K hr φ s emb q (Lp.weyl _ β * (U * x * star U) *
      Lp.weyl _ (-β))‖ ≤ ‖x‖ := by
  intro U
  have hc := fourierMultiplier_fockWeight_conj_mem_norm d hd hx
  exact (norm_sliceRealisation_le emb hr hφ hs hrq hc.1 β).trans (le_of_eq hc.2)

end Realisation

/-- Ordered modulated local realisations keep the product of the original local norms.
The empty family is included, even when the slice Hilbert space is zero. -/
theorem norm_list_prod_sliceRealisation_conj_le
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
    [MeasurableSingletonClass (Finset K)] {e : ι → X} {r q : ℝ} {k : ℕ}
    {S Λ : α → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Λ i)] [∀ i, LinearOrder (Λ i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hrq : r * q = 2 * Real.pi)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (hs : ∀ i, Function.Injective fun σ ↦ (⟨φ (s i σ).site, (s i σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (emb : ∀ i, Λ i ↪ K)
    (site : ∀ i, Λ i → CubicalCell (ι → ℤ) ι k) (c : ∀ i, Λ i → ℤ)
    (x : ∀ i, Lp (EuclideanSpace ℂ (Finset (Λ i))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (Λ i))) 2 (volume : Measure (EuclideanSpace ℝ (S i))))
    (hx : ∀ i, x i ∈ localWeylAlgebra k q (site i) (c i) (s i))
    (β : ∀ i, EuclideanSpace ℝ (S i)) (l : List α) :
    let B := fun i ↦ sliceRealisation e K hr φ (s i) (emb i) q
      (Lp.weyl _ (β i) * x i * Lp.weyl _ (-β i))
    ‖(l.map B).prod‖ ≤ (l.map fun i ↦ ‖x i‖).prod := by
  intro B
  have hB (i) : ‖B i‖ ≤ ‖x i‖ :=
    norm_sliceRealisation_le (emb i) hr hφ (hs i) hrq (hx i) (β i)
  induction l with
  | nil => exact ContinuousLinearMap.norm_id_le
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (norm_mul_le _ _).trans (mul_le_mul (hB i) ih (norm_nonneg _) (norm_nonneg _))

/-- The ordered product of translated local realisations keeps the product of the original
local norms, including after crossing phase conversion and for an empty insertion family. -/
theorem norm_list_prod_sliceRealisation_fockWeight_conj_le
    {X ι K α : Type*} [AddCommGroup X] [Fintype X] [LinearOrder ι] [Fintype ι]
    [LinearOrder K] [Fintype K] [MeasurableSpace (Finset K)]
    [MeasurableSingletonClass (Finset K)] {e : ι → X} {r q : ℝ} {k : ℕ}
    {S Λ : α → Type*} [∀ i, Fintype (S i)] [∀ i, Fintype (Λ i)] [∀ i, LinearOrder (Λ i)]
    (hr : 0 < r) (φ : (ι → ℤ) → X)
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e i) (hrq : r * q = 2 * Real.pi)
    (s : ∀ i, S i → CubicalCell (ι → ℤ) ι (k + 1))
    (hs : ∀ i, Function.Injective fun σ ↦ (⟨φ (s i σ).site, (s i σ).dirs⟩ :
      CubicalCell X ι (k + 1))) (emb : ∀ i, Λ i ↪ K)
    (site : ∀ i, Λ i → CubicalCell (ι → ℤ) ι k) (c : ∀ i, Λ i → ℤ)
    (d : ∀ i, Λ i → ℂ) (hd : ∀ i m, d i m ∈ unitary ℂ)
    (x : ∀ i, Lp (EuclideanSpace ℂ (Finset (Λ i))) 2
        (volume : Measure (EuclideanSpace ℝ (S i))) →L[ℂ]
      Lp (EuclideanSpace ℂ (Finset (Λ i))) 2 (volume : Measure (EuclideanSpace ℝ (S i))))
    (hx : ∀ i, x i ∈ localWeylAlgebra k q (site i) (c i) (s i))
    (β : ∀ i, EuclideanSpace ℝ (S i)) (l : List α) :
    let U := fun i ↦ Lp.fourierMultiplierStarAlgHom (EuclideanSpace ℂ (Finset (Λ i)))
      (const (EuclideanSpace ℝ (S i)) (Matrix.toEuclideanCLM (𝕜 := ℂ) (fockWeight (d i))))
    let B := fun i ↦ sliceRealisation e K hr φ (s i) (emb i) q
      (Lp.weyl _ (β i) * (U i * x i * star (U i)) * Lp.weyl _ (-β i))
    ‖(l.map B).prod‖ ≤ (l.map fun i ↦ ‖x i‖).prod := by
  intro U B
  have hmem (i) := fourierMultiplier_fockWeight_conj_mem_norm (d i) (hd i) (hx i)
  have h := norm_list_prod_sliceRealisation_conj_le hr φ hφ hrq s hs emb site c
    (fun i ↦ U i * x i * star (U i)) (fun i ↦ (hmem i).1) β l
  have hnorm : (l.map fun i ↦ ‖U i * x i * star (U i)‖).prod =
      (l.map fun i ↦ ‖x i‖).prod :=
    congrArg List.prod (List.map_congr_left fun i _ ↦ (hmem i).2)
  exact h.trans_eq hnorm

end AbelianGauge
