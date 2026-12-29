/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.PlaneChain
public import GibbsMeasure.Model.AbelianGauge.PlaneReflection
public import GibbsMeasure.Model.AbelianGauge.AxisReflection
public import GibbsMeasure.Model.ChamberDirac.ChamberChainReflection
public import GibbsMeasure.Model.SlabDirac
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.SlabMirror
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliHadamard
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SigmaBlock

/-!
# The reflection of a slab of a coordinate chain in a site plane

On the cylinder `ℤ³ / S` of a cross-section along the coordinate normal `e₁`
(`CubicalCochain.PlaneCylinder`, `axisNormal`), the slabs of a chain between site planes are
reflected into one another by the reflection `x₁ ↦ -x₁` of the cylinder moved by the slab
translation. This file supplies the instances of the fermion and photon reflection identities of
[LP1] `eq:slab-matrix-adjoint` and `eq:slab-operator-rules` for these slabs.

* **The spin frame of `e₁`** (`pauliFrame`): the Pauli triple conjugated by the Hadamard frame,
  `σ' = H σ H`, has `σ'₁ = σ₃` diagonal, so the spin reflection `γ'_{e₁} = diag(σ₃, -σ₃)` is
  diagonal (`spinMatrix_pauliFrame_axisNormal`). It is a Hermitian Clifford triple, and the
  photon–fermion weight does not depend on the frame (`photonFermionWeight_pauliFrame`): the
  chamber Dirac matrices are unitarily conjugate. On Grassmann integrands the change of frame is
  the substitution `ℓ_V` of the spinor generators (`chamberFunctional_conj`); for the doubled
  frame it is the Hadamard rotation `ℓ_{H ⊕ H}` (`chamberFunctional_pauliFrame`).
* **The reflection of the cylinder** is `planeRefl` in `e₁` (`x₁ ↦ -x₁`, `PlaneReflection`): it
  reverses the translations along `e₁` (`planeRefl_axisNormal_add_axis`) and fixes the cells of
  the collar of the site plane `0` with orientation `1`
  (`cellMap_planeRefl_axisNormal_of_mem_collarCells`).
* **The reflection rule on Grassmann insertions** (`eq:slab-operator-rules`): the symmetric slab
  integrand `K[G]` of a site-plane slab carries the insertion `G` of its open slab
  (`axisSymIntegrand`); the integrand of the reflected insertion `Θ (G ∘ mirror)`
  (`axisSlabReflIns`, `slabReflectIns` at the reflection of the slab) is the adjoint at the
  reflected variables (`axisSymIntegrand_axisSlabMirror`), and so is the slab operator
  (`transferOp_axisSymIntegrand_axisSlabMirror`). A real insertion is fixed by `Θ`
  (`transferOp_axisSymIntegrand_axisSlabMirror_algebraMap`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §2.2
  (`eq:reg-clifford-reflection`, the frame `e^±_n`), §4.2 (`eq:slab-matrix-adjoint`,
  `eq:slab-operator-rules`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra

namespace AbelianGauge

/-! ### The spin frame of the first coordinate -/

section Frame

/-- The Hadamard frame as a unitary matrix. -/
noncomputable def hadamardUnitary : unitaryGroup (Fin 2) ℂ :=
  ⟨pauliHadamard, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_pauliHadamard,
      pauliHadamard_mul_self]⟩

/-- **The Pauli triple in the frame of `e₁`**: `σ'_μ = H σ_μ H`, `H` the Hadamard frame. -/
noncomputable def pauliFrame (μ : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  star (hadamardUnitary : Matrix (Fin 2) (Fin 2) ℂ) * pauli μ * (hadamardUnitary : Matrix _ _ ℂ)

theorem pauliFrame_eq (μ : Fin 3) : pauliFrame μ = pauliHadamard * pauli μ * pauliHadamard := by
  rw [pauliFrame, star_eq_conjTranspose]
  change pauliHadamardᴴ * pauli μ * pauliHadamard = _
  rw [conjTranspose_pauliHadamard]

/-- **The first Pauli matrix in the frame of `e₁` is diagonal**: `σ'₁ = σ₃`. -/
theorem pauliFrame_zero : pauliFrame 0 = pauli 2 := by
  rw [pauliFrame_eq, pauliHadamard_mul_pauli_zero_mul]

theorem isHermitian_pauliFrame (μ : Fin 3) : (pauliFrame μ).IsHermitian := by
  rw [pauliFrame_eq, IsHermitian, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_pauliHadamard, (isHermitian_pauli μ).eq, Matrix.mul_assoc]

/-- **The frame triple is a Clifford triple.** -/
theorem pauliFrame_mul_add_pauliFrame_mul (μ ν : Fin 3) :
    pauliFrame μ * pauliFrame ν + pauliFrame ν * pauliFrame μ = if μ = ν then 2 else 0 := by
  have hH := pauliHadamard_mul_self
  have key : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      pauliHadamard * A * pauliHadamard * (pauliHadamard * B * pauliHadamard) =
        pauliHadamard * (A * B) * pauliHadamard := fun A B ↦ by
    calc pauliHadamard * A * pauliHadamard * (pauliHadamard * B * pauliHadamard) =
        pauliHadamard * A * (pauliHadamard * pauliHadamard) * B * pauliHadamard := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hH, Matrix.mul_one, Matrix.mul_assoc pauliHadamard A B]
  rw [pauliFrame_eq, pauliFrame_eq, key, key, ← Matrix.add_mul, ← Matrix.mul_add,
    pauli_mul_add_pauli_mul]
  split_ifs
  · rw [Matrix.mul_assoc, show (2 : Matrix (Fin 2) (Fin 2) ℂ) * pauliHadamard =
      pauliHadamard * 2 by rw [two_mul, mul_two], ← Matrix.mul_assoc, hH, Matrix.one_mul]
  · simp

/-- **The photon–fermion weight does not depend on the spin frame**: for a unitary `V` the
chamber Dirac matrices of `σ` and of `V⋆ σ V` are unitarily conjugate
(`AffineSignedPerm.det_chamberDirac_conj`). -/
theorem photonFermionWeight_conj {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {s : Type*} [Fintype s] [DecidableEq s] (p : (Fin (n + 1) → ℤ) →+ X)
    (σ : Fin (n + 1) → Matrix s s ℂ) (V : unitaryGroup s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) {r : ℝ}
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p (fun μ ↦ star (V : Matrix s s ℂ) * σ μ * (V : Matrix s s ℂ)) w ρ M τ c =
      photonFermionWeight p σ w ρ M τ c := by
  rw [photonFermionWeight, photonFermionWeight, det_chamberDirac_conj]

/-- **The photon–fermion weight does not depend on the spin frame of `e₁`**: the instance
`V = H` of `photonFermionWeight_conj`. -/
theorem photonFermionWeight_pauliFrame {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin 3) 1 → Circle) {r : ℝ}
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    photonFermionWeight p pauliFrame w ρ M τ c = photonFermionWeight p pauli w ρ M τ c :=
  photonFermionWeight_conj p pauli hadamardUnitary w ρ M τ c

open scoped Kronecker in
/-- **A unitary change of the spin frame is a substitution of the generators** ([LP1] §2.2, the
frame `e^±_n`): `Z_{V⋆ γ V}[ℓ_V G] = Z_γ[G]` for every Grassmann integrand `G`, where
`ℓ_V = pairMap (1 ⊗ V)ᵀ (1 ⊗ V⋆)` substitutes `ψ_{(x, α)} ↦ ∑_β V_{αβ} ψ_{(x, β)}` and
`ψ̄_{(x, α)} ↦ ∑_β conj V_{αβ} ψ̄_{(x, β)}`. It carries the chamber action of `γ` to that of
`V⋆ γ V` (`AffineSignedPerm.chamberDirac_conj`) and has determinant `det (1 ⊗ V⋆ V) = 1`; on
scalar integrands it is the identity (`chamberFunctional_algebraMap_conj`). -/
theorem chamberFunctional_conj {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    {s : Type*} [Fintype s] [DecidableEq s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (V : unitaryGroup s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p (fun μ ↦ star (V : Matrix s s ℂ) * γ μ * (V : Matrix s s ℂ)) w ρ M τ r
        (fun c ↦ ExteriorAlgebra.map (pairMap
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (V : Matrix s s ℂ))ᵀ
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (V : Matrix s s ℂ))) (G c)) =
      chamberFunctional p γ w ρ M τ r G := by
  rw [chamberFunctional_eq_integral, chamberFunctional_eq_integral]
  refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
  simp only
  congr 1
  have hP := map_pairMap_gaussianForm
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (V : Matrix s s ℂ))ᵀ
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (V : Matrix s s ℂ))
    (chamberDirac p γ w ρ M (τ * linkField c))
  rw [transpose_transpose, ← chamberDirac_conj p γ w ρ M (τ * linkField c) V] at hP
  have hdet : det ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ (V : Matrix s s ℂ))ᵀ *
      det ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ star (V : Matrix s s ℂ)) = 1 := by
    rw [det_transpose, mul_comm, ← det_mul, ← mul_kronecker_mul, Matrix.one_mul,
      Unitary.coe_star_mul_self, one_kronecker_one, det_one]
  rw [← hP, ← IsNilpotent.map_exp (isNilpotent_gaussianForm _), ← map_mul, berezin_map_pairMap]
  convert one_mul _ using 2
  convert hdet

/-- **The doubled frame** `V ⊕ V` of a unitary `V` on both halves of the doubled spin space
`s ⊕ s`. -/
noncomputable def unitaryDouble {s : Type*} [Fintype s] [DecidableEq s] (V : unitaryGroup s ℂ) :
    unitaryGroup (s ⊕ s) ℂ :=
  ⟨fromBlocks (V : Matrix s s ℂ) 0 0 (V : Matrix s s ℂ), by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, fromBlocks_conjTranspose,
      conjTranspose_zero, fromBlocks_multiply, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem V.2]
    simp [fromBlocks_one]⟩

/-- **The doubled frame conjugates a doubled family block by block**:
`(V ⊕ V)⋆ diag(A, -A) (V ⊕ V) = diag(V⋆ A V, -V⋆ A V)`. -/
theorem star_unitaryDouble_mul_fromBlocks_mul {s : Type*} [Fintype s] [DecidableEq s]
    (V : unitaryGroup s ℂ) (A : Matrix s s ℂ) :
    star (unitaryDouble V : Matrix (s ⊕ s) (s ⊕ s) ℂ) * fromBlocks A 0 0 (-A) *
        (unitaryDouble V : Matrix (s ⊕ s) (s ⊕ s) ℂ) =
      fromBlocks (star (V : Matrix s s ℂ) * A * (V : Matrix s s ℂ)) 0 0
        (-(star (V : Matrix s s ℂ) * A * (V : Matrix s s ℂ))) := by
  change star (fromBlocks (V : Matrix s s ℂ) 0 0 (V : Matrix s s ℂ)) * _ *
    fromBlocks (V : Matrix s s ℂ) 0 0 (V : Matrix s s ℂ) = _
  rw [star_eq_conjTranspose, fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply,
    fromBlocks_multiply, ← star_eq_conjTranspose]
  simp

/-- The Hadamard frame on both halves of the doubled spin space, `H ⊕ H` (the instance `V = H` of
`unitaryDouble`). -/
noncomputable def hadamardUnitaryDouble : unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
  unitaryDouble hadamardUnitary

/-- **The doubled frame triple is the conjugated doubled Pauli triple**:
`diag(σ'_μ, -σ'_μ) = (H ⊕ H)⋆ diag(σ_μ, -σ_μ) (H ⊕ H)` (the instance `V = H` of
`star_unitaryDouble_mul_fromBlocks_mul`). -/
theorem fromBlocks_pauliFrame_eq (μ : Fin 3) :
    fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ) =
      star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
        fromBlocks (pauli μ) 0 0 (-pauli μ) * (hadamardUnitaryDouble : Matrix _ _ ℂ) :=
  (star_unitaryDouble_mul_fromBlocks_mul hadamardUnitary (pauli μ)).symm

open scoped Kronecker in
/-- **The functional in a doubled spin frame** (the instance `V ⊕ V` of `chamberFunctional_conj`):
for a unitary `V` and a family `σ`, `Z_{diag(V⋆ σ V, -V⋆ σ V)}[ℓ_{V ⊕ V} G] = Z_{diag(σ, -σ)}[G]`,
`ℓ_{V ⊕ V}` the substitution of the spinor generators at every site. -/
theorem chamberFunctional_unitaryDouble {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × (s ⊕ s))] (p : (Fin (n + 1) → ℤ) →+ X)
    (σ : Fin (n + 1) → Matrix s s ℂ) (V : unitaryGroup s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (r : ℝ)
    (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × (s ⊕ s)) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p (fun μ ↦ fromBlocks (star (V : Matrix s s ℂ) * σ μ * (V : Matrix s s ℂ))
        0 0 (-(star (V : Matrix s s ℂ) * σ μ * (V : Matrix s s ℂ)))) w ρ M τ r
        (fun c ↦ ExteriorAlgebra.map (pairMap
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
            (unitaryDouble V : Matrix (s ⊕ s) (s ⊕ s) ℂ))ᵀ
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ
            star (unitaryDouble V : Matrix (s ⊕ s) (s ⊕ s) ℂ))) (G c)) =
      chamberFunctional p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M τ r G := by
  simp only [← star_unitaryDouble_mul_fromBlocks_mul]
  exact chamberFunctional_conj p _ (unitaryDouble V) w ρ M τ r G

open scoped Kronecker in
/-- **The functional in the frame of `e₁` is the functional in the Pauli frame** after the
Hadamard rotation `ℓ_{H ⊕ H}` of the spinor generators (the instance `V = H` of
`chamberFunctional_unitaryDouble`): `Z_{diag(σ', -σ')}[ℓ_{H ⊕ H} G] = Z_{diag(σ, -σ)}[G]`. -/
theorem chamberFunctional_pauliFrame {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin 3) 1 → Circle)
    (r : ℝ) (G : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M τ r
        (fun c ↦ ExteriorAlgebra.map (pairMap
          ((1 : Matrix (X × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))ᵀ
          ((1 : Matrix (X × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
            star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))) (G c)) =
      chamberFunctional p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r G :=
  chamberFunctional_unitaryDouble p pauli hadamardUnitary w ρ M τ r G

open scoped Kronecker in
/-- **Products of placed block insertions in the two frames**: the Hadamard rotation acts block
by block. For block insertions `F_l` placed along maps of the sites `(y, α) ↦ (f_l y, α)`
injective on the block (`AffineSignedPerm.injOn_chamberProj_stdChamberBlock` along a chain), the
functional in the Pauli frame of their product is the functional in the frame of `e₁` of the
product of the rotated insertions `ℓ_{H ⊕ H} F_l` (`chamberFunctional_pauliFrame`,
`ExteriorAlgebra.pairMap_one_kronecker_comp_extendByZero`). -/
theorem chamberFunctional_pauliFrame_list_prod {X Y : Type*} [AddCommGroup X] [Fintype X]
    [DecidableEq X] [DecidableEq Y] [LinearOrder ((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin 3) 1 → Circle)
    (r : ℝ) {B : Set (Y × SignedPerm (Fin 3))}
    [Fintype {z : (Y × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) // z.1 ∈ B}]
    [LinearOrder {z : (Y × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) // z.1 ∈ B}] {L : ℕ}
    {f : Fin L → Y × SignedPerm (Fin 3) → X × SignedPerm (Fin 3)} (hf : ∀ l, Set.InjOn (f l) B)
    (F : Fin L → Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ExteriorAlgebra ℂ
      ({z : (Y × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) // z.1 ∈ B} ×ₗ Fin 2 → ℂ)) :
    chamberFunctional p (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M τ r
        (fun c ↦ (List.ofFn fun l ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : {z : (Y × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) // z.1 ∈ B} ↦
            (f l a.1.1, a.1.2))) (ExteriorAlgebra.map (pairMap
              (((1 : Matrix (Y × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
                (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ).submatrix
                  Subtype.val Subtype.val)
              (((1 : Matrix (Y × SignedPerm (Fin 3)) _ ℂ) ⊗ₖ
                star (hadamardUnitaryDouble : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)).submatrix
                  Subtype.val Subtype.val)) (F l c))).prod) =
      chamberFunctional p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M τ r
        (fun c ↦ (List.ofFn fun l ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : {z : (Y × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) // z.1 ∈ B} ↦
            (f l a.1.1, a.1.2))) (F l c)).prod) := by
  rw [← chamberFunctional_pauliFrame]
  congr 1
  funext c
  rw [map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_))
  rw [Function.comp_apply, ← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, ← kroneckerMap_transpose, transpose_one,
    pairMap_one_kronecker_comp_extendByZero (hf l)]

/-- **The spin reflection of `e₁` in the frame** is diagonal:
`γ'_{e₁} = diag(σ₃, -σ₃) = diag(1, -1, -1, 1)` (the coordinate instance of
`AffineSignedPerm.spinMatrix_fromBlocks_neg_eq_diagonal`; `AffineSignedPerm.spinFrame` is the
frame of every unit normal). -/
theorem spinMatrix_pauliFrame_axisNormal :
    spinMatrix (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) (unitNormal axisNormal) =
      diagonal (Sum.elim (fun i ↦ pauli 2 i i) fun i ↦ -pauli 2 i i) := by
  refine spinMatrix_fromBlocks_neg_eq_diagonal ?_
  have hu : unitNormal axisNormal = Pi.single 0 1 := by
    funext μ
    have h1 : ((axisNormal ⬝ᵥ axisNormal : ℤ) : ℝ) = 1 := by
      rw [axisNormal_dotProduct]; simp [axisNormal]
    simp only [unitNormal, h1, Real.sqrt_one, inv_one, one_smul]
    fin_cases μ <;> simp [axisNormal]
  rw [hu, spinMatrix_single_zero, Complex.ofReal_one, one_smul, pauliFrame_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli]

theorem pauli_two_diag_eq_one_or (σ : Fin 2 ⊕ Fin 2) :
    (Sum.elim (fun i ↦ pauli 2 i i) fun i ↦ -pauli 2 i i) σ = 1 ∨
      (Sum.elim (fun i ↦ pauli 2 i i) fun i ↦ -pauli 2 i i) σ = -1 := by
  rcases σ with i | i <;> fin_cases i <;> simp [pauli]

end Frame

/-! ### The reflection of a coordinate cylinder in its site plane -/

section Reflection

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS0 : ∀ v ∈ S, v 0 = 0)

omit hS0 in
theorem axisNeg_zero_eq_self {y : Fin 3 → ℤ} (hy : y 0 = 0) : axisNeg 0 y = y := by
  funext i
  rw [axisNeg_apply]
  split_ifs with hi
  · rw [hi, hy, neg_zero]
  · rfl

include hS0 in
/-- A cross-section in the site plane `x₁ = 0` is invariant under the negation of `x₁`. -/
theorem map_axisNeg_zero_eq : S.map (axisNeg 0).toAddMonoidHom = S := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    change axisNeg 0 u ∈ S
    rwa [axisNeg_zero_eq_self (hS0 u hu)]
  · intro hv
    exact ⟨v, hv, axisNeg_zero_eq_self (hS0 v hv)⟩

/-- **The reflection `planeRefl` in `e₁` reverses the translations along `e₁`.** -/
theorem planeRefl_axisNormal_add_axis (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (x : PlaneCylinder S)
    (t : ℤ) :
    (planeRefl axisNormal_dvd_two hS).toFun (x + planeCylinderHom S (t • Pi.single 0 1)) =
      (planeRefl axisNormal_dvd_two hS).toFun x - planeCylinderHom S (t • Pi.single 0 1) := by
  have h : (t • Pi.single 0 1 : Fin 3 → ℤ) = t • axisNormal := by
    funext i
    fin_cases i <;> simp [axisNormal]
  rw [h, map_zsmul, planeRefl_add_zsmul_normal]

/-- **The reflection `planeRefl` in `e₁` is the coordinate site reflection `x₁ ↦ -x₁`**
(`LatticeReflection.axisSite_eq_ofSignedPerm`). -/
theorem planeRefl_axisNormal_eq_axisSite (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
    (hneg : S.map (axisNeg 0).toAddMonoidHom = S) :
    planeRefl axisNormal_dvd_two hS = LatticeReflection.axisSite (Γ := S) 0 hneg := by
  have he : axisNormal = Pi.single 0 1 := by
    funext i
    fin_cases i <;> rfl
  have hn : (Pi.single 0 1 : Fin 3 → ℤ) ⬝ᵥ Pi.single 0 1 ∣ 2 := he ▸ axisNormal_dvd_two
  have hΓ : ∀ v ∈ S, SignedPerm.reflection (Pi.single 0 1) hn • v ∈ S := fun v hv ↦ by
    rwa [SignedPerm.reflection_smul_of_dotProduct_eq_zero hn (he ▸ hS v hv)]
  have hr : ∀ (a b : Fin 3 → ℤ) (h : a = b) (ha : a ⬝ᵥ a ∣ 2) (hb : b ⬝ᵥ b ∣ 2),
      SignedPerm.reflection a ha = SignedPerm.reflection b hb := by
    rintro _ _ rfl _ _
    rfl
  rw [LatticeReflection.axisSite_eq_ofSignedPerm 0 hneg hn hΓ]
  unfold planeRefl
  congr 1
  exact hr _ _ he _ _

/-- The height of a site of the cylinder along `e₁` is twice its first coordinate. -/
theorem planeHeight_axis_mk (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (y : Fin 3 → ℤ) :
    planeHeight hS (planeCylinderHom S y) = 2 * y 0 := by
  rw [planeHeight_planeCylinderHom]
  simp [axisNormal, dotProduct, Fin.sum_univ_three]

/-- **The cells of the collar of the site plane `0` are fixed by the reflection `planeRefl` in
`e₁` with orientation `1`**: they lie in the plane `x₁ = 0`. -/
theorem cellMap_planeRefl_axisNormal_of_mem_collarCells (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {n : ℕ}
    {c : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0 n) :
    (planeRefl axisNormal_dvd_two hS).cellMap c = c ∧
      cellSign (planeRefl axisNormal_dvd_two hS) c = 1 := by
  have hc' := (mem_collarCells hfin).1 hc
  have hstep : ∀ i : Fin 3, planeHeight hS (planeCylinderHom S (Pi.single i 1)) =
      if i = 0 then 2 else 0 := fun i ↦ by
    rw [planeHeight_axis_mk]
    fin_cases i <;> simp
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective c.site
  have hsite : planeHeight hS c.site = 2 * y 0 := by
    rw [← hy]
    exact planeHeight_axis_mk hS y
  have hmin : c.heightMin (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site := by
    rw [CubicalCell.heightMin]
    simp only [hstep]
    rw [Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp, add_zero]
  have hmax : c.heightMax (planeHeight hS) (fun i ↦ planeCylinderHom S (Pi.single i 1)) =
      planeHeight hS c.site + if (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) then 2 else 0 := by
    rw [CubicalCell.heightMax]
    simp only [hstep]
    congr 1
    have hm : ∀ x : Fin 3, max 0 (if x = 0 then (2 : ℤ) else 0) = if x = 0 then 2 else 0 :=
      fun x ↦ by split_ifs <;> simp
    simp only [hm, Finset.sum_ite_eq']
  have h1 := hc'.1
  have h2 := hc'.2
  rw [hmin, hsite] at h1
  rw [hmax, hsite] at h2
  have h0 : (0 : Fin 3) ∉ (c.dirs : Finset (Fin 3)) := fun h0 ↦ by
    simp only [h0, ↓reduceIte] at h2
    omega
  simp only [h0, ↓reduceIte] at h2
  have hc0 : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 n := by
    refine (mem_collarCells hfin).2 ⟨?_, ?_⟩
    · rw [hmin, hsite]
      omega
    · rw [hmax, hsite]
      simp only [h0, ↓reduceIte]
      omega
  obtain ⟨h3, h4⟩ := cellMap_planeRefl_of_mem_collarCells axisNormal_dvd_two hS hc0
  rw [zero_smul, neg_zero, cellTranslate_zero] at h3
  exact ⟨h3, h4⟩

end Reflection

/-! ### The reflection rule for the slabs of a coordinate chain -/

section Rule

open scoped ComplexConjugate

variable {S : AddSubgroup (Fin 3 → ℤ)} {m : Fin 3 → ℤ} (hS : ∀ v ∈ S, m ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)

/-- **The seam gauge from the height `H` on**: `-1` at the sites of height at least `H`, `1` below
(the gauge of the closing seam of a chain: along `e₁` from the height `2t`, along the diagonal
normals from the height of the upper crossing sites). -/
noncomputable def planeSeamGauge (H : ℤ) : PlaneCylinder S → Circle :=
  fun x ↦ if H ≤ planeHeight hS x then -1 else 1

omit [DecidableEq (PlaneCylinder S)] in
theorem planeSeamGauge_eq_one_or (H : ℤ) (x : PlaneCylinder S) :
    planeSeamGauge hS H x = 1 ∨ planeSeamGauge hS H x = -1 := by
  unfold planeSeamGauge
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

omit [DecidableEq (PlaneCylinder S)] in
/-- **The reflected link field of the slab variables** of the mirror slab is the link field of the
reflected variables, for a background invariant under the reflection. -/
theorem slabLinkField_slabMirrorVar
    {θ : LatticeReflection fun i ↦ planeCylinderHom S (Pi.single i 1)}
    {a : ℤ} (hθ : ∀ x, planeHeight hS (θ.toFun x) = 2 * a - planeHeight hS x)
    (hr : r ≠ 0) (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField θ τ' = τ') {δ o H o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : H + o' = 2 * a)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ ℝ ℤ 1 o' H')
    {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o' H' 1) :
    slabLinkField (planeCylinderHom S) hfin δ r τ' D b =
      reflectLinkField θ (slabLinkField (planeCylinderHom S) hfin δ r τ'
        (slabMirrorVar θ r hθ hoH hHo D)) b := by
  have hθb := cellMap_mem_slabWindowCells θ hθ ((add_comm o' H).trans hHo)
    ((add_comm H' o).trans hoH) hb
  have hτb : τ' (θ.cellMap b) ^ cellSign θ b = τ' b := by
    have := congrFun hτ' b
    rwa [reflectLinkField] at this
  have hs := cellSign_eq_one_or θ b
  have hsθ : cellSign θ (θ.cellMap b) = cellSign θ b := cellSign_cellMap θ b
  rw [reflectLinkField]
  change _ = (slabLinkField (planeCylinderHom S) hfin δ r τ'
    (slabMirrorVar θ r hθ hoH hHo D) (θ.cellMap b)) ^ cellSign θ b
  simp only [slabLinkField, slabLinkFieldOf, hb, hθb, ↓reduceDIte]
  change τ' b * Circle.exp (2 * Real.pi / r * D.1 ⟨b, hb⟩) =
    (τ' (θ.cellMap b) * Circle.exp (2 * Real.pi / r *
      mirrorPotential θ r (θ.cellMap b) (D.1 ⟨θ.cellMap (θ.cellMap b), _⟩))) ^ cellSign θ b
  have hbb : (⟨θ.cellMap (θ.cellMap b), by rw [θ.cellMap_cellMap]; exact hb⟩ :
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o' H' 1) = ⟨b, hb⟩ :=
    Subtype.ext (θ.cellMap_cellMap b)
  simp only [hbb, mul_zpow, hτb, mirrorPotential, hsθ]
  congr 1
  rcases hs with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    have h2 : 2 * Real.pi / r * (((-1 : ℤ) : ℝ) * D.1 ⟨b, hb⟩ + r) =
        -(2 * Real.pi / r * D.1 ⟨b, hb⟩) + 2 * Real.pi := by
      field_simp
      ring
    simp only [ite_true, h2, Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_neg]
    simp

end Rule

/-! ### The steps of a chain along `e₁` -/

section Step

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) {t : ℤ} (ht : 0 < t)

/-- The step `t e₁` of a chain along `e₁`. -/
abbrev axisStep (t : ℤ) : PlaneCylinder S :=
  planeCylinderHom S (t • Pi.single 0 1)

theorem planeHeight_axisStep (t : ℤ) : planeHeight hS (axisStep (S := S) t) = 2 * t := by
  rw [planeHeight_axis_mk]
  simp

include ht in
theorem axisStep_gap : (0 : ℤ) < planeHeight hS (axisStep (S := S) t) + 0 := by
  rw [planeHeight_axisStep]
  omega

end Step

/-! ### The symmetric slab integrand of a site-plane slab and its reflection rule -/

section Integrand

open scoped InnerProductSpace

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]

/-- The doubled spin family in the frame of `e₁`. -/
noncomputable abbrev frameGamma : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)

/-- The signs of the spin reflection `γ'_{e₁} = diag(1, -1, -1, 1)`. -/
noncomputable abbrev frameSign : Fin 2 ⊕ Fin 2 → ℂ :=
  Sum.elim (fun i ↦ pauli 2 i i) fun i ↦ -pauli 2 i i

/-- **The weights of the crossing modes of a site plane**, `√|c|` of the crossing
coefficients `c` of the level `0` ([LP1] `eq:reg-crossing-modes`, `ω^{1/2}`). -/
noncomputable def siteCrossRoot (q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ
    Fin 2) : ℂ :=
  (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M 1 0 q‖ : ℂ)

/-- **The signed weights** `-j_σ √|c|` of the crossing modes of a site plane. -/
noncomputable def siteCrossSign (q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ
    Fin 2) : ℂ :=
  -frameSign (ofLex (ofLex q).1).2.1.2 * siteCrossRoot hS w ρ M q

variable {t : ℤ} (ht : 0 < t)
  [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
    (planeHeight hS (axisStep (S := S) t) + 0))]

/-- **The symmetric slab Fock matrix of a site-plane slab** of height `2 t` along `e₁`, in the
background `τ'`, with the Grassmann insertion `x` of the open slab: `β 𝔑[B; x] α` with the
weights `α = √|c|`, `β = -j √|c|` of the crossing modes at both levels ([LP1] `eq:slab-kernel`,
`√(ω_{I'} ω_I) N`). -/
noncomputable def axisSymFock (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2))
      (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) ℂ :=
  fockWeight (siteCrossSign hS w ρ M) *
    slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
      (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 1 r τ' D) 0
      (planeHeight hS (axisStep (S := S) t) + 0)) x (axisStep t) rfl (axisStep_gap hS ht) *
    fockWeight (siteCrossRoot hS w ρ M)

/-- **The symmetric slab integrand of a site-plane slab**: the slab weight with the symmetric
collar split and the transpose of the symmetric slab Fock matrix with the Grassmann insertion
`G(D)` of the open slab, placed on the one class of the chain: `K(D) = (w(D) • β 𝔑[B; G(D)] α)ᵀ`.
A real insertion `Y` is the case `G = Y` (`axisSymIntegrand_algebraMap`). -/
noncomputable def axisSymIntegrand (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) :
    Matrix (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
        ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))
      (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
        ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) ℂ :=
  (Matrix.sigmaBlock (Φ := fun c : Unit ↦ Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) c) ×ₗ Fin 2)) () ()
    (((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
      (axisStep t) 0 D : ℝ) : ℂ) • axisSymFock hS hfin r w ρ M ht τ' D (G D)))ᵀ

/-- **A scalar insertion factors out of the symmetric slab Fock matrix**: `𝔑[B; c] = c 𝔑[B]`. -/
theorem axisSymFock_algebraMap (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) (c : ℂ) :
    axisSymFock hS hfin r w ρ M ht τ' D (algebraMap ℂ _ c) =
      c • axisSymFock hS hfin r w ρ M ht τ' D 1 := by
  rw [axisSymFock, axisSymFock, slabFock_algebraMap, Matrix.mul_smul, Matrix.smul_mul]

/-- **The symmetric slab integrand of a real insertion** `G = Y`: the transposed symmetric slab
Fock matrix without insertion, scaled by the slab weight and the insertion. -/
theorem axisSymIntegrand_algebraMap (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ℝ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) :
    axisSymIntegrand hS hfin r w ρ M ht τ' (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) D =
      (((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
        (axisStep t) 0 D * Y D : ℝ) : ℂ) •
        Matrix.sigmaBlock (Φ := fun c : Unit ↦ Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) c) ×ₗ Fin 2)) () ()
          (axisSymFock hS hfin r w ρ M ht τ' D 1))ᵀ := by
  rw [axisSymIntegrand, axisSymFock_algebraMap, smul_smul, Matrix.sigmaBlock_smul,
    Complex.ofReal_mul]

end Integrand

/-! ### The reflection identity of the symmetric integrand -/

section Reflect

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  (r : ℝ) {t : ℤ}

/-- **The reflection of a slab of the chain in its upper site plane**, read from the base point
of the slab above: `x ↦ θ x + t e₁`, `θ` the reflection `x₁ ↦ -x₁`. -/
noncomputable def axisSlabRefl (t : ℤ) :
    LatticeReflection fun i ↦ planeCylinderHom S (Pi.single i 1) :=
  (planeRefl axisNormal_dvd_two hS).translate (axisStep t) fun x ↦
    planeRefl_axisNormal_add_axis hS x t

theorem planeHeight_axisSlabRefl (x : PlaneCylinder S) :
    planeHeight hS ((axisSlabRefl hS t).toFun x) = 2 * t - planeHeight hS x := by
  rw [axisSlabRefl, LatticeReflection.translate_toFun, map_add, planeHeight_axisStep,
    planeHeight_planeRefl]
  ring

/-- The reflection of a slab of the chain in its upper site plane has the signed permutation of the
reflection in the plane `x₁ = 0`. -/
theorem signedPerm_axisSlabRefl (c : ℤ) :
    (axisSlabRefl hS c).signedPerm = SignedPerm.reflection axisNormal axisNormal_dvd_two := by
  rw [axisSlabRefl, LatticeReflection.signedPerm_translate,
    signedPerm_planeRefl axisNormal_dvd_two hS]

theorem axisStep_add_eq : (0 : ℤ) + (planeHeight hS (axisStep (S := S) t) + 0) = 2 * t := by
  rw [planeHeight_axisStep]
  ring

/-- **The reflected variables of a site-plane slab**: the variables of the slab above the mirror,
reflected onto the slab. -/
noncomputable abbrev axisSlabMirror
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) :
    SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) :=
  slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) (axisStep_add_eq hS)
    ((add_comm _ _).trans (axisStep_add_eq hS)) D

theorem cellMap_axisSlabRefl_of_mem_collarCells {n : ℕ}
    {c : CubicalCell (PlaneCylinder S) (Fin 3) n}
    (hc : c ∈ collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0 n) :
    (axisSlabRefl hS t).cellMap c = cellTranslate (axisStep t) c ∧
      cellSign (axisSlabRefl hS t) c = 1 := by
  obtain ⟨h1, h2⟩ := cellMap_planeRefl_axisNormal_of_mem_collarCells hS hc
  refine ⟨?_, h2⟩
  rw [axisSlabRefl, LatticeReflection.translate_cellMap, h1]
  rfl

theorem collarCells_three_eq_empty :
    collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0 3 = ∅ := by
  refine collarCells_one_eq_empty_of_even hfin (fun x ↦ ?_) ⟨0, rfl⟩ fun c ↦ ?_
  · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨y 0, by
      rw [show (y : PlaneCylinder S) = planeCylinderHom S y from rfl, planeHeight_axis_mk]; ring⟩
  · have hdirs : (0 : Fin 3) ∈ (c.dirs : Finset (Fin 3)) := by
      have hcard : (c.dirs : Finset (Fin 3)).card = 3 := Set.powersetCard.card_eq c.dirs
      rw [Finset.eq_univ_of_card _ hcard]
      exact Finset.mem_univ _
    have hstep : ∀ i : Fin 3, planeHeight hS (planeCylinderHom S (Pi.single i 1)) =
        if i = 0 then 2 else 0 := fun i ↦ by
      rw [planeHeight_axis_mk]
      fin_cases i <;> simp
    rw [CubicalCell.heightMin, CubicalCell.heightMax]
    simp only [hstep]
    have h1 : ∑ i ∈ (c.dirs : Finset (Fin 3)), min 0 (if i = 0 then (2 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by split_ifs <;> simp
    have h2 : ∑ i ∈ (c.dirs : Finset (Fin 3)), max 0 (if i = 0 then (2 : ℤ) else 0) = 2 := by
      rw [Finset.sum_eq_single_of_mem 0 hdirs fun i _ hi ↦ by simp [hi]]
      simp
    rw [h1, h2]
    omega

theorem measurePreserving_axisMirrorInterior :
    MeasurePreserving (mirrorInteriorEquiv (axisSlabRefl hS t) r
      (planeHeight_axisSlabRefl hS) (axisStep_add_eq hS)
        ((add_comm _ _).trans (axisStep_add_eq hS)))
      (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
        Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
        Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0)) := by
  rw [coe_mirrorInteriorEquiv]
  exact measurePreserving_mirrorInterior (axisSlabRefl hS t) r
    (planeHeight_axisSlabRefl hS) (axisStep_add_eq hS)
      ((add_comm _ _).trans (axisStep_add_eq hS))

theorem axisSlabMirror_slabAssemble (ht1 : 1 < t)
    (y : CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0)
    (w : InteriorCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (y' : CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0) :
    axisSlabMirror hS hfin r
      (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) 0 0
        (planeHeight hS (axisStep (S := S) t) + 0) y w y') =
      slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) 0 0
        (planeHeight hS (axisStep (S := S) t) + 0) y'
        (mirrorInteriorEquiv (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
          (axisStep_add_eq hS) ((add_comm _ _).trans (axisStep_add_eq hS)) w) y := by
  have hH := planeHeight_axisStep hS t
  exact slabMirrorVar_slabAssemble (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
    zero_le_one (Or.inr (sum_abs_planeHeightHom_single_le axisNormal_dvd_two)) rfl rfl
    (axisStep_add_eq hS)
    ((add_comm _ _).trans (axisStep_add_eq hS)) (by omega) (by omega)
    (fun n c hc ↦ cellMap_axisSlabRefl_of_mem_collarCells hS hfin hc)
    (fun n c hc ↦ ⟨by rw [← (cellMap_axisSlabRefl_of_mem_collarCells hS hfin hc).1,
      (axisSlabRefl hS t).cellMap_cellMap], (cellMap_axisSlabRefl_of_mem_collarCells hS hfin
        hc).2⟩) y w y'

end Reflect

/-! ### The reflection rule of the symmetric slab integrand -/

section Rule2

open scoped InnerProductSpace

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  {t : ℤ} (ht : 0 < t)
  [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
    (planeHeight hS (axisStep (S := S) t) + 0))]

theorem isHermitian_frameGamma (μ : Fin 3) : (frameGamma μ).IsHermitian :=
  IsHermitian.fromBlocks (isHermitian_pauliFrame μ) (by simp)
    (isHermitian_pauliFrame μ).neg

theorem frameGamma_mul_add (μ ν : Fin 3) :
    frameGamma μ * frameGamma ν + frameGamma ν * frameGamma μ = if μ = ν then 2 else 0 :=
  fromBlocks_neg_anticomm pauliFrame_mul_add_pauliFrame_mul μ ν

/-- **The reflection `Θ` of an insertion of a site-plane slab** ([LP1] `Θ_{c'}` on the open slab,
`slabReflectIns`): the reflection `x ↦ θ x + t e₁` of the slab in its upper site plane on the
generators, the conjugation and the reversal, with the spin signs `-j` of `e₁` in the frame. -/
noncomputable abbrev axisSlabReflIns
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ) :=
  slabReflectIns axisNormal_dvd_two (signedPerm_axisSlabRefl hS t) (planeHeight_axisSlabRefl hS)
    (Fin 2 ⊕ Fin 2) (diagonal frameSign) (axisStep_add_eq hS) (axisStep_add_eq hS) x

omit [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)] in
/-- **The reflection of a scalar insertion is its conjugate.** -/
theorem axisSlabReflIns_algebraMap (z : ℂ) :
    axisSlabReflIns hS (t := t) (algebraMap ℂ _ z) = algebraMap ℂ _ (starRingEnd ℂ z) :=
  slabReflectIns_algebraMap _ _ _ _ _ _ z

include ht in
/-- **The slab matrix of the reflected slab is the adjoint** (the case of [LP1]
`eq:slab-matrix-adjoint` of a site-plane slab of a chain along `e₁`): the symmetric
slab Fock matrix of the reflected variables with the reflected insertion `Θ x` is the adjoint of
that of the variables with the insertion `x`, for a background invariant under the reflection of
the slab. -/
theorem axisSymFock_axisSlabMirror (hr : r ≠ 0)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    axisSymFock hS hfin r w ρ M ht τ' D (axisSlabReflIns hS x) =
      (axisSymFock hS hfin r w ρ M ht τ' (axisSlabMirror hS hfin r D) x)ᴴ := by
  have hB : slabBlockMatrix (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
      (slabLinkField (planeCylinderHom S) hfin 1 r τ' D) 0
        (planeHeight hS (axisStep (S := S) t) + 0) =
      slabBlockMatrix (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
        (reflectLinkField (axisSlabRefl hS t) (slabLinkField (planeCylinderHom S) hfin 1 r τ'
          (axisSlabMirror hS hfin r D))) 0 (planeHeight hS (axisStep (S := S) t) + 0) :=
    slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two fun b hb ↦
      slabLinkField_slabMirrorVar hS hfin r (θ := axisSlabRefl hS t)
        (planeHeight_axisSlabRefl hS) hr τ' hτ' (axisStep_add_eq hS)
        ((add_comm _ _).trans (axisStep_add_eq hS)) D
        (mem_slabWindowCells_of_mem_heightWindow zero_le_one hb)
  rw [axisSymFock, hB]
  exact symSlabFock_reflectLinkField_translate axisNormal_dvd_two
    (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
    (signedPerm_planeRefl axisNormal_dvd_two hS) ⟨0, map_zero _⟩
    (planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS)
    isHermitian_frameGamma frameGamma_mul_add spinMatrix_pauliFrame_axisNormal w ρ M
    pauli_two_diag_eq_one_or (fun x ↦ planeRefl_axisNormal_add_axis hS x t) rfl
    (axisStep_gap hS ht) _ x _ (slabReflectIns_congr _ _ _ _ _ _ _ _ _ _)

include ht in
/-- **The reflection identity of the symmetric slab integrand** ([LP1] `eq:slab-operator-rules`,
`𝔖[Θ G] = 𝔖[G]⋆` at the integrand level): the integrand of the reflected insertion
`Θ (G ∘ mirror)` (`axisSlabReflIns`) is the adjoint of the integrand of `G` at the reflected
variables. -/
theorem axisSymIntegrand_axisSlabMirror (hr : r ≠ 0)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) :
    axisSymIntegrand hS hfin r w ρ M ht τ'
        (fun D ↦ axisSlabReflIns hS (G (axisSlabMirror hS hfin r D))) D =
      (axisSymIntegrand hS hfin r w ρ M ht τ' G (axisSlabMirror hS hfin r D))ᴴ := by
  have hW := slabWeight_slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
    zero_le_one rfl rfl (axisStep_add_eq hS) ((add_comm _ _).trans (axisStep_add_eq hS))
    (by have := axisStep_gap hS ht; omega)
    (fun c hc ↦ (cellMap_axisSlabRefl_of_mem_collarCells hS hfin hc).1)
    (fun c hc ↦ by rw [← (cellMap_axisSlabRefl_of_mem_collarCells hS hfin hc).1,
      (axisSlabRefl hS t).cellMap_cellMap])
    (collarCells_three_eq_empty hS hfin) (collarCells_three_eq_empty hS hfin) D
  rw [axisSymIntegrand, axisSymIntegrand, transpose_conjTranspose, ← conjTranspose_transpose,
    conjTranspose_sigmaBlock,
    conjTranspose_smul, ← axisSymFock_axisSlabMirror hS hfin r w ρ M ht hr τ' hτ' D]
  congr 3
  rw [Complex.star_def, Complex.conj_ofReal, hW]

include ht in
/-- **The reflection identity of the symmetric slab integrand for a real insertion**: `Θ Y = Y`
(`axisSlabReflIns_algebraMap`), so the integrand of `Y ∘ mirror` is the adjoint of the integrand
of `Y` at the reflected variables. -/
theorem axisSymIntegrand_axisSlabMirror_algebraMap (hr : r ≠ 0)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ℝ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0)) :
    axisSymIntegrand hS hfin r w ρ M ht τ'
        (fun D ↦ algebraMap ℂ _ (Y (axisSlabMirror hS hfin r D) : ℂ)) D =
      (axisSymIntegrand hS hfin r w ρ M ht τ' (fun D ↦ algebraMap ℂ _ (Y D : ℂ))
        (axisSlabMirror hS hfin r D))ᴴ := by
  have hc : ∀ D, axisSlabReflIns hS (t := t)
      (algebraMap ℂ _ (Y (axisSlabMirror hS hfin r D) : ℂ)) =
        algebraMap ℂ _ (Y (axisSlabMirror hS hfin r D) : ℂ) := fun D ↦ by
    rw [axisSlabReflIns_algebraMap, Complex.conj_ofReal]
  simpa only [hc] using axisSymIntegrand_axisSlabMirror hS hfin r w ρ M ht hr τ' hτ'
    (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) D

end Rule2

/-! ### The reflection rule of the slab operators -/

section Operator

open scoped InnerProductSpace

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  {t : ℤ} (ht : 0 < t)
  [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
    (planeHeight hS (axisStep (S := S) t) + 0))]

/-- The symmetric slab Fock matrix with a fixed insertion as a function of the link phases of
the window. -/
theorem continuous_axisSymFock_phases (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
    Continuous fun φ : slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
        (planeHeight hS (axisStep (S := S) t) + 0) 1 → Circle ↦
      fockWeight (siteCrossSign hS w ρ M) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkFieldOf (planeCylinderHom S) hfin 1 τ' φ)
          0 (planeHeight hS (axisStep (S := S) t) + 0)) x (axisStep t) rfl (axisStep_gap hS ht) *
        fockWeight (siteCrossRoot hS w ρ M) :=
  (continuous_const.matrix_mul ((continuous_slabFock (planeCylinderHom S) frameGamma w ρ M
    (axisStep t) rfl (axisStep_gap hS ht) x).comp
      (continuous_slabLinkFieldOf (planeCylinderHom S) hfin 1 τ'))).matrix_mul continuous_const

/-- **The entries of the symmetric slab Fock matrix are linear in the insertion**: for the
ordered monomials `ψ^S` of the Grassmann algebra of the open slab,
`(β 𝔑[B; ξ] α)_{I I'} = ∑_S ξ_S (β 𝔑[B; ψ^S] α)_{I I'}`. -/
theorem axisSymFock_apply_eq_sum_repr (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (ξ : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (I I' : Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) :
    axisSymFock hS hfin r w ρ M ht τ' D ξ I I' =
      ∑ K, (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr ξ K *
        axisSymFock hS hfin r w ρ M ht τ' D ((Pi.basisFun ℂ _).ExteriorAlgebra K) I I' := by
  simp only [axisSymFock, fockWeight, Matrix.diagonal_mul, Matrix.mul_diagonal, slabFock,
    Matrix.of_apply]
  conv_lhs => rw [← (Pi.basisFun ℂ _).ExteriorAlgebra.sum_repr ξ]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun K _ ↦ by ring

/-- **The entries of the symmetric slab Fock matrix with an insertion `G(D)` are measurable** in
the slab variables, for insertions with measurable coefficients. -/
theorem measurable_axisSymFock_apply (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hG : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    (I I' : Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) :
    Measurable fun D ↦ axisSymFock hS hfin r w ρ M ht τ' D (G D) I I' := by
  have hfix (ξ : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
      Measurable fun D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦
        axisSymFock hS hfin r w ρ M ht τ' D ξ I I' := by
    have hc := ((continuous_axisSymFock_phases hS hfin w ρ M ht τ' ξ).matrix_elem I I').comp
      (continuous_pi fun ℓ ↦ Circle.exp.continuous.comp
        (continuous_const.mul (continuous_apply ℓ)) :
        Continuous fun A : slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
          (planeHeight hS (axisStep (S := S) t) + 0) 1 → ℝ ↦
          fun ℓ ↦ Circle.exp (2 * Real.pi / r * A ℓ))
    exact hc.measurable.comp measurable_fst
  simp only [axisSymFock_apply_eq_sum_repr hS hfin r w ρ M ht τ' _ (G _) I I']
  exact Finset.measurable_sum _ fun K _ ↦ (hG K).mul (hfix _)

/-- **The symmetric slab Fock matrices are bounded by the coefficients of the insertion**,
uniformly in the slab variables: `|(β 𝔑[B; ξ] α)_{I I'}| ≤ C ‖ξ‖₁`, `‖ξ‖₁ = ∑_S |ξ_S|`. For every
monomial `ψ^S` the matrix depends on the slab variables only through the link phases of the
window, which range over a compact torus. -/
theorem exists_norm_axisSymFock_le (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) :
    ∃ C, 0 ≤ C ∧ ∀ (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) t) + 0)) ξ I I',
      ‖axisSymFock hS hfin r w ρ M ht τ' D ξ I I'‖ ≤
        C * weightedCoeffNorm (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)) (fun _ ↦ 1)
          ξ := by
  have hfix (ξ : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) :
      ∃ C, 0 ≤ C ∧ ∀ (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ
          1 0 (planeHeight hS (axisStep (S := S) t) + 0)) I I',
        ‖axisSymFock hS hfin r w ρ M ht τ' D ξ I I'‖ ≤ C := by
    have hf := continuous_pi fun xy : Finset (chainMode (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2) × Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2) ↦
      (continuous_axisSymFock_phases hS hfin w ρ M ht τ' ξ).matrix_elem xy.1 xy.2
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨C, (norm_nonneg _).trans (hC (fun _ ↦ 1) (Set.mem_univ _)), fun D I I' ↦ ?_⟩
    exact (norm_le_pi_norm (fun xy : Finset (chainMode (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2) × Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2) ↦
        (fockWeight (siteCrossSign hS w ρ M) *
          slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
            (planeCylinderHom S) frameGamma w ρ M (slabLinkFieldOf (planeCylinderHom S) hfin 1 τ'
              fun ℓ ↦ Circle.exp (2 * Real.pi / r * D.1 ℓ))
            0 (planeHeight hS (axisStep (S := S) t) + 0)) ξ (axisStep t) rfl
              (axisStep_gap hS ht) *
          fockWeight (siteCrossRoot hS w ρ M)) xy.1 xy.2) (I, I')).trans (hC _ (Set.mem_univ _))
  choose C hC0 hC using fun K ↦ hfix ((Pi.basisFun ℂ _).ExteriorAlgebra K)
  refine ⟨∑ K, C K, Finset.sum_nonneg fun K _ ↦ hC0 K, fun D ξ I I' ↦ ?_⟩
  rw [axisSymFock_apply_eq_sum_repr hS hfin r w ρ M ht τ' D ξ I I']
  simp only [weightedCoeffNorm, Finset.prod_const_one, mul_one, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ ↦ ?_)
  rw [norm_mul, mul_comm (∑ K, C K)]
  exact mul_le_mul_of_nonneg_left ((hC K D I I').trans
    (Finset.single_le_sum (fun K _ ↦ hC0 K) (Finset.mem_univ K))) (norm_nonneg _)

end Operator

/-! ### The slab operators of a site-plane slab and their reflection -/

section Rule3

open scoped InnerProductSpace

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  {t : ℤ} (ht : 0 < t)
  [Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
    (planeHeight hS (axisStep (S := S) t) + 0))]

/-- The entries of the symmetric slab integrand: `K(D)_{I I'} = w(D) (β 𝔑[B; G(D)] α)_{I' I}`. -/
theorem axisSymIntegrand_apply (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0))
    (I I' : Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :
    axisSymIntegrand hS hfin r w ρ M ht τ' G D I I' =
      ((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
        (axisStep t) 0 D : ℝ) : ℂ) * axisSymFock hS hfin r w ρ M ht τ' D (G D) I'.2 I.2 := by
  obtain ⟨⟨⟩, I⟩ := I
  obtain ⟨⟨⟩, I'⟩ := I'
  rw [axisSymIntegrand, Matrix.transpose_apply, Matrix.sigmaBlock_apply_mk, Matrix.smul_apply,
    smul_eq_mul]

/-- The entries of the symmetric slab integrand are measurable for insertions with measurable
coefficients. -/
theorem measurable_axisSymIntegrand_apply (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    (I I' : Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :
    Measurable fun D ↦ axisSymIntegrand hS hfin r w ρ M ht τ' G D I I' := by
  simp only [axisSymIntegrand_apply]
  exact (Complex.measurable_ofReal.comp (measurable_slabWeight _ _ _)).mul
    (measurable_axisSymFock_apply hS hfin r w ρ M ht τ' hGm I'.2 I.2)

theorem norm_axisSymIntegrand_le (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    {κ CG : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D) :
    ∃ C, 0 ≤ C ∧ ∀ D I I', ‖axisSymIntegrand hS hfin r w ρ M ht τ' G D I I'‖ ≤
      C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D := by
  obtain ⟨CF, hCF0, hCF⟩ := exists_norm_axisSymFock_le hS hfin r w ρ M ht τ'
  refine ⟨CF * (Fintype.card (Finset (chainBlockSite (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)) * CG),
    by positivity, fun D I I' ↦ ?_⟩
  have hw := slabWeight_nonneg (r := r) (fun _ ↦ 1 / 4) (v := axisStep t) (o' := 0) D
  rw [axisSymIntegrand_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
  calc slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
        (axisStep t) 0 D * ‖axisSymFock hS hfin r w ρ M ht τ' D (G D) I'.2 I.2‖
      ≤ slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
        (axisStep t) 0 D * (CF * weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (G D)) :=
        mul_le_mul_of_nonneg_left (hCF D _ I'.2 I.2) hw
    _ = CF * (weightedCoeffNorm (Pi.basisFun ℂ _) (fun _ ↦ 1) (G D) *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D) := by ring
    _ ≤ CF * (Fintype.card (Finset (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)) *
        (CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0
          D)) :=
        mul_le_mul_of_nonneg_left (weightedCoeffNorm_mul_le_card_mul _ (hG D)) hCF0
    _ = _ := by ring

theorem measurable_axisSymIntegrand_slabAssemble
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    (I I' : Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) :
    Measurable fun q : (CollarCellVar (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 × InteriorCellVar (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 (planeHeight hS (axisStep (S := S) t) + 0)) ×
          CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 ↦
      axisSymIntegrand hS hfin r w ρ M ht τ' G (slabAssemble (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 (axisStep t) 0 0 (planeHeight hS (axisStep (S := S) t) + 0)
          q.1.1 q.1.2 q.2) I I' :=
  (measurable_axisSymIntegrand_apply hS hfin r w ρ M ht τ' hGm I I').comp
    (measurable_slabAssemble _ _ _ _)

theorem lintegral_axisSymIntegrand_sq_ne_top (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] :
    ∫⁻ p, (∫⁻ z, ‖axisSymIntegrand hS hfin r w ρ M ht τ' G
        (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t)
          ((fun _ : Unit ↦ (0 : ℤ)) ()) ((fun _ : Unit ↦ (0 : ℤ)) ())
          (planeHeight hS (axisStep (S := S) t) + 0) p.2.1 z p.1.1) p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())
            (planeHeight hS (axisStep (S := S) t) + 0))) ^ 2
      ∂(((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod
          (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
            (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))).prod
        ((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count)) ≠ ⊤ := by
  have hH := planeHeight_axisStep hS t
  obtain ⟨C, hC0, hC⟩ :=
    norm_axisSymIntegrand_le hS hfin r w ρ M ht τ' (G := G) (κ := κ) hCG hG
  exact lintegral_slabKernel_sq_ne_top hr hκ 0 zero_le_one (v := axisStep t) (o := 0) (o' := 0)
    rfl (by omega) hC0 fun x z x' I' I ↦ hC _ I' I

/-- **The reflection rule `𝔖[Θ G] = 𝔖[G]⋆` at a coordinate site plane** (the third rule of [LP1]
`eq:slab-operator-rules`, slabs along `e₁` between site planes): for a slab
of height `2 t` of a chain along `e₁` between site planes, a background invariant under the
reflection of the slab, and a Grassmann insertion `G` with measurable coefficients dominated by a
slab Gaussian, the slab operator of the reflected insertion `Θ (G ∘ mirror)` (`axisSlabReflIns`)
is the adjoint of the slab operator of `G`. The collars are fixed (`V = 1`): they lie in the site
planes. -/
theorem transferOp_axisSymIntegrand_axisSlabMirror (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] :
    transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (boxReal r 0) Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) Measure.count)
      (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) () ()
        (axisSymIntegrand hS hfin r w ρ M ht τ'
          fun D ↦ axisSlabReflIns hS (G (axisSlabMirror hS hfin r D)))) =
      ContinuousLinearMap.adjoint (transferOp
        (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
          (boxReal r 0) Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
        (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
          (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) () ()
          (axisSymIntegrand hS hfin r w ρ M ht τ' G))) := by
  exact transferOp_sigmaSlabKernel_eq_adjoint (boxReal r 0) Measure.count
    (ofs := fun _ : Unit ↦ (0 : ℤ)) (a := ()) (b := ()) (v := axisStep t) (v' := axisStep t)
    (axisSymIntegrand hS hfin r w ρ M ht τ' G)
    (axisSymIntegrand hS hfin r w ρ M ht τ'
      fun D ↦ axisSlabReflIns hS (G (axisSlabMirror hS hfin r D)))
    (axisSlabMirror hS hfin r)
    (mirrorInteriorEquiv (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
      (axisStep_add_eq hS) ((add_comm _ _).trans (axisStep_add_eq hS)))
    (measurePreserving_axisMirrorInterior hS hfin r)
    (axisSlabMirror_slabAssemble hS hfin r ht1)
    (fun D ↦ axisSymIntegrand_axisSlabMirror hS hfin r w ρ M ht hr.ne' τ' hτ' G D)
    (measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' hGm)
    (lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ' hκ hCG hG)

/-- **The reflection rule `𝔖[Θ Y] = 𝔖[Y]⋆` at a coordinate site plane for a real insertion**
(`Θ Y = Y`, `axisSymIntegrand_axisSlabMirror_algebraMap`): the slab operator of `Y ∘ mirror` is
the adjoint of the slab operator of `Y`, for a measurable `Y` dominated by a slab Gaussian. -/
theorem transferOp_axisSymIntegrand_axisSlabMirror_algebraMap (hr : 0 < r) (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ℝ} (hYm : Measurable Y) {κ CY : ℝ}
    (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] :
    transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (boxReal r 0) Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) Measure.count)
      (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) () ()
        (axisSymIntegrand hS hfin r w ρ M ht τ'
          fun D ↦ algebraMap ℂ _ (Y (axisSlabMirror hS hfin r D) : ℂ))) =
      ContinuousLinearMap.adjoint (transferOp
        (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
          (boxReal r 0) Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
        (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
          (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) Measure.count)
        (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (axisStep t) () ()
          (axisSymIntegrand hS hfin r w ρ M ht τ' fun D ↦ algebraMap ℂ _ (Y D : ℂ)))) := by
  exact transferOp_sigmaSlabKernel_eq_adjoint (boxReal r 0) Measure.count
    (ofs := fun _ : Unit ↦ (0 : ℤ)) (a := ()) (b := ()) (v := axisStep t) (v' := axisStep t)
    (axisSymIntegrand hS hfin r w ρ M ht τ' fun D ↦ algebraMap ℂ _ (Y D : ℂ))
    (axisSymIntegrand hS hfin r w ρ M ht τ'
      fun D ↦ algebraMap ℂ _ (Y (axisSlabMirror hS hfin r D) : ℂ))
    (axisSlabMirror hS hfin r)
    (mirrorInteriorEquiv (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
      (axisStep_add_eq hS) ((add_comm _ _).trans (axisStep_add_eq hS)))
    (measurePreserving_axisMirrorInterior hS hfin r)
    (axisSlabMirror_slabAssemble hS hfin r ht1)
    (fun D ↦ axisSymIntegrand_axisSlabMirror_algebraMap hS hfin r w ρ M ht hr.ne' τ' hτ' Y D)
    (measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ'
      (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
      (fun K ↦ measurable_repr_algebraMap (Complex.measurable_ofReal.comp hYm) K))
    (lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ'
      (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ)) hκ hCY
      (fun D K ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) _ D) (hY D) K))

end Rule3

end AbelianGauge
