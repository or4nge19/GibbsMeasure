/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StepComparison

/-!
# The symmetries of the chamber mass counterterm

The ingredients of [RN1, proof of prop:rg-scalar-counterterms] (QED3.tex 31a47c5, L8879–8893:
"take `S = γ₁, γ₂, γ₃` or `γ₅`. The symmetry `(S, (1 - r(S)) z)` fixes `□` and permutes the small
polymers containing it") at the chamber objects of `Renormalization/ChamberActivitySpace.lean`:

* `chamberGamma_mul_chamberGamma_of_ne`, `chamberGamma_mul_chamberGammaFive`,
  `chamberClifford_mul_self`, `chamberClifford_anticomm`: `γ₁, γ₂, γ₃, γ₅` form a Clifford family
  (the premises `hsq`, `hanti` of `exists_massCounterterm_eq_smul_one`);
* `chamberGamma_mem_chamberSpinGroup`, `chamberGammaFive_mem_chamberSpinGroup`,
  `chamberGamma_conj`, `chamberGammaFive_conj`: each of the four lies in the spin group and acts on
  the `γ_μ` by a diagonal sign change `r(S)` (`S γ_μ S⁻¹ = r(S)_μ γ_μ`, `r(S).right = 1`);
* `blockSymm_one_smul_eq_self`: the cube symmetry `(r, (1 - r) z)` fixes the cube `z`;
  `blockSymm_one_one_smul_eq`: the translation by `q' - q` carries the cube `q` to `q'`;
* `finsetCongr_toPerm_mem_smallPolymers_iff`: the lattice symmetries permute the small polymers;
* `ExteriorAlgebra.monomialSubst_comp_monomialSubst`, `chamberLatticeSubst_eq_monomialSubst`: at
  monomial spin matrices the lattice substitution is one monomial substitution;
* `extendFamily_finsetCongr_zero_of_mem_chamberActivitySpace`: the lattice requirement of
  `K_k^{x,ℂ}` at the zero connection, `𝓔(φ X; 0) = a_g 𝓔(X; 0)`;
* `IsChamberZeroCovariant`: that requirement as a property of a zero-connection family `Z`
  (the counterterms read only `Z = 𝓔(·; 0)`); `isChamberZeroCovariant_of_mem_chamberActivitySpace`.
  Each statement below holds for any such `Z` (`…_of_isChamberZeroCovariant`) and is stated on
  `K_k^{x,ℂ}` at `Z = 𝓔(·; 0)` (`…_of_mem_chamberActivitySpace`);
* `massCoeff_finsetCongr_of_mem_chamberActivitySpace`: for `𝓔 ∈ K_k^{x,ℂ}` and a monomial `S` of
  the spin group, `a₂(g̃X) = S a₂(X) S⁻¹` (first line of eq:rg-extraction-matrix-symmetries);
* `commute_massCounterterm_of_mem_chamberActivitySpace`: `M(𝓔, q)` commutes with every monomial
  element of the spin group;
* `massCounterterm_eq_of_mem_chamberActivitySpace`: `M(𝓔, q)` does not depend on the cube `q`;
* `vacuumCoeff_finsetCongr_of_mem_chamberActivitySpace`,
  `vacuumCounterterm_eq_of_mem_chamberActivitySpace`: `a₀(g̃X) = a₀(X)`, and `ε_v(𝓔, q)` does not
  depend on the cube `q`;
* `exists_involutive_chamberGamma_eq_zero`, `exists_involutive_chamberGammaFive_eq_zero`: the four
  generators are monomial;
* `exists_massCounterterm_eq_smul_one_of_mem_chamberActivitySpace`: `M(𝓔) = m 1`, one `m` for all
  cubes.

## References

* [RN1] *Relevant extraction and contraction of local interactions*, now §RG of `QED3.tex`
  (31a47c5): §2.1 (the Dirac matrices and the spin group) and `prop:rg-scalar-counterterms`.
-/

@[expose] public section

noncomputable section

open Finset Matrix AffineSignedPerm AbelianGauge.OddCover

namespace AbelianGauge.Extraction

section Clifford

/-- **The `γ_μ` anticommute** ([RN1, §2.1]): `γ_μ γ_ν = -γ_ν γ_μ` for `μ ≠ ν`. -/
theorem chamberGamma_mul_chamberGamma_of_ne {μ ν : Fin 3} (h : μ ≠ ν) :
    chamberGamma μ * chamberGamma ν = -(chamberGamma ν * chamberGamma μ) := by
  have hp : pauli μ * pauli ν = -(pauli ν * pauli μ) := by
    have := pauli_mul_add_pauli_mul μ ν
    simp only [h, ↓reduceIte] at this
    exact eq_neg_of_add_eq_zero_left this
  simp only [chamberGamma, fromBlocks_multiply, fromBlocks_neg, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, neg_mul_neg, neg_zero, hp]

/-- **`γ₅` anticommutes with the `γ_μ`** ([RN1, §2.1]). -/
theorem chamberGamma_mul_chamberGammaFive (μ : Fin 3) :
    chamberGamma μ * chamberGammaFive = -(chamberGammaFive * chamberGamma μ) := by
  simp only [chamberGamma, chamberGammaFive, fromBlocks_multiply, fromBlocks_neg, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, neg_neg, neg_zero]

theorem chamberGammaFive_mul_chamberGamma (μ : Fin 3) :
    chamberGammaFive * chamberGamma μ = -(chamberGamma μ * chamberGammaFive) := by
  rw [chamberGamma_mul_chamberGammaFive, neg_neg]

/-- **`γ₁, γ₂, γ₃, γ₅` square to one** (the premise `hsq` of
`exists_massCounterterm_eq_smul_one`). -/
theorem chamberClifford_mul_self (i : Fin 4) :
    ![chamberGamma 0, chamberGamma 1, chamberGamma 2, chamberGammaFive] i *
      ![chamberGamma 0, chamberGamma 1, chamberGamma 2, chamberGammaFive] i = 1 := by
  fin_cases i
  · exact chamberGamma_mul_self 0
  · exact chamberGamma_mul_self 1
  · exact chamberGamma_mul_self 2
  · exact chamberGammaFive_mul_self

/-- **`γ₁, γ₂, γ₃, γ₅` anticommute pairwise** (the premise `hanti` of
`exists_massCounterterm_eq_smul_one`). -/
theorem chamberClifford_anticomm (i j : Fin 4) (h : i ≠ j) :
    ![chamberGamma 0, chamberGamma 1, chamberGamma 2, chamberGammaFive] i *
        ![chamberGamma 0, chamberGamma 1, chamberGamma 2, chamberGammaFive] j =
      -(![chamberGamma 0, chamberGamma 1, chamberGamma 2, chamberGammaFive] j *
        ![chamberGamma 0, chamberGamma 1, chamberGamma 2, chamberGammaFive] i) := by
  fin_cases i <;> fin_cases j <;> simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue,
    ne_eq, not_true_eq_false] at h ⊢
  · exact chamberGamma_mul_chamberGamma_of_ne (μ := 0) (ν := 1) (by decide)
  · exact chamberGamma_mul_chamberGamma_of_ne (μ := 0) (ν := 2) (by decide)
  · exact chamberGamma_mul_chamberGammaFive 0
  · exact chamberGamma_mul_chamberGamma_of_ne (μ := 1) (ν := 0) (by decide)
  · exact chamberGamma_mul_chamberGamma_of_ne (μ := 1) (ν := 2) (by decide)
  · exact chamberGamma_mul_chamberGammaFive 1
  · exact chamberGamma_mul_chamberGamma_of_ne (μ := 2) (ν := 0) (by decide)
  · exact chamberGamma_mul_chamberGamma_of_ne (μ := 2) (ν := 1) (by decide)
  · exact chamberGamma_mul_chamberGammaFive 2
  · exact chamberGammaFive_mul_chamberGamma 0
  · exact chamberGammaFive_mul_chamberGamma 1
  · exact chamberGammaFive_mul_chamberGamma 2

end Clifford

section SpinGenerators

/-- **`γ_μ` is in the spin group** ([RN1, §2.1]). -/
theorem chamberGamma_mem_chamberSpinGroup (μ : Fin 3) :
    (⟨chamberGamma μ, chamberGamma μ, chamberGamma_mul_self μ, chamberGamma_mul_self μ⟩ :
      (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) ∈ chamberSpinGroup :=
  Subgroup.subset_closure (Or.inl ⟨μ, rfl⟩)

/-- **`γ₅` is in the spin group** ([RN1, §2.1]). -/
theorem chamberGammaFive_mem_chamberSpinGroup :
    (⟨chamberGammaFive, chamberGammaFive, chamberGammaFive_mul_self,
      chamberGammaFive_mul_self⟩ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) ∈
      chamberSpinGroup :=
  Subgroup.subset_closure (Or.inr (Set.mem_singleton _))

/-- **The sign action `r(γ_ν)`** ([RN1, §2.1]: `S γ_μ S⁻¹ = r(S)_μ γ_μ`): `γ_ν` fixes `γ_ν` and
reverses the other two, the diagonal sign change `r_μ = 1` for `μ = ν`, `-1` otherwise. -/
theorem chamberGamma_conj (ν μ : Fin 3) :
    chamberGamma ν * chamberGamma μ * chamberGamma ν =
      (((SemidirectProduct.inl fun κ ↦ if κ = ν then 1 else -1 : SignedPerm (Fin 3)).left μ :
        ℤ) : ℂ) • chamberGamma μ := by
  rw [SemidirectProduct.left_inl]
  split_ifs with h
  · subst h
    rw [chamberGamma_mul_self, Matrix.one_mul, Units.val_one, Int.cast_one, one_smul]
  · rw [chamberGamma_mul_chamberGamma_of_ne (Ne.symm h), neg_mul, mul_assoc, chamberGamma_mul_self,
      Matrix.mul_one, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul]

/-- **The sign action `r(γ₅) = -1`** ([RN1, §2.1]): `γ₅` reverses every `γ_μ`. -/
theorem chamberGammaFive_conj (μ : Fin 3) :
    chamberGammaFive * chamberGamma μ * chamberGammaFive =
      (((SemidirectProduct.inl fun _ ↦ -1 : SignedPerm (Fin 3)).left μ : ℤ) : ℂ) •
        chamberGamma μ := by
  rw [SemidirectProduct.left_inl, chamberGammaFive_mul_chamberGamma, neg_mul, mul_assoc,
    chamberGammaFive_mul_self, Matrix.mul_one, Units.val_neg, Units.val_one, Int.cast_neg,
    Int.cast_one, neg_one_smul]

end SpinGenerators

section Monomial

/-- **The `γ_μ` are monomial** ([RN1, §2.1]: the Dirac basis is fixed): `γ_μ` is supported on the
graph of an involution `π` of the spin indices, `(γ_μ)_{βγ} = 0` for `γ ≠ π β`. -/
theorem exists_involutive_chamberGamma_eq_zero (μ : Fin 3) :
    ∃ π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2, Function.Involutive π ∧
      ∀ β γ, γ ≠ π β → chamberGamma μ β γ = 0 := by
  fin_cases μ
  · refine ⟨Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1), fun x ↦ ?_, fun β γ h ↦ ?_⟩
    · rcases x with x | x <;> simp
    · rcases β with β | β <;> rcases γ with γ | γ <;> fin_cases β <;> fin_cases γ <;>
        simp [chamberGamma, pauli] at h ⊢
  · refine ⟨Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1), fun x ↦ ?_, fun β γ h ↦ ?_⟩
    · rcases x with x | x <;> simp
    · rcases β with β | β <;> rcases γ with γ | γ <;> fin_cases β <;> fin_cases γ <;>
        simp [chamberGamma, pauli] at h ⊢
  · refine ⟨Equiv.refl _, fun x ↦ rfl, fun β γ h ↦ ?_⟩
    rcases β with β | β <;> rcases γ with γ | γ <;> fin_cases β <;> fin_cases γ <;>
      simp [chamberGamma, pauli] at h ⊢

/-- **`γ₅` is monomial** ([RN1, §2.1]): supported on the graph of the block swap. -/
theorem exists_involutive_chamberGammaFive_eq_zero :
    ∃ π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2, Function.Involutive π ∧
      ∀ β γ, γ ≠ π β → chamberGammaFive β γ = 0 := by
  refine ⟨Equiv.sumComm _ _, fun x ↦ ?_, fun β γ h ↦ ?_⟩
  · rcases x with x | x <;> rfl
  · rcases β with β | β <;> rcases γ with γ | γ <;> fin_cases β <;> fin_cases γ <;>
      simp [chamberGammaFive] at h ⊢

end Monomial

section Fixing

/-- **The symmetry `(r, (1 - r) z)` fixes the cube `z`** ([RN1, proof of
prop:rg-scalar-counterterms]): with the integer representative `z = (q_i.val)` of a cube `q`
of `(ℤ/K)^ι`, the cube symmetry `blockSymm 1 r (z - r z)`, `x ↦ r x + z - r z`, fixes `q`. -/
theorem blockSymm_one_smul_eq_self {ι : Type*} {K : ℕ} [NeZero K] (r : SignedPerm ι)
    (q : ι → ZMod K) :
    blockSymm 1 r ((fun i ↦ ((q i).val : ℤ)) - r • fun i ↦ ((q i).val : ℤ)) • q = q := by
  funext i
  rw [blockSymm_one_smul_apply, Pi.sub_apply, SignedPerm.smul_apply, Units.smul_def,
    smul_eq_mul]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

/-- **The translation `x ↦ x + (q' - q)` carries the cube `q` to `q'`** ([RN1, before
prop:rg-scalar-counterterms]: "Translations by `M ℤ³` identify the small-polymer sets over
different cubes"): with the integer representatives `(q_i.val)`, `blockSymm 1 1 (q' - q) • q = q'`.
-/
theorem blockSymm_one_one_smul_eq {ι : Type*} {K : ℕ} [NeZero K] (q q' : ι → ZMod K) :
    blockSymm 1 1 ((fun i ↦ ((q' i).val : ℤ)) - fun i ↦ ((q i).val : ℤ)) • q = q' := by
  funext i
  rw [blockSymm_one_smul_apply, Pi.sub_apply]
  simp

open scoped ENNReal in
/-- **The lattice symmetries permute the small polymers** ([RN1, proof of
prop:rg-scalar-counterterms]): wall-connectedness (`connected_induce_finsetCongr_toPerm`) and the
free-net size (`torusFreeTreeLength_image_smul`) are invariant. -/
theorem finsetCongr_toPerm_mem_smallPolymers_iff {N : ℕ} [NeZero N] {L : ℝ≥0∞}
    (g : AffineSignedPerm (Fin 3)) (X : Finset (Fin 3 → ZMod N)) :
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) g).finsetCongr X ∈ smallPolymers N L ↔
      X ∈ smallPolymers N L := by
  have h : EuclideanSpace.torusFreeTreeLength N
      ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) g).finsetCongr X) =
        EuclideanSpace.torusFreeTreeLength N X := by
    rw [Equiv.finsetCongr_apply, Finset.map_eq_image]
    exact torusFreeTreeLength_image_smul g X
  rw [mem_smallPolymers, mem_smallPolymers, connected_induce_finsetCongr_toPerm, h]

end Fixing

section Subst

/-- **Monomial substitutions compose**: `e_j ↦ λ₂_j e_{σ₂ j}` after `e_i ↦ λ₁_i e_{σ₁ i}` is
`e_i ↦ λ₁_i λ₂_{σ₁ i} e_{σ₂ (σ₁ i)}`. -/
theorem _root_.ExteriorAlgebra.monomialSubst_comp_monomialSubst {R I J K : Type*} [CommRing R]
    (σ₁ : I ≃ J) (lam₁ : I → R) (σ₂ : J ≃ K) (lam₂ : J → R) :
    ExteriorAlgebra.monomialSubst σ₂ lam₂ ∘ₗ ExteriorAlgebra.monomialSubst σ₁ lam₁ =
      ExteriorAlgebra.monomialSubst (σ₁.trans σ₂) fun i ↦ lam₁ i * lam₂ (σ₁ i) := by
  refine LinearMap.ext fun v ↦ funext fun k ↦ ?_
  simp only [ExteriorAlgebra.monomialSubst, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  ring

variable {N sc : ℕ} {s : Type*} [Fintype s]

/-- **A monomial lattice substitution is a monomial substitution** ([RN1, §2.2]: the `γ_μ` and
`γ₅` are monomial in the Dirac basis): if both spin matrices are supported on the graph of one
permutation `π`, `chamberLatticeSubst g ε M` is
`e_{(ξ, ω)} ↦ (M ω)_{β, π β} ε(site ξ) e_{(g ξ[π β], ω)}`, `β = spin ξ`
(`legSpinSubst_activityLegChart_eq_monomialSubst` followed by the relabelling of the legs). -/
theorem chamberLatticeSubst_eq_monomialSubst (g : AffineSignedPerm (Fin 3))
    (ε : (Fin 3 → ZMod N) → ℂ) (M : Fin 2 → Matrix s s ℂ) (π : s ≃ s)
    (hM : ∀ ω β γ, γ ≠ π β → M ω β γ = 0) :
    chamberLatticeSubst (sc := sc) g ε M =
      ExteriorAlgebra.monomialSubst ((legSpinPerm activityLegChart 1 π).trans (genAct g)) fun j ↦
        M (ofLex j).2 (legSpin (ofLex j).1) (π (legSpin (ofLex j).1)) *
          ε (legSite (ofLex j).1) := by
  rw [chamberLatticeSubst, legSpinSubst_activityLegChart_eq_monomialSubst 1 M π hM,
    ExteriorAlgebra.monomialSubst_comp_monomialSubst]
  congr 1
  funext j
  simp only [legSpinPerm_apply, ofLex_toLex, legSpinEquiv_activityLegChart_apply, legSite_legRespin]

end Subst

section Zero

variable {n N M K : ℕ} [NeZero n] [NeZero N]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The lattice requirement at the zero connection** ([RN1, proof of
prop:rg-scalar-counterterms]: the extraction reads `𝓔(X; 0, 0)`): for `e > 0` the zero connection
lies in the domain of `K_k^{x,ℂ}` and is fixed by the symmetries, so for `𝓔 ∈ K_k^{x,ℂ}` and every
element `(S, a)` of RN1's group, `𝓔(φ X; 0) = a_g 𝓔(X; 0)`. -/
theorem extendFamily_finsetCongr_zero_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a : Fin 3 → ℤ) (X : Finset (Fin 3 → ZMod K)) :
    extendFamily _ 𝓔 ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a)).finsetCongr X) 0 =
      ExteriorAlgebra.map (chamberLatticeSubst (blockSymm (n * M) r a)
        (latticeSymmetrySign (n * N) (blockSymm (n * M) r a))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (extendFamily _ 𝓔 X 0) := by
  have h0 : (0 : (LatticeGauge.LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeGauge.LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) ∈
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain n N (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
  obtain ⟨-, -, -, h4, -⟩ := h𝓔
  have h := h4 S hS r hr hSr a X 0 h0
  rw [map_zero] at h
  exact h

/-- **The lattice requirement of a zero-connection family** ([RN1, proof of
prop:rg-scalar-counterterms]: the extraction reads only the activity at the zero connection): for
every element `(S, a)` of RN1's group (`S` in the spin group with sign action `r`, `r.right = 1`),
`Z(φ X) = a_g Z(X)`, `a_g` the lattice substitution. The zero-connection families `𝓔(·; 0)` of
`K_k^{x,ℂ}` have it (`isChamberZeroCovariant_of_mem_chamberActivitySpace`), and so do those of the
one-connection space `K_k^ℂ`. -/
def IsChamberZeroCovariant (n N M K : ℕ) [NeZero n] [NeZero N]
    [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
    (Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) : Prop :=
  ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
    (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) →
    ∀ (a : Fin 3 → ℤ) (X : Finset (Fin 3 → ZMod K)),
      Z ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).finsetCongr X) =
        ExteriorAlgebra.map (chamberLatticeSubst (blockSymm (n * M) r a)
          (latticeSymmetrySign (n * N) (blockSymm (n * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) (Z X)

/-- The zero-connection family of `𝓔 ∈ K_k^{x,ℂ}` (`e > 0`) has the lattice requirement
(`extendFamily_finsetCongr_zero_of_mem_chamberActivitySpace`). -/
theorem isChamberZeroCovariant_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) :
    IsChamberZeroCovariant n N M K (fun X ↦ extendFamily _ 𝓔 X 0) :=
  fun _ hS r hr hSr a X ↦
    extendFamily_finsetCongr_zero_of_mem_chamberActivitySpace he h𝓔 hS r hr hSr a X

end Zero

section Commute

open LatticeGauge Polymer

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]

open scoped ENNReal in
/-- **The covariance of the chamber mass matrix** ([RN1, proof of prop:rg-scalar-counterterms],
first line of eq:rg-extraction-matrix-symmetries, `a₂(𝓔, g̃X) = S a₂(𝓔, X) S⁻¹`): on the torus `(ℤ/n
N)³` with `K = N / M` cubes of odd side `n M`, `2 (L + 2) ≤ K` (RN1's admissible side), the small
polymers `d_M(X) ≤ L` and the antiperiodic extraction signs `polymerLiftSign`, if the
zero-connection family `Z` is lattice covariant (`IsChamberZeroCovariant`) and `S` is in the spin
group with sign action `r`, `r.right = 1`, and `S⁻¹`, `Sᵀ` are supported on the graph of one
permutation `π` of the spin indices, then for every `a : ℤ³` and small `X` the image `g̃X` of `X`
under the cube symmetry `g = blockSymm 1 r a` (`x ↦ r x + a`) has `a₂(g̃X) = S a₂(X) S⁻¹`
(`massCoeff_eq_mul_massCoeff_map_mul` at `g̃X`, with `hZ`, `chamberLatticeSubst_eq_monomialSubst`
and `polymerLiftSign_smul_mul`). -/
theorem massCoeff_finsetCongr_of_isChamberZeroCovariant
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hZ : IsChamberZeroCovariant n N M K Z)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2)
    (hπ : ∀ β γ, γ ≠ π β → ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β γ = 0)
    (hπ' : ∀ β γ, γ ≠ π β → (S : Matrix _ _ ℂ)ᵀ β γ = 0) (ν : ℝ) (a : Fin 3 → ℤ)
    {X : Finset (Fin 3 → ZMod K)} (hX : X ∈ smallPolymers K L) :
    massCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν (polymerLiftSign (n * M) K)
        Z
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).finsetCongr X) =
      (S : Matrix _ _ ℂ) * massCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν (polymerLiftSign (n * M) K)
        Z X * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) := by
  have hXX : ∀ X : Finset (Fin 3 → ZMod K),
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).finsetCongr
        (X.map (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).symm.toEmbedding) = X := fun X ↦
    (Equiv.finsetCongr (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (blockSymm 1 r a))).apply_symm_apply X
  obtain ⟨Y, rfl⟩ : ∃ Y : Finset (Fin 3 → ZMod K), X = Y.map
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).symm.toEmbedding :=
    ⟨_, ((Equiv.finsetCongr (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (blockSymm 1 r a))).symm_apply_apply X).symm⟩
  rw [hXX Y]
  have hT : n * M * K = n * N := by rw [mul_assoc, hMK]
  have hA : (Matrix.of fun γ β ↦ if π β = γ then (S : Matrix _ _ ℂ)ᵀ β (π β) else 0) =
      (S : Matrix _ _ ℂ) := by
    ext γ β
    rw [Matrix.of_apply]
    split_ifs with h
    · subst h
      rfl
    · exact (hπ' β γ (Ne.symm h)).symm
  have hB : (Matrix.of fun β' γ' ↦ if π β' = γ' then
      ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β' (π β') else 0) =
        ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) := by
    ext β' γ'
    rw [Matrix.of_apply]
    split_ifs with h
    · subst h
      rfl
    · exact (hπ β' γ' (Ne.symm h)).symm
  have hM : ∀ (ω : Fin 2) β γ, γ ≠ π β →
      (![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ] ω) β γ = 0 := by
    intro ω β γ h
    fin_cases ω
    · exact hπ β γ h
    · exact hπ' β γ h
  have hcube : ∀ x : ChamberSite (n * N),
      cubeIndex (n * M) K ((chamberSiteAct (blockSymm (n * M) r a)).symm x).1 =
        (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).symm
          (cubeIndex (n * M) K x.1) := fun x ↦ by
    rw [Equiv.eq_symm_apply, MulAction.toPerm_apply, ← cubeIndex_blockSymm_smul hnM hT r a]
    exact congrArg (fun y : ChamberSite (n * N) ↦ cubeIndex (n * M) K y.1)
      ((chamberSiteAct _).apply_symm_apply x)
  rw [← hA, ← hB]
  refine massCoeff_eq_mul_massCoeff_map_mul
    (cube := fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (fun x y hxy ↦ by simpa using congrArg (fun j ↦ (ofLex j).2) hxy) hcube
    ((legSpinPerm activityLegChart 1 π).trans (genAct (blockSymm (n * M) r a)))
    (fun j ↦ ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ] (ofLex j).2
      (legSpin (ofLex j).1) (π (legSpin (ofLex j).1)) *
        latticeSymmetrySign (n * N) (blockSymm (n * M) r a) (legSite (ofLex j).1))
    π π (fun β ↦ (S : Matrix _ _ ℂ)ᵀ β (π β))
    (fun β ↦ ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β (π β))
    (fun x ↦ latticeSymmetrySign (n * N) (blockSymm (n * M) r a) x.1)
    (fun x β ↦ congrArg (fun y ↦ toLex (Sum.inl (y, π β), (1 : Fin 2)))
      ((chamberSiteAct _).apply_symm_apply x))
    (fun x β ↦ congrArg (fun y ↦ toLex (Sum.inl (y, π β), (0 : Fin 2)))
      ((chamberSiteAct _).apply_symm_apply x))
    (fun x β ↦ mul_comm _ _) (fun x β ↦ mul_comm _ _) ν (polymerLiftSign (n * M) K)
    Z Y ?_ fun x hx x' hx' ↦ ?_
  · have h := hZ _ hS r hr hSr a
      (Y.map (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).symm.toEmbedding)
    rw [chamberLatticeSubst_eq_monomialSubst _ _ _ π hM] at h
    exact h.symm.trans (congrArg Z (hXX Y))
  · obtain ⟨hconn, hlen⟩ := mem_smallPolymers.1 hX
    have hsz : size K (Y.map (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a)).symm.toEmbedding) ≤ L :=
      ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg L)
        (hlen.trans_eq (ENNReal.ofReal_natCast L).symm)
    have hy := hcube x ▸ Finset.mem_map_of_mem
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).symm.toEmbedding
      (mem_filter.1 hx).2
    have hy' := hcube x' ▸ Finset.mem_map_of_mem
      (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).symm.toEmbedding
      (mem_filter.1 hx').2
    have h := polymerLiftSign_smul_mul hT hK (blockSymm (n * M) r a) (blockSymm 1 r a)
      (fun z ↦ latticeCoarse_blockSymm_smul hnM r a z) hconn hsz hy hy'
    rw [hXX, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h

open scoped ENNReal in
/-- **On `K_k^{x,ℂ}`**: `massCoeff_finsetCongr_of_isChamberZeroCovariant` at the
zero-connection family `Z = 𝓔(·; 0)` of `𝓔 ∈ K_k^{x,ℂ}`, `e > 0`
(`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem massCoeff_finsetCongr_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 < e)
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2)
    (hπ : ∀ β γ, γ ≠ π β → ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β γ = 0)
    (hπ' : ∀ β γ, γ ≠ π β → (S : Matrix _ _ ℂ)ᵀ β γ = 0) (ν : ℝ) (a : Fin 3 → ℤ)
    {X : Finset (Fin 3 → ZMod K)} (hX : X ∈ smallPolymers K L) :
    massCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν (polymerLiftSign (n * M) K)
        (fun X ↦ extendFamily _ 𝓔 X 0)
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).finsetCongr X) =
      (S : Matrix _ _ ℂ) * massCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν (polymerLiftSign (n * M) K)
        (fun X ↦ extendFamily _ 𝓔 X 0) X * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) :=
  massCoeff_finsetCongr_of_isChamberZeroCovariant hnM hMK hK
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) hS r hr
    hSr π hπ hπ' ν a hX

/-- **The chamber mass counterterm commutes with a monomial spin symmetry** ([RN1, proof of
prop:rg-scalar-counterterms]: "the symmetry `(S, (1 - r(S)) z)` fixes `□` and permutes the small
polymers containing it. The first relation in eq:rg-extraction-matrix-symmetries therefore shows
that `M(𝓔)` commutes with" `S`): in the setting of
`massCoeff_finsetCongr_of_mem_chamberActivitySpace`, `M(𝓔, q)` commutes with `S` for every cube
`q` (that covariance at the symmetry `blockSymm 1 r (z - r z)` fixing `q`,
`blockSymm_one_smul_eq_self`, and `commute_massCounterterm`). -/
theorem commute_massCounterterm_of_isChamberZeroCovariant
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hZ : IsChamberZeroCovariant n N M K Z)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2)
    (hπ : ∀ β γ, γ ≠ π β → ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β γ = 0)
    (hπ' : ∀ β γ, γ ≠ π β → (S : Matrix _ _ ℂ)ᵀ β γ = 0) (ν : ℝ) (q : Fin 3 → ZMod K) :
    Commute (massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
      Z q) (S : Matrix _ _ ℂ) := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 3 → ℤ, blockSymm 1 r a • q = q :=
    ⟨_, blockSymm_one_smul_eq_self r q⟩
  have hq : (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).symm q = q :=
    (Equiv.symm_apply_eq _).2 ha.symm
  refine commute_massCounterterm S.inv_mul
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).finsetCongr
    (fun X ↦ ?_) fun X hX _ ↦
      massCoeff_finsetCongr_of_isChamberZeroCovariant hnM hMK hK hZ hS r hr hSr π hπ hπ' ν
        a hX
  rw [finsetCongr_toPerm_mem_smallPolymers_iff, Equiv.finsetCongr_apply, mem_map_equiv, hq]

/-- **On `K_k^{x,ℂ}`**: `commute_massCounterterm_of_isChamberZeroCovariant` at the
zero-connection family `Z = 𝓔(·; 0)` of `𝓔 ∈ K_k^{x,ℂ}`, `e > 0`
(`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem commute_massCounterterm_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 < e)
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2)
    (hπ : ∀ β γ, γ ≠ π β → ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β γ = 0)
    (hπ' : ∀ β γ, γ ≠ π β → (S : Matrix _ _ ℂ)ᵀ β γ = 0) (ν : ℝ) (q : Fin 3 → ZMod K) :
    Commute (massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
      (fun X ↦ extendFamily _ 𝓔 X 0) q) (S : Matrix _ _ ℂ) :=
  commute_massCounterterm_of_isChamberZeroCovariant hnM hMK hK
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) hS r hr
    hSr π hπ hπ' ν q

/-- **The chamber mass counterterm does not depend on the cube** ([RN1, before
prop:rg-scalar-counterterms]: "Translations by `M ℤ³` identify the small-polymer sets over different
cubes. They leave the two extracted quantities unchanged. Thus the two sums do not depend on `□`"):
in the setting of `massCoeff_finsetCongr_of_mem_chamberActivitySpace`, for a lattice covariant
zero-connection family `Z` and any two cubes, `M(𝓔, q) = M(𝓔, q')` (that covariance at `S = 1` and
the translation `blockSymm 1 1 (q' - q)`, `blockSymm_one_one_smul_eq`, and
`massCounterterm_eq_of_equiv`). -/
theorem massCounterterm_eq_of_isChamberZeroCovariant
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hZ : IsChamberZeroCovariant n N M K Z) (ν : ℝ) (q q' : Fin 3 → ZMod K) :
    massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
        Z q =
      massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
        Z q' := by
  have hq : (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 1
      ((fun i ↦ ((q' i).val : ℤ)) - fun i ↦ ((q i).val : ℤ)))).symm q' = q :=
    (Equiv.symm_apply_eq _).2 (blockSymm_one_one_smul_eq q q').symm
  refine massCounterterm_eq_of_equiv
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 1
      ((fun i ↦ ((q' i).val : ℤ)) - fun i ↦ ((q i).val : ℤ)))).finsetCongr
    (fun X ↦ ?_) fun X hX _ ↦ ?_
  · rw [finsetCongr_toPerm_mem_smallPolymers_iff, Equiv.finsetCongr_apply, mem_map_equiv, hq]
  · have h := massCoeff_finsetCongr_of_isChamberZeroCovariant hnM hMK hK hZ (one_mem _) 1
      rfl (fun μ ↦ by simp) (Equiv.refl _)
      (fun β γ h ↦ by rw [inv_one, Units.val_one]; exact Matrix.one_apply_ne (Ne.symm h))
      (fun β γ h ↦ by
        rw [Units.val_one, Matrix.transpose_one]; exact Matrix.one_apply_ne (Ne.symm h))
      ν ((fun i ↦ ((q' i).val : ℤ)) - fun i ↦ ((q i).val : ℤ)) hX
    rwa [inv_one, Units.val_one, one_mul, mul_one] at h

/-- **On `K_k^{x,ℂ}`**: `massCounterterm_eq_of_isChamberZeroCovariant` at the
zero-connection family `Z = 𝓔(·; 0)` of `𝓔 ∈ K_k^{x,ℂ}`, `e > 0`
(`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem massCounterterm_eq_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 < e)
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (ν : ℝ) (q q' : Fin 3 → ZMod K) :
    massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
        (fun X ↦ extendFamily _ 𝓔 X 0) q =
      massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
        (fun X ↦ extendFamily _ 𝓔 X 0) q' :=
  massCounterterm_eq_of_isChamberZeroCovariant hnM hMK hK
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) ν q q'

/-- **The covariance of the chamber vacuum coefficient** ([RN1, proof of
prop:rg-scalar-counterterms], eq:rg-extraction-matrix-symmetries, `a₀(𝓔, g̃X) = a₀(𝓔, X)`): on the
torus `(ℤ/n N)³` with `K = N / M` cubes of odd side `n M`, if `Z` is lattice covariant and `S`
is in the spin group with sign action `r`, `r.right = 1`, and `S⁻¹`, `Sᵀ` are supported on the
graph of one permutation `π` of the spin indices, then for every `a : ℤ³` and polymer `X` the
image `g̃X` under the cube symmetry `g = blockSymm 1 r a` has `a₀(g̃X) = a₀(X)` (the volume is
invariant, `polymerVolume_map`, and a monomial substitution keeps the constant coefficient,
`constCoeff_map_monomialSubst`). -/
theorem vacuumCoeff_finsetCongr_of_isChamberZeroCovariant
    (hnM : Odd (n * M)) (hMK : M * K = N)
    {Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hZ : IsChamberZeroCovariant n N M K Z)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2)
    (hπ : ∀ β γ, γ ≠ π β → ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β γ = 0)
    (hπ' : ∀ β γ, γ ≠ π β → (S : Matrix _ _ ℂ)ᵀ β γ = 0) (ν : ℝ) (a : Fin 3 → ℤ)
    (X : Finset (Fin 3 → ZMod K)) :
    vacuumCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1) ν
        Z
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).finsetCongr X) =
      vacuumCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1) ν
        Z X := by
  have hT : n * M * K = n * N := by rw [mul_assoc, hMK]
  have hM : ∀ (ω : Fin 2) β γ, γ ≠ π β →
      (![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ] ω) β γ = 0 := by
    intro ω β γ h
    fin_cases ω
    · exact hπ β γ h
    · exact hπ' β γ h
  have hcube : ∀ x : ChamberSite (n * N),
      cubeIndex (n * M) K (chamberSiteAct (blockSymm (n * M) r a) x).1 =
        MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)
          (cubeIndex (n * M) K x.1) := fun x ↦ by
    rw [MulAction.toPerm_apply, ← cubeIndex_blockSymm_smul hnM hT r a]
    rfl
  have h := hZ _ hS r hr hSr a X
  rw [chamberLatticeSubst_eq_monomialSubst _ _ _ π hM] at h
  simp only [vacuumCoeff]
  rw [h, constCoeff_map_monomialSubst, Equiv.finsetCongr_apply,
    polymerVolume_map (gV := chamberSiteAct (blockSymm (n * M) r a)) hcube]

/-- **On `K_k^{x,ℂ}`**: `vacuumCoeff_finsetCongr_of_isChamberZeroCovariant` at the
zero-connection family `Z = 𝓔(·; 0)` of `𝓔 ∈ K_k^{x,ℂ}`, `e > 0`
(`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem vacuumCoeff_finsetCongr_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 < e)
    (hnM : Odd (n * M)) (hMK : M * K = N)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2)
    (hπ : ∀ β γ, γ ≠ π β → ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) β γ = 0)
    (hπ' : ∀ β γ, γ ≠ π β → (S : Matrix _ _ ℂ)ᵀ β γ = 0) (ν : ℝ) (a : Fin 3 → ℤ)
    (X : Finset (Fin 3 → ZMod K)) :
    vacuumCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1) ν
        (fun X ↦ extendFamily _ 𝓔 X 0)
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r a)).finsetCongr X) =
      vacuumCoeff (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1) ν
        (fun X ↦ extendFamily _ 𝓔 X 0) X :=
  vacuumCoeff_finsetCongr_of_isChamberZeroCovariant hnM hMK
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) hS r hr hSr π
    hπ hπ' ν a X

/-- **The chamber vacuum counterterm does not depend on the cube** ([RN1, before
prop:rg-scalar-counterterms]: "Translations by `M ℤ³` identify the small-polymer sets over
different cubes. They leave the two extracted quantities unchanged. Thus the two sums do not
depend on `□`"): on the torus `(ℤ/n N)³` with `K = N / M` cubes of odd side `n M`, for
a lattice covariant zero-connection family `Z`, the small polymers `d_M(X) ≤ L` and any two cubes,
`ε_v(𝓔, q) = ε_v(𝓔, q')` (`vacuumCoeff_finsetCongr_of_mem_chamberActivitySpace` at `S = 1` and
the translation `blockSymm 1 1 (q' - q)`, and `vacuumCounterterm_eq_of_equiv`). -/
theorem vacuumCounterterm_eq_of_isChamberZeroCovariant
    (hnM : Odd (n * M)) (hMK : M * K = N) (L : ℕ)
    {Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hZ : IsChamberZeroCovariant n N M K Z) (ν : ℝ) (q q' : Fin 3 → ZMod K) :
    vacuumCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1) (smallPolymers K L)
        ν Z q =
      vacuumCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (smallPolymers K L) ν Z q' := by
  have hq : (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 1
      ((fun i ↦ ((q' i).val : ℤ)) - fun i ↦ ((q i).val : ℤ)))).symm q' = q :=
    (Equiv.symm_apply_eq _).2 (blockSymm_one_one_smul_eq q q').symm
  refine vacuumCounterterm_eq_of_equiv
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 1
      ((fun i ↦ ((q' i).val : ℤ)) - fun i ↦ ((q i).val : ℤ)))).finsetCongr
    (fun X ↦ ?_) fun X _ _ ↦ ?_
  · rw [finsetCongr_toPerm_mem_smallPolymers_iff, Equiv.finsetCongr_apply, mem_map_equiv, hq]
  · exact vacuumCoeff_finsetCongr_of_isChamberZeroCovariant hnM hMK hZ (one_mem _) 1
      rfl (fun μ ↦ by simp) (Equiv.refl _)
      (fun β γ h ↦ by rw [inv_one, Units.val_one]; exact Matrix.one_apply_ne (Ne.symm h))
      (fun β γ h ↦ by
        rw [Units.val_one, Matrix.transpose_one]; exact Matrix.one_apply_ne (Ne.symm h))
      ν _ X

/-- **On `K_k^{x,ℂ}`**: `vacuumCounterterm_eq_of_isChamberZeroCovariant` at the
zero-connection family `Z = 𝓔(·; 0)` of `𝓔 ∈ K_k^{x,ℂ}`, `e > 0`
(`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem vacuumCounterterm_eq_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 < e)
    (hnM : Odd (n * M)) (hMK : M * K = N) (L : ℕ)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (ν : ℝ) (q q' : Fin 3 → ZMod K) :
    vacuumCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1) (smallPolymers K L)
        ν (fun X ↦ extendFamily _ 𝓔 X 0) q =
      vacuumCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (smallPolymers K L) ν (fun X ↦ extendFamily _ 𝓔 X 0) q' :=
  vacuumCounterterm_eq_of_isChamberZeroCovariant hnM hMK L
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) ν q q'

end Commute

section Scalar

open LatticeGauge Polymer

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The chamber mass counterterm is scalar** ([RN1, prop:rg-scalar-counterterms], the scalar
assertion `M(𝓔) = m(𝓔) 1`: "take `S = γ₁, γ₂, γ₃` or `γ₅` … `M(𝓔)` commutes with all four matrices.
Their commutant is scalar"): on the torus `(ℤ/n N)³` with `K = N / M` cubes of odd side `n M`, `2 (L
+ 2) ≤ K`, the small polymers `d_M(X) ≤ L` and the antiperiodic extraction signs, for a lattice
covariant zero-connection family `Z` there is `m` with `M(𝓔, q) = m 1` at every cube `q`
(`commute_massCounterterm_of_mem_chamberActivitySpace` at the four monomial generators,
`exists_massCounterterm_eq_smul_one`, and the cube independence
`massCounterterm_eq_of_mem_chamberActivitySpace`). The complex linearity of `m`, its reality on
`K_k^x` and the bound eq:rg-counterterm-bounds are the proposition's other clauses. -/
theorem exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hZ : IsChamberZeroCovariant n N M K Z) (ν : ℝ) :
    ∃ m : ℂ, ∀ q : Fin 3 → ZMod K,
      massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
        Z q = m • 1 := by
  have key : ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (hΓ : Γ * Γ = 1),
      (⟨Γ, Γ, hΓ, hΓ⟩ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) ∈ chamberSpinGroup →
      ∀ t : Fin 3 → ℤˣ, (∀ μ, Γ * chamberGamma μ * Γ =
        ((((SemidirectProduct.inl t : SignedPerm (Fin 3))).left μ : ℤ) : ℂ) • chamberGamma μ) →
      ∀ π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2, Function.Involutive π →
      (∀ β γ, γ ≠ π β → Γ β γ = 0) →
      Commute (massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
        Z 0) Γ :=
    fun Γ hΓ hS t hSr π hinv hsupp ↦
      commute_massCounterterm_of_isChamberZeroCovariant hnM hMK hK hZ hS
        (SemidirectProduct.inl t) (SemidirectProduct.right_inl t) hSr π hsupp
        (fun β γ h ↦ hsupp γ β fun h' ↦ h (by rw [h', hinv γ])) ν 0
  refine (exists_massCounterterm_eq_smul_one (by simp) chamberClifford_mul_self
    chamberClifford_anticomm fun i ↦ ?_).imp fun m hm q ↦
      (massCounterterm_eq_of_isChamberZeroCovariant hnM hMK hK hZ ν q 0).trans hm
  fin_cases i <;> simp only [Fin.reduceFinMk, Matrix.cons_val, Fin.isValue]
  · obtain ⟨π, hinv, hsupp⟩ := exists_involutive_chamberGamma_eq_zero 0
    exact key _ (chamberGamma_mul_self 0) (chamberGamma_mem_chamberSpinGroup 0) _
      (chamberGamma_conj 0) π hinv hsupp
  · obtain ⟨π, hinv, hsupp⟩ := exists_involutive_chamberGamma_eq_zero 1
    exact key _ (chamberGamma_mul_self 1) (chamberGamma_mem_chamberSpinGroup 1) _
      (chamberGamma_conj 1) π hinv hsupp
  · obtain ⟨π, hinv, hsupp⟩ := exists_involutive_chamberGamma_eq_zero 2
    exact key _ (chamberGamma_mul_self 2) (chamberGamma_mem_chamberSpinGroup 2) _
      (chamberGamma_conj 2) π hinv hsupp
  · obtain ⟨π, hinv, hsupp⟩ := exists_involutive_chamberGammaFive_eq_zero
    exact key _ chamberGammaFive_mul_self chamberGammaFive_mem_chamberSpinGroup _
      chamberGammaFive_conj π hinv hsupp

/-- **On `K_k^{x,ℂ}`**: `exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant` at the
zero-connection family `Z = 𝓔(·; 0)` of `𝓔 ∈ K_k^{x,ℂ}`, `e > 0`
(`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem exists_massCounterterm_eq_smul_one_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ}
    (he : 0 < e) (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (ν : ℝ) :
    ∃ m : ℂ, ∀ q : Fin 3 → ZMod K,
      massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (smallPolymers K L) ν (polymerLiftSign (n * M) K)
        (fun X ↦ extendFamily _ 𝓔 X 0) q = m • 1 :=
  exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant hnM hMK hK
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) ν

end Scalar

end AbelianGauge.Extraction
