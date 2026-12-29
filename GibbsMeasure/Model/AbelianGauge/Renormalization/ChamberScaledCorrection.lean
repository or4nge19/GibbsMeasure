/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberMassCounterterm
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CouplingLipschitz
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSourceFrame
public import GibbsMeasure.Model.ChamberDirac.CoarseTransport
public import GibbsMeasure.Model.ChamberDirac.BoundaryCharacter
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutCycle
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GeneratorSupport

/-!
# The chamber activities in the first localization

[NL1, prop:rgnl-scaled-correction] (QED3.tex 31a47c5) extracts the counterterms of an activity
`𝓔 ∈ K_k^{x,ℂ}` among the generators of the first localization, whose legs are the unit labels of
`Ψ` and the activity legs (`FirstLeg`). The activity does not involve the unit labels: it is the
image of a chamber activity along the injection `Sum.inr` of the legs, extended by zero.

* `ExteriorAlgebra.basis_mem_evenOdd`, `ExteriorAlgebra.mem_even_of_repr_eq_zero`: a basis monomial
  `e_T` has parity `|T|`, so an element whose odd coefficients vanish is even;
* `ExteriorAlgebra.map_basis_of_apply_eq_smul`, `ExteriorAlgebra.repr_map_of_apply_eq_smul`,
  `ExteriorAlgebra.mem_supportAlg_of_map_eq`: a diagonal substitution scales the monomials by the
  product of its factors, so the substitution doubling the generators off `A` fixes only `𝒜(A)`;
* `fluctuationActivity_mem_supportAlg`: the connected-logarithm activity `E^#` is fixed by every
  substitution of the old generators fixing its local terms (`map_fluctuationActivity_eq` at
  `h = id`, `σ = id`), so it has no old legs off `A` when its local terms have none
  (`WeightedEven.val_liftContinuous_mem` for lifted local terms);
* `ExteriorAlgebra.prod_chargeScale_eq_one_iff`, `ExteriorAlgebra.exists_chargeScaling`,
  `repr_fluctuationActivity_eq_zero_of_card_ne`: the charge scaling `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` of all
  generators fixes the Gaussian form, has determinant one and fixes exactly the balanced
  monomials, so `E^#` is balanced when its local terms are (reduction of RN1's balance
  requirement for `E^#`; the instance at `V = F` is owed);
* `ExteriorAlgebra.gaussianForm_mem_supportAlg`,
  `ExteriorAlgebra.pairMap_shiftRows_fromBlocks_mem_supportSpan`,
  `ExteriorAlgebra.map_inr_mem_adjoin`, `ExteriorAlgebra.fluctuationShift_map_inr_mem_adjoin`,
  `Extraction.diagBilin_mem_supportAlg`, `Extraction.remainder_mem_supportAlg`,
  `Extraction.localSubstitutionMap_mem_supportSpan`, `localInteraction_mem_supportAlg`: the label
  supports of the pieces of the two localizations (quadratic forms, shifts of the activity legs by
  unit legs, fluctuation shifts, extractions and the local substitution, which eliminates its
  unit labels); `ExteriorAlgebra.map_extendByZero_lexMap_mem_supportAlg`,
  `ExteriorAlgebra.map_extendByZero_map_funLeft_of_mem_supportAlg`: the subalgebra of the labels
  `range g` is the image of the extension by zero along `g`, which inverts the restriction on it;
* `weakenedFirstFamily_mem_supportAlg`, `fermionParam_eq_zero_of_weakeningCells`,
  `firstActivity_weakenedFirstFamily_mem_supportAlg`, `chamberFiniteActivity_mem_adjoin`,
  `chamberFluctuationLogarithm_mem_supportAlg`: the unit legs of the first families lie over
  their polymer, `sub_{Y,B}` eliminates them (QED3.tex:11517–11519), so `F(Y)` and `E_k^#` have
  no unit legs;
* `Extraction.IsAnalyticOn.map`, `Extraction.activityNorm_map_extendByZero_le`: a substitution of
  the generators keeps an analytic family analytic, and an extension by zero along an injection
  does not increase the activity norm when every image generator weighs at most its source;
* `Extraction.massCounterterm_map_eq_of_single`: the mass counterterm of the image along an
  injection of the generators is that of the family (`Extraction.massCoeff_eq_of_single`);
* `extendFamily_mem_even_of_mem_chamberActivitySpace`: `𝓔 ∈ K_k^{x,ℂ}` is even (its monomials are
  charge balanced);
* `exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant`,
  `exists_massCounterterm_ordinaryGen_eq_smul_one_of_mem_chamberActivitySpace`: [RN1,
  prop:rg-scalar-counterterms] `M(Z) = m 1` for the image of any lattice covariant
  zero-connection family `Z`, in particular of `𝓔 ∈ K_k^{x,ℂ}`, the scalar extraction (`hm₀`) of
  the scaled-correction chain.
* `activityNorm_lt_top_of_mem_chamberActivitySpace`,
  `isAnalyticOn_extendFamily_of_mem_chamberActivitySpace`,
  `isAnalyticOn_map_extendFamily_of_mem_chamberActivitySpace`,
  `activityNorm_legWeight_map_extendFamily_le`: finiteness, analyticity on the open domain and the
  norm of the first-localization image of `𝓔 ∈ K_k^{x,ℂ}`;
* `isHermitian_chamberGamma`, `chamberGamma_mul_add_chamberGamma_mul`, `norm_polymerLiftSign`,
  `chamberSide_conditions`: the chamber data of the chain;
* `isHermitian_chamberGammaFive`, `chamberCube_conditions`, `exists_blk_chamber`,
  `nestedPhaseMap_chamber_conditions`: the lattice data of the chain at the chamber torus (`γ₅`,
  the cubes, the block assignment and FBM1's phase map `τ_{k+1}` at `torusCast`, `torusLift`);
* `legWeight_pos`, `weightedCoeffNorm_ι_chamberLegScaling_funLeft_le`, `chamberCharge_conditions`:
  the printed weights of the first localization, the leg map `S_L` after the restriction to the
  activity legs and the charge conjugation `𝖢 = iγ₂` of the barred rows;
* **`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic`**:
  [NL1, prop:rgnl-scaled-correction] (norm clause and eq:rgnl-coupling-Lipschitz) at the chamber
  data for every family with the chain's per-activity premises (analytic, even, lattice covariant
  at the zero connection), the lattice, penalty and scaled-domain data and the leg map `S_L`
  discharged, and `E_k^#` without unit legs (reduction to the first-localization data); the
  gauge clause of `K_k^{x,ℂ}` is not used, so the chain also runs on one connection (QED3.tex
  31a47c5 l.12619–12625); both clauses at every fermion boundary character `α_χ`, the source's
  antiperiodic `α_χ = π / e` included (the chain at the seam scale);
  **`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber`**:
  its case `𝓔 ∈ K_k^{x,ℂ}`.
* `IsSplitGaugeRegular.add_of_forall_exists_gradient`, `IsSplitGaugeRegular.add_seam`,
  `Extraction.add_seam_mem_splitGaugeDomain`, `Extraction.sub_seam_mem_splitGaugeDomain`,
  `chamber_seam_noWrap` (moved here from `ChamberScaledCorrectionMap`): the seam connection keeps
  the split gauge domains when the enlarged cubes do not wrap.

## References

* [NL1] *Nonlinear renormalization-group step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, now §RG of `QED3.tex`.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra

namespace ExteriorAlgebra

variable {R I : Type*} [CommRing R] [LinearOrder I]

/-- **A basis monomial `e_T` has parity `|T|`.** -/
theorem basis_mem_evenOdd [Finite I] (T : Finset I) :
    (Pi.basisFun R I).ExteriorAlgebra T ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R (I → R)) (T.card : ZMod 2) := by
  rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun R I) (rfl : T.card = T.card)]
  unfold ExteriorAlgebra.ιMulti_family
  have key (n : ℕ) (v : Fin n → I → R) : (List.ofFn fun i ↦ ι R (v i)).prod ∈
      CliffordAlgebra.evenOdd (0 : QuadraticForm R (I → R)) (n : ZMod 2) := by
    simpa [List.map_ofFn, Function.comp_def] using
      list_prod_map_ι_mem_evenOdd (R := R) (List.ofFn v)
  rw [ιMulti_apply]
  exact key _ _

/-- **An element whose odd coefficients vanish is even.** -/
theorem mem_even_of_repr_eq_zero [Finite I] {x : ExteriorAlgebra R (I → R)}
    (hx : ∀ T : Finset I, Odd T.card → (Pi.basisFun R I).ExteriorAlgebra.repr x T = 0) :
    x ∈ CliffordAlgebra.even (0 : QuadraticForm R (I → R)) := by
  have := Fintype.ofFinite I
  rw [← (Pi.basisFun R I).ExteriorAlgebra.sum_repr x]
  refine Submodule.sum_mem _ fun T _ ↦ ?_
  rcases Nat.even_or_odd T.card with h | h
  · refine Submodule.smul_mem _ _ ?_
    have := basis_mem_evenOdd (R := R) T
    rwa [h.natCast_zmod_two] at this
  · rw [hx T h, zero_smul]
    exact Submodule.zero_mem _

section Scale

variable {M : Type*} [AddCommGroup M] [Module R M] (b : Module.Basis I R M)

/-- **A diagonal substitution scales the basis monomials**: if `f (b i) = c i • b i`, then
`map f b_S = (∏_{i ∈ S} c i) b_S`. -/
theorem map_basis_of_apply_eq_smul {f : M →ₗ[R] M} {c : I → R} (hf : ∀ i, f (b i) = c i • b i)
    (S : Finset I) : map f (b.ExteriorAlgebra S) = (∏ i ∈ S, c i) • b.ExteriorAlgebra S := by
  induction S using Finset.induction_on_min with
  | empty => simp [basis_empty]
  | insert j S hj ih =>
    rw [← ι_mul_basis_of_forall_lt b hj, map_mul, map_apply_ι, hf, ih, map_smul, smul_mul_smul,
      prod_insert fun h ↦ lt_irrefl j (hj j h)]

/-- **The coefficients of a diagonal substitution**: `(map f x)_S = (∏_{i ∈ S} c i) x_S`. -/
theorem repr_map_of_apply_eq_smul {f : M →ₗ[R] M} {c : I → R} (hf : ∀ i, f (b i) = c i • b i)
    (x : ExteriorAlgebra R M) (S : Finset I) :
    b.ExteriorAlgebra.repr (map f x) S = (∏ i ∈ S, c i) * b.ExteriorAlgebra.repr x S := by
  have h : (Finsupp.lapply S).comp (b.ExteriorAlgebra.repr.toLinearMap.comp (map f).toLinearMap) =
      (∏ i ∈ S, c i) • (Finsupp.lapply S).comp b.ExteriorAlgebra.repr.toLinearMap := by
    refine b.ExteriorAlgebra.ext fun T ↦ ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      LinearEquiv.coe_coe, LinearMap.smul_apply, Module.Basis.repr_self, Finsupp.lapply_apply,
      map_basis_of_apply_eq_smul b hf, map_smul, smul_eq_mul]
    by_cases hT : T = S
    · subst hT; simp
    · simp [Finsupp.single_eq_of_ne (Ne.symm hT)]
  exact LinearMap.congr_fun h x

end Scale

/-- **A substitution doubling the generators off `A` fixes only the subalgebra of `A`**: if
`f ψ_q = ψ_q` for the labels of `A` and `f ψ_q = 2 ψ_q` off `A`, and `map f x = x`, then every
monomial of `x` has its labels in `A`, so `x ∈ 𝒜(A)`. -/
theorem mem_supportAlg_of_map_eq {κ : Type*} [Finite κ] [LinearOrder κ] {A : Set κ}
    [DecidablePred (· ∈ A)] {f : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)}
    (hf : ∀ q, f (Pi.single q 1) = (if (ofLex q).1 ∈ A then 1 else 2 : ℂ) • Pi.single q 1)
    {x : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hx : map f x = x) : x ∈ supportAlg ℂ A := by
  classical
  have : Finite (κ ×ₗ Fin 2) := inferInstanceAs (Finite (κ × Fin 2))
  have hsub : Algebra.adjoin ℂ ((fun q ↦ ι ℂ (Pi.basisFun ℂ (κ ×ₗ Fin 2) q)) ''
      {q | (ofLex q).1 ∈ A}) ≤ supportAlg ℂ A := by
    refine Algebra.adjoin_mono ?_
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨_, single_mem_supportSpan hq 1, by simp only [Pi.basisFun_apply]⟩
  refine hsub ((mem_adjoin_iff_forall_repr (Pi.basisFun ℂ (κ ×ₗ Fin 2))).2 fun S hS q hq ↦ ?_)
  by_contra hqA
  have h := repr_map_of_apply_eq_smul (Pi.basisFun ℂ (κ ×ₗ Fin 2)) (f := f)
    (c := fun q ↦ if (ofLex q).1 ∈ A then 1 else 2) (fun q ↦ by rw [Pi.basisFun_apply, hf]) x S
  rw [hx] at h
  have h1 : ∏ i ∈ S, (if (ofLex i).1 ∈ A then 1 else 2 : ℂ) = 1 :=
    (mul_left_eq_self₀.1 h.symm).resolve_right hS
  rw [prod_ite, prod_const_one, one_mul, prod_const] at h1
  have hcard : (S.filter fun i ↦ (ofLex i).1 ∉ A).card ≠ 0 :=
    (card_pos.2 ⟨q, mem_filter.2 ⟨hq, hqA⟩⟩).ne'
  have h2 : ((2 ^ (S.filter fun i ↦ (ofLex i).1 ∉ A).card : ℕ) : ℂ) = 1 := by
    push_cast
    exact h1
  have := (Nat.one_lt_two_pow_iff.2 hcard).ne'
  exact this (Nat.cast_eq_one.1 h2)

section Support

open Matrix

/-- **The quadratic form lies in the subalgebra of the labels of its nonzero entries.** -/
theorem gaussianForm_mem_supportAlg {κ : Type*} [Fintype κ] [LinearOrder κ] {D : Matrix κ κ R}
    {A : Set κ} (hD : ∀ i j, D i j ≠ 0 → i ∈ A ∧ j ∈ A) : gaussianForm D ∈ supportAlg R A := by
  refine neg_mem (Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦ ?_)
  by_cases h : D i j = 0
  · rw [h, zero_smul]
    exact zero_mem _
  · exact Subalgebra.smul_mem _ (mul_mem
      (ι_mem_supportAlg (single_mem_supportSpan (by simpa using (hD i j h).1) 1))
      (ι_mem_supportAlg (single_mem_supportSpan (by simpa using (hD i j h).2) 1))) _

/-- **A shift of the right legs by left legs** (`ψ_x ↦ ψ_x + ∑_v C x v Ψ_v` on the right labels,
the rows of `fromBlocks 0 0 C 0`) carries the span of the right labels into that of the right
labels and the left labels `Aα` carrying the nonzero columns of `C`, `C'`. -/
theorem pairMap_shiftRows_fromBlocks_mem_supportSpan {α β : Type*} [Fintype α] [Fintype β]
    [LinearOrder (α ⊕ β)] (U : Finset (α ⊕ β))
    (C C' : Matrix β α R) {Aα : Set α} (hC : ∀ x v, (C x v ≠ 0 ∨ C' x v ≠ 0) → v ∈ Aα)
    {v : (α ⊕ β) ×ₗ Fin 2 → R} (hv : v ∈ supportSpan R (Set.range Sum.inr)) :
    pairMap (shiftRows U (fromBlocks 0 0 C 0)) (shiftRows U (fromBlocks 0 0 C' 0)) v ∈
      supportSpan R (Sum.inl '' Aα ∪ Set.range Sum.inr) := by
  refine pairMap_mem_supportSpan _ _ (fun j hj k hk ↦ ?_) hv
  obtain ⟨x, rfl⟩ := hj
  rcases k with u | y
  · refine Or.inl ⟨u, hC x u ?_, rfl⟩
    have hk' : Sum.inr x ∈ U ∧ C x u ≠ 0 ∨ Sum.inr x ∈ U ∧ C' x u ≠ 0 := by
      simpa [shiftRows] using hk
    exact hk'.imp And.right And.right
  · exact Or.inr ⟨y, rfl⟩

variable {N : Type*} [AddCommGroup N] [Module R N] {κ : Type*}

/-- **The old algebra of the labels `A` among the old and fluctuation generators**: its image
under `map inr` lies in the subalgebra generated by the fluctuation generators and the old
generators of `A`. -/
theorem map_inr_mem_adjoin {A : Set κ} {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)}
    (hx : x ∈ supportAlg R A) :
    map (LinearMap.inr R N (κ ×ₗ Fin 2 → R)) x ∈ Algebra.adjoin R
      (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
        (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
          (supportSpan R A : Set (κ ×ₗ Fin 2 → R))) := by
  have h : (supportAlg R A).map (map (LinearMap.inr R N (κ ×ₗ Fin 2 → R))) ≤ Algebra.adjoin R
      (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
        (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
          (supportSpan R A : Set (κ ×ₗ Fin 2 → R))) := by
    rw [supportAlg, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [map_apply_ι]
    exact Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩)
  exact h (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)

/-- **The fluctuation shift of an old element of the labels `A`** lies in the subalgebra generated
by the fluctuation generators and the old generators of `A`, for every shift `f`. -/
theorem fluctuationShift_map_inr_mem_adjoin {A : Set κ} (f : (κ ×ₗ Fin 2 → R) →ₗ[R] N)
    {x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)} (hx : x ∈ supportAlg R A) :
    fluctuationShift f (map (LinearMap.inr R N (κ ×ₗ Fin 2 → R)) x) ∈ Algebra.adjoin R
      (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
        (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
          (supportSpan R A : Set (κ ×ₗ Fin 2 → R))) := by
  rw [fluctuationShift_map_inr]
  have h : (supportAlg R A).map (map (LinearMap.inr R N (κ ×ₗ Fin 2 → R) +
      LinearMap.inl R N (κ ×ₗ Fin 2 → R) ∘ₗ f)) ≤ Algebra.adjoin R
      (Set.range (fun u ↦ ι R (LinearMap.inl R N (κ ×ₗ Fin 2 → R) u)) ∪
        (fun v ↦ ι R (LinearMap.inr R N (κ ×ₗ Fin 2 → R) v)) ''
          (supportSpan R A : Set (κ ×ₗ Fin 2 → R))) := by
    rw [supportAlg, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rw [map_apply_ι, LinearMap.add_apply, map_add]
    exact add_mem (Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩))
      (Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩))
  exact h (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)

/-- **The extension by zero along `g` lands in the subalgebra of the labels `range g`.** -/
theorem map_extendByZero_lexMap_mem_supportAlg {κ' : Type*} (g : κ → κ')
    (x : ExteriorAlgebra R (κ ×ₗ Fin 2 → R)) :
    map (Function.ExtendByZero.linearMap R R (lexMap g)) x ∈ supportAlg R (Set.range g) := by
  have hx : x ∈ Algebra.adjoin R (Set.range (ι R)) := by
    rw [CliffordAlgebra.adjoin_range_ι]
    trivial
  have h : (Algebra.adjoin R (Set.range (ι R : (κ ×ₗ Fin 2 → R) →ₗ[R] _))).map
      (map (Function.ExtendByZero.linearMap R R (lexMap g))) ≤ supportAlg R (Set.range g) := by
    rw [AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [map_apply_ι]
    refine ι_mem_supportAlg (mem_supportSpan.2 fun q hq ↦ ?_)
    have hq' : ¬∃ p, lexMap g p = q := fun ⟨p, hp⟩ ↦ hq (hp ▸ ⟨(ofLex p).1, rfl⟩)
    rw [Function.ExtendByZero.linearMap_apply, Function.extend_apply' _ _ _ hq', Pi.zero_apply]
  exact h (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩)

/-- **An element of the subalgebra of the labels `range g` is the extension by zero of its
restriction** along an injection `g`: `ext₀ (x|_g) = x`. -/
theorem map_extendByZero_map_funLeft_of_mem_supportAlg {κ' : Type*} {g : κ → κ'}
    (hg : Function.Injective g)
    {x : ExteriorAlgebra R (κ' ×ₗ Fin 2 → R)} (hx : x ∈ supportAlg R (Set.range g)) :
    map (Function.ExtendByZero.linearMap R R (lexMap g))
      (map (LinearMap.funLeft R R (lexMap g)) x) = x := by
  rw [← AlgHom.comp_apply, map_comp_map]
  refine map_eq_self_of_mem_supportAlg _ (fun v hv ↦ funext fun q ↦ ?_) hx
  rw [LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply]
  by_cases hq : ∃ p, lexMap g p = q
  · obtain ⟨p, rfl⟩ := hq
    rw [(lexMap_injective hg).extend_apply, LinearMap.funLeft_apply]
  · rw [Function.extend_apply' _ _ _ hq, Pi.zero_apply,
      mem_supportSpan.1 hv q fun ⟨a, ha⟩ ↦ hq ⟨toLex (a, (ofLex q).2), ?_⟩]
    simp [lexMap, ha]

end Support

section ChargeScaling

/-- **The charge scaling factors are one exactly on the balanced monomials**:
`∏_{i ∈ S} c_i = 1` for `c_i = 2` on the unbarred and `c_i = 1/2` on the barred labels iff `S`
has as many barred as unbarred labels. -/
theorem prod_chargeScale_eq_one_iff {I : Type*} (β : I → Fin 2) (S : Finset I) :
    ∏ i ∈ S, (if β i = 0 then 2 else 2⁻¹ : ℂ) = 1 ↔
      (S.filter fun i ↦ β i = 0).card = (S.filter fun i ↦ β i = 1).card := by
  have hS : S.filter (fun i ↦ ¬β i = 0) = S.filter fun i ↦ β i = 1 :=
    Finset.filter_congr fun i _ ↦ by generalize β i = c; fin_cases c <;> simp
  rw [Finset.prod_ite, hS, Finset.prod_const, Finset.prod_const, inv_pow,
    mul_inv_eq_one₀ (pow_ne_zero _ two_ne_zero)]
  refine ⟨fun h ↦ Nat.pow_right_injective le_rfl (by exact_mod_cast h), fun h ↦ by rw [h]⟩

/-- **The charge scaling** `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` of the pairs: a linear automorphism of
determinant one fixing every quadratic form `ψ̄ D ψ`. -/
theorem exists_chargeScaling (κ : Type*) [Fintype κ] [LinearOrder κ] :
    ∃ D : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ),
      (∀ q, (D : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (Pi.single q 1) =
        (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) • Pi.single q 1) ∧
      LinearMap.det (D : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1 ∧
      ∀ A : Matrix κ κ ℂ, map (D : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm A) = gaussianForm A := by
  classical
  let u : κ ×ₗ Fin 2 → ℂˣ := fun q ↦ if (ofLex q).2 = 0 then Units.mk0 2 two_ne_zero
    else (Units.mk0 2 two_ne_zero)⁻¹
  have hu : ∀ q, (u q : ℂ) = if (ofLex q).2 = 0 then 2 else 2⁻¹ := fun q ↦ by
    by_cases h : (ofLex q).2 = 0 <;> simp [u, h]
  let D : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ) :=
    LinearEquiv.piCongrRight fun q ↦ LinearEquiv.smulOfUnit (u q)
  have hD : ∀ q, (D : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (Pi.single q 1) =
      (if (ofLex q).2 = 0 then 2 else 2⁻¹ : ℂ) • Pi.single q 1 := fun q ↦ by
    ext q'
    by_cases h : q' = q
    · subst h
      simp [D, ← hu, LinearEquiv.smulOfUnit, Units.smul_def]
    · simp [D, h, LinearEquiv.smulOfUnit]
  have hdiag : (D : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) =
      Matrix.toLin' (Matrix.diagonal fun q ↦ (u q : ℂ)) :=
    LinearMap.ext fun v ↦ funext fun q ↦ by
      simp [D, Matrix.mulVec_diagonal, LinearEquiv.smulOfUnit, Units.smul_def]
  refine ⟨D, hD, ?_, fun A ↦ ?_⟩
  · rw [hdiag, LinearMap.det_toLin', Matrix.det_diagonal,
      ← Fintype.prod_equiv toLex (fun p ↦ (u (toLex p) : ℂ)) _ fun _ ↦ rfl,
      Fintype.prod_prod_type]
    refine Finset.prod_eq_one fun a _ ↦ ?_
    rw [Fin.prod_univ_two, hu, hu]
    simp
  · simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, map_apply_ι, hD, ofLex_toLex,
      smul_mul_smul_comm]
    simp

end ChargeScaling

end ExteriorAlgebra

namespace ExteriorAlgebra.WeightedEven

variable {I M X : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  {b : Module.Basis I ℂ M} {w : I → ℝ} [Fact (∀ i, 0 < w i)] [TopologicalSpace X]

/-- **The lift of a family with values in a submodule has values in it**: the lift is the family
itself when it exists, and `0` otherwise. -/
theorem val_liftContinuous_mem {f : X → ExteriorAlgebra ℂ M}
    {S : Submodule ℂ (ExteriorAlgebra ℂ M)} (hf : ∀ x, f x ∈ S) (x : X) :
    val b w (liftContinuous b w f x) ∈ S := by
  by_cases h : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x
  · rw [val_liftContinuous_of_exists h]
    exact hf x
  · simp only [liftContinuous, h, ↓reduceDIte, ContinuousMap.zero_apply]
    exact S.zero_mem

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

section LegSupport

open MeasureTheory WeightedEven

variable {κ N J L T : Type*} [Fintype κ] [LinearOrder κ] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ J))]
  {Ω : L → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)] [Fintype L]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **No unit legs in the connected-logarithm activity** (the activity-leg form of
`map_fluctuationActivity_eq`): if every value of every local term lies in the subalgebra
generated by all fluctuation generators and the old generators with labels in `A`, then
`E^#(X; ζ)` lies in the subalgebra `𝒜(A)` of the old labels `A`. The substitution doubling the
old generators off `A` fixes the local terms, hence `E^#` (`map_fluctuationActivity_eq`), and it
fixes only `𝒜(A)` (`ExteriorAlgebra.mem_supportAlg_of_map_eq`). -/
theorem fluctuationActivity_mem_supportAlg {G D : Type*} [Fintype G] [LinearOrder G] {A : Set G}
    (w : G ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < w j)]
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ (G ×ₗ Fin 2)))]
    (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ (G ×ₗ Fin 2))).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hV : ∀ ζ t Φ, val _ _ (V ζ t Φ) ∈ Algebra.adjoin ℂ
      (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ A : Set (G ×ₗ Fin 2 → ℂ))))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) (ζ : D) :
    fluctuationActivity (Pi.basisFun ℂ (G ×ₗ Fin 2)) w wW ν μ sup V Λ X ζ ∈ supportAlg ℂ A := by
  classical
  have hsm : ∀ (a : ℂˣ) (x : ℂ), LinearEquiv.smulOfUnit a x = (a : ℂ) * x := fun _ _ ↦ rfl
  obtain ⟨D₂, hD, hDA⟩ : ∃ D₂ : (G ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (G ×ₗ Fin 2 → ℂ),
      (∀ q, (D₂ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (Pi.single q 1) =
        (if (ofLex q).1 ∈ A then 1 else 2 : ℂ) • Pi.single q 1) ∧
      ∀ v ∈ supportSpan ℂ A, (D₂ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) v = v := by
    refine ⟨LinearEquiv.piCongrRight fun q ↦ LinearEquiv.smulOfUnit
      (if (ofLex q).1 ∈ A then 1 else Units.mk0 (2 : ℂ) two_ne_zero), fun q ↦ ?_, fun v hv ↦ ?_⟩
    · ext q'
      by_cases h : q' = q
      · subst h
        by_cases hq : (ofLex q').1 ∈ A <;> simp [hq, hsm]
      · simp [h, hsm]
    · funext q
      by_cases hq : (ofLex q).1 ∈ A
      · simp [hq, hsm]
      · simp [hq, hsm, mem_supportSpan.1 hv q hq]
  refine mem_supportAlg_of_map_eq hD ?_
  refine map_fluctuationActivity_eq _ w wW ν μ (LinearEquiv.refl ℂ _) (by simp)
    (by simp) D₂ (Homeomorph.refl _) (MeasurePreserving.id _) sup V Λ X fun t _ Φ ↦ ?_
  change map ((LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
    (D₂ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _)) (val _ _ (V ζ t Φ)) = val _ _ (V ζ t Φ)
  have hgen : (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ (κ ×ₗ Fin 2 → ℂ) (G ×ₗ Fin 2 → ℂ) u)) ∪
      (fun v ↦ ι ℂ (LinearMap.inr ℂ (κ ×ₗ Fin 2 → ℂ) (G ×ₗ Fin 2 → ℂ) v)) ''
        (supportSpan ℂ A : Set (G ×ₗ Fin 2 → ℂ))) ⊆
      AlgHom.equalizer (map ((LinearMap.id : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
        (D₂ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))) (AlgHom.id ℂ _) := by
    rintro _ (⟨u, rfl⟩ | ⟨v, hv, rfl⟩)
    · rw [SetLike.mem_coe, AlgHom.mem_equalizer, map_apply_ι, AlgHom.id_apply,
        LinearMap.prodMap_apply, LinearMap.inl_apply, LinearMap.id_apply, map_zero]
      rfl
    · rw [SetLike.mem_coe, AlgHom.mem_equalizer, map_apply_ι, AlgHom.id_apply,
        LinearMap.prodMap_apply, LinearMap.inr_apply]
      exact congrArg (ι ℂ) (Prod.ext rfl (hDA v hv))
  have h := AlgHom.adjoin_le_equalizer _ _ hgen (hV ζ t Φ)
  rwa [AlgHom.mem_equalizer, AlgHom.id_apply] at h

/-- **Reduction of the charge balance of `E^#`** (the balance requirement of [RN1, §2.2],
RNM1.tex:470–528, for NLM1's `E_k^#`) to that of its local terms: if every coefficient of every
local term vanishes on the monomials with unequal numbers of unbarred and barred generators
(fluctuation and old generators together), then every coefficient of `E^#(X; ζ)` vanishes on the
monomials of the old generators with unequal numbers of unbarred and barred legs. The charge
scaling `ψ ↦ 2ψ`, `ψ̄ ↦ ψ̄/2` of all generators fixes the Gaussian form, has determinant one and
fixes exactly the balanced monomials (`map_fluctuationActivity_eq`,
`ExteriorAlgebra.prod_chargeScale_eq_one_iff`). The instance at `V = F` is owed. -/
theorem repr_fluctuationActivity_eq_zero_of_card_ne {G D : Type*} [Fintype G] [LinearOrder G]
    (w : G ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < w j)]
    [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ (G ×ₗ Fin 2)))]
    (sup : T → Finset (Fin 3 → ZMod n))
    (V : D → T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
      (Pi.basisFun ℂ (G ×ₗ Fin 2))).reindex toLex) (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))))
    (hV : ∀ ζ t Φ (S : Finset ((κ ×ₗ Fin 2) ⊕ₗ (G ×ₗ Fin 2))),
      (S.filter fun q ↦ Sum.elim (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2) (ofLex q) = 0).card ≠
        (S.filter fun q ↦ Sum.elim (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2)
          (ofLex q) = 1).card →
      (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ (G ×ₗ Fin 2))).reindex
        toLex).ExteriorAlgebra.repr (val _ _ (V ζ t Φ)) S = 0)
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) (ζ : D)
    (S : Finset (G ×ₗ Fin 2))
    (hS : (S.filter fun g ↦ (ofLex g).2 = 0).card ≠ (S.filter fun g ↦ (ofLex g).2 = 1).card) :
    (Pi.basisFun ℂ (G ×ₗ Fin 2)).ExteriorAlgebra.repr
      (fluctuationActivity (Pi.basisFun ℂ (G ×ₗ Fin 2)) w wW ν μ sup V Λ X ζ) S = 0 := by
  classical
  obtain ⟨D₁, hD₁, hdet, hG⟩ := exists_chargeScaling κ
  obtain ⟨D₂, hD₂, -, -⟩ := exists_chargeScaling G
  have key := map_fluctuationActivity_eq _ w wW ν μ D₁ (hG _) hdet D₂ (Homeomorph.refl _)
    (MeasurePreserving.id _) sup V Λ X (ζ := ζ) (ζ' := ζ) fun t _ Φ ↦ by
      change map _ (val _ _ (V ζ t Φ)) = val _ _ (V ζ t Φ)
      let B := ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ (G ×ₗ Fin 2))).reindex toLex
      have hB : ∀ q, ((D₁ : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (D₂ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _))
          (B q) = (if Sum.elim (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2) (ofLex q) = 0
            then 2 else 2⁻¹ : ℂ) • B q := fun q ↦ by
        obtain ⟨a | g, rfl⟩ := toLex.surjective q
        · simp [B, Module.Basis.prod_apply, hD₁]
          split_ifs with hc <;> simp [hc]
        · simp [B, Module.Basis.prod_apply, hD₂]
          split_ifs with hc <;> simp [hc]
      refine B.ExteriorAlgebra.repr.injective (Finsupp.ext fun S' ↦ ?_)
      rw [repr_map_of_apply_eq_smul B hB]
      by_cases hb : (S'.filter fun q ↦ Sum.elim (fun a ↦ (ofLex a).2) (fun g ↦ (ofLex g).2)
          (ofLex q) = 0).card = (S'.filter fun q ↦ Sum.elim (fun a ↦ (ofLex a).2)
            (fun g ↦ (ofLex g).2) (ofLex q) = 1).card
      · rw [(prod_chargeScale_eq_one_iff _ S').2 hb, one_mul]
      · rw [hV ζ t Φ S' hb, mul_zero]
  have h := repr_map_of_apply_eq_smul (Pi.basisFun ℂ (G ×ₗ Fin 2))
    (f := (D₂ : (G ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _)) (fun q ↦ by rw [Pi.basisFun_apply]; exact hD₂ q)
    (fluctuationActivity (Pi.basisFun ℂ (G ×ₗ Fin 2)) w wW ν μ sup V Λ X ζ) S
  rw [key] at h
  have hne := mt (prod_chargeScale_eq_one_iff (fun g : G ×ₗ Fin 2 ↦ (ofLex g).2) S).1 hS
  by_contra h0
  exact hne ((mul_eq_right₀ h0).1 h.symm)

end LegSupport

namespace Extraction

section Transport

/-- **Reblocking at a composed scale**: reblocking at `r ∘ scale` is reblocking at `scale` the
family read through `r`, `𝓛_{r ∘ s} F = 𝓛_s (F ∘ r)` (the seam scale of `…_le_analytic`). -/
theorem reblockFamily_comp_scale {C C' D D' D'' G J : Type*} [DecidableEq C']
    (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
    (scale : D' → D'') (r : D'' → D) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    reblockFamily 𝒳 cls f (fun ζ ↦ r (scale ζ)) E =
      reblockFamily 𝒳 cls f scale (fun X ζ ↦ E X (r ζ)) :=
  rfl

/-- **A substitution of the generators keeps a family analytic**: if every coefficient of
`E(X; ·)` is holomorphic on `U`, so is every coefficient of `f E(X; ·)`. -/
theorem IsAnalyticOn.map {G G' C D : Type*} [Finite G] [LinearOrder G] [Finite G']
    [LinearOrder G'] [NormedAddCommGroup D] [NormedSpace ℂ D] {U : Set D}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsAnalyticOn U E)
    (f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)) : IsAnalyticOn U fun X ζ ↦ map f (E X ζ) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite G'
  exact fun X ↦ map_mem_coeffDifferentiableOn (f := fun _ ↦ f)
    (fun _ _ ↦ differentiableOn_const _) (hE X)

/-- **The activity norm along an extension by zero**: along an injection `g` of the generators
with `w' (g i) ≤ w i`, the image family has activity norm at most that of `E`. -/
theorem activityNorm_map_extendByZero_le {G G' C D : Type*} [Fintype G] [LinearOrder G]
    [Fintype G'] [LinearOrder G'] {g : G → G'} (hg : Function.Injective g) {w : G → ℝ}
    {w' : G' → ℝ} (hw' : 0 ≤ w') (hww : ∀ i, w' (g i) ≤ w i) (κ : ℝ) (d : Finset C → ℝ)
    (dom : Set D) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) :
    activityNorm w' κ d dom (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ g) (E X ζ)) ≤
      activityNorm w κ d dom E :=
  iSup_mono fun _ ↦ iSup₂_mono fun _ _ ↦ ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (weightedCoeffNorm_map_extendByZero_le hg hw' hww _)
      (Real.exp_pos _).le)

end Transport

section Single

variable {G G' C V s : Type*} [Finite G] [LinearOrder G] [Finite G'] [LinearOrder G']
  [DecidableEq C] [Fintype V]

/-- **The mass counterterm along an injection of the generators**: if `f` sends each generator
`e_i` to `e_{g i}` along an injection `g` and the generators `ψ', ψ̄'` are the images of `ψ, ψ̄`,
the mass counterterm of the image family `f E₀` is that of `E₀`
(`massCoeff_eq_of_single` at every polymer). -/
theorem massCounterterm_map_eq_of_single {g : G → G'} (hg : Function.Injective g)
    {f : (G → ℂ) →ₗ[ℂ] (G' → ℂ)} (hf : ∀ i, f (Pi.single i 1) = Pi.single (g i) 1)
    {cube : V → C} {ψ ψb : V × s → G} {ψ' ψb' : V × s → G'} (hψ : ∀ a, ψ' a = g (ψ a))
    (hψb : ∀ a, ψb' a = g (ψb a)) (hdisj : ∀ a b, ψb a ≠ ψ b) (𝒮 : Finset (Finset C)) (ν : ℝ)
    (σ : Finset C → V → ℂ) (E₀ : Finset C → ExteriorAlgebra ℂ (G → ℂ)) (q : C) :
    massCounterterm cube ψ' ψb' 𝒮 ν σ (fun X ↦ map f (E₀ X)) q =
      massCounterterm cube ψ ψb 𝒮 ν σ E₀ q := by
  rw [massCounterterm, massCounterterm]
  congr 1
  refine sum_congr rfl fun X _ ↦ massCoeff_eq_of_single (c := fun _ ↦ 1) hg
    (fun i ↦ by rw [hf, one_smul]) (Set.bijOn_id _) (fun x β ↦ hψ _) (fun x β ↦ hψb _) hdisj ν
    (fun x _ x' _ β β' ↦ by rw [mul_one, mul_one]; rfl) rfl

end Single

section NoUnitLegsGeneric

variable {κ C V s : Type*} [LinearOrder κ] [DecidableEq C] [Fintype V]
  [Fintype s] (cube : V → C) {ψ ψb : V × s → κ ×ₗ Fin 2} {A : Set κ}

/-- **The diagonal bilinear lies in the subalgebra of its labels.** -/
theorem diagBilin_mem_supportAlg (hψ : ∀ a, (ofLex (ψ a)).1 ∈ A) (hψb : ∀ a, (ofLex (ψb a)).1 ∈ A)
    (ν : ℝ) (M : Matrix s s ℂ) (X : Finset C) : diagBilin cube ψ ψb ν M X ∈ supportAlg ℂ A :=
  Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.sum_mem _ fun _ _ ↦ Subalgebra.sum_mem _ fun _ _ ↦
    Subalgebra.smul_mem _ (mul_mem (ι_mem_supportAlg (single_mem_supportSpan (hψb _) 1))
      (ι_mem_supportAlg (single_mem_supportSpan (hψ _) 1))) _

/-- **The normalized remainder keeps the subalgebra of the labels** of the extracted bilinear. -/
theorem remainder_mem_supportAlg [Finite (κ ×ₗ Fin 2)] (hψ : ∀ a, (ofLex (ψ a)).1 ∈ A)
    (hψb : ∀ a, (ofLex (ψb a)).1 ∈ A) (𝒮 : Finset (Finset C)) (ν : ℝ) (σ : Finset C → V → ℂ)
    (E₀ : Finset C → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)) (X : Finset C)
    {F : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hF : F ∈ supportAlg ℂ A) :
    remainder cube ψ ψb 𝒮 ν σ E₀ X F ∈ supportAlg ℂ A := by
  unfold remainder
  split_ifs
  · exact sub_mem (sub_mem hF (Subalgebra.smul_mem _ (one_mem _) _))
      (diagBilin_mem_supportAlg cube hψ hψb ν _ X)
  · exact hF

end NoUnitLegsGeneric

/-- **The local substitution eliminates its unit labels**: the generators of the unit labels `U`
go to rows on the activity legs, so `sub` carries the span of the unit labels of `U` and the
activity legs into the span of the activity legs. -/
theorem localSubstitutionMap_mem_supportSpan {N sc : ℕ} {s B₁ : Type*} [NeZero N] [Fintype s]
    [Fintype B₁] [LinearOrder (FirstLeg N sc s B₁)] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (U : Finset (B₁ × s)) (T₁ T₂ T₁b T₂b : Matrix (B₁ × s) (ChamberSite N × s) ℂ)
    {v : FirstLeg N sc s B₁ ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ (Sum.inl '' (U : Set (B₁ × s)) ∪ Set.range Sum.inr)) :
    localSubstitutionMap p U T₁ T₂ T₁b T₂b v ∈ supportSpan ℂ (Set.range Sum.inr) := by
  refine pairMap_mem_supportSpan _ _ (fun j hj k hk ↦ ?_) hv
  rcases hj with ⟨b, hb, rfl⟩ | ⟨x, rfl⟩
  · rcases k with b' | y
    · exfalso
      have hb' : (Sum.inl b : FirstLeg N sc s B₁) ∈ U.map Function.Embedding.inl :=
        mem_map_of_mem Function.Embedding.inl hb
      simp [substRows, substitutionRows, hb'] at hk
    · exact ⟨y, rfl⟩
  · rcases k with b' | y
    · exfalso
      simp [substRows] at hk
    · exact ⟨y, rfl⟩

end Extraction

section Chamber

open Extraction LatticeGauge Polymer

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N))]

omit [NeZero M] [NeZero K]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N))] in
/-- **The chamber activities are even** ([RN1, §RG]: the activities of `K_k^{x,ℂ}` have
balanced charge, so every nonzero monomial has as many `ψ̄` as `ψ` legs): for
`𝓔 ∈ K_k^{x,ℂ}`, `𝓔(X; ζ)` (zero off the domain) lies in the even part. -/
theorem extendFamily_mem_even_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ}
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) :
    extendFamily _ 𝓔 X ζ ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) := by
  obtain ⟨-, -, -, -, h5⟩ := h𝓔
  have h01 : ∀ a : Fin 2, ¬a = 0 ↔ a = 1 := by decide
  refine mem_even_of_repr_eq_zero fun T hT ↦ ?_
  simp only [extendFamily, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hζ
  · refine h5 X ⟨ζ, hζ⟩ T fun h ↦ ?_
    have hc := Finset.card_filter_add_card_filter_not (s := T)
      (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (ofLex g).2 = 0)
    have hf : T.filter (fun g ↦ ¬(ofLex g).2 = 0) = T.filter (fun g ↦ (ofLex g).2 = 1) :=
      Finset.filter_congr fun g _ ↦ h01 _
    rw [hf, ← h] at hc
    exact Nat.not_even_iff_odd.2 hT ⟨_, hc.symm⟩
  · rw [map_zero, Finsupp.zero_apply]

/-- **The mass counterterm at the first-localization generators is scalar** for any lattice
covariant zero-connection family `Z` ([RN1, prop:rg-scalar-counterterms];
`exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant` carried along the activity legs
`Sum.inr`, `massCounterterm_map_eq_of_single`): `M(Z, q) = m 1` with one `m` for all cubes. -/
theorem exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant
    (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ} (hK : 2 * (L + 2) ≤ K)
    {Z : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hZ : IsChamberZeroCovariant n N M K Z) (ν : ℝ) :
    ∃ m : ℂ, ∀ q : Fin 3 → ZMod K,
      massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N) 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N) 1) (smallPolymers K L) ν
        (polymerLiftSign (n * M) K)
        (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N)))) (Z X)) q = m • 1 := by
  have hg : Function.Injective (lexMap (Sum.inr : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
      FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N))) :=
    lexMap_injective Sum.inr_injective
  refine (exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant hnM hMK hK hZ
    ν).imp fun m hm q ↦ ?_
  exact (massCounterterm_map_eq_of_single hg (fun i ↦ extendByZero_single hg i 1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun a b h ↦ by simpa using congrArg (fun j ↦ (ofLex j).2) h) _ ν _ Z q).trans (hm q)

/-- **The scalar mass extraction in the first localization** ([RN1, prop:rg-scalar-counterterms]
at the generators of [NL1, §5]: the premise `hm₀` of the scaled-correction chain
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks`): on
the torus `(ℤ/n N)³` with `K = N / M` cubes of odd side `n M`, `2 (L + 2) ≤ K`, the small
polymers `d_M(X) ≤ L` and the antiperiodic extraction signs, for `𝓔 ∈ K_k^{x,ℂ}` (`e > 0`) the
image of `𝓔` along the activity legs `Sum.inr` of the first localization (unit labels
`Fin 3 → ℤ/N`) has, at the ordinary generators, `M(𝓔, q) = m 1` with one `m` for all cubes
(`exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant` at `Z = 𝓔(·; 0)`,
`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem exists_massCounterterm_ordinaryGen_eq_smul_one_of_mem_chamberActivitySpace
    {e ε α κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (n * M)) (hMK : M * K = N) {L : ℕ}
    (hK : 2 * (L + 2) ≤ K)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) (ν : ℝ) :
    ∃ m : ℂ, ∀ q : Fin 3 → ZMod K,
      massCounterterm (fun x : ChamberSite (n * N) ↦ cubeIndex (n * M) K x.1)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N) 0)
        (ordinaryGen (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N) 1) (smallPolymers K L) ν
        (polymerLiftSign (n * M) K)
        (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N))))
          (extendFamily _ 𝓔 X 0)) q = m • 1 :=
  exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK hK
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) ν

omit [NeZero M] [NeZero K]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N))] in
/-- **The chamber activities have finite norm**: for `e ≥ 0` and `𝓔 ∈ K_k^{x,ℂ}`,
`‖𝓔‖_k < ∞` at the weights `h_k = (e^{-1/4}, e^{-1/4+ε})`. -/
theorem activityNorm_lt_top_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (he : 0 ≤ e)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) :
    activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ
      (size K) Set.univ 𝓔 < ⊤ := by
  have h := h𝓔.1.2.2.2.1
  have hw : ∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_nonneg he _)
      (Real.rpow_nonneg he _) _)
  simp only [hw] at h
  exact h

omit [NeZero M] [NeZero K]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N))] in
/-- **The chamber activities are analytic on the connection domain** (`0 ≤ α`: the domain is
open; the first clause of `K_k^{x,ℂ}` on the interior). -/
theorem isAnalyticOn_extendFamily_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (hα : 0 ≤ α)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) :
    Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) := by
  have h := h𝓔.1.1
  rwa [(isOpen_connectionDomain hα).interior_eq] at h

omit [NeZero M] [NeZero K]
  [LinearOrder (FirstLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N))] in
/-- **The chamber activities are analytic on the connection domain** (`0 ≤ α`: the domain is
open), and so is their image along any substitution `f` of the generators. -/
theorem isAnalyticOn_map_extendFamily_of_mem_chamberActivitySpace {e ε α κ R₀ : ℝ} (hα : 0 ≤ α)
    {G' : Type*} [Finite G'] [LinearOrder G']
    (f : (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (G' → ℂ))
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) :
    Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) fun X ζ ↦ map f (extendFamily _ 𝓔 X ζ) := by
  have h := h𝓔.1.1
  rw [(isOpen_connectionDomain hα).interior_eq] at h
  exact h.map f

end Chamber

section FirstLocalization

open Extraction LatticeGauge Polymer

/-- **The first-localization image has at most the chamber norm**: the image of a family `𝓔`
on `dom` (extended by zero off `dom`) along the activity legs `Sum.inr` of the first
localization has, at the weights `legWeight w₃ h₁ h₂` (`w₃ ≥ 0` on the unit labels), activity
norm on `dom` at most the norm of `𝓔` at the activity-leg weights `(h₁, h₂)`. -/
theorem activityNorm_legWeight_map_extendFamily_le {N sc : ℕ} [NeZero N] {s B₁ C D : Type*}
    [Fintype s] [Fintype B₁] [LinearOrder (ActivityLeg N sc s)] [LinearOrder (FirstLeg N sc s B₁)]
    {w₃ h₁ h₂ : ℝ} (hw₃ : 0 ≤ w₃) (h₁0 : 0 ≤ h₁) (h₂0 : 0 ≤ h₂) (κ : ℝ) (d : Finset C → ℝ)
    (dom : Set D) (𝓔 : Finset C → dom → ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) :
    activityNorm (legWeight w₃ h₁ h₂) κ d dom (fun X ζ ↦
        map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg N sc s →
          FirstLeg N sc s B₁))) (extendFamily dom 𝓔 X ζ)) ≤
      activityNorm (fun g ↦ activityLegWeight h₁ h₂ (ofLex g).1) κ d Set.univ 𝓔 := by
  refine (activityNorm_map_extendByZero_le (lexMap_injective Sum.inr_injective)
    (w := fun g ↦ activityLegWeight h₁ h₂ (ofLex g).1) (legWeight_nonneg hw₃ h₁0 h₂0)
    (fun _ ↦ le_rfl) κ d dom (extendFamily dom 𝓔)).trans
    (le_of_eq ?_)
  rw [← activityNorm_restrictFamily (dom := dom) (extendFamily dom 𝓔), restrictFamily_extendFamily]

/-- **The chamber `γ_μ` are Hermitian.** -/
theorem isHermitian_chamberGamma (μ : Fin 3) : (chamberGamma μ).IsHermitian :=
  (Matrix.isHermitian_pauli μ).fromBlocks (by simp) (Matrix.isHermitian_pauli μ).neg

/-- **The Clifford relation of the chamber `γ_μ`**: `γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν}`. -/
theorem chamberGamma_mul_add_chamberGamma_mul (μ ν : Fin 3) :
    chamberGamma μ * chamberGamma ν + chamberGamma ν * chamberGamma μ =
      if μ = ν then 2 else 0 := by
  by_cases h : μ = ν
  · subst h
    rw [chamberGamma_mul_self, ite_eq_left_iff.2 fun h ↦ absurd rfl h, one_add_one_eq_two]
  · rw [chamberGamma_mul_chamberGamma_of_ne h, ite_eq_right_iff.2 fun h' ↦ absurd h' h,
      neg_add_cancel]

/-- **The extraction signs have modulus one.** -/
theorem norm_polymerLiftSign (sc K : ℕ) {T : ℕ} (X : Finset (Fin 3 → ZMod K))
    (x : ChamberSite T) : ‖polymerLiftSign sc K X x‖ = 1 := by
  rcases mul_self_eq_one_iff.1 (polymerLiftSign_mul_self sc K X x) with h | h <;> simp [h]

/-- **The side conditions of the scaled-correction chain at `M = L^{i+1}`** on an admissible side
`K' ≥ 13` ([RN1, §RG]: `ℓ/(LM) ≥ 13`), for odd `L`: `L ℓ₁ ∣ sc`, `sc/(L ℓ₁)` odd,
`3 sc + L ℓ₁ ≤ L^k ℓ` at `ℓ₁ = L^k`, `sc = L^k M`, `ℓ = L M K'`, and `2 (L + 2) ≤ L K'`. -/
theorem chamberSide_conditions {L : ℕ} (hL : Odd L) (k i : ℕ) {K' : ℕ} (hK' : 13 ≤ K') :
    L * L ^ k ∣ L ^ k * L ^ (i + 1) ∧ Odd (L ^ k * L ^ (i + 1) / (L * L ^ k)) ∧
      3 * (L ^ k * L ^ (i + 1)) + L * L ^ k ≤ L ^ k * (L * (L ^ (i + 1) * K')) ∧
      2 * (L + 2) ≤ L * K' := by
  have hL0 : 0 < L := hL.pos
  have hL1 : 1 ≤ L := hL0
  have hb1 : 1 ≤ L ^ (i + 1) := Nat.one_le_pow _ _ hL0
  refine ⟨⟨L ^ i, by ring⟩, ?_, ?_, by nlinarith⟩
  · rw [show L ^ k * L ^ (i + 1) = L * L ^ k * L ^ i by ring,
      Nat.mul_div_cancel_left _ (Nat.mul_pos hL0 (Nat.pow_pos hL0))]
    exact hL.pow
  · have h2 : 3 * L ^ (i + 1) + L ≤ L * (L ^ (i + 1) * K') := by
      generalize L ^ (i + 1) = b at hb1 ⊢
      nlinarith [Nat.mul_le_mul_left (L * b) hK', Nat.mul_le_mul_left L hb1,
        Nat.mul_le_mul_left b hL1]
    calc 3 * (L ^ k * L ^ (i + 1)) + L * L ^ k = L ^ k * (3 * L ^ (i + 1) + L) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2

end FirstLocalization

open Extraction in
/-- **The local interaction terms keep the subalgebra of the labels** of the mass form. -/
theorem localInteraction_mem_supportAlg {κ C V s : Type*} [LinearOrder κ]
    [DecidableEq C] [Fintype V] [Fintype s] [DecidableEq s] (cube : V → C)
    {ψ ψb : V × s → κ ×ₗ Fin 2} {A : Set κ} (hψ : ∀ a, (ofLex (ψ a)).1 ∈ A)
    (hψb : ∀ a, (ofLex (ψb a)).1 ∈ A) (ν : ℝ) (m : ℂ)
    {F : Finset C → ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ)} (hF : ∀ X, F X ∈ supportAlg ℂ A)
    (X : Finset C) : localInteraction cube ψ ψb ν m F X ∈ supportAlg ℂ A := by
  unfold localInteraction
  split_ifs
  · exact sub_mem (hF X) (Subalgebra.smul_mem _ (diagBilin_mem_supportAlg cube hψ hψb ν 1 X) _)
  · exact sub_mem (hF X) (zero_mem _)


section NoUnitLegs

open Matrix LatticeGauge ExteriorAlgebra Localization WeightedEven Extraction AffineSignedPerm
  Polymer EuclideanSpace

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The unit legs of the first families lie over their polymer** ([NL1, §5.2] before the
substitution): for a cube assignment `cube` of the unit blocks (`cube ∘ β₁ = cubeIndex`) whose
`L`-blocks meet the cubes of `cube` (`hblk`), activities `𝓔`, `y` without unit legs, a polymer
`X ⊆ Y` and parameters whose fermion part vanishes off `Y`, the families `G₁, G₂, G₃` have unit
legs only at labels `v` with `cube v.1 ∈ Y`: `M_k(X)` has its rows and columns over `X`
(`cube_mem_of_weakenedDiracPrimitive_apply_ne_zero`) and the columns of `J^#`, `J̄^#` at
parameters vanishing off `Y` lie over `Y` (`evalMatrix_weakenedMeanField_eq_zero`,
`evalMatrix_barWeakenedMeanField_eq_zero`). -/
theorem weakenedFirstFamily_mem_supportAlg
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] (hn : sc * K = L ^ k * N')
    (hsc : 0 < sc) (cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K)
    (hcube : ∀ x, cube (β₁ x) = cubeIndex sc K x)
    (hblk : ∀ (v : (Fin 3 → ZMod N') × s) d, π (β₁ d) = π v.1 →
      ∃ d', cubeIndex sc K d' = cube v.1 ∧
      ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc) (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inr))
    (hy : ∀ X, y X ∈ supportAlg ℂ (Set.range Sum.inr)) {X Y : Finset (Fin 3 → ZMod K)}
    (hXY : X ⊆ Y) {σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ}
    (hσ : ∀ c ∉ Y, σ (Sum.inr c) = 0) (i : Fin 3) :
    weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i X σ ∈
      supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪ Set.range Sum.inr) := by
  have hD : ∀ B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      ∀ i j, (fromBlocks (weakenedDiracCell (sc := sc) γ w ρ p L β₁ m Γ τ π ψc q a b' ℓ₁ B
        X) 0 0 0 : Matrix (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))
          (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N')) ℂ) i j ≠ 0 →
        i ∈ Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪ Set.range Sum.inr ∧
          j ∈ Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪ Set.range Sum.inr := by
    intro B i j hij
    rcases i with y₁ | x₁ <;> rcases j with y₂ | x₂
    · rw [fromBlocks_apply₁₁] at hij
      obtain ⟨h₁, h₂⟩ := cube_mem_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁ β₁ _ sc Γ
        π _ a b' _ _ hn hsc cube hcube hij
      exact ⟨Or.inl ⟨y₁, hXY h₁, rfl⟩, Or.inl ⟨y₂, hXY h₂, rfl⟩⟩
    · rw [fromBlocks_apply₁₂, Matrix.zero_apply] at hij
      exact absurd rfl hij
    · rw [fromBlocks_apply₂₁, Matrix.zero_apply] at hij
      exact absurd rfl hij
    · rw [fromBlocks_apply₂₂, Matrix.zero_apply] at hij
      exact absurd rfl hij
  have hJ : ∀ B' B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ,
      ∀ v ∈ supportSpan ℂ (Set.range (Sum.inr : ActivityLeg (L ^ k * N') sc s →
        FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))),
      pairMap (shiftRows activityLegSet (weakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b'
        α ℓ₁ B' B fun c ↦ σ (.inr c)))
        (shiftRows activityLegSet (barWeakenedSharpShift γ w ρ p L β₁ m Γ τ π ψc q a b' α
          ℓ₁ V V' B' B fun c ↦ σ (.inr c))) v ∈
        supportSpan ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪
          Set.range Sum.inr) := by
    intro B' B v hv
    rw [weakenedSharpShift, barWeakenedSharpShift]
    refine pairMap_shiftRows_fromBlocks_mem_supportSpan _ _ _ (fun x u hxu ↦ ?_) hv
    by_contra hu
    have hu' : (fun v : (Fin 3 → ZMod N') × s ↦ cube v.1) u ∉ Y := hu
    refine hxu.elim (fun h ↦ h ?_) fun h ↦ h ?_
    · rw [Matrix.transpose_apply, Matrix.sub_apply,
        evalMatrix_weakenedMeanField_eq_zero γ w ρ p L ℓ₁ β₁ _ Γ π _ a b' _ _ hn hsc _ _ hblk Y
          _ hσ x u hu',
        evalMatrix_weakenedMeanField_eq_zero γ w ρ p L ℓ₁ β₁ _ Γ π _ a b' _ _ hn hsc _ _ hblk Y
          _ hσ x u hu', sub_zero]
    · rw [Matrix.transpose_apply, Matrix.sub_apply,
        evalMatrix_barWeakenedMeanField_eq_zero γ w ρ p L ℓ₁ β₁ _ Γ π _ a b' _ _ V V' hn hsc _ _
          hblk Y _ hσ x u hu',
        evalMatrix_barWeakenedMeanField_eq_zero γ w ρ p L ℓ₁ β₁ _ Γ π _ a b' _ _ V V' hn hsc _ _
          hblk Y _ hσ x u hu', sub_zero]
  fin_cases i
  · exact sub_mem (gaussianForm_mem_supportAlg (hD _)) (gaussianForm_mem_supportAlg (hD _))
  · exact sub_mem (map_mem_supportAlg _ (hJ _ _) (hE _ _))
      (supportAlg_mono Set.subset_union_right (hE _ _))
  · exact sub_mem (map_mem_supportAlg _ (hJ _ _) (hy _))
      (supportAlg_mono Set.subset_union_right (hy _))


omit [NeZero L] in
/-- **The vertex parameters of the first localization vanish off the reached polymer**: for an
interpolated set `P` with `X ∪ ⋃_{c ∈ P} cells(c) = Y` and parameters vanishing off `P₀ X ∪ P`
(`P₀ X` the parameters whose cells lie in `X`), the fermion parameters vanish off `Y`. -/
theorem fermionParam_eq_zero_of_weakeningCells [NeZero K'] {X Y : Finset (Fin 3 → ZMod K)}
    {P : Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K))}
    (hXP : X ∪ P.biUnion (weakeningCells L) = Y)
    {σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ}
    (hσ : ∀ c ∉ ({c | weakeningCells L c ⊆ X} : Finset _) ∪ P, σ c = 0) :
    ∀ c ∉ Y, σ (Sum.inr c) = 0 := by
  intro c hc
  refine hσ _ ?_
  intro h
  apply hc
  rw [← hXP]
  rcases mem_union.1 h with h | h
  · exact mem_union_left _ ((mem_filter.1 h).2 (mem_singleton_self c))
  · exact mem_union_right _ (mem_biUnion.2 ⟨_, h, mem_singleton_self c⟩)

/-- **The first activity has no unit legs** ([NL1, §5.2]: "the local reconstruction formula then
eliminates those generators", QED3.tex:11517–11519): under the hypotheses of
`weakenedFirstFamily_mem_supportAlg`, with the unit blocks those of `β₁ = torusCoarse`, the first
activity `E_{≤3}(Y) = ∑ᵢ sub_{Y,B} Loc Gᵢ (Y)` lies in the subalgebra of the activity legs: the
terms reaching `Y` have their unit legs over `Y`
(`fermionParam_eq_zero_of_weakeningCells`), and `sub_{Y,B}` replaces every unit label over `Y` by
activity legs (`Extraction.localSubstitutionMap_mem_supportSpan`). -/
theorem firstActivity_weakenedFirstFamily_mem_supportAlg
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (hn : sc * K = L ^ k * N') (hsc : 0 < sc) (cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K)
    (hcube : ∀ x, cube (β₁ x) = cubeIndex sc K x) (hβ : ∀ x, β₁ x = torusCoarse (L ^ k) N' x)
    (hblk : ∀ (v : (Fin 3 → ZMod N') × s) d, π (β₁ d) = π v.1 →
      ∃ d', cubeIndex sc K d' = cube v.1 ∧ ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (V V' : Matrix s s ℂ) (bT μT hT : ℝ)
    (Bs : CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inr))
    (hy : ∀ X, y X ∈ supportAlg ℂ (Set.range Sum.inr)) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Y : Finset (Fin 3 → ZMod K)) :
    firstActivity 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (weakeningCells L))
      (fun Y ↦ (ExteriorAlgebra.map (reconstructionSubstitutionMap p γ w ρ V V'
        {x | cubeIndex sc K x ∈ Y} bT μT hT q Bs)).toLinearMap)
      (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y) Y ∈
        supportAlg ℂ (Set.range Sum.inr) := by
  unfold firstActivity
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  have hloc := localize_mem 𝒳 (fun X ↦ ({c | weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (weakeningCells L))
    (weakenedFirstFamily γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' Zf A Cc E y i) Y
    (S := (supportAlg ℂ (Sum.inl '' {v : (Fin 3 → ZMod N') × s | cube v.1 ∈ Y} ∪
      Set.range Sum.inr)).toSubmodule.toAddSubgroup) fun X _ P _ hXP σ hσ ↦
      weakenedFirstFamily_mem_supportAlg γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hn hsc cube hcube
        hblk V V' Zf A Cc hE hy (hXP ▸ subset_union_left)
        (fermionParam_eq_zero_of_weakeningCells hXP hσ) i
  refine map_mem_supportAlg _ (fun v hv ↦ ?_) hloc
  refine localSubstitutionMap_mem_supportSpan _ _ _ _ _ _ (supportSpan_mono ?_ hv)
  rintro j (⟨u, hu, rfl⟩ | h)
  · refine Or.inl ⟨u, ?_, rfl⟩
    simp only [unitLabelsOver, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    intro c hc
    rw [← hcube c, hβ c, hc]
    exact hu
  · exact Or.inr h

/-- **The localized fluctuation activity has no unit legs** ([NL1, eq:rgnl-finite-activity];
"only after this substitution do we add the fermion fluctuation", QED3.tex:11519): under the
hypotheses of `firstActivity_weakenedFirstFamily_mem_supportAlg`, `F(Y; 𝒜, 𝒞)` lies in the
subalgebra generated by the fluctuation generators and the old generators of the activity legs.
The second localization only shifts the activity legs by fluctuation generators
(`ExteriorAlgebra.fluctuationShift_map_inr_mem_adjoin`), and the local terms `I(X)` carry the mass
form on the ordinary generators (`localInteraction_mem_supportAlg`). -/
theorem chamberFiniteActivity_mem_adjoin
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))] [NeZero K']
    (hn : sc * K = L ^ k * N') (hsc : 0 < sc) (cube : (Fin 3 → ZMod N') → Fin 3 → ZMod K)
    (hcube : ∀ x, cube (β₁ x) = cubeIndex sc K x) (hβ : ∀ x, β₁ x = torusCoarse (L ^ k) N' x)
    (hblk : ∀ (v : (Fin 3 → ZMod N') × s) d, π (β₁ d) = π v.1 →
      ∃ d', cubeIndex sc K d' = cube v.1 ∧ ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inr))
    (hy : ∀ X, y X ∈ supportAlg ℂ (Set.range Sum.inr)) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf
      ζ Y ∈ Algebra.adjoin ℂ (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ
          ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ))
          (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) u)) ∪
        (fun v ↦ ι ℂ (LinearMap.inr ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ))
          (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) v)) ''
          (supportSpan ℂ (Set.range (Sum.inr : ActivityLeg (L ^ k * N') sc s →
            FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))) :
              Set (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))) := by
  have hI : ∀ X, localInteraction (fun x : ChamberSite (L ^ k * N') ↦ cubeIndex sc K x.1)
      (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 0)
      (ordinaryGen (L ^ k * N') sc s (Fin 3 → ZMod N') 1) ν' m' (fun X ↦ E X ζ) X ∈
        supportAlg ℂ (Set.range Sum.inr) :=
    localInteraction_mem_supportAlg _ (A := Set.range (Sum.inr : ActivityLeg (L ^ k * N') sc s →
      FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))) (fun a ↦ ⟨Sum.inl a, rfl⟩)
      (fun a ↦ ⟨Sum.inl a, rfl⟩) ν' m' (fun X ↦ hE X ζ)
  unfold chamberFiniteActivity
  rw [← localize_secondFamily_map_inr_firstActivity]
  refine localize_mem _ _ _ _ Y (S := (Algebra.adjoin ℂ (Set.range (fun u ↦ ι ℂ (LinearMap.inl ℂ
      ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ))
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) u)) ∪
    (fun v ↦ ι ℂ (LinearMap.inr ℂ ((((Fin 3 → ZMod N') × s) ×ₗ Fin 2 → ℂ))
      (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ) v)) ''
      (supportSpan ℂ (Set.range (Sum.inr : ActivityLeg (L ^ k * N') sc s →
        FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))) :
          Set (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)))).toSubmodule
            |>.toAddSubgroup) fun X _ P _ _ t _ ↦ ?_
  simp only [secondFamily, AlgHom.toLinearMap_apply]
  exact add_mem (fluctuationShift_map_inr_mem_adjoin _
      (firstActivity_weakenedFirstFamily_mem_supportAlg γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ hn hsc
        cube hcube hβ hblk V V' bT μT hT _ Zf ζ.1 ζ.2 hE hy 𝒳 X))
    (sub_mem (fluctuationShift_map_inr_mem_adjoin _ (hI X)) (map_inr_mem_adjoin (hI X)))

end NoUnitLegs

section NoUnitLegsLog

open Matrix LatticeGauge LatticeGauge.Abelian ExteriorAlgebra Localization WeightedEven Extraction
  AffineSignedPerm Polymer EuclideanSpace

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **`E_k^#` has no unit legs** ([NL1, eq:rgnl-log-activity]; QED3.tex:11517–11519): under the
hypotheses of `chamberFiniteActivity_mem_adjoin`, the connected logarithm of the fluctuation
integral `E_k^#(X; 𝒜, 𝒞)` lies in the subalgebra of the activity legs, so it is the extension by
zero of its restriction to them. Its local terms, the lifts of `F(z, Y)`, have no unit legs
(`chamberFiniteActivity_mem_adjoin`, `WeightedEven.val_liftContinuous_mem`), and the field Gaussian
integral and the connected logarithm keep the subalgebra (`fluctuationActivity_mem_supportAlg`). -/
theorem chamberFluctuationLogarithm_mem_supportAlg
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)] (hn : sc * K = L ^ k * (L * (M * K')))
    (hsc : 0 < sc) (cube : (Fin 3 → ZMod (L * (M * K'))) → Fin 3 → ZMod K)
    (hcube : ∀ x, cube (β₁ x) = cubeIndex sc K x)
    (hβ : ∀ x, β₁ x = torusCoarse (L ^ k) (L * (M * K')) x)
    (hblk : ∀ (v : (Fin 3 → ZMod (L * (M * K'))) × s) d, π (β₁ d) = π v.1 →
      ∃ d', cubeIndex sc K d' = cube v.1 ∧ ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * sc)
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    {E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ)}
    {y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ)}
    (hE : ∀ X ζ, E X ζ ∈ supportAlg ℂ (Set.range Sum.inr))
    (hy : ∀ X, y X ∈ supportAlg ℂ (Set.range Sum.inr))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E
      y 𝒳 b p₀ wW wl 𝒴 Λ X ζ ∈ supportAlg ℂ (Set.range Sum.inr) := by
  unfold chamberFluctuationLogarithm
  refine fluctuationActivity_mem_supportAlg wW _ _ wl _ _ (fun ζ' t Φ ↦ ?_) Λ X ζ
  have h := chamberFiniteActivity_mem_adjoin (N' := L * (M * K')) (K' := K') γ w ρ p β₁ m Γ τ π ψc
    q a b' α ℓ₁ hn hsc cube hcube hβ hblk c' V V' bT μT hT ν' m' hE hy 𝒳
  exact (Subalgebra.mem_toSubmodule _).1 (val_liftContinuous_mem (S := Subalgebra.toSubmodule _)
    (fun z ↦ (Subalgebra.mem_toSubmodule _).2 (h _ ζ' t.1)) Φ)

end NoUnitLegsLog

section ScaledCorrectionChamber

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

/-- **`γ₅` is Hermitian.** -/
theorem isHermitian_chamberGammaFive : chamberGammaFive.IsHermitian := by
  rw [Matrix.IsHermitian, chamberGammaFive, Matrix.fromBlocks_conjTranspose]
  simp

/-- **`M^d` sites per cube** on a torus whose side is `M K` only propositionally
(`card_filter_cubeIndex_eq_le` at `n = M K`). -/
theorem card_filter_cubeIndex_eq_le_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {Mc K n : ℕ}
    [NeZero n] (h : n = Mc * K) (c : ι → ZMod K) :
    #(univ.filter fun y : ι → ZMod n ↦ cubeIndex Mc K y = c) ≤ Mc ^ Fintype.card ι := by
  subst h
  exact card_filter_cubeIndex_eq_le c

/-- **The cubes of the chain at the chamber torus** (witness of its `cube` premises): on
`(ℤ/L^k L M K')³`, `cube = cubeIndex M (L K')` on the unit blocks of side `L^k` is the cube of
side `L^k M`, and a cube has at most `M³` unit blocks. -/
theorem chamberCube_conditions (L k M K' : ℕ) [NeZero L] [NeZero M] [NeZero K'] :
    (∀ x : Fin 3 → ZMod (L ^ k * (L * (M * K'))),
      cubeIndex M (L * K') (torusBlockIndex (L ^ k) (L * (M * K')) x) =
        cubeIndex (L ^ k * M) (L * K') x) ∧
    ∀ c : Fin 3 → ZMod (L * K'),
      (#(univ.filter fun y : Fin 3 → ZMod (L * (M * K')) ↦ cubeIndex M (L * K') y = c) : ℝ) ≤
        (M : ℝ) ^ 3 := by
  refine ⟨fun x ↦ (cubeIndex_torusBlockIndex x).trans (by rw [Nat.mul_comm M (L ^ k)]),
    fun c ↦ ?_⟩
  have h := card_filter_cubeIndex_eq_le_of_eq (ι := Fin 3) (Mc := M) (K := L * K')
    (n := L * (M * K')) (by ring) c
  rw [Fintype.card_fin] at h
  exact_mod_cast h

/-- **The block assignment of the chain at the chamber torus** (witness of its `blk` premise):
the blocks of side `L^{k+1}` of `(ℤ/L^k L M K')³`, `M = L^{i+1}`, lie in the cubes of side
`L^k M` (`exists_blk_of_nested`). -/
theorem exists_blk_chamber (L k i K' : ℕ) [NeZero L] [NeZero K'] :
    ∃ blk : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2) → Fin 3 → ZMod (L * K'),
      ∀ v (d : Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))),
        torusBlockIndex L (L ^ (i + 1) * K') (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K')) d) =
          torusBlockIndex L (L ^ (i + 1) * K') v.1 →
        ∃ d', cubeIndex (L ^ k * L ^ (i + 1)) (L * K') d' = blk v ∧
          ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * (L ^ k * L ^ (i + 1)) := by
  refine exists_blk_of_nested _ _ fun d d' h ↦ ?_
  have e : ∀ d : Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))),
      cubeIndex (L ^ k * L ^ (i + 1)) (L * K') d = cubeIndex (L ^ i) (L * K')
        (torusBlockIndex L (L ^ (i + 1) * K')
          (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K')) d)) :=
    fun d ↦ by
      rw [cubeIndex_torusBlockIndex, cubeIndex_torusBlockIndex,
        show L ^ i * L * L ^ k = L ^ k * L ^ (i + 1) by ring]
  rw [e d, e d', h]

/-- **FBM1's phase map `τ_{k+1}` at the chamber torus** (witness of the gauge premises of the
chain): on `(ℤ/L^k L M K')³` with the reduction `torusCast`, the section `torusLift` and the
blocks of side `L^{k+1}`, `τ_{k+1}` sends a gradient `d f` to `f - f(ctr)` with the block centres
`ctr` (constant on the blocks), it is real on real connections, and `|τ_{k+1} A (v)| ≤ 3 L^{k+1} ε`
when `|A| ≤ ε` on the block of `v`. -/
theorem nestedPhaseMap_chamber_conditions {L : ℕ} [NeZero L] (hL : Odd L) (k M K' : ℕ) [NeZero M]
    [NeZero K'] :
    (1 : ℝ) ≤ 3 * (L * (L ^ k : ℕ)) ∧
    (∀ x x' : Fin 3 → ZMod (L ^ k * (L * (M * K'))),
      torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x) =
        torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x') →
      ZMod.torusCast (L ^ k * (L * (M * K')))
          (blockCenter (L ^ (k + 1)) (blockIndex (L ^ (k + 1)) (ZMod.torusLift x))) =
        ZMod.torusCast (L ^ k * (L * (M * K')))
          (blockCenter (L ^ (k + 1)) (blockIndex (L ^ (k + 1)) (ZMod.torusLift x')))) ∧
    (∀ (f : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ) v,
      nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift
          (fun l ↦ ((f ((linkEquiv.symm l).1 + ZMod.torusCast (L ^ k * (L * (M * K')))
            (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ZMod.torusCast (L ^ k * (L * (M * K'))) (blockCenter (L ^ (k + 1))
          (blockIndex (L ^ (k + 1)) (ZMod.torusLift v.1)))) : ℝ) : ℂ)) ∧
    (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) v,
      (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift
        (fun l ↦ (A l : ℂ)) v).im = 0) ∧
    ∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) y) =
        torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) v.1) →
        ‖A (linkEquiv (y, μ))‖ ≤ ε) →
      ‖nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift A v‖ ≤
        3 * (L * (L ^ k : ℕ)) * ε := by
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL.pos
  refine ⟨one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_mul_of_one_le_of_one_le hL1
    (Nat.one_le_cast.2 (Nat.one_le_pow _ _ hL.pos))), fun x x' h ↦ ?_,
    fun f v ↦ nestedPhaseMap_gradient _ L (k + 1) (ZMod.torusCast_torusLift _) f v,
    fun A v ↦ by rw [nestedPhaseMap_ofReal]; exact Complex.ofReal_im _, fun A v ε hA ↦ ?_⟩
  · rw [blockIndex_pow_succ_torusLift, blockIndex_pow_succ_torusLift]
    exact congrArg (fun z ↦ ZMod.torusCast (L ^ k * (L * (M * K')))
      (blockCenter (L ^ (k + 1)) (ZMod.torusLift z))) h
  · refine (norm_nestedPhaseMap_le_of_blockIndex _ hL (k + 1) ZMod.torusLift A v
      fun z μ hz ↦ hA _ μ ?_).trans_eq (by push_cast; ring)
    change torusCoarse L (M * K') (torusCoarse (L ^ k) (L * (M * K')) _) =
      torusCoarse L (M * K') (torusCoarse (L ^ k) (L * (M * K')) _)
    rw [torusCoarse_torusCoarse_torusCast, hz, ← torusCoarse_torusCoarse_torusCast,
      ZMod.torusCast_torusLift]

/-- **The source coarse frame at the chamber torus** (witness of the frame premises of
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber` at the
source data, QED3.tex:7618–7657): FBM1's `τ_{k+1}` is `τ_k + τ(z', z) ∘ β₁` for the unit blocks
`β₁ = torusBlockIndex (L^k)`, the coarse transports `τ(z', z)` are real on real connections and of
length `Λ_c = 3 L^k ⌊L/2⌋`, and `2 Λ_c ≤ 3 L^{k+1}` (`coarseTransportMap_frame_conditions`,
`two_mul_coarseTransportLength_le`). -/
theorem coarseTransportMap_chamber_frame_conditions {L : ℕ} [NeZero L] (hL : Odd L) (k M K' : ℕ)
    [NeZero M] [NeZero K'] :
    (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) v,
      nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift A v =
      nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift A v +
        coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')) A
          (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) ∧
    (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
      (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))
        (fun l ↦ (A l : ℂ)) j).im = 0) ∧
    (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
      (∀ c, ‖A c‖ ≤ ε') → ‖coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
        (L * (M * K')) A j‖ ≤ (((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) * ε') ∧
    2 * (((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) ≤ 3 * (L * (L ^ k : ℕ)) :=
  ⟨(coarseTransportMap_frame_conditions (n := 2) (N' := M * K') k hL).1,
    (coarseTransportMap_frame_conditions (n := 2) (N' := M * K') k hL).2.1,
    (coarseTransportMap_frame_conditions (n := 2) (N' := M * K') k hL).2.2,
    two_mul_coarseTransportLength_le L k⟩

/-- **[RN1, eq:rg-scaled-domain-inclusion] into `R̃_k^- × 𝔛_k`**: if `e^ε ≤ 1 - L^{-7/8+ε/2}`,
the connection scaling maps the level-`k+1` connection domain (charge `L^{1/2} e`, scale `L n`)
into the split gauge domain with global bounds `(1 - e^ε) θᵢ` and local bounds `θᵢ`
(`θᵢ = connectionThreshold e ε i`) times the difference domain `𝔛_k`: by
`connectionScale_mem` the scaled ratios are at most `L^{-7/8+ε/2}` (RN1 uses
`L^{-3/4} ≤ 1/2 ≤ 1 - e_k^ε`). -/
theorem connectionScale_mem_splitGaugeDomain {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L n N' M : ℕ} [NeZero L] [NeZero n] [NeZero N'] (hL : 1 < L) {e ε α R : ℝ} (he : 0 < e)
    (hε' : ε ≤ 1) (hα : 0 ≤ α) (hM : 0 < M) (hR₀ : 0 ≤ R) (hR : ((M / 2 : ℕ) + R) / L + 1 ≤ R)
    (hN : 2 * (((M / 2 : ℕ) + R) / L + 1) ≤ N') (hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2))
    {ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) × (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ)}
    (hζ : ζ ∈ connectionDomain (L * n) N' M R α
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε))) :
    (connectionScale L n N' ζ).1 ∈ splitGaugeDomain n (L * N') M R α
        ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
        ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      (connectionScale L n N' ζ).2 ∈ differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) := by
  rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three] at hζ
  obtain ⟨h1, h2⟩ := connectionScale_mem he hε' hα hM hR₀ hR hN hζ
  rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three]
  have hL1 : (1 : ℝ) < L := Nat.one_lt_cast.2 hL
  have hle (x y : ℝ) (hx : x ≤ -7 / 8 + ε / 2) : (L : ℝ) ^ x * e ^ y ≤ (1 - e ^ ε) * e ^ y :=
    mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le hL1.le hx).trans
      (le_sub_comm.1 hc))
      (Real.rpow_nonneg he.le _)
  have hle₁ (x y : ℝ) (hx : x ≤ 0) : (L : ℝ) ^ x * e ^ y ≤ e ^ y :=
    mul_le_of_le_one_left (Real.rpow_nonneg he.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hL1.le hx)
  exact ⟨splitGaugeDomain_mono (hle _ _ (by linarith)) (hle _ _ (by linarith))
    (hle _ _ (by linarith)) (hle₁ _ _ (by linarith)) (hle₁ _ _ (by linarith))
    (hle₁ _ _ (by linarith)) h1.1, h2.2⟩

/-- The radius and side conditions of `connectionScale_mem` at the chamber data: radius
`R = L M` at both levels, coarse side `M K'` with `K' ≥ 13` ([RN1, §RG]), `L ≥ 3`, `M ≥ 1`. -/
theorem chamberScale_conditions {L M K' : ℕ} (hL : 3 ≤ L) (hM : 1 ≤ M) (hK' : 13 ≤ K') :
    ((M / 2 : ℕ) + (L : ℝ) * M) / L + 1 ≤ (L : ℝ) * M ∧
      2 * (((M / 2 : ℕ) + (L : ℝ) * M) / L + 1) ≤ ((M * K' : ℕ) : ℝ) := by
  have hL0 : (0 : ℝ) < L := by positivity
  have hL3 : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hK : (13 : ℝ) ≤ K' := by exact_mod_cast hK'
  have hx : ((M / 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  have hd : (((M / 2 : ℕ) : ℝ) + L * M) / L ≤ 2 * M := by
    rw [div_le_iff₀ hL0]
    nlinarith [mul_nonneg (sub_nonneg.2 hL3) (by linarith : (0 : ℝ) ≤ M)]
  refine ⟨by nlinarith [mul_nonneg (sub_nonneg.2 hL3) (by linarith : (0 : ℝ) ≤ M)], ?_⟩
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hK) (by linarith : (0 : ℝ) ≤ M)]

/-- **FBM1's penalty data at level `k ≥ 1` in lattice units at mesh `ℓ⁻¹`** (QED3.tex:6893–6926:
`b = 1`, `b_k = blockPenaltyCoeff L k`, `b_L = L⁻¹`, `y = 0`) satisfy the penalty premises of the
scaled-correction chain with `κ = b_- / L`, `b_- = 1 - L⁻¹`: `b_k ∈ [b_-, 1]`, the disk bounds
`|c|² ≤ ℓ⁻¹ Re c`, `Re c_fine ≥ 0`, `Re c_coarse ≥ b_- / (L ℓ)`, and the same at `y = ∞`, where
every coefficient is `ℓ⁻¹ b_k`. -/
theorem blockPenaltyCoeffs_mesh_conditions {L : ℝ} (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    1 - L⁻¹ ≤ blockPenaltyCoeff L k ∧ blockPenaltyCoeff L k ≤ 1 ∧ 0 ≤ L⁻¹ ∧
      (∀ x, ‖blockPenaltyCoeffs (1 / ℓ) (blockPenaltyCoeff L k) L⁻¹ 0 x‖ ^ 2 ≤
        1 / ℓ * (blockPenaltyCoeffs (1 / ℓ) (blockPenaltyCoeff L k) L⁻¹ 0 x).re) ∧
      (∀ σ, 0 ≤ (blockPenaltyCoeffs (1 / ℓ) (blockPenaltyCoeff L k) L⁻¹ 0 (σ, false)).re) ∧
      (∀ σ, (1 - L⁻¹) / L / ℓ ≤
        (blockPenaltyCoeffs (1 / ℓ) (blockPenaltyCoeff L k) L⁻¹ 0 (σ, true)).re) ∧
      ‖((1 / ℓ * blockPenaltyCoeff L k : ℝ) : ℂ)‖ ^ 2 ≤ 1 / ℓ * (1 / ℓ * blockPenaltyCoeff L k) ∧
      0 ≤ 1 / ℓ * blockPenaltyCoeff L k ∧ (1 - L⁻¹) / L / ℓ ≤ 1 / ℓ * blockPenaltyCoeff L k := by
  have hb1 := sub_le_blockPenaltyCoeff hL hk
  have hb2 := blockPenaltyCoeff_le_one hL hk
  have hi : 0 < L⁻¹ := inv_pos.2 (by linarith)
  have hbm : 0 < 1 - L⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL)
  have hbk : 0 < blockPenaltyCoeff L k := hbm.trans_le hb1
  have ha : 0 < 1 / ℓ := one_div_pos.2 hℓ
  have hab : 1 / ℓ * blockPenaltyCoeff L k ≤ 1 / ℓ := mul_le_of_le_one_right ha.le hb2
  have hab0 : 0 ≤ 1 / ℓ * blockPenaltyCoeff L k := mul_nonneg ha.le hbk.le
  obtain ⟨hd, hf, hc⟩ := blockPenaltyCoeffs_bounds ha.le hbk hi 0
  have hκ := div_le_mul_div_add_blockPenaltyCoeff hL hk
  have hdiv : ∀ t, t / ℓ = 1 / ℓ * t := fun t ↦ by ring
  refine ⟨hb1, hb2, hi.le, fun x ↦ (hd x).trans (mul_le_mul_of_nonneg_right hab ?_), hf,
    fun σ ↦ ?_, ?_, hab0, ?_⟩
  · obtain ⟨σ, _ | _⟩ := x
    · exact hf σ
    · exact (mul_nonneg ha.le (div_nonneg (mul_nonneg hbk.le hi.le) (add_pos hbk hi).le)).trans
        (hc σ)
  · rw [hdiv]
    exact (mul_le_mul_of_nonneg_left hκ ha.le).trans (hc σ)
  · rw [Complex.norm_real, Real.norm_of_nonneg hab0, sq]
    exact mul_le_mul_of_nonneg_right hab hab0
  · rw [hdiv]
    exact mul_le_mul_of_nonneg_left ((div_le_self hbm.le (by linarith)).trans hb1) ha.le

/-- The generator weights of the first localization are positive when `w₃`, `h₁`, `h₂` are (the
`Fact` premises of `chamberFluctuationLogarithm` at the printed weights). -/
theorem legWeight_pos {N sc : ℕ} {s B₁ : Type*} {w₃ h₁ h₂ : ℝ} (h₃ : 0 < w₃) (h₁0 : 0 < h₁)
    (h₂0 : 0 < h₂) (g : FirstLeg N sc s B₁ ×ₗ Fin 2) : 0 < legWeight w₃ h₁ h₂ g := by
  obtain ⟨⟨u | ξ | ζ, b⟩, rfl⟩ := toLex.surjective g
  exacts [h₃, h₁0, h₂0]

/-- **The leg map of the scaled correction on the generators** ([NL1, prop:rgnl-scaled-correction],
proof, QED3.tex:12548–12554 at 31a47c5): `S_L` (`chamberLegScaling`, eq:rg-leg-scaling) after the
restriction to the activity legs maps each generator of the first localization to weight at most
its weight in `‖·‖_{(w₃, h_k/4)}`, measured at `h_{k+1}` (`e_{k+1} = L^{1/2} e`), once `L ≥ 4`:
unit legs go to `0`, ordinary legs gain `L^{-9/8} ≤ 1/4` and pair legs `L^{-1-α-1/8+ε/2} ≤ 1/4`
(eq:rg-degree-scaling, `weightedCoeffNorm_ι_chamberLegScaling`). -/
theorem weightedCoeffNorm_ι_chamberLegScaling_funLeft_le {T T' sc sc' K : ℕ} {s : Type*}
    [Fintype s] [NeZero K] [NeZero T] [NeZero T'] [LinearOrder (ActivityLeg T sc s)]
    [LinearOrder (ActivityLeg T' sc' s)] (hT : T = T') (hsc : sc ≤ sc') {L e α ε w₃ : ℝ}
    (hL : 4 ≤ L) (he : 0 < e) (hα : 0 ≤ α) (hε : ε ≤ 1 / 4) (hw₃ : 0 ≤ w₃)
    (g : FirstLeg T sc s (Fin 3 → ZMod K) ×ₗ Fin 2) :
    weightedCoeffNorm (Pi.basisFun ℂ _) (fun j : ActivityLeg T' sc' s ×ₗ Fin 2 ↦
        activityLegWeight ((L ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ)) ((L ^ (1 / 2 : ℝ) * e) ^
          (-1 / 4 + ε)) (ofLex j).1)
        (ι ℂ ((chamberLegScaling hT hsc L α ∘ₗ LinearMap.funLeft ℂ ℂ (lexMap Sum.inr))
          (Pi.basisFun ℂ _ g))) ≤
      legWeight w₃ (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) g := by
  classical
  have hq : ∀ x : ℝ, x ≤ -1 → L ^ x ≤ 1 / 4 := fun x hx ↦
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hx).trans (by
      rw [Real.rpow_neg_one, one_div]
      exact inv_anti₀ (by norm_num) hL)
  obtain ⟨⟨u | ξ, b⟩, rfl⟩ := toLex.surjective g
  · have h0 : LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg T sc s →
        FirstLeg T sc s (Fin 3 → ZMod K)))
        (Pi.basisFun ℂ _ (toLex (Sum.inl u, b))) = 0 := by
      funext q
      simp [LinearMap.funLeft_apply, lexMap]
    rw [LinearMap.comp_apply, h0, map_zero, map_zero, weightedCoeffNorm_zero]
    exact hw₃
  · have h1 : LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg T sc s →
        FirstLeg T sc s (Fin 3 → ZMod K)))
        (Pi.basisFun ℂ _ (toLex (Sum.inr ξ, b))) = Pi.basisFun ℂ _ (toLex (ξ, b)) := by
      funext q
      simp only [LinearMap.funLeft_apply, Pi.basisFun_apply, Pi.single_apply]
      exact if_congr ((lexMap_injective Sum.inr_injective).eq_iff' rfl) rfl rfl
    rw [LinearMap.comp_apply, h1,
      weightedCoeffNorm_ι_chamberLegScaling hT hsc (by linarith : (0 : ℝ) < L) he]
    simp only [legWeight, ofLex_toLex, Sum.elim_inr]
    rcases ξ with ξ | ζ
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, activityLegWeight, Sum.elim_inl]
      have h := Real.rpow_nonneg he.le (-1 / 4 : ℝ)
      nlinarith [hq (-9 / 8) (by norm_num)]
    · simp only [Sum.isRight_inr, ↓reduceIte, activityLegWeight, Sum.elim_inr]
      have h := Real.rpow_nonneg he.le (-1 / 4 + ε)
      nlinarith [hq (-1 - α - 1 / 8 + ε / 2) (by linarith)]

/-- **The charge-conjugation matrix of the barred rows** `𝖢 = iγ₂` (QED3.tex:8533 at 31a47c5;
`T̄_Y^{(i)}(A) = 𝖢⁻¹ T_Y^{(i)}(-A) 𝖢`, QED3.tex:9301): `𝖢⁻¹ = -𝖢` (QED3.tex:8536) and the rows of
`𝖢` and `𝖢⁻¹` have `ℓ¹`-norm at most one. -/
theorem chamberCharge_conditions :
    (Complex.I • chamberGamma 1) * -(Complex.I • chamberGamma 1) = 1 ∧
    (∀ σ, ∑ τ, ‖(Complex.I • chamberGamma 1) σ τ‖ ≤ 1) ∧
    (∀ σ, ∑ τ, ‖(-(Complex.I • chamberGamma 1)) σ τ‖ ≤ 1) := by
  have h : ∀ σ, ∑ τ, ‖(Complex.I • chamberGamma 1) σ τ‖ ≤ 1 := by
    intro σ
    rcases σ with σ | σ <;> fin_cases σ <;>
      simp [chamberGamma, pauli, Fintype.sum_sum_type, Fin.sum_univ_two]
  refine ⟨?_, h, fun σ ↦ by simpa only [Matrix.neg_apply, norm_neg] using h σ⟩
  rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, chamberGamma_mul_self, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul, neg_neg]

/-! ### The seam connection in the connection domain -/

/-- **Adding a real field that is a real gradient on every enlarged cube keeps a field in the
split gauge domain** (home: `ChamberDirac/BoundaryCharacter`, the analogue of
`IsLocallyGaugeBounded.add_of_forall_exists_gradient`). -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.add_of_forall_exists_gradient
    {ι : Type*} [Fintype ι] [LinearOrder ι] {n N M : ℕ} {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B S : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B) (hS : ∀ l, (S l).im = 0)
    (hloc : ∀ z₀ : ι → ZMod N, ∃ ω : (ι → ZMod (n * N)) → ℝ, ∀ y ∈ enlargedCube n N M z₀ R,
      ∀ μ, y + Pi.single μ 1 ∈ enlargedCube n N M z₀ R →
        S ⟨y, μ⟩ = (gradient (Pi.single · 1) ω ⟨y, μ⟩ : ℂ)) :
    IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ (B + S) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀ + S, B₁, by rw [hB]; abel, fun l ↦ by simp [hre l, hS l], hB₁, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  obtain ⟨ω, hω⟩ := hloc z₀
  refine ⟨ν + ω, hν.congr fun y hy μ hyμ ↦ ?_⟩
  simp only [Pi.add_apply, map_add, Complex.ofReal_add, hω y hy μ hyμ]
  ring

/-- **The seam connection stays in the split gauge domain** when the enlarged cubes do not wrap,
`2 (⌊M / 2⌋ + R + 1) ≤ N` (home: `ChamberDirac/BoundaryCharacter`, after
`IsLocallyGaugeBounded.add_seam`): `A_χ = seam α` is a real gradient on every enlarged cube
(`exists_gradient_eq_seam`, `exists_forall_mem_enlargedCube_ne`). -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.add_seam {ι : Type*} [Fintype ι]
    [LinearOrder ι] {n N M : ℕ} [NeZero n] [NeZero N] {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B)
    (hR : 2 * (((M / 2 : ℕ) : ℝ) + R + 1) ≤ N) (α : Set.powersetCard ι 1 → ℝ) :
    IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ (B + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ n * N) α (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) := by
  refine h.add_of_forall_exists_gradient (fun l ↦ Complex.ofReal_im _) fun z₀ ↦ ?_
  obtain ⟨ω, hω⟩ := exists_gradient_eq_seam (K := n * N) α fun σ ↦
    exists_forall_mem_enlargedCube_ne hR z₀ σ
  exact ⟨ω, fun y hy μ hyμ ↦ congrArg Complex.ofReal (hω y hy μ hyμ)⟩

/-- **The split gauge domain is invariant under the seam connection** (`R̃_k^-`, `R̃_k`, for
non-wrapping enlarged cubes): `B ∈ R̃ ⇒ B + A_χ ∈ R̃`. -/
theorem Extraction.add_seam_mem_splitGaugeDomain {ι : Type*} [Fintype ι] [LinearOrder ι]
    {n N M : ℕ} [NeZero n] [NeZero N] {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : B ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃)
    (hR : 2 * (((M / 2 : ℕ) : ℝ) + R + 1) ≤ N) (α : Set.powersetCard ι 1 → ℝ) :
    (B + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ n * N) α
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) ∈
        splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ := by
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, k₁, b₂, k₂, b₃, k₃, hB⟩ := h
  exact ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, k₁, b₂, k₂, b₃, k₃, hB.add_seam hR α⟩

/-- **The split gauge domain is invariant under the reversed seam connection**: `B ∈ R̃ ⇒
B - A_χ ∈ R̃` (`seam (-α) = -seam α`). -/
theorem Extraction.sub_seam_mem_splitGaugeDomain {ι : Type*} [Fintype ι] [LinearOrder ι]
    {n N M : ℕ} [NeZero n] [NeZero N] {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : B ∈ splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃)
    (hR : 2 * (((M / 2 : ℕ) : ℝ) + R + 1) ≤ N) (α : Set.powersetCard ι 1 → ℝ) :
    (B - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ n * N) α
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) ∈
        splitGaugeDomain n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ := by
  have h' := Extraction.add_seam_mem_splitGaugeDomain h hR (-α)
  have he : (B + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ n * N) (-α)
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) = B - fun l ↦
        ((CubicalCochain.seam (n := fun _ ↦ n * N) α
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) := by
    funext l
    simp only [map_neg, Pi.neg_apply, Complex.ofReal_neg, Pi.add_apply, Pi.sub_apply,
      sub_eq_add_neg]
  rwa [he] at h'

/-- **The chamber torus is wide enough for the seam**: the enlarged cubes of `R̃_k` (`R = L M`)
do not wrap around the `L M K'` blocks for `L ≥ 3`, `M ≥ 1`, `K' ≥ 13` (QED3.tex 31a47c5
l.7208–7209: `ℓ / (L M) ≥ 13`). -/
theorem chamber_seam_noWrap {L M K' : ℕ} (hL3 : 3 ≤ L) (hM : 1 ≤ M) (hK' : 13 ≤ K') :
    2 * (((M / 2 : ℕ) : ℝ) + (L : ℝ) * M + 1) ≤ ((L * (M * K') : ℕ) : ℝ) := by
  have h2 : ((M / 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  have hL : (3 : ℝ) ≤ L := by exact_mod_cast hL3
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hK : (13 : ℝ) ≤ K' := by exact_mod_cast hK'
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ L * M),
    mul_le_mul_of_nonneg_right hL (by positivity : (0 : ℝ) ≤ M)]

/-- **[NL1, prop:rgnl-scaled-correction] at the chamber data, for every family with the chain's
per-activity premises** (reduction, NOT the source statement; the same clauses as `…_le_chamber`,
which is its case `𝓔 ∈ K_k^{x,ℂ}`): the chain reads the incoming family only through four
properties, here premises: analyticity on the level-`k` connection domain, evenness, the norm, and
the lattice requirement at the zero connection (`IsChamberZeroCovariant`), which makes RN1's
counterterm scalar (`exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant`).
The gauge clause of `K_k^{x,ℂ}` is not used. This is the form in which the source runs the chain on
one connection (QED3.tex 31a47c5 l.12619–12625: "setting `𝒞 = 0` gives exactly the finite
expressions, connected series and scaled correction for the activity `𝓔|₀`, analytic in `A`
alone"): the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` of `E ∈ K_k^ℂ` has the four properties but not
the pair gauge clause (`G_{λ+λ'}`), so it is not in `K_k^{x,ℂ}`. The second clause (the
torus-block chain's second clause at the chamber data) is the holomorphy of `E_k^#` on
`R̃_k^- × 𝔛_k` for every even family `E` analytic on the level-`k` connection domain with
`‖E‖ ≤ 12 e^{1/4-7ε}` there, every even local mass term `y` on single cubes with
`‖y‖ ≤ 32 M³ e^{1/4-8ε}` and `|m'| ≤ 8 e^{3/4-8ε}` (QED3.tex 31a47c5 l.12528 with l.8612–8613;
the hypothesis `hchain` of `isAnalyticOn_chamberScaledCorrection_of_chain`). The norm and
Lipschitz clauses hold at every fermion boundary character `α_χ`, in particular the source's
antiperiodic `α_χ = π / e` (QED3.tex 31a47c5 l.948–949): `E_k^#` is read at `(𝒜 + A_χ, 𝒞)` with
the remainder at `(𝒜' - A_χ, 𝒞')` (`A_χ = seam α_χ`, the form of `chamberScaledCorrection`). The
proof is the torus-block chain at the seam scale `ζ ↦ (ζ_L.1 + A_χ, ζ_L.2)`, which maps the
level-`k+1` domain into `R̃_k^- × 𝔛_k` (`connectionScale_mem_splitGaugeDomain`,
`Extraction.add_seam_mem_splitGaugeDomain`), with the remainder translated by `A_χ`
(`Extraction.sub_seam_mem_splitGaugeDomain`): the enlarged cubes do not wrap
(`chamber_seam_noWrap`); `α_χ = 0` is the periodic case. -/
theorem exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      1 ≤ k →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift A v =
        τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * (L ^ k : ℕ)) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * K')))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
                (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
                τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
                (blockPenaltyCoeff L k) α (L ^ k)
                (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
                (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
                (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤
          ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
          ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔) →
        (∀ X ζ, extendFamily _ 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) →
        IsChamberZeroCovariant (L ^ k) (L * (M * K')) M (L * K') (fun X ↦ extendFamily _ 𝓔 X 0) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∃ m₀ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
          ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔
          X 0)) c = m₀ • 1) ∧
          (∀ X ζ,
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ ∈ supportAlg ℂ (Set.range (Sum.inr :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K')))))) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M
            * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤ ENNReal.ofReal (e ^ (1 /
            4 - 6 * ε))) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔₁) →
      (∀ X ζ, extendFamily _ 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) →
      IsChamberZeroCovariant (L ^ k) (L * (M * K')) M (L * K') (fun X ↦ extendFamily _ 𝓔₁ X 0) →
      Extraction.IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
        ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔₂) →
      (∀ X ζ, extendFamily _ 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))) →
      IsChamberZeroCovariant (L ^ k) (L * (M * K')) M (L * K') (fun X ↦ extendFamily _ 𝓔₂ X 0) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ∃ m₀₁ m₀₂ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex
        (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕
        Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^
        k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M
        * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X
        0)) c = m₀₁ • 1) ∧
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M)
          (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 →
          ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k *
          M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂
          X 0)) c = m₀₂ • 1) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr
          : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L
          * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _
          𝓔₁ X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) (localInteraction (fun x : ChamberSite
          (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun
          l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) -
          reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L
          * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg
          (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K')))
          (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂ X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) + (activityNorm
            (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd (size
            (L * K')) Set.univ (𝓔₁ - 𝓔₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast (le_trans (by norm_num) hL8 : 4 ≤ L)
  have hL1' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL1
  have hκ0 : 0 < (1 - (L : ℝ)⁻¹) / L :=
    div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')) (by linarith)
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks
      chamberGamma w ρ isHermitian_chamberGamma chamberGamma_mul_add_chamberGamma_mul hw hρ hw0
      hw3 hρ1 L hL hL1 zero_le_one le_rfl hκ0 hα0 hα1 hθ0 hθ1 bE
  have hpow : ∀ᶠ M in Filter.map (L ^ ·) atTop, ∃ i, M = L ^ (i + 1) :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 1).mono fun j hj ↦
      ⟨j - 1, by rw [Nat.sub_add_cancel hj]⟩)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    (hev.and hpow).mono fun M hM ↦ ?_⟩
  obtain ⟨hM, i, rfl⟩ := hM
  intro _ ε hε hε'
  have hb₀ : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')
  refine (hM (1 - (L : ℝ)⁻¹) ε hε hε').elim fun ē hēē ↦ ?_
  have hē := hēē.1
  have hē' := hēē.2
  have hc0 : 0 < 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg hL1' (by linarith))
  refine (exists_pos_forall_le_of_eventually_nhdsGT (eventually_mul_rpow_le 1 hc0 hε)).elim
    fun ē₂ hē₂₂ ↦ ?_
  have hē₂ := hē₂₂.1
  have hē₂' := hē₂₂.2
  refine ⟨min ē ē₂, lt_min hē hē₂, fun e he heē₀ ↦ ?_⟩
  have hc : e ^ ε ≤ 1 - (L : ℝ) ^ (-7 / 8 + ε / 2) :=
    (one_mul (e ^ ε)).symm.le.trans (hē₂' e he (heē₀.trans (min_le_right _ _)))
  have heē := heē₀.trans (min_le_left _ _)
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have hpen := blockPenaltyCoeffs_mesh_conditions hL1' hk (ℓ := ((L ^ k : ℕ) : ℝ)) (by positivity)
  have hb'1 := hpen.1
  have hb'2 := hpen.2.1
  have hc' := hpen.2.2.1
  have hdy := hpen.2.2.2.1
  have hfy := hpen.2.2.2.2.1
  have hcy := hpen.2.2.2.2.2.1
  have hdi := hpen.2.2.2.2.2.2.1
  have hfi := hpen.2.2.2.2.2.2.2.1
  have hci := hpen.2.2.2.2.2.2.2.2
  have hside := chamberSide_conditions hL k i hK'
  have hsc := chamberScale_conditions (L := L) (M := L ^ (i + 1)) (by obtain ⟨r, rfl⟩ := hL; omega)
    (Nat.one_le_pow _ _ (by omega)) hK'
  have hscale := fun ζ hζ ↦ connectionScale_mem_splitGaugeDomain (ι := Fin 3) (n := L ^ k)
    (N' := L ^ (i + 1) * K') (M := L ^ (i + 1)) hL1 he (by linarith) hθ0 (pow_pos (by omega) _)
    (by positivity) hsc.1 hsc.2 hc (ζ := ζ) hζ
  -- the seam scale `ζ ↦ (ζ_L.1 + A_χ, ζ_L.2)`: the enlarged cubes do not wrap
  have hnw := chamber_seam_noWrap (L := L) (M := L ^ (i + 1)) (K' := K')
    (by obtain ⟨r, rfl⟩ := hL; omega) (Nat.one_le_pow _ _ (by omega)) hK'
  have hscale' := fun (αχ : Set.powersetCard (Fin 3) 1 → ℝ) ζ hζ ↦
    (⟨Extraction.add_seam_mem_splitGaugeDomain (hscale ζ hζ).1 hnw αχ, (hscale ζ hζ).2⟩ : _ ∧ _)
  refine (exists_blk_chamber L k i K').elim fun blk hblk ↦ ?_
  refine (exists_lblk (L := L) (N := L ^ (i + 1) * K') (K := L * K') (M := L ^ (i + 1))
    (κb := κb)).elim fun lblk hlblk ↦ ?_
  have hnest := nestedPhaseMap_chamber_conditions hL k (L ^ (i + 1)) K'
  have hΛ := hnest.1
  have hctr := hnest.2.1
  have hτd := hnest.2.2.1
  have hτr := hnest.2.2.2.1
  have hτb := hnest.2.2.2.2
  have hcubes := chamberCube_conditions L k (L ^ (i + 1)) K'
  have hcubeβ := hcubes.1
  have hcube := hcubes.2
  have hLk : (0 : ℝ) < (L ^ k : ℕ) := Nat.cast_pos.2 (pow_pos (by omega) _)
  have hμ0 : 0 ≤ ((L ^ k : ℕ) : ℝ) * m := mul_nonneg hLk.le hm0
  have hμ1 : ((L ^ k : ℕ) : ℝ) * m ≤ 1 :=
    (mul_le_mul_of_nonneg_left hm1 hLk.le).trans_eq (mul_one_div_cancel hLk.ne')
  have hh1 : |(1 / (L ^ k : ℕ) : ℝ) ^ α| ≤ 1 := by
    rw [abs_of_nonneg (Real.rpow_nonneg (div_nonneg zero_le_one hLk.le) _)]
    exact Real.rpow_le_one (div_nonneg zero_le_one hLk.le) (div_le_one_of_le₀ (Nat.one_le_cast.2
      (Nat.one_le_pow _ _ (by omega))) hLk.le) hα0
  have hCT0 : 0 ≤ CT * e ^ (-1 / 4 : ℝ) :=
    mul_nonneg (hCT ▸ (reconstructionRowConstant_pos L hb₀).le) (Real.rpow_nonneg he.le _)
  have hLe : 0 ≤ (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg L) _) he.le
  have hw' : 0 ≤ fun g : ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1 :=
    fun g ↦ activityLegWeight_nonneg (Real.rpow_nonneg hLe _) (Real.rpow_nonneg hLe _) _
  have hf := fun g ↦ (weightedCoeffNorm_ι_chamberLegScaling_funLeft_le (s := Fin 2 ⊕ Fin 2)
    (K := L * (L ^ (i + 1) * K'))
    (show L ^ k * (L * (L ^ (i + 1) * K')) = L * L ^ k * (L ^ (i + 1) * K') by ring)
    (show L ^ k * L ^ (i + 1) ≤ L * L ^ k * L ^ (i + 1) by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L))
    hL4 he hα0 (by linarith) (div_nonneg hCT0 (by norm_num)) g).trans_eq (congrFun hwl g).symm
  have key := fun αχ : Set.powersetCard (Fin 3) 1 → ℝ ↦
    hē' e he heē (k := k) (Kc := K') (K' := K') (sc := L ^ k * L ^ (i + 1))
    (cube := cubeIndex (L ^ (i + 1)) (L * K')) (ZMod.torusCast _) m chamberGammaFive
    (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift) q (1 / (L ^ k : ℕ)) (L ^ k)
    (blockPenaltyCoeff L k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
    (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
    ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
    𝒳 p₀ wW wl hwW blk lblk h𝒴 (fun ζ ↦ ((connectionScale L (L ^ k) (L ^ (i + 1) * K') ζ).1 +
      fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (connectionScale L (L ^ k) (L ^ (i + 1) * K')
          ζ).2)) (by ring) hblk
    (by ring) hlblk
    (fun μ ↦ ZMod.torusCast_single _ μ) isHermitian_chamberGammaFive chamberGammaFive_mul_self
    hb'1 hb'2 hc' hdy hfy hcy hdi hfi hci hm0 hm1 hside.1 hside.2.1 hside.2.2.1 rfl hΛ hctr hτd
    hτr hτb τf τc Λc hfr hτcr hτcb hΛcL hcubeβ hq le_rfl
    hθ₀ hθ₁ hcube (by simp) chamberCharge_conditions.2.1
    chamberCharge_conditions.2.2 subset_rfl h𝒳 hwW7 hwl.le hν' hν'M hb₀
    hb'1 hμ0 hμ1 hh1 hCT hΛp h𝒳' _ hw' hf (hscale' αχ) (mul_comm _ _) hp₀
    (𝒮 := smallPolymers (L * K') L)
    (fun X hX ↦ (mem_smallPolymers.1 hX).1) (polymerLiftSign (L ^ k * L ^ (i + 1)) (L * K'))
    (norm_polymerLiftSign _ _)
  have hh₁ : 0 ≤ e ^ (-1 / 4 : ℝ) := Real.rpow_nonneg he.le _
  have hh₂ : 0 ≤ e ^ (-1 / 4 + ε) := Real.rpow_nonneg he.le _
  have hnM : Odd (L ^ k * L ^ (i + 1)) := hL.pow.mul hL.pow
  have hMK : L ^ (i + 1) * (L * K') = L * (L ^ (i + 1) * K') := by ring
  have hcu : ∀ b : Fin 3 → ZMod (L * (L ^ (i + 1) * K')), cubeIndex (L ^ (i + 1)) (L * K') b =
      cubeIndex (L ^ i) (L * K') (torusBlockIndex L (L ^ (i + 1) * K') b) := fun b ↦ by
    rw [cubeIndex_torusBlockIndex, ← pow_succ]
  have hblk' : ∀ (v : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))
      (d : Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))),
      torusBlockIndex L (L ^ (i + 1) * K') (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K')) d) =
        torusBlockIndex L (L ^ (i + 1) * K') v.1 →
      ∃ d', cubeIndex (L ^ k * L ^ (i + 1)) (L * K') d' = cubeIndex (L ^ (i + 1)) (L * K') v.1 ∧
        ∀ μ, 4 * circleDist (d' μ - d μ) ≤ 3 * (L ^ k * L ^ (i + 1)) := fun v d h ↦
    ⟨d, (hcubeβ d).symm.trans ((hcu _).trans ((congrArg _ h).trans (hcu _).symm)),
      fun μ ↦ by simp [circleDist]⟩
  have hnK : L ^ k * L ^ (i + 1) * (L * K') = L ^ k * (L * (L ^ (i + 1) * K')) := by ring
  refine ⟨(key 0).1, (key 0).2.1, fun αχ mₖ 𝓔 hAn hEv hZc hn hm ↦ ?_,
    fun αχ m₁ m₂ 𝓔₁ 𝓔₂ hAn₁ hEv₁ hZc₁ hAn₂ hEv₂ hZc₂ hn₁ hn₂ hm₁ hm₂ ↦ ?_⟩
  · refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK
      hside.2.2.2 hZc ν').elim fun m₀ hm₀ ↦ ?_
    have hE : ∀ X ζ, remainderFamily (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
        cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) (smallPolymers (L * K') L) ν'
        (polymerLiftSign (L ^ k * L ^ (i + 1)) (L * K')) 0 (fun X ζ ↦
          map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L *
            (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
            (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))))) (extendFamily _ 𝓔 X ζ)) X ζ ∈
          supportAlg ℂ (Set.range Sum.inr) := fun X ζ ↦
      remainder_mem_supportAlg _ (fun a ↦ by exact ⟨Sum.inl a, rfl⟩)
        (fun a ↦ by exact ⟨Sum.inl a, rfl⟩) _ _ _ _ X (map_extendByZero_lexMap_mem_supportAlg _ _)
    have hy : ∀ X, localInteraction (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
        cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) ν' (mₖ + m₀) 0 X ∈
          supportAlg ℂ (Set.range Sum.inr) := fun X ↦
      localInteraction_mem_supportAlg _ (fun a ↦ by exact ⟨Sum.inl a, rfl⟩)
        (fun a ↦ by exact ⟨Sum.inl a, rfl⟩) ν' _ (fun _ ↦ zero_mem _) X
    refine ⟨m₀, hm₀, fun X ζ ↦ chamberFluctuationLogarithm_mem_supportAlg (M := L ^ (i + 1))
      (K := L * K') (K' := K') chamberGamma w ρ (ZMod.torusCast _) _ m _ _ _ _ q _ _ α _ hnK hnM.pos
      _ hcubeβ (fun _ ↦ rfl) hblk' _ _ _ _ _ _ ν' (mₖ + m₀) (fun X ζ ↦ hE X _) hy 𝒳 bE p₀ wW wl 𝒴
      Λp X ζ, ?_⟩
    have h := (key αχ).2.2.2.2.1 _
      (fun ζ hζ ↦ Set.mk_mem_prod (Extraction.sub_seam_mem_splitGaugeDomain (Set.mem_prod.1 hζ).1
        hnw αχ) (Set.mem_prod.1 hζ).2) mₖ _ (hAn.map _)
      ((activityNorm_legWeight_map_extendFamily_le hCT0 hh₁ hh₂ κd _ _ 𝓔).trans hn)
      (fun X ζ ↦ map_mem_even _ (hEv X ζ)) hm₀
      hm
    -- the seam scale read as the seam on `E_k^#` (`reblockFamily_comp_scale`, by definition)
    rw [Extraction.reblockFamily_comp_scale (scale := connectionScale L (L ^ k) (L ^ (i + 1) * K'))
      (r := fun ζ ↦ (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) *
        K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))] at h
    exact h
  · refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK
      hside.2.2.2 hZc₁ ν').elim fun m₀₁ hm₀₁ ↦ ?_
    refine (exists_massCounterterm_ordinaryGen_eq_smul_one_of_isChamberZeroCovariant hnM hMK
      hside.2.2.2 hZc₂ ν').elim fun m₀₂ hm₀₂ ↦ ?_
    have h := (key αχ).2.2.2.2.2 _
      (fun ζ hζ ↦ Set.mk_mem_prod (Extraction.sub_seam_mem_splitGaugeDomain (Set.mem_prod.1 hζ).1
        hnw αχ) (Set.mem_prod.1 hζ).2) m₁ m₂ _ _
      (hAn₁.map _) (hAn₂.map _)
      ((activityNorm_legWeight_map_extendFamily_le hCT0 hh₁ hh₂ κd _ _ 𝓔₁).trans hn₁)
      ((activityNorm_legWeight_map_extendFamily_le hCT0 hh₁ hh₂ κd _ _ 𝓔₂).trans hn₂)
      (fun X ζ ↦ map_mem_even _ (hEv₁ X ζ)) (fun X ζ ↦ map_mem_even _ (hEv₂ X ζ))
      hm₀₁ hm₀₂ hm₁ hm₂
    rw [Extraction.reblockFamily_comp_scale (scale := connectionScale L (L ^ k) (L ^ (i + 1) * K'))
      (r := fun ζ ↦ (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) *
        K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)),
      Extraction.reblockFamily_comp_scale (scale := connectionScale L (L ^ k) (L ^ (i + 1) * K'))
      (r := fun ζ ↦ (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) *
        K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))] at h
    refine ⟨m₀₁, m₀₂, hm₀₁, hm₀₂, h.trans ?_⟩
    have hsub := activityNorm_legWeight_map_extendFamily_le (B₁ := Fin 3 → ZMod (L * (L ^ (i + 1)
      * K'))) hCT0 hh₁ hh₂ κd (size (L * K')) _ (𝓔₁ - 𝓔₂)
    simp only [map_sub, Pi.sub_apply] at hsub
    have hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1) κd (size (L * K')) Set.univ (𝓔₁ - 𝓔₂) < ⊤ := by
      rw [sub_eq_add_neg]
      refine (activityNorm_add_le (fun g ↦ activityLegWeight_nonneg hh₁ hh₂ _) _ _).trans_lt ?_
      rw [activityNorm_neg]
      exact ENNReal.add_lt_top.2 ⟨hn₁.trans_lt ENNReal.ofReal_lt_top,
        hn₂.trans_lt ENNReal.ofReal_lt_top⟩
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne ?_) (Real.rpow_nonneg he.le _)))
      (Real.rpow_nonneg he.le _))
    exact hsub

/-- **[NL1, prop:rgnl-scaled-correction] at the chamber activities** (reduction of the norm
clause on `Ball_k^x(4)` and of eq:rgnl-coupling-Lipschitz on `Ball_k^x(1)`, QED3.tex:12525–12538
at 31a47c5, to the first-localization data), at every scale `k ≥ 1` and odd `L ≥ 4^8` (a fixed
parameter of §RGNL, QED3.tex:11240): the torus-block chain
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_torusBlocks` at
the chamber generators (`s = Fin 2 ⊕ Fin 2`, `γ = chamberGamma`), the small polymers
`d_M(X) ≤ L` (`smallPolymers`), the antiperiodic extraction signs (`polymerLiftSign`) and
`ℓ₁ = L^k`, `sc = L^k M`, with the activity `𝓔 ∈ K_k^{x,ℂ}` (`chamberActivitySpace` at scale
`L^k`, torus side `L M K'`, `L K'` cubes, radius `L M`, Hölder exponent `θ`) entering through
its image in the first localization (activity legs `Sum.inr`, extended by zero off the domain)
and measured by its own norm `‖𝓔‖_k`. Every per-activity premise of the chain is discharged:
analyticity (the domain is open), evenness (`extendFamily_mem_even_of_mem_chamberActivitySpace`),
the norm (`activityNorm_legWeight_map_extendFamily_le`) and the scalar extraction, which is RN1's
counterterm `M(𝓔) = m₀ 1`
(`exists_massCounterterm_ordinaryGen_eq_smul_one_of_mem_chamberActivitySpace`) and is part of the
conclusion. RN1's admissible side `ℓ/(LM) = K' ≥ 13` ([RN1, §RG]) and
`M = L^j` give `2 (L + 2) ≤ L K'`, `L ℓ₁ ∣ sc`, `sc/(L ℓ₁)` odd and `3 sc + L ℓ₁ ≤ L^k ℓ`. The
lattice data are the chamber objects: the reduction `p = torusCast`, FBM1's phase map
`τ = τ_{k+1}` at the section `torusLift` with `Λ = 3 L^{k+1}` (`nestedPhaseMap_chamber_conditions`)
and the families at the fine and coarse phases `e^{iqτ_f B}`, `e^{iqτ_c B}` of any frame
`τ_{k+1} = τ_f + τ_c ∘ β₁` (`τ_c` real of length `Λ_c`, `2 Λ_c ≤ 3 L^{k+1}`). At the source frame
`τ_f = τ_k`, `τ_c = τ(z', z)`, `Λ_c = 3 L^k ⌊L/2⌋` (the source's `H_k^#`,
`ψ_c(B) = e^{iqτB(z', z)}`, QED3.tex:7618–7657) the frame premises are
`coarseTransportMap_chamber_frame_conditions`, the statement there is `…_le_chamber_transport`,
and `…_le_connected` (ChamberScaledCorrectionSymmetry) proves the charge clauses there;
`τ_f = τ_{k+1}`, `τ_c = 0` is the frame transported to the centres of the `L^{k+1}`-blocks (coarse
phases `1`; rs104 §4.2: same fine operators, `Ĥ = H R_B⁻¹`),
`Γ = γ₅` (`chamberGammaFive`), the cubes `cubeIndex M (L K')` (`chamberCube_conditions`) and the
block and slice assignments (`exists_blk_chamber`, `exists_lblk`). The penalty data are FBM1's
(QED3.tex:6893–6926) in lattice units at mesh `L^{-k}`: `b = 1`, `b_k = blockPenaltyCoeff L k`,
`b_L = L⁻¹`, `y = 0`, `κ = b_- / L` (`blockPenaltyCoeffs_mesh_conditions`); the charge ceiling of
the chain is uniform in `b_k ∈ [1 - L⁻¹, 1]`, so `ē` does not depend on `k`. The scaled domain is
RN1's: the norm is taken on the level-`k+1` connection domain (charge `L^{1/2} e`, scale
`L · L^k`, side `M K'`) through the connection scaling `connectionScale L (L^k) (M K')`
(eq:rg-connection-scaling), which maps it into `R̃_k^- × 𝔛_k` once `e^ε ≤ 1 - L^{-7/8+ε/2}`
(`connectionScale_mem_splitGaugeDomain`, eq:rg-scaled-domain-inclusion; the ceiling `ē` is
lowered for it). The leg map is RN1's `S_L` (`chamberLegScaling`, eq:rg-leg-scaling) into the
level-`k+1` generators after the restriction to the activity legs, and the norm is `‖·‖_{k+1}` at
`h_{k+1}` (`e_{k+1} = L^{1/2} e`); the old generators carry the printed weights `h_k/4` (and
`C_T h_{k,1}/4` on the unit labels; eq:rgnl-F-bound, QED3.tex:11822), so that
`‖S_L Q‖_{h_{k+1}} ≤ ‖Q‖_{h_k/4}` on generators (`weightedCoeffNorm_ι_chamberLegScaling_funLeft_le`,
`L ≥ 4`, QED3.tex:12554). The barred rows and the barred mean field are conjugated by the charge
conjugation `𝖢 = iγ₂`, `𝖢⁻¹ = -𝖢` (`chamberCharge_conditions`, QED3.tex:8533, 9301, 11384).
The reconstruction rows are RN1's at `b_k`, at the mass `μ = L^k m` of the level-`k` operator
(lattice mass `m = η_k μ`; `0 ≤ μ ≤ 1`, QED3.tex:6907) and at the Hölder factor `η_k^α` of
`T_Y^{(2)}` (eq:rg-reconstruction-two-pieces), with `C_T` at `b_- = 1 - L⁻¹` (QED3.tex:9114).
`E_k^#` has no unit legs: it lies in the subalgebra of the activity legs (the third clause;
`sub_{Y,B}` eliminates `Ψ`, QED3.tex:10888–10905, 11517–11519;
`chamberFluctuationLogarithm_mem_supportAlg` at the cubes `cubeIndex M (L K')` of the unit
blocks), so the restriction to the activity legs is inverted by the extension by zero on it
(`ExteriorAlgebra.map_extendByZero_map_funLeft_of_mem_supportAlg`) and the leg map is `S_L` on
`E_k^#` itself. The first clause is the box-coordinate continuity of the local terms at the
chain constants (the torus-block chain's first clause at the chamber data): for even `E`
analytic on the level-`k` connection domain and even `y`, at every `ζ ∈ R̃_k^- × 𝔛_k` the
continuous lift of `F(z, Y)` has the value `F(z, Y)`; it is the premise `hV` of
`isChargeConjugate_chamberFluctuationLogarithm_of_val_eq` (ChamberChargeConjugation), discharged
at the source families by `…_le_connected` (ChamberScaledCorrectionSymmetry). The second clause
is the holomorphy of `E_k^#` on `R̃_k^- × 𝔛_k` of `…_le_analytic` at the chain constants. The
norm and Lipschitz clauses hold at every fermion boundary character `α_χ` (the source's
antiperiodic `α_χ = π / e` included; `E_k^#` at `(𝒜 + A_χ, 𝒞)`, the remainder at
`(𝒜' - A_χ, 𝒞')`, as in `chamberScaledCorrection`). Owed:
the remaining clauses of `E_k^* ∈ K_{k+1}^{x,ℂ}`; real data;
`k = 0` (the level-zero operator `F_0 = D_A + μ + b_L J P_L J^*`, eq:level-zero-covariance, where
`b_0` and `S_∞` are not defined); `𝒞 = 0`. It is
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic` at
`𝓔 ∈ K_k^{x,ℂ}` (`isAnalyticOn_extendFamily_of_mem_chamberActivitySpace`,
`extendFamily_mem_even_of_mem_chamberActivitySpace`,
`isChamberZeroCovariant_of_mem_chamberActivitySpace`). -/
theorem exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      1 ≤ k →
      ∀ (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
        (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
          ((Fin 3 → ZMod (L * (M * K'))) → ℂ)) (Λc : ℝ),
      (∀ A v, nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift A v =
        τf A v + τc A (torusBlockIndex (L ^ k) (L * (M * K')) v.1)) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℝ) j,
        (τc (fun l ↦ (A l : ℂ)) j).im = 0) →
      (∀ (A : CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) j (ε' : ℝ),
        (∀ c, ‖A c‖ ≤ ε') → ‖τc A j‖ ≤ Λc * ε') →
      2 * Λc ≤ 3 * (L * (L ^ k : ℕ)) →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * K')))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
                (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
                τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
                (blockPenaltyCoeff L k) α (L ^ k)
                (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
                (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
                (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤
          ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive τf
            (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∃ m₀ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
          ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔
          X 0)) c = m₀ • 1) ∧
          (∀ X ζ,
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ ∈ supportAlg ℂ (Set.range (Sum.inr :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K')))))) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M
            * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤ ENNReal.ofReal (e ^ (1 /
            4 - 6 * ε))) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔₁ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      𝓔₂ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ∃ m₀₁ m₀₂ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex
        (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕
        Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^
        k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M
        * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X
        0)) c = m₀₁ • 1) ∧
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M)
          (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 →
          ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k *
          M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂
          X 0)) c = m₀₂ • 1) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr
          : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L
          * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _
          𝓔₁ X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) (localInteraction (fun x : ChamberSite
          (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun
          l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) -
          reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          τf (torusBlockIndex L (M * K')) (expPhaseC q τc) q (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L
          * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg
          (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K')))
          (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂ X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) + (activityNorm
            (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd (size
            (L * K')) Set.univ (𝓔₁ - 𝓔₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_analytic w ρ
      hw hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    hev.mono fun M hM ↦ ?_⟩
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē hē ↦ ⟨ē, hē.1, fun e he heē ↦ ?_⟩
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL 𝒴 h𝒴
    hm0 hm1 θ₀ θ₁ CT hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT Λp hΛp 𝒳' h𝒳' hp₀
  have H := hē.2 e he heē m q ν' 𝒳 p₀ wW wl hwW hK' hk τf τc Λc hfr hτcr hτcb hΛcL h𝒴 hm0 hm1
    hq hθ₀ hθ₁ h𝒳 hwW7 hwl hν' hν'M hCT hΛp h𝒳' hp₀
  exact ⟨H.1, H.2.1, fun αχ mₖ 𝓔 h𝓔 ↦ H.2.2.1 αχ mₖ 𝓔
    (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h𝓔)
    (extendFamily_mem_even_of_mem_chamberActivitySpace h𝓔)
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔),
    fun αχ m₁ m₂ 𝓔₁ 𝓔₂ h₁ h₂ ↦ H.2.2.2 αχ m₁ m₂ 𝓔₁ 𝓔₂
    (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h₁)
    (extendFamily_mem_even_of_mem_chamberActivitySpace h₁)
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h₁)
    (isAnalyticOn_extendFamily_of_mem_chamberActivitySpace hθ0 h₂)
    (extendFamily_mem_even_of_mem_chamberActivitySpace h₂)
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h₂)⟩

/-- **[NL1, prop:rgnl-scaled-correction] at the chamber activities, at the source frame**
(reduction, NOT the source statement: QED3.tex:12525–12544 at 31a47c5 also requires the remaining
clauses of `E_k^* ∈ K_{k+1}^{x,ℂ}` (its charge symmetry and charge balance at these families, for
the source's polymer families, are `…_le_connected`), the real-data membership, `k = 0` and the
restriction to `𝒞 = 0`; Divergences NLM1-8.1-M′). This is
`exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber` at the
source frame `τ_f = τ_k`, `τ_c = τ(z', z)` (`coarseTransportMap`), `Λ_c = 3 L^k ⌊L/2⌋`: the
families are the source's `H_k^#` at the fine phases `e^{iqτ_k B}` and the coarse phases
`U_B(z', z) = e^{iqτB(z', z)}` (QED3.tex:7618–7657), and every frame premise is discharged by
`coarseTransportMap_chamber_frame_conditions`. At these families: the box-coordinate lift values
of `F(z, Y)`; the holomorphy of `E_k^#` on `R̃_k^- × 𝔛_k`; on `Ball_k^x(4)` RN1's counterterm
`M(𝓔) = m₀ 1`, `E_k^#` free of unit legs and
`‖E_k^*‖_{k+1}^x ≤ e^{1/4-6ε}`; on `Ball_k^x(1)` eq:rgnl-coupling-Lipschitz; the last two at every
fermion boundary character `α_χ`, the source's antiperiodic `α_χ = π / e` included. -/
theorem
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber_transport
    (w : Fin 4 → ℝ) (ρ : ℝ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (hw3 : |w (Fin.last (2 + 1))| ≤ 6) (hρ1 : |ρ| ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL8 : 4 ^ 8 ≤ L) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∃ CP γP : ℝ, 4 * Real.exp 2 ≤ CP ∧ 0 < γP ∧ γP ≤ 1 ∧
      ∃ κd : ℝ, 7 * decay₀ + 7 ≤ κd ∧ κd ≤ L * (κd - 6 * decay₀ - 4) - 1 ∧
      ∀ᶠ M in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε : ℝ), 0 < ε → ε ≤ 1 / 200 →
      ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ {k K' : ℕ} [NeZero K']
          (m : ℝ)
          (q : ℝ)
          [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
            (L * (M * K'))))]
          [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)]
          (wW : ℝ)
          (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M
            * K'))) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
            (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
      1 ≤ wW →
      13 ≤ K' →
      1 ≤ k →
      ∀ {𝒴 : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      0 ≤ m →
      m ≤ 1 / (L ^ k : ℕ) →
      ∀ {θ₀ θ₁ : ℝ},
      ∀ {CT : ℝ},
      |q| = e →
      θ₀ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) →
      θ₁ * (L ^ k : ℕ) = e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 →
      (∀ X ∈ 𝒳, X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce (X : Set (Fin 3 → ZMod (L *
        K')))).Connected) →
      wW ≤ 7 →
      wl = legWeight (CT * e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) →
      0 ≤ ν' →
      ν' * (48 * (L ^ k * M : ℕ) ^ 3) = M ^ 3 →
      reconstructionRowConstant L (1 - (L : ℝ)⁻¹) = CT →
      ∀ {Λp : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ Y, Y ∈ Λp ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (Y : Set (Fin 3 → ZMod (L * K')))).Connected) →
      ∀ {𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
      (∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
      p₀ ≤ e ^ (-ε / 4) →
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ∀ ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
        ζ.1 ∈ splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
        ζ.2 ∈ differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ (Y : Finset (Fin 3 → ZMod (L * K')))
          (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
            Set.Icc (-p₀) p₀),
        WeightedEven.val (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
            Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
          (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
          (WeightedEven.liftContinuous (((Pi.basisFun ℂ (((Fin 3 → ZMod (L * (M * K'))) ×
            (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).prod (Pi.basisFun ℂ
              (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))).reindex toLex)
            (fun g ↦ Sum.elim (fun _ ↦ wW) wl (ofLex g))
            (fun z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
                Set.Icc (-p₀) p₀ ↦
              chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
                (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
                (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
                (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
                (1 / (L ^ k : ℕ))
                (blockPenaltyCoeff L k) α (L ^ k)
                (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
                (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
                (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y)
            z) =
          chamberFiniteActivity chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k)
            (L : ℝ)⁻¹ (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
            (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳
            (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE fun c ↦ (z c : ℝ)) ζ Y) ∧
      (∀ (m' : ℂ) (E : Finset (Fin 3 → ZMod (L * K')) →
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
          (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
            (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)),
        IsAnalyticOn (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E →
        activityNorm (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) κd
          (Polymer.size (L * K')) (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M
            ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E ≤
          ENNReal.ofReal (12 * e ^ (1 / 4 - 7 * ε)) →
        (∀ X, weightedCoeffNorm (Pi.basisFun ℂ (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
            (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2))
          (legWeight (CT * e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))) (y X) ≤
            32 * M ^ 3 * e ^ (1 / 4 - 8 * ε)) →
        (∀ X, y X ≠ 0 → ∃ c, X = {c}) →
        (∀ X ζ, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        (∀ X, y X ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ
          (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))) →
        ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        IsAnalyticOn (splitGaugeDomain (L ^ k) (L * (M * K')) M ((L : ℝ) * M) θ
          ((1 - e ^ ε) * connectionThreshold e ε 1) ((1 - e ^ ε) * connectionThreshold e ε 2)
          ((1 - e ^ ε) * connectionThreshold e ε 3) (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ k) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
          (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' m' E y 𝒳 bE p₀ wW wl 𝒴 Λp X ζ)) ∧
      (∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (mₖ : ℂ) (𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L *
        (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
        𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κd (size (L * K')) Set.univ 𝓔 ≤ ENNReal.ofReal (4 * e ^ (1 / 4 - 7 * ε)) →
        ‖mₖ‖ ≤ 4 * e ^ (3 / 4 - 8 * ε) →
        ∃ m₀ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L
          ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔
          X 0)) c = m₀ • 1) ∧
          (∀ X ζ,
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X ζ ∈ supportAlg ℂ (Set.range (Sum.inr :
              ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
                FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                  (Fin 3 → ZMod (L * (M * K')))))) ∧
          activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
            (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
            (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
            chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
            (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
            (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
            (1 / (L ^ k : ℕ))
            (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
            (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
            ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
            (mₖ + m₀) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L
            ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin
            2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
            (polymerLiftSign (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap
            ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M *
            K')))))) (extendFamily _ 𝓔 X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L
            ^ k * (L * (M * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
            (localInteraction (fun x : ChamberSite (L ^ k * (L *
            (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K')))
            (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L *
            (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (mₖ + m₀) 0)
            𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M
            * K'))) αχ (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤ ENNReal.ofReal (e ^ (1 /
            4 - 6 * ε))) ∧
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m₁ m₂ : ℂ) (𝓔₁ 𝓔₂ : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k)
        (L * (M * K')) M ((L : ℝ) * M) θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) → ExteriorAlgebra ℂ
        (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      𝓔₁ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      𝓔₂ ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κd ((L : ℝ) * M) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₁ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd
        (size (L * K')) Set.univ 𝓔₂ ≤ ENNReal.ofReal (e ^ (1 / 4 - 7 * ε)) →
      ‖m₁‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ‖m₂‖ ≤ e ^ (3 / 4 - 8 * ε) →
      ∃ m₀₁ m₀₂ : ℂ, (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex
        (L ^ k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕
        Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^
        k * M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M
        * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₁ X
        0)) c = m₀₁ • 1) ∧
        (∀ c, massCounterterm (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M)
          (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 →
          ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k *
          M) (L * K')) (fun X ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L *
          (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂
          X 0)) c = m₀₂ • 1) ∧
        activityNorm (fun g : ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2)
            ×ₗ Fin 2 ↦
            activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κd (size K')
          (connectionDomain (ι := Fin 3) (L * L ^ k) (M * K') M ((L : ℝ) * M) θ
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
          (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₁ + m₀₁) (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign
          (L ^ k * M) (L * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr
          : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L
          * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _
          𝓔₁ X ζ)) X (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) (localInteraction (fun x : ChamberSite
          (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2
          ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) 1) ν' (m₁ + m₀₁) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun
          l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) -
          reblockFamily 𝒳' (fun X ↦ X.image (torusCoarse L K'))
            (chamberLegScaling
            (show L ^ k * (L * (M * K')) = L * L ^ k * (M * K') by ring)
            (show L ^ k * M ≤ L * L ^ k * M by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α ∘ₗ
            LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr : ActivityLeg (L ^ k * (L * (M * K')))
              (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M)
              (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))))))
          (connectionScale L (L ^ k) (M * K')) (fun X ζ ↦
          chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
          (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L (M * K'))
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))) q
          (1 / (L ^ k : ℕ))
          (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
          (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
          ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (m₂ + m₀₂)
          (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^
          k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L
          * K')) 0 (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr : ActivityLeg
          (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) → FirstLeg (L ^ k * (L * (M * K')))
          (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K')))))) (extendFamily _ 𝓔₂ X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
          (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L
          * K') x.1) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod
          (L * (M * K'))) 0) (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) (Fin
          3 → ZMod (L * (M * K'))) 1) ν' (m₂ + m₀₂) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X (ζ.1 + fun l ↦
          ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))) ≤
          ENNReal.ofReal (e ^ (1 / 4 - 6 * ε) * (‖m₁ - m₂‖ / e ^ (3 / 4 - 8 * ε) + (activityNorm
            (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κd (size
            (L * K')) Set.univ (𝓔₁ - 𝓔₂)).toReal / e ^ (1 / 4 - 7 * ε))) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ, hev⟩ :=
    exists_chargeCeiling_activityNorm_reblockFamily_chamberFluctuationLogarithm_le_chamber w ρ hw
      hρ hw0 hw3 hρ1 L hL hL8 hα0 hα1 hθ0 hθ1 bE
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, CP, γP, hCP, hγP, hγP1, κd, hκ, hLκ,
    hev.mono fun M hM ↦ ?_⟩
  intro _ ε hε hε'
  refine (hM ε hε hε').elim fun ē hēē ↦ ⟨ē, hēē.1, fun e he heē ↦ ?_⟩
  intro k K' _ m q _ _ _ _ ν' 𝒳 p₀ _ wW wl _ _ hwW hK' hk 𝒴
  have hfc := coarseTransportMap_chamber_frame_conditions hL k M K'
  exact hēē.2 e he heē (k := k) (K' := K') m q ν' 𝒳 p₀ wW wl hwW hK' hk
    (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift)
    (coarseTransportMap (ZMod.torusCast _) L k (L * (M * K')))
    (((2 + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) hfc.1 hfc.2.1 hfc.2.2.1 hfc.2.2.2 (𝒴 := 𝒴)

end ScaledCorrectionChamber

end AbelianGauge
