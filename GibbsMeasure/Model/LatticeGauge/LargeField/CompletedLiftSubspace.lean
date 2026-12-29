/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ConjInvariantIdeal
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisCoordinates
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOperatorSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.NewCoordIdealLayer

/-!
# The completed lift of the constrained minimiser on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (45)–(48), p. 285. Let `𝔤` be a real subspace of the self-adjoint
elements which is invariant under the conjugations and `H` the lift of the constrained minimiser on
`𝔤`-valued fields. The averages of `H w` are `w` for data `w` with values in the complex span of
`𝔤` only. With `π` the trace projection onto this span and `H'` the lift for all self-adjoint
elements, the operator `H + (1 - π) H' (1 - π)` has averages `w` for every datum `w`, is equal to
`H` on the `𝔤`-valued data, has the trace coordinates of `H` along `𝔤`, and has the reality, the
bound and the kernel decay of `H`. The averages commute with `π` because `𝔤` and its trace
complement are ideals for the commutator.

* `exists_fderiv_structureNewCoordC_eq_sum_of_mulVec_eq_subrepresentation`: the averages of a
  `𝔤`-valued field from its rows in the trace coordinates;
* `exists_clm_toFun_eq_apply_of_unitary_conj`: a colour operator commuting with the conjugations
  acts on the covariant jet space;
* `exists_completedLift_norm_le_subrepresentation`: the completed lift.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- **A colour operator which commutes with the conjugations acts on the covariant jet space** with
its operator norm. -/
theorem exists_clm_toFun_eq_apply_of_unitary_conj {ι A X : Type*} [Fintype ι] [CStarAlgebra A]
    [FiniteDimensional ℂ A] [AddCommGroup X] [Fintype X] (e : ι → X)
    (W : LatticeLink X ι → unitary A) {w : LatticeLink X ι → ℝ} (hw : ∀ l, 0 < w l)
    {w' : LatticeLink X ι × ι → ℝ} (hw' : ∀ k, 0 ≤ w' k) (T : A →L[ℂ] A)
    (hT : ∀ (u : unitary A) (z : A), T (u * z * star (u : A)) = u * T z * star (u : A)) :
    ∃ G : ScaledSup (covariantGradScaling e W w hw w' hw') →L[ℂ]
        ScaledSup (covariantGradScaling e W w hw w' hw'),
      (∀ Y l, ScaledSup.toFun (G Y) l = T (ScaledSup.toFun Y l)) ∧ ‖G‖ ≤ ‖T‖ := by
  obtain ⟨S, hS⟩ : ∃ S, S = covariantGradScaling e W w hw w' hw' := ⟨_, rfl⟩
  rw [← hS]
  obtain ⟨G, hG⟩ : ∃ G : ScaledSup S →L[ℂ] ScaledSup S,
      ∀ Y l, ScaledSup.toFun (G Y) l = T (ScaledSup.toFun Y l) :=
    ⟨((ScaledSup.equiv S).symm : (LatticeLink X ι → A) →L[ℂ] ScaledSup S).comp
      ((ContinuousLinearMap.pi fun l ↦ T.comp (ContinuousLinearMap.proj l)).comp
        (ScaledSup.equiv S : ScaledSup S →L[ℂ] (LatticeLink X ι → A))), fun _ _ ↦ rfl⟩
  refine ⟨G, hG, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun Y ↦ ?_⟩
  refine (ScaledSup.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun k ↦ ?_⟩
  · rw [hG]
    calc S.weight l * ‖T (ScaledSup.toFun Y l)‖ ≤
          S.weight l * (‖T‖ * ‖ScaledSup.toFun Y l‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm _) (S.weight_pos l).le
      _ = ‖T‖ * (S.weight l * ‖ScaledSup.toFun Y l‖) := by ring
      _ ≤ ‖T‖ * ‖Y‖ :=
          mul_le_mul_of_nonneg_left (ScaledSup.weight_mul_norm_le Y l) (norm_nonneg T)
  · have h1 : S.der (ScaledSup.toFun (G Y)) k = T (S.der (ScaledSup.toFun Y) k) := by
      subst hS
      change (W ⟨k.1.site, k.2⟩ : A) * ScaledSup.toFun (G Y) ⟨k.1.site + e k.2, k.1.dir⟩ *
          star (W ⟨k.1.site, k.2⟩ : A) - ScaledSup.toFun (G Y) k.1 =
        T ((W ⟨k.1.site, k.2⟩ : A) * ScaledSup.toFun Y ⟨k.1.site + e k.2, k.1.dir⟩ *
          star (W ⟨k.1.site, k.2⟩ : A) - ScaledSup.toFun Y k.1)
      rw [map_sub, hT, hG, hG]
    rw [h1]
    calc S.derWeight k * ‖T (S.der (ScaledSup.toFun Y) k)‖ ≤
          S.derWeight k * (‖T‖ * ‖S.der (ScaledSup.toFun Y) k‖) :=
          mul_le_mul_of_nonneg_left (T.le_opNorm _) (S.derWeight_nonneg k)
      _ = ‖T‖ * (S.derWeight k * ‖S.der (ScaledSup.toFun Y) k‖) := by ring
      _ ≤ ‖T‖ * ‖Y‖ :=
          mul_le_mul_of_nonneg_left (ScaledSup.derWeight_mul_norm_le Y k) (norm_nonneg T)

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

include htr hb in
/-- **The averages of a `𝔤`-valued field from its rows in the trace coordinates**: at a background
with the layer bound let `Q` be the matrix of the trace coordinates of the averages of `𝔤`-valued
fields, `Φ` the chart of the retained rows and `Y` a field with values in the complex span of `𝔤`.
If `(Q c(Y))(p, i) = L^{d (K - j(p))} τ(b_i X(p))` on the retained rows `p`, then
`Φ′(0) Y (p) = ∑_i τ(b_i X(p)) b_i`. The averages have values in the span because `𝔤` is an ideal
for the commutator. -/
theorem exists_fderiv_structureNewCoordC_eq_sum_of_mulVec_eq_subrepresentation [Nontrivial A]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
        Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A),
        (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
      ∀ Y : ScaledSup S, (∀ l, ScaledSup.toFun Y l ∈ Submodule.span ℂ (𝔤 : Set A)) →
      ∀ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A,
        (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) i,
          (Q *ᵥ fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            τ ((b r.2 : A) * ScaledSup.toFun Y ⟨r.1.1, r.1.2⟩)) (retainedLevelBond hΩ p.1 p.2, i) =
            (L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ))) * τ ((b i : A) * X p.1 p.2)) →
      ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
        fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 Y j c =
            ∑ i, τ ((b i : A) * X j c) • (b i : A) := by
  obtain ⟨η, _, _, B₀, hB₀⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hτ0
  obtain ⟨B', e, hB', he⟩ := Submodule.exists_basis_extension_of_trace_mul
    (b := b) (B := B₀) (τ := τᵣ) h𝔤 hb hB₀
  let B₁ : Module.Basis η ℝ (selfAdjoint A) := B'
  obtain ⟨α₁, hα₁, ν₁, ϱ₁, H1⟩ :=
    exists_pow_mul_repr_fderiv_structureNewCoordC_eq_mulVec_of_layer (ι := ι) B₁ hL
  obtain ⟨α₂, hα₂, ρ, -, M, -, ν₂, H2⟩ :=
    exists_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  refine ⟨min α₁ α₂, lt_min hα₁ hα₂, max ν₁ ν₂, max ϱ₁ (2 * (Fintype.card ι + 1) * L),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Q hQ P _ S hS Y hY X hX j c ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαα
  have hcl : IsClosed (Submodule.span ℂ (𝔤 : Set A) : Set A) :=
    Submodule.isClosed_of_finiteDimensional _
  have hu : ∀ u : unitary A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A),
      (u : A) * n * star (u : A) ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun u n hn ↦ Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hn
  have hl : ∀ a : A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A), ⁅a, n⁆ ∈ Submodule.span ℂ (𝔤 : Set A) :=
    fun a n hn ↦ Submodule.lie_mem_of_unitary_conj_mem hcl hu a hn
  have hz := ((H2 N K Mc hN.2 ϱ Ω hΩ hϱ.2 W α hα hαα.2 hW P S hS).2.2.2 _ hl
    (fun g n hn ↦ Submodule.units_conj_mem_of_unitary hcl hl hu g hn) Y hY).2.1 j c
  have hr := fun i ↦ H1 N K Mc hN.1 ϱ Ω hΩ hϱ.1 W α hα hαα.1 hW _ rfl S Y (⟨j, c⟩, e i)
  dsimp only at hz hr
  obtain ⟨z, hzd⟩ : ∃ z, z = fderiv ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 Y j c :=
    ⟨_, rfl⟩
  rw [← hzd] at hz hr ⊢
  have htb : ∀ i j, τ ((b i : A) * b j) = τ ((b j : A) * b i) := fun i j ↦ htr (b i) (b j)
  have hco : ∀ {y : A}, y ∈ Submodule.span ℂ (𝔤 : Set A) → ∀ i,
      B₁.ofSelfAdjoint.repr y (e i) = τ ((b i : A) * y) := fun hy i ↦ by
    rw [Module.Basis.ofSelfAdjoint_repr_eq_extend b τ htb hb B₁ e he hy, e.injective.extend_apply]
  have hco0 : ∀ {y : A}, y ∈ Submodule.span ℂ (𝔤 : Set A) → ∀ i ∉ Set.range e,
      B₁.ofSelfAdjoint.repr y i = 0 := fun hy i hi ↦ by
    rw [Module.Basis.ofSelfAdjoint_repr_eq_extend b τ htb hb B₁ e he hy,
      Function.extend_apply' _ _ _ hi, Pi.zero_apply]
  -- the entries of the averages in the two bases
  have hbe (i : κ) : B₁ (e i) = Submodule.inclusion h𝔤 (b i) := Subtype.ext (he i)
  have hrepr (x : selfAdjoint A) (i : κ) : B₁.repr x (e i) = τᵣ ((b i : A) * x) :=
    (selfAdjoint.repr_eq_trace_mul B₁ hB' x (e i)).trans
      (congrArg (fun y : A ↦ τᵣ (y * x)) (he i))
  have hrow : ∀ i, τ ((b i : A) * z) = τ ((b i : A) * X j c) := fun i ↦ by
    have h1 := hX ⟨j, c⟩ i
    have h2 := hr i
    rw [hco hz] at h2
    refine mul_left_cancel₀ (pow_ne_zero (Fintype.card ι * (K - (j : ℕ)))
      (Nat.cast_ne_zero.2 (NeZero.ne L))) (h2.trans (Eq.trans ?_ h1))
    simp only [mulVec, dotProduct]
    symm
    refine Fintype.sum_of_injective
      (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (p.1, e p.2)) (fun p q h ↦ ?_) _ _
      (fun r hr ↦ ?_) fun p ↦ ?_
    · have h3 := congrArg Prod.fst h
      exact Prod.ext h3 (e.injective (congrArg Prod.snd h))
    · rw [hco0 (hY _) r.2 fun ⟨i', hi'⟩ ↦ hr ⟨(r.1, i'), Prod.ext rfl hi'⟩, mul_zero]
    · rw [hco (hY _), hQ]
      simp only [of_apply, LinearMap.toMatrix_apply, levelBasis_repr_apply, levelBasis_apply, hbe,
        hrepr]
  rw [← PositiveLinearMap.sum_map_mul_smul_of_mem_span (b := b) h𝔤 htb hb hz]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hrow]

open scoped Matrix.Norms.L2Operator in
/-- **The completed lift of the constrained minimiser on a colour subspace, every `L ≥ 2`**
(T. Bałaban, CMP 102 (1985), 277, (45), (46), p. 285): `𝔤` is a real subspace of the self-adjoint
elements invariant under the conjugations. There are `δ₀ > 0`, `η₁ > 0`, `α_* > 0`, `ϱ_*`, `ν_*`,
all bound before the volume, the depth, the domain sequence and the background, such that at every
background of the class of (14), p. 280, `α ≤ α_*`, there is an operator `H` from the `A`-valued
data on the retained rows to the fields with these properties. Its trace coordinates along `𝔤` are
`M₀ c(X)`, with `M₀` the matrix of the constrained minimiser of the pulled form on `𝔤`-valued
fields; for data `X` with values in the complex span of `𝔤` it is the lift
`H X = ∑_i (M₀ c(X))(·, i) b_i` of `exists_minimizer_lift_norm_le_subrepresentation`; `‖H‖ ≤ η₁`;
it commutes with the star; the averages of `H X` are `X` for EVERY datum `X`; and its kernel decays
exponentially from the rows. The print has the lift on `𝔤`-valued data only, where the two agree. -/
theorem exists_completedLift_norm_le_subrepresentation [Nontrivial A] [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ δ₀ η₁ αs ϱs : ℝ, ∃ νs : ℕ, 0 < δ₀ ∧ 0 < η₁ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
      (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
      (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
        d.1) ^ 2) (fun _ ↦ sq_nonneg _)
    let cr := fun (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
      (q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ) ↦ τ ((b q.2 : A) * X q.1.1 q.1.2)
    ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X (p : ((ι → ZMod (towerSize L N K)) × ι) × κ),
        τ ((b p.2 : A) * ScaledSup.toFun (Hl X) ⟨p.1.1, p.1.2⟩) = (M₀ *ᵥ cr X) p) ∧
      (∀ X, (∀ j c, X j c ∈ Submodule.span ℂ (𝔤 : Set A)) → ∀ l,
        ScaledSup.toFun (Hl X) l = ∑ i, (M₀ *ᵥ cr X) ((l.site, l.dir), i) • (b i : A)) ∧
      ‖Hl‖ ≤ η₁ ∧ (∀ X, ScaledSup.toFun (Hl (star X)) = star (ScaledSup.toFun (Hl X))) ∧
      (∀ (X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (Hl X) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (Hl X) l)) c.1 : A) = X j c) ∧
      ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (Hl fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          η₁ * Real.exp (-(δ₀ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
  obtain ⟨η, _, _, B₀, hB₀⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hτ0
  -- the lifts at `𝔤` and at all self-adjoint elements
  obtain ⟨δ₁, η₁, α₁, ϱ₁, ν₁, hδ₁, hη₁, hα₁, H1⟩ :=
    exists_minimizer_lift_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨δ₂, η₂, α₂, ϱ₂, ν₂, hδ₂, hη₂, hα₂, H2⟩ :=
    exists_minimizer_lift_norm_le_subrepresentation (ι := ι) (𝔤 := selfAdjoint.submodule ℝ A)
      B₀ τ htr hB₀ le_rfl hτ0 hL ha
  obtain ⟨α₃, hα₃, ν₃, ϱ₃, H3⟩ :=
    exists_fderiv_structureNewCoordC_eq_sum_of_mulVec_eq_subrepresentation (ι := ι) b τ htr hb h𝔤
      hτ0 hL
  obtain ⟨α₄, hα₄, ν₄, ϱ₄, H4⟩ :=
    exists_fderiv_structureNewCoordC_eq_sum_of_mulVec_eq_subrepresentation (ι := ι)
      (𝔤 := selfAdjoint.submodule ℝ A) B₀ τ htr hB₀ le_rfl hτ0 hL
  obtain ⟨α₅, hα₅, ν₅, ϱ₅, H5⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  obtain ⟨α₆, hα₆, ρ, -, M, -, ν₆, H6⟩ :=
    exists_structureNewCoordC_mem_of_layer (ι := ι) (A := A) hL
  -- the trace projections
  have hf := PositiveLinearMap.eq_zero_of_map_star_mul_self_of_trace htr hτ0
  obtain ⟨π, hπ, hπfix, hπmem, hπco, hπstar, hπu⟩ :=
    Submodule.IsUnitaryConjInvariant.exists_traceProjection (b := b) hf h𝔤 htr hb
  obtain ⟨π', hπ', hπfix', -, -, -, -⟩ :=
    Submodule.IsUnitaryConjInvariant.exists_traceProjection (𝔤 := selfAdjoint.submodule ℝ A)
      (b := B₀) hf le_rfl htr hB₀
  have hall : ∀ z : A, z ∈ Submodule.span ℂ ((selfAdjoint.submodule ℝ A : Submodule ℝ A) : Set A) :=
    fun z ↦ by
      rw [← realPart_add_I_smul_imaginaryPart z]
      exact Submodule.add_mem _ (Submodule.subset_span (realPart z).2)
        (Submodule.smul_mem _ _ (Submodule.subset_span (imaginaryPart z).2))
  obtain ⟨T, hT⟩ : ∃ T : A →L[ℂ] A, T = ContinuousLinearMap.id ℂ A - π := ⟨_, rfl⟩
  have hTa : ∀ z, T z = z - π z := fun z ↦ by
    rw [hT, _root_.sub_apply, ContinuousLinearMap.id_apply]
  have hTπ : ∀ z, π (T z) = 0 := fun z ↦ by rw [hTa, map_sub, hπfix _ (hπmem z), sub_self]
  have hTu : ∀ (u : unitary A) (z : A), T (u * z * star (u : A)) = u * T z * star (u : A) :=
    fun u z ↦ by rw [hTa, hTa, hπu, mul_sub, sub_mul]
  have hTs : ∀ z, T (star z) = star (T z) := fun z ↦ by rw [hTa, hTa, hπstar, star_sub]
  have hTc : ∀ i z, τ ((b i : A) * T z) = 0 := fun i z ↦ by
    rw [hTa, mul_sub, map_sub, hπco, sub_self]
  -- the kernel of `π` is an ideal
  obtain ⟨𝔫, h𝔫⟩ : ∃ 𝔫 : Submodule ℂ A, ∀ z, z ∈ 𝔫 ↔ π z = 0 :=
    ⟨LinearMap.ker (π : A →ₗ[ℂ] A), fun _ ↦ LinearMap.mem_ker⟩
  have hncl : IsClosed (𝔫 : Set A) := Submodule.isClosed_of_finiteDimensional _
  have hnu : ∀ u : unitary A, ∀ n ∈ 𝔫, (u : A) * n * star (u : A) ∈ 𝔫 := fun u n hn ↦ by
    rw [h𝔫] at hn ⊢
    rw [hπu, hn, mul_zero, zero_mul]
  have hnl : ∀ a : A, ∀ n ∈ 𝔫, ⁅a, n⁆ ∈ 𝔫 := fun a n hn ↦
    Submodule.lie_mem_of_unitary_conj_mem hncl hnu a hn
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = η₁ + ‖T‖ * (η₂ * ‖T‖) + 1 := ⟨_, rfl⟩
  have hE1 : η₁ ≤ E := by
    rw [hE]
    have : 0 ≤ ‖T‖ * (η₂ * ‖T‖) := by positivity
    linarith
  refine ⟨min δ₁ δ₂, E, min (min α₁ α₂) (min (min α₃ α₄) (min α₅ α₆)),
    max (max ϱ₁ ϱ₂) (max (max ϱ₃ ϱ₄) (max ϱ₅ (2 * (Fintype.card ι + 1) * L))),
    max (max ν₁ ν₂) (max (max ν₃ ν₄) (max ν₅ ν₆)), lt_min hδ₁ hδ₂, by rw [hE]; positivity,
    lt_min (lt_min hα₁ hα₂) (lt_min (lt_min hα₃ hα₄) (lt_min hα₅ hα₆)),
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW Q hQ ↦ ?_⟩
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  obtain ⟨H₁, hH₁, hn₁, hs₁, hQ₁, -, -, hk₁⟩ :=
    H1 N K Mc hN.1.1 ϱ Ω hΩ hϱ.1.1 W α hα hαs.1.1 hW Q hQ
  obtain ⟨H₂, -, hn₂, hs₂, hQ₂, -, -, hk₂⟩ :=
    H2 N K Mc hN.1.2 ϱ Ω hΩ hϱ.1.2 W α hα hαs.1.2 hW _ rfl
  intro Q' H D R Sπ Δπ Tπ M₀ S cr
  have hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l := fun l ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l
  -- the two factors `1 - π`
  obtain ⟨G, hG, hGn⟩ := exists_clm_toFun_eq_apply_of_unitary_conj
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
    (w := fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
    (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
    (w' := fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
      d.1) ^ 2) (fun _ ↦ sq_nonneg _) T hTu
  obtain ⟨Gd, hGd⟩ : ∃ Gd : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A), ∀ X j c, Gd X j c = T (X j c) :=
    ⟨ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun c ↦
      T.comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : retainedBonds L N K Ω j ↦ A) c).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun j ↦ retainedBonds L N K Ω j → A) j)),
      fun _ _ _ ↦ rfl⟩
  have hGdn : ‖Gd‖ ≤ ‖T‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun X ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
    rw [hGd]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (X j) c).trans (norm_le_pi_norm X j)) (norm_nonneg T))
  obtain ⟨Hl, hHl⟩ : ∃ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      ∀ X, Hl X = H₁ X + G (H₂ (Gd X)) :=
    ⟨H₁ + G.comp (H₂.comp Gd), fun _ ↦ rfl⟩
  have hHl' : ∀ X l, ScaledSup.toFun (Hl X) l =
      ScaledSup.toFun (H₁ X) l + T (ScaledSup.toFun (H₂ (Gd X)) l) := fun X l ↦ by
    rw [hHl, ScaledSup.toFun_add, Pi.add_apply]
    exact congrArg (_ + ·) (hG _ l)
  have hon : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0 :=
    PositiveLinearMap.map_mul_eq_ite_of_re (b := b) h𝔤 (fun i j ↦ htr (b i) (b j)) hb
  have hmem₁ : ∀ X l, ScaledSup.toFun (H₁ X) l ∈ Submodule.span ℂ (𝔤 : Set A) := fun X l ↦ by
    rw [hH₁]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (b i).2)
  -- the averages
  have hP₁ : ∀ X j c, fderiv ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 (H₁ X) j c =
        π (X j c) := fun X j c ↦ by
    rw [hπ]
    exact H3 N K Mc hN.2.1.1 ϱ Ω hΩ hϱ.2.1.1 W α hα hαs.2.1.1 hWp Q hQ S hSw (H₁ X) (hmem₁ X) X
      (hQ₁ X) j c
  have hP₂ : ∀ X j c, fderiv ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 (H₂ X) j c =
        X j c := fun X j c ↦
    (H4 N K Mc hN.2.1.2 ϱ Ω hΩ hϱ.2.1.2 W α hα hαs.2.1.2 hWp _ rfl S hSw (H₂ X) (fun l ↦ hall _) X
      (hQ₂ X) j c).trans ((hπ' _).symm.trans (hπfix' _ (hall _)))
  have hideal := (H6 N K Mc hN.2.2.2 ϱ Ω hΩ hϱ.2.2.2 W α hα hαs.2.2.2 hWp _ S hSw).2.2.2
  have hP₃ : ∀ X j c, fderiv ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0
        (G (H₂ (Gd X))) j c = T (X j c) := fun X j c ↦ by
    obtain ⟨Φ', hΦ'⟩ : ∃ Φ', Φ' = fderiv ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)) 0 := ⟨_, rfl⟩
    rw [← hΦ'] at hP₂ hideal ⊢
    -- the part along `𝔤` and the part along the complement
    obtain ⟨V, hV⟩ : ∃ V : ScaledSup S, V = H₂ (Gd X) - G (H₂ (Gd X)) := ⟨_, rfl⟩
    have hVl : ∀ l, ScaledSup.toFun V l ∈ Submodule.span ℂ (𝔤 : Set A) := fun l ↦ by
      have h1 : ScaledSup.toFun V l = π (ScaledSup.toFun (H₂ (Gd X)) l) := by
        rw [hV, ScaledSup.toFun_sub, Pi.sub_apply]
        refine (congrArg (_ - ·) (hG _ l)).trans ?_
        rw [hTa, sub_sub_cancel]
      rw [h1]
      exact hπmem _
    have hcl : IsClosed (Submodule.span ℂ (𝔤 : Set A) : Set A) :=
      Submodule.isClosed_of_finiteDimensional _
    have hu : ∀ u : unitary A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A),
        (u : A) * n * star (u : A) ∈ Submodule.span ℂ (𝔤 : Set A) :=
      fun u n hn ↦ Submodule.IsUnitaryConjInvariant.unitary_conj_mem_span u hn
    have hl : ∀ a : A, ∀ n ∈ Submodule.span ℂ (𝔤 : Set A),
        ⁅a, n⁆ ∈ Submodule.span ℂ (𝔤 : Set A) :=
      fun a n hn ↦ Submodule.lie_mem_of_unitary_conj_mem hcl hu a hn
    have h1 := (hideal _ hl (fun g n hn ↦ Submodule.units_conj_mem_of_unitary hcl hl hu g hn) V
      hVl).2.1 j c
    have h2 := (hideal 𝔫 hnl (fun g n hn ↦ Submodule.units_conj_mem_of_unitary hncl hnl hnu g hn)
      (G (H₂ (Gd X))) (fun l ↦ (h𝔫 _).2 ((congrArg π (hG _ l)).trans (hTπ _)))).2.1 j c
    have h3 : Φ' V j c = T (X j c) - Φ' (G (H₂ (Gd X))) j c := by
      rw [hV, map_sub, Pi.sub_apply, Pi.sub_apply, hP₂, hGd]
    rw [h3] at h1
    have h4 : π (T (X j c) - Φ' (G (H₂ (Gd X))) j c) = 0 := by
      rw [map_sub, hTπ, (h𝔫 _).1 h2, sub_zero]
    have h5 := (hπfix _ h1).symm.trans h4
    exact (sub_eq_zero.1 h5).symm
  have hkmin : ∀ {δ' : ℝ} (_ : min δ₁ δ₂ ≤ δ') (x y : ι → ZMod (towerSize L N K)),
      Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) K Ω x y)) ≤
        Real.exp (-(min δ₁ δ₂ * layerDist 𝕋 (L : ℝ) K Ω x y)) := fun h x y ↦
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h
      (layerDist_nonneg (Nat.cast_nonneg L) _ _)))
  refine ⟨Hl, fun X p ↦ ?_, fun X hX l ↦ ?_, ?_, fun X ↦ funext fun l ↦ ?_, fun X j c ↦ ?_,
    fun p w l ↦ ?_⟩
  · rw [hHl', mul_add, map_add, hTc, add_zero, hH₁]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, smul_eq_mul, hon, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rfl
  · have h1 : Gd X = 0 := funext fun j ↦ funext fun c ↦ by
      rw [hGd, hTa, hπfix _ (hX j c), sub_self]
      rfl
    rw [hHl', h1, map_zero, ScaledSup.toFun_zero, Pi.zero_apply, map_zero, add_zero, hH₁]
  · refine ContinuousLinearMap.opNorm_le_bound _ (hη₁.trans hE1) fun X ↦ ?_
    have h1 : ‖G (H₂ (Gd X))‖ ≤ ‖T‖ * (η₂ * (‖T‖ * ‖X‖)) :=
      (G.le_opNorm _).trans (mul_le_mul hGn ((H₂.le_opNorm _).trans (mul_le_mul hn₂
        ((Gd.le_opNorm _).trans (mul_le_mul_of_nonneg_right hGdn (norm_nonneg X)))
          (norm_nonneg _) hη₂)) (norm_nonneg _) (norm_nonneg T))
    rw [hHl]
    calc ‖H₁ X + G (H₂ (Gd X))‖ ≤ η₁ * ‖X‖ + ‖T‖ * (η₂ * (‖T‖ * ‖X‖)) :=
          (norm_add_le _ _).trans (add_le_add ((H₁.le_opNorm _).trans
            (mul_le_mul_of_nonneg_right hn₁ (norm_nonneg X))) h1)
      _ = (η₁ + ‖T‖ * (η₂ * ‖T‖)) * ‖X‖ := by ring
      _ ≤ E * ‖X‖ := mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (norm_nonneg X)
  · have h1 : Gd (star X) = star (Gd X) := funext fun j ↦ funext fun c ↦ by
      rw [hGd, Pi.star_apply, Pi.star_apply, hTs, Pi.star_apply, Pi.star_apply, hGd]
    rw [hHl', h1, hs₁, hs₂, Pi.star_apply, Pi.star_apply, hTs, Pi.star_apply, hHl', star_add]
  · have h1 := congrFun (congrFun (H5 N K Mc hN.2.2.1 ϱ Ω hΩ hϱ.2.2.1 W α hα hαs.2.2.1 hWp _ S
      (Hl X)) j) c
    refine h1.symm.trans ?_
    rw [hHl, map_add, Pi.add_apply, Pi.add_apply, hP₁, hP₃, hTa, add_sub_cancel]
  · obtain ⟨X, hXd⟩ : ∃ X : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A, X = fun j c ↦
      (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩ := ⟨_, rfl⟩
    have h1 : Gd X = fun j c ↦
        (Pi.single p (T w) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩ :=
      funext fun j ↦ funext fun c ↦ by
        rw [hGd, hXd]
        exact (Pi.apply_single (fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ T)
          (fun _ ↦ map_zero T) p w ⟨j, c⟩)
    have h2 := hk₁ p w l
    have h3 := hk₂ p (T w) l
    rw [← hXd] at h2 ⊢
    rw [← h1] at h3
    rw [hHl']
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Real.exp (-(min δ₁ δ₂ * layerDist 𝕋 (L : ℝ) K Ω
        (layerCorner L K Ω l.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) := ⟨_, rfl⟩
    have hd0 : 0 ≤ d := by rw [hd]; exact (Real.exp_pos _).le
    have hm : 0 ≤ ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by positivity
    rw [← hd]
    calc ‖ScaledSup.toFun (H₁ X) l + T (ScaledSup.toFun (H₂ (Gd X)) l)‖ ≤
          η₁ * d * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ +
            ‖T‖ * (η₂ * d * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * (‖T‖ * ‖w‖)) := by
          refine (norm_add_le _ _).trans (add_le_add (h2.trans ?_)
            ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (norm_nonneg T))))
          · have := hkmin (min_le_left δ₁ δ₂) (layerCorner L K Ω l.site)
              (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                towerCorner L N K p.1 p.2.1.site
              else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
            rw [hd]
            gcongr
          · have := hkmin (min_le_right δ₁ δ₂) (layerCorner L K Ω l.site)
              (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                towerCorner L N K p.1 p.2.1.site
              else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
            have h4 := T.le_opNorm w
            rw [hd]
            gcongr
      _ = (η₁ + ‖T‖ * (η₂ * ‖T‖)) * (d * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) := by ring
      _ ≤ E * (d * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) :=
          mul_le_mul_of_nonneg_right (by rw [hE]; linarith) (by positivity)
      _ = E * d * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by ring

end LatticeGauge.Multiscale
