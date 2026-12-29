/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.SelfAdjointSpan
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TraceBasisMatrix
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariant
public import GibbsMeasure.Model.LatticeGauge.RetainedRowMatrixBackground

/-!
# The derivative on the retained rows in subspace coordinates

The real and imaginary parts of the input pass through the same tower. Preservation
of the real subspace ensures that synthesis reconstructs the derivative itself.
The level-bond rows carry the volume factor of the corresponding block.
-/

@[expose] public section

open Finset Matrix ComplexStarModule

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

omit [DecidableEq κ] in
/-- Every matrix from retained data to fine fields has a unique continuous linear
realisation by trace analysis and colour synthesis. The row sets may depend on the
level. This also applies when the colours span only a proper subspace of the fibre. -/
theorem existsUnique_toFun_eq_sum_mulVec_trace_smul [FiniteDimensional ℂ A]
    {J X P : Type*} [Fintype J] [Fintype X] [Fintype P]
    {R : J → Type*} [∀ j, Fintype (R j)] (S : ScaledSupData ℂ X P A)
    (u : κ → A) (τ : A →ₗ[ℂ] ℂ) (M : Matrix (X × κ) ((Σ j, R j) × κ) ℂ) :
    ∃! H : ((j : J) → R j → A) →L[ℂ] ScaledSup S, ∀ w x,
      ScaledSup.toFun (H w) x = ∑ i, (M *ᵥ fun q : (Σ j, R j) × κ ↦
        τ (u q.2 * w q.1.1 q.1.2)) (x, i) • u i := by
  let T : ((j : J) → R j → A) →ₗ[ℂ] (Σ j, R j) × κ → ℂ :=
    { toFun := fun w q ↦ τ (u q.2 * w q.1.1 q.1.2)
      map_add' := by
        intro w z
        funext q
        simp only [Pi.add_apply, mul_add, map_add]
      map_smul' := by
        intro c w
        funext q
        simp only [Pi.smul_apply, mul_smul_comm, map_smul, RingHom.id_apply] }
  let B : (X × κ → ℂ) →ₗ[ℂ] X → A :=
    { toFun := fun z x ↦ ∑ i, z (x, i) • u i
      map_add' := by
        intro w z
        funext x
        simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := by
        intro c z
        funext x
        simp only [Pi.smul_apply, RingHom.id_apply, smul_sum, smul_assoc] }
  refine ⟨(ScaledSup.equiv S).symm.toContinuousLinearMap.comp
    (B.comp (M.mulVecLin.comp T)).toContinuousLinearMap, fun w x ↦ rfl, fun H hH ↦ ?_⟩
  apply ContinuousLinearMap.ext
  intro w
  exact (ScaledSup.equiv S).injective (funext (hH w))

/-- Synthesis of the retained derivative from the level-bond matrix in the restricted
colours. No extension of the basis or of the trace pairing is required. -/
theorem exists_pow_smul_fderiv_structureNewCoordC_eq_sum [FiniteDimensional ℂ A]
    {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤) (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    {τ : A →L[ℝ] ℝ} (hb : ∀ i j, τ ((b i : A) * b j) = if i = j then 1 else 0)
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱ₀ ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      (∀ i Y, (∀ l, (Y l : A) ∈ 𝔤) → ∀ c,
        (towerBlockSumAverage contourFamily W i Y c : A) ∈ 𝔤) →
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦
        (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          τ ((b r.2 : A) * (towerBlockSumAverage contourFamily W (K - r.1.1.1.1)
            (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
            ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)) : ℝ) : ℂ)) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A) (B : ScaledSup S),
      (∀ l, ScaledSup.toFun B l ∈ Submodule.span ℂ (𝔤 : Set A)) →
      ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
        let v := fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          (τ ((b p.2 : A) * (ℜ (ScaledSup.toFun B ⟨p.1.1, p.1.2⟩) : A)) : ℂ) +
          Complex.I * (τ ((b p.2 : A) * (ℑ (ScaledSup.toFun B ⟨p.1.1, p.1.2⟩) : A)) : ℂ)
        (L : ℂ) ^ (Fintype.card ι * (K - (j : ℕ))) •
            fderiv ℂ (fun Z : ScaledSup S ↦
              structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z))
              0 B j c =
          ∑ i, (Qb *ᵥ v) (retainedLevelBond hΩ j c, i) • (b i : A) := by
  obtain ⟨α₀, hα₀, ν₁, ϱ₀, HF⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, ν₁, ϱ₀, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW hQ Qb hQb P _ S B hB j c ↦ ?_⟩
  intro v
  let T := towerBlockSumAverage contourFamily W j
  let M := Matrix.of (fun (r : levelCoordIndex ι κ L N j) (p : levelCoordIndex ι κ L N K) ↦
    τ ((b r.2 : A) * (T (Pi.single p.1 (Submodule.inclusion h𝔤 (b p.2))) r.1 : A)))
  let d := Fintype.card ι * (K - (j : ℕ))
  have hrow (i : κ) (p : levelCoordIndex ι κ L N K) :
      Qb (retainedLevelBond hΩ j c, i) ((p.1.site, p.1.dir), p.2) =
        (L : ℂ) ^ d * (M (c.1, i) p : ℂ) := by
    let f (k : ℕ) := τ ((b i : A) * (towerBlockSumAverage contourFamily W k
      (Pi.single p.1 (Submodule.inclusion h𝔤 (b p.2)))
      ⟨towerIndex L N K k (towerCorner L N K j c.1.site), c.1.dir⟩ : A))
    have hj : (j : ℕ) ≤ K := Nat.le_of_lt_succ j.2
    have e : f (K - (K - j)) = f j := congrArg f (Nat.sub_sub_self hj)
    simp only [f, towerIndex_towerCorner hj] at e
    rw [hQb]
    simp only [retainedLevelBond, Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast, d, M, T]
    exact congrArg (fun x : ℝ ↦ (L : ℂ) ^ d * (x : ℂ)) e
  let R := fun l ↦ ℜ (ScaledSup.toFun B l)
  let I := fun l ↦ ℑ (ScaledSup.toFun B l)
  let w := fun Y : FineField ι A L N K ↦ fun p : levelCoordIndex ι κ L N K ↦
    τ ((b p.2 : A) * (Y p.1 : A))
  have hmul (i : κ) : (Qb *ᵥ v) (retainedLevelBond hΩ j c, i) =
      (L : ℂ) ^ d * (((M *ᵥ w R) (c.1, i) : ℂ) + Complex.I * ((M *ᵥ w I) (c.1, i) : ℂ)) := by
    rw [mulVec, dotProduct, ← (LatticeLink.equivProd.prodCongr (Equiv.refl κ)).sum_comp]
    simp only [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change Qb _ ((p.1.site, p.1.dir), p.2) * ((w R p : ℂ) + Complex.I * (w I p : ℂ)) = _
    rw [hrow]
    ring
  have he (Y : FineField ι A L N K) (hY : ∀ l, (Y l : A) ∈ 𝔤) :
      ∑ i, ((M *ᵥ w Y) (c.1, i) : ℂ) • (b i : A) = (T Y c.1 : A) := by
    simp only [Complex.coe_smul]
    exact (Submodule.mem_iff_sum_mulVec_trace_smul_eq (τ := τ.toLinearMap) hb h𝔤 T hY c.1).1
      (hQ j Y hY c.1)
  have hm := fun l ↦ (Submodule.mem_span_complex_iff_of_selfAdjoint h𝔤).1 (hB l)
  rw [HF N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW P S B]
  simp only [hmul, mul_smul, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum,
    he R (fun l ↦ (hm l).1), he I (fun l ↦ (hm l).2)]
  rfl

end LatticeGauge.Multiscale
