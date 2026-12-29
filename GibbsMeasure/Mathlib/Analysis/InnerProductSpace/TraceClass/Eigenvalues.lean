/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.Powers
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.AdjointCompSelf
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TraceClass.Gram
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap

/-!
# Eigenvectors of compact self-adjoint operators, power sums of positive trace-class operators

For bounded operators on Hilbert spaces:

* `ContinuousLinearMap.isCompactOperator_of_tsum_enorm_apply_sq_ne_top`: an operator `S` with
  `∑ᵢ ‖S bᵢ‖² < ∞` in one Hilbert basis `b` (a Hilbert–Schmidt operator) is compact;
* `ContinuousLinearMap.IsCompactOperator.exists_hilbertBasis_hasEigenvector` (**the
  Hilbert–Schmidt theorem**, [RS, Theorem VI.16]): a compact self-adjoint operator has a Hilbert
  basis of eigenvectors with real eigenvalues tending to `0`;
* `ContinuousLinearMap.approximationNumber_pow_of_nonneg`: for a positive compact `T` and
  `p ≥ 1`, `sⱼ(T^p) = sⱼ(T)^p`, where `sⱼ = aⱼ` are the singular values
  (`ContinuousLinearMap.approximationNumber`);
* `ContinuousLinearMap.tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow`: for a
  positive `T` of finite trace `Tr T = ∑ᵢ ⟪bᵢ, T bᵢ⟫` in one Hilbert basis, `(sₙ(T)^p)ₙ` is
  summable and `Tr T^p = ∑ₙ sₙ(T)^p` for every `p ≥ 1`, in the same basis;
* `ContinuousLinearMap.exists_tsum_pow_eq_tsum_enorm_inner_pow_apply`: the same as a nonnegative
  summable family `l : ℕ → ℝ`, `l = (sₙ(T))ₙ`, with `Tr T^p = ∑ₙ lₙ^p` for every `p ≥ 1`;
* `ContinuousLinearMap.exists_tsum_inner_pow_eq_tsum_pow_of_eq_comp_adjoint`: for a Gram
  operator `K = T T†` with `T` Hilbert–Schmidt and any bounded `Y`, one nonnegative summable family
  `l` with `Tr (Y K Y† K)^p = ∑ₙ lₙ^p` for every `p ≥ 1`: the singular values of `A A†`,
  `A = T† Y T`.

The singular values of a positive compact operator are its nonzero eigenvalues repeated with their
multiplicities in decreasing order, followed by zeros [Si, Chapter 1]. That identification is not
proved here: the trace formulas use the singular values only through their power sums.

## Implementation notes

With `R = √T` (`CFC.sqrt`), `T = R† R`, `R` is Hilbert–Schmidt when `Tr T < ∞`, and
`sₙ(T^p) = sₙ(R)^{2p}` (`ContinuousLinearMap.approximationNumber_adjoint_comp_self_pow`); the
trace of the positive operator `T^p` is its Schatten `1`-norm
(`ContinuousLinearMap.tsum_enorm_inner_apply_eq_eSchattenNorm_one`). No eigenvector basis is used
for the trace formulas.

Searched at the pinned Mathlib and in this library: Mathlib has the orthogonality of the
eigenspaces of a symmetric operator (`LinearMap.IsSymmetric.orthogonalFamily_eigenspaces`) and the
triviality of the orthogonal complement of their sum for a compact one
(`ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot`), but no Hilbert basis of
eigenvectors and no Hilbert basis collected from Hilbert bases of orthogonal summands; its
`LinearMap.singularValues` are finite dimensional. That a Hilbert–Schmidt operator is compact is
the composition of `ContinuousLinearMap.tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top`
and `ContinuousLinearMap.isCompactOperator_of_tendsto_approximationNumber`.

## Provenance

The name and the statement of `IsCompactOperator.exists_hilbertBasis_hasEigenvector` are those of
mathlib4 PR #44525 by T. J. Heeringa (Apache 2.0; head `08e1695`, file
`Mathlib/Analysis/InnerProductSpace/Schatten.lean`), where the statement has no proof, is over
`ℂ`, and binds the index type in a universe unrelated to that of the space, in which form it does
not hold in general (the index of a Hilbert basis has the cardinality of the Hilbert dimension).
Here the index type lies in the universe of the space and the field is any `RCLike` field; the
proof is new. Delete the statement here when a proved version lands in Mathlib.

## References

* [RS] M. Reed, B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Theorem VI.16.
* [Si] B. Simon, *Trace Ideals and Their Applications*, Chapter 1.
-/

@[expose] public section

universe u

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace ContinuousLinearMap

section RCLike

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- **A Hilbert–Schmidt operator is compact**: if `∑ᵢ ‖S bᵢ‖² < ∞` in one Hilbert basis `b`,
then `S` is compact. -/
theorem isCompactOperator_of_tsum_enorm_apply_sq_ne_top (b : HilbertBasis ι 𝕜 E)
    {S : E →L[𝕜] F} (hS : ∑' i, ‖S (b i)‖ₑ ^ 2 ≠ ∞) : IsCompactOperator S :=
  isCompactOperator_of_tendsto_approximationNumber
    (tendsto_approximationNumber_of_tsum_enorm_apply_sq_ne_top b hS)

/-- **The Hilbert–Schmidt theorem** ([RS, Theorem VI.16]): a compact self-adjoint operator `T`
on a Hilbert space `H` has a Hilbert basis `b` of eigenvectors, `T bᵢ = μᵢ bᵢ`, with real
eigenvalues `μᵢ → 0` along the cofinite filter. The index type lies in the universe of `H`; the
basis is the union of Hilbert bases of the eigenspaces. -/
theorem IsCompactOperator.exists_hilbertBasis_hasEigenvector {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H}
    (hTc : IsCompactOperator T) (hTa : IsSelfAdjoint T) :
    ∃ (ι : Type u) (b : HilbertBasis ι 𝕜 H) (μ : ι → ℝ),
      (∀ i, Module.End.HasEigenvector (T : Module.End 𝕜 H) (μ i : 𝕜) (b i)) ∧
      Tendsto μ cofinite (𝓝 0) := by
  classical
  have hS : (T : H →ₗ[𝕜] H).IsSymmetric := hTa.isSymmetric
  have hc : ∀ c : 𝕜, CompleteSpace (Module.End.eigenspace (T : Module.End 𝕜 H) c) := fun c ↦
    (isClosed_eigenspace T c).completeSpace_coe
  choose s v _ using fun c : 𝕜 ↦
    exists_hilbertBasis 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) c)
  obtain ⟨w, hw, hwT, hsp⟩ : ∃ w : Set H, Orthonormal 𝕜 ((↑) : w → H) ∧
      (∀ x ∈ w, ∃ c : 𝕜, x ∈ Module.End.eigenspace (T : Module.End 𝕜 H) c) ∧
      (Submodule.span 𝕜 w)ᗮ = ⊥ := by
    have hf : Orthonormal 𝕜 (fun a : Σ c : 𝕜, s c ↦ (v a.1 a.2 : H)) :=
      hS.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal fun c ↦ (v c).orthonormal
    refine ⟨Set.range (fun a : Σ c : 𝕜, s c ↦ (v a.1 a.2 : H)),
      (orthonormal_subtype_range hf.linearIndependent.injective).2 hf, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨a.1, (v a.1 a.2).2⟩
    · refine (Submodule.eq_bot_iff _).2 fun x hx ↦ ?_
      have hx' : ∀ (c : 𝕜) (i : s c), ⟪x, (v c i : H)⟫_𝕜 = 0 := fun c i ↦
        (Submodule.mem_orthogonal' _ x).1 hx _ (Submodule.subset_span ⟨⟨c, i⟩, rfl⟩)
      have hmem : x ∈ (⨆ c, Module.End.eigenspace (T : Module.End 𝕜 H) c)ᗮ := by
        rw [← Submodule.iInf_orthogonal, Submodule.mem_iInf]
        intro c
        rw [Submodule.mem_orthogonal']
        intro u hu
        have hd : Dense ((Submodule.span 𝕜 (Set.range (v c)) :
            Submodule 𝕜 (Module.End.eigenspace (T : Module.End 𝕜 H) c)) :
              Set (Module.End.eigenspace (T : Module.End 𝕜 H) c)) :=
          Submodule.dense_iff_topologicalClosure_eq_top.2 (v c).dense_span
        have hL : (innerSL 𝕜 x).comp (Module.End.eigenspace (T : Module.End 𝕜 H) c).subtypeL =
            0 := by
          refine ext_on hd ?_
          rintro _ ⟨i, rfl⟩
          rw [comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply, zero_apply]
          exact hx' c i
        have h := DFunLike.congr_fun hL ⟨u, hu⟩
        rwa [comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply, zero_apply] at h
      rw [orthogonalComplement_iSup_eigenspaces_eq_bot hTc hS] at hmem
      simpa using hmem
  have hsp' : (Submodule.span 𝕜 (Set.range ((↑) : w → H)))ᗮ = ⊥ := by
    rwa [Subtype.range_coe]
  obtain ⟨b, μ, hTb⟩ : ∃ (b : HilbertBasis w 𝕜 H) (μ : w → ℝ),
      ∀ x, T (b x) = (μ x : 𝕜) • b x := by
    refine ⟨HilbertBasis.mkOfOrthogonalEqBot hw hsp', fun x ↦ RCLike.re (hwT x.1 x.2).choose,
      fun x ↦ ?_⟩
    have hbx : HilbertBasis.mkOfOrthogonalEqBot hw hsp' x = x.1 :=
      congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hw hsp') x
    have hcx := (hwT x.1 x.2).choose_spec
    have hreal := hS.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hcx, hw.ne_zero x⟩)
    have hTx : T x.1 = (hwT x.1 x.2).choose • x.1 := Module.End.mem_eigenspace_iff.1 hcx
    rw [hbx]
    change T x.1 = ((RCLike.re (hwT x.1 x.2).choose : ℝ) : 𝕜) • x.1
    rw [RCLike.conj_eq_iff_re.1 hreal]
    exact hTx
  refine ⟨w, b, μ, fun x ↦ ⟨Module.End.mem_eigenspace_iff.2 (hTb x), b.orthonormal.ne_zero x⟩,
    ?_⟩
  have hkey : ∀ x y : w, x ≠ y → |μ x| ≤ ‖T (b x) - T (b y)‖ := by
    intro x y hxy
    have h := norm_inner_le_norm (𝕜 := 𝕜) (b x) (T (b x) - T (b y))
    have e : ⟪b x, T (b x) - T (b y)⟫_𝕜 = (μ x : 𝕜) := by
      rw [hTb x, hTb y, inner_sub_right, inner_smul_right, inner_smul_right,
        b.orthonormal.2 hxy, inner_self_eq_norm_sq_to_K, b.orthonormal.1 x]
      simp
    rwa [e, b.orthonormal.1 x, one_mul, RCLike.norm_ofReal] at h
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  rw [Filter.eventually_cofinite]
  by_contra hinf
  obtain ⟨g⟩ : Nonempty (ℕ ↪ ({x | ¬dist (μ x) 0 < ε} : Set w)) :=
    ⟨Set.Infinite.natEmbedding _ hinf⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := (IsCompactOperator.isCompact_closure_image_closedBall
    (f := (T : H →ₗ[𝕜] H)) hTc 1).tendsto_subseq (x := fun n ↦ T (b (g n).1))
      fun n ↦ subset_closure ⟨b (g n).1, by simp [b.orthonormal.1], rfl⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hlim.cauchySeq ε hε
  have h1 := hN (N + 1) (Nat.le_succ N)
  have hne : (g (φ (N + 1))).1 ≠ (g (φ N)).1 := fun h ↦
    (hφ (Nat.lt_add_one N)).ne' (g.injective (Subtype.ext h))
  have h3 : ε ≤ |μ (g (φ (N + 1))).1| := by
    have h := (g (φ (N + 1))).2
    simp only [Set.mem_ofPred_eq, not_lt, Real.dist_0_eq_abs] at h
    exact h
  rw [dist_eq_norm] at h1
  exact lt_irrefl ε (h3.trans_lt ((hkey _ _ hne).trans_lt h1))

end RCLike

section Complex

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The singular values of the powers of a positive compact operator**: for `T ≥ 0` with
`sₙ(T) → 0` and `p ≥ 1`, `sⱼ(T^p) = sⱼ(T)^p`. -/
theorem approximationNumber_pow_of_nonneg {T : E →L[ℂ] E} (hT : 0 ≤ T)
    (hc : Tendsto T.approximationNumber atTop (𝓝 0)) {p : ℕ} (hp : p ≠ 0) (j : ℕ) :
    (T ^ p).approximationNumber j = T.approximationNumber j ^ p := by
  set R := CFC.sqrt T
  have hRadj : R† = R := (CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq
  have hRR : R† ∘L R = T := by
    rw [hRadj, ← mul_def]
    exact CFC.sqrt_mul_sqrt_self T hT
  have hs : Tendsto (fun n ↦ Real.sqrt (T.approximationNumber n)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hc
    rw [Real.sqrt_zero] at h
    exact h
  have hR : Tendsto R.approximationNumber atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
      (fun n ↦ approximationNumber_nonneg R n) fun n ↦ ?_
    change R.approximationNumber n ≤ Real.sqrt (T.approximationNumber n)
    rw [← Real.sqrt_sq (approximationNumber_nonneg R n)]
    refine Real.sqrt_le_sqrt ?_
    have h := approximationNumber_sq_le_adjoint_comp_self R n
    rwa [hRR] at h
  rw [← hRR, approximationNumber_adjoint_comp_self_pow hR hp j,
    approximationNumber_adjoint_comp_self hR j, ← pow_mul]

variable (b : HilbertBasis ι ℂ E) {T : E →L[ℂ] E}

/-- **The traces of the powers of a positive operator of finite trace are the power sums of its
singular values**: if `T ≥ 0` and `Tr T = ∑ᵢ ⟪bᵢ, T bᵢ⟫ < ∞` in a Hilbert basis `b`, then for
every `p ≥ 1` the family `(sₙ(T)^p)ₙ` is summable and `Tr T^p = ∑ₙ sₙ(T)^p`. -/
theorem tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow (hT : 0 ≤ T)
    (htr : ∑' i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ ≠ ∞) {p : ℕ} (hp : p ≠ 0) :
    Summable (fun n ↦ T.approximationNumber n ^ p) ∧
      ∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ = ENNReal.ofReal (∑' n, T.approximationNumber n ^ p) := by
  have htrace : ∀ K : E →L[ℂ] E, 0 ≤ K →
      ∑' i, ‖⟪b i, K (b i)⟫_ℂ‖ₑ = ∑' n, ENNReal.ofReal (K.approximationNumber n) := by
    intro K hK
    have h := eSchattenNorm_rpow (p := 1) one_pos K
    simp only [ENNReal.rpow_one] at h
    rw [tsum_enorm_inner_apply_eq_eSchattenNorm_one b hK, h]
  have hc : Tendsto T.approximationNumber atTop (𝓝 0) := by
    refine tendsto_approximationNumber_of_isSchatten (p := 1) one_pos ?_
    change T.eSchattenNorm 1 ≠ ∞
    rwa [← tsum_enorm_inner_apply_eq_eSchattenNorm_one b hT]
  have hpow : ∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ =
      ∑' n, ENNReal.ofReal (T.approximationNumber n ^ p) := by
    rw [htrace _ (CStarAlgebra.pow_nonneg T p hT)]
    exact tsum_congr fun n ↦ by rw [approximationNumber_pow_of_nonneg hT hc hp n]
  have hfin : ∑' n, ENNReal.ofReal (T.approximationNumber n ^ p) ≠ ∞ := by
    rw [← hpow]
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top htr) (tsum_enorm_inner_pow_apply_le b hT hp)
  have hsum : Summable (fun n ↦ T.approximationNumber n ^ p) :=
    (ENNReal.summable_toReal hfin).congr fun n ↦
      ENNReal.toReal_ofReal (pow_nonneg (approximationNumber_nonneg T n) p)
  refine ⟨hsum, ?_⟩
  rw [hpow]
  exact (ENNReal.ofReal_tsum_of_nonneg
    (fun n ↦ pow_nonneg (approximationNumber_nonneg T n) p) hsum).symm

/-- **The eigenvalue family of a positive operator of finite trace**: if `T ≥ 0` and
`Tr T = ∑ᵢ ⟪bᵢ, T bᵢ⟫ < ∞` in a Hilbert basis `b`, there is a nonnegative summable family
`l : ℕ → ℝ` with `Tr T^p = ∑ₓ lₓ^p` for every `p ≥ 1`. The family is the sequence of singular
values `(sₙ(T))ₙ` (`tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow`). -/
theorem exists_tsum_pow_eq_tsum_enorm_inner_pow_apply (hT : 0 ≤ T)
    (htr : ∑' i, ‖⟪b i, T (b i)⟫_ℂ‖ₑ ≠ ⊤) :
    ∃ l : ℕ → ℝ, (∀ x, 0 ≤ l x) ∧ Summable l ∧
      ∀ p : ℕ, p ≠ 0 → ∑' i, ‖⟪b i, (T ^ p) (b i)⟫_ℂ‖ₑ = ENNReal.ofReal (∑' x, l x ^ p) := by
  refine ⟨T.approximationNumber, approximationNumber_nonneg T, ?_, fun p hp ↦
    (tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow b hT htr hp).2⟩
  simpa using (tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow b hT htr
    one_ne_zero).1

end Complex

section Gram

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- **The traces of the powers of a word through a Gram operator are the power sums of one
family**: if `K = T T†` with `∑ₖ ‖T cₖ‖² < ∞` in a Hilbert basis `c`, then for every bounded `Y`
there is one nonnegative summable family `l : ℕ → ℝ`, all of whose powers `l^p`, `p ≥ 1`, are
summable, with `Tr (Y K Y† K)^p = ∑ₓ lₓ^p` for every `p ≥ 1`. The family is the sequence of
singular values of the positive operator `A A†`, `A = T† Y T`. -/
theorem exists_tsum_inner_pow_eq_tsum_pow_of_eq_comp_adjoint (b : HilbertBasis ι ℂ E)
    (c : HilbertBasis κ ℂ F) {T : F →L[ℂ] E} (hT : ∑' k, ‖T (c k)‖ₑ ^ 2 ≠ ∞) {K : E →L[ℂ] E}
    (hK : K = T ∘L adjoint T) (Y : E →L[ℂ] E) :
    ∃ l : ℕ → ℝ, (∀ x, 0 ≤ l x) ∧ Summable l ∧ (∀ p : ℕ, p ≠ 0 → Summable fun x ↦ l x ^ p) ∧
      ∀ p : ℕ, p ≠ 0 →
        ∑' i, ⟪b i, ((Y * K * adjoint Y * K) ^ p) (b i)⟫_ℂ = ((∑' x, l x ^ p : ℝ) : ℂ) := by
  have hA0 : 0 ≤ (adjoint T ∘L Y ∘L T) * adjoint (adjoint T ∘L Y ∘L T) :=
    mul_star_self_nonneg _
  have htr := (tsum_inner_pow_eq_toReal_of_eq_comp_adjoint b c hT hK Y one_ne_zero).1
  rw [pow_one] at htr
  have hfam := fun p (hp : p ≠ 0) ↦
    tsum_enorm_inner_pow_apply_eq_ofReal_tsum_approximationNumber_pow c hA0 htr hp
  refine ⟨((adjoint T ∘L Y ∘L T) * adjoint (adjoint T ∘L Y ∘L T)).approximationNumber,
    approximationNumber_nonneg _, by simpa using (hfam 1 one_ne_zero).1,
    fun p hp ↦ (hfam p hp).1, fun p hp ↦ ?_⟩
  rw [(tsum_inner_pow_eq_toReal_of_eq_comp_adjoint b c hT hK Y hp).2, (hfam p hp).2,
    ENNReal.toReal_ofReal (tsum_nonneg fun x ↦ pow_nonneg (approximationNumber_nonneg _ x) p)]

end Gram

end ContinuousLinearMap
