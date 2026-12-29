/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace

/-!
# The real chamber activity space `K_k^x` is a real Banach space

[RN1, §2.2] (QED3.tex 31a47c5 L8542–8672, `K_k^x` at L8665–8668; the tuned flow of
`thm:rgfl-terminal-zero-pair` L13669–13698 solves its fixed-point problem "on the product of
the real mass coordinates and the activity spaces `K_j`", whose closed unit subset must be
complete): the real subspace of the chamber activity space `K_k^{x,ℂ}` (`chamberActivitySpace`)
is closed in the Banach space `holomorphicActivitySpace` of the analytic local families, hence
complete.

* `continuous_repr_extendFamily`: every coefficient `E ↦ (E(X; ζ))_S` of the extension by zero is
  continuous (Lipschitz with constant `e^{-κ d(X)} / ∏_{g ∈ S} w g`) on the activity space;
* `isClosed_setOf_map_extendFamily_eq`: an identity `map f (E(X; ζ)) = E(X'; ζ')` between two
  evaluations, `f` a substitution of the generators, cuts out a closed set; the gauge, charge and
  lattice requirements of `K_k^{x,ℂ}` are intersections of such identities, and balance is the
  vanishing of fixed coefficients;
* `chamberRealActivitySpace`: `K_k^x`, the members of the activity space in `K_k^{x,ℂ}` fixed by the
  reality map `𝐊 = conj ∘ map ϰ̄`, `ϰ = γ₅ 𝖢`, `𝖢 = i γ₂` (`chamberReality`, `realActivitySpace`;
  the reality clause of `chamberContraction_mem_chamberActivitySpace`);
  `mem_chamberRealActivitySpace`;
* `isClosed_chamberRealActivitySpace` and the instance `instCompleteSpaceChamberRealActivitySpace`:
  it is closed, hence a real Banach space, for positive generator weights
  (`fact_activityLegWeight_pos`, i.e. `0 < e`).

* `IsLocallyRegular.star`, `IsSplitGaugeRegular.star`, `IsDifferenceBounded.star`,
  `star_mem_connectionDomain`, `neg_star_mem_connectionDomain`: the connection domain
  `R̃_k × 𝔛_k` is invariant under conjugation, hence under the reality map `ζ ↦ -ζ̄`;
* `one_mem_chamberRealActivitySpace`: the vacuum family `𝓔 = 1` lies in `K_k^x` (witness).

## References

* [RN1] *Relevant extraction and contraction of local interactions*, §2.2 (the activity space and
  its real subspace), at QED3.tex 31a47c5 (the merged manuscript).
-/

@[expose] public section

noncomputable section

open Filter Topology Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AbelianGauge.Polymer AffineSignedPerm AbelianGauge.OddCover

namespace AbelianGauge.Extraction

section Coefficients

variable {C D G : Type*} [Fintype G] [LinearOrder G] [NormedAddCommGroup D] [NormedSpace ℂ D]
  {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ} {dom : Set D} {legs : Finset C → Set G}
  {rd : Finset C → dom → dom → Prop} [Fact (∀ g, 0 < w g)]

/-- **Every coefficient of the extension by zero is continuous on the activity space**: it is
additive and `‖E(X; ζ)_S‖ ≤ ‖E‖ e^{-κ d(X)} / ∏_{g ∈ S} w g` (`norm_repr_le_of_activityNorm_le`),
and it vanishes off the domain. -/
theorem continuous_repr_extendFamily (X : Finset C) (ζ : D) (S : Finset G) :
    Continuous fun E : holomorphicActivitySpace w κ d dom legs rd ↦
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr
        (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X ζ) S := by
  have hw : ∀ g, 0 < (w g : ℝ) := fun g ↦ NNReal.coe_pos.2 ((Fact.out : ∀ g, 0 < w g) g)
  by_cases hζ : ζ ∈ dom
  · simp only [extendFamily_apply_of_mem _ hζ]
    refine (LipschitzWith.of_dist_le' (K := Real.exp (-κ * d X) / ∏ g ∈ S, (w g : ℝ))
      fun E E' ↦ ?_).continuous
    have hfin := activityNorm_lt_top (E - E')
    have hB : activityNorm (fun g ↦ (w g : ℝ)) κ d Set.univ
        ((E - E' : holomorphicActivitySpace w κ d dom legs rd) :
          Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) ≤ ENNReal.ofReal ‖E - E'‖ :=
      (ENNReal.le_ofReal_iff_toReal_le hfin.ne (norm_nonneg _)).2
        (norm_holomorphicActivitySpace (E - E')).ge
    have h := norm_repr_le_of_activityNorm_le hw (norm_nonneg _) hB X (Set.mem_univ ⟨ζ, hζ⟩) S
    rw [Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, map_sub, Finsupp.sub_apply] at h
    rw [dist_eq_norm, dist_eq_norm, mul_comm]
    exact h
  · simp only [extendFamily_apply_of_notMem _ hζ, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact continuous_const

/-- **An identity between two evaluations is a closed condition**: for a substitution `f` of the
generators, `{E | map f (E(X; ζ)) = E(X'; ζ')}` (on the extensions by zero) is closed in the
activity space. Each coefficient of `map f x` is a fixed linear combination of those of `x`
(`map_eq_sum_repr_smul`), so the identity is a family of equalities of continuous functions
(`continuous_repr_extendFamily`). -/
theorem isClosed_setOf_map_extendFamily_eq (f : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (X X' : Finset C)
    (ζ ζ' : D) :
    IsClosed {E : holomorphicActivitySpace w κ d dom legs rd |
      map f (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X ζ) =
        extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X' ζ'} := by
  set r := (Pi.basisFun ℂ G).ExteriorAlgebra.repr
  set c : Finset G → Finset G → ℂ := fun T S ↦ r (map f ((Pi.basisFun ℂ G).ExteriorAlgebra T)) S
  have key : ∀ (x : ExteriorAlgebra ℂ (G → ℂ)) (S : Finset G),
      r (map f x) S = ∑ T, r x T * c T S := by
    intro x S
    rw [map_eq_sum_repr_smul f x, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, c]
    rfl
  have hset : {E : holomorphicActivitySpace w κ d dom legs rd |
      map f (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X ζ) =
        extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X' ζ'} =
      ⋂ S, {E : holomorphicActivitySpace w κ d dom legs rd |
        ∑ T, r (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X ζ) T *
          c T S =
        r (extendFamily dom (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) X' ζ') S} := by
    ext E
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h S ↦ by rw [← key, h], fun h ↦ r.injective (Finsupp.ext fun S ↦ ?_)⟩
    exact (key _ S).trans (h S)
  rw [hset]
  exact isClosed_iInter fun S ↦ isClosed_eq (continuous_finsetSum _ fun T _ ↦
    (continuous_repr_extendFamily X ζ T).mul continuous_const)
    (continuous_repr_extendFamily X' ζ' S)

end Coefficients

/-! ### The connection domain is invariant under `ζ ↦ -ζ̄` -/

section StarDomain

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- `(n : ℂ) (z̄ - w̄) = conj ((n : ℂ) (z - w))`. -/
theorem natCast_mul_star_sub_star (n : ℕ) (z w : ℂ) :
    (n : ℂ) * (star z - star w) = star ((n : ℂ) * (z - w)) := by
  rw [star_mul', star_sub, star_natCast]

/-- **Local regularity is invariant under conjugation** (home: `LineDomain`, next to
`IsLocallyRegular.smul`): the three norms are those of the conjugated differences. -/
theorem _root_.LatticeGauge.Abelian.IsLocallyRegular.star {m n : ℕ} {S : Set (ι → ZMod m)}
    {θ t₁ t₂ t₃ : ℝ} {B : LatticeLink (ι → ZMod m) ι → ℂ}
    (h : IsLocallyRegular n S θ t₁ t₂ t₃ B) : IsLocallyRegular n S θ t₁ t₂ t₃ (star B) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : ∀ z : ℂ, ‖Star.star z‖ = ‖z‖ := Complex.norm_conj
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · rw [Pi.star_apply, hs]
    exact h1 y hy μ hyμ
  · rw [Pi.star_apply, Pi.star_apply, natCast_mul_star_sub_star, hs]
    exact h2 y hy α hyα μ hyμ hyαμ
  · rw [Pi.star_apply, Pi.star_apply, Pi.star_apply, Pi.star_apply, natCast_mul_star_sub_star,
      natCast_mul_star_sub_star, ← star_sub, hs]
    exact h3 y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ

/-- **The split gauge domain is invariant under conjugation** (home: `LineDomain`, next to
`IsSplitGaugeRegular.neg`): `B̄ = B₀ + B̄₁` for `B = B₀ + B₁` with `B₀` real. -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.star {n N M : ℕ}
    {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ} {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B) :
    IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ (star B) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  have h0 : Star.star B₀ = B₀ := funext fun l ↦ Complex.conj_eq_iff_im.2 (hre l)
  exact ⟨B₀, Star.star B₁, by rw [hB, star_add, h0], hre, hB₁.star, h₀⟩

omit [Fintype ι] in
/-- **`𝔛_k` is invariant under conjugation** (home: `Activity`, next to
`IsDifferenceBounded.smul`). -/
theorem IsDifferenceBounded.star {m n : ℕ} {t₁ t₂ : ℝ} {C : LatticeLink (ι → ZMod m) ι → ℂ}
    (h : IsDifferenceBounded n t₁ t₂ C) : IsDifferenceBounded n t₁ t₂ (star C) := by
  have hs : ∀ z : ℂ, ‖Star.star z‖ = ‖z‖ := Complex.norm_conj
  refine ⟨fun y μ ↦ ?_, fun y α μ ↦ ?_⟩
  · rw [Pi.star_apply, hs]
    exact h.1 y μ
  · rw [Pi.star_apply, Pi.star_apply, natCast_mul_star_sub_star, hs]
    exact h.2 y α μ

/-- **The connection domain is invariant under conjugation** (home: `NormalizedMembership`, next
to `neg_mem_connectionDomain`): `ζ̄ ∈ R̃_k × 𝔛_k` for `ζ ∈ R̃_k × 𝔛_k`. -/
theorem star_mem_connectionDomain {n N M : ℕ} {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (h : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    star ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
  obtain ⟨⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA⟩, ⟨c₁, h₇, c₂, h₈, hC⟩⟩ := h
  exact ⟨⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA.star⟩, ⟨c₁, h₇, c₂, h₈, hC.star⟩⟩

/-- **The connection domain is invariant under the reality map** `ζ ↦ -ζ̄` (home:
`NormalizedMembership`): the domain of the reality requirement `𝐊 𝓔(X; -ζ̄) = 𝓔(X; ζ)` of `K_k^x`
([RN1, §2.2]; QED3.tex 31a47c5 L8665–8668) is preserved (`neg_mem_connectionDomain`,
`star_mem_connectionDomain`). -/
theorem neg_star_mem_connectionDomain {n N M : ℕ} {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (h : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    -star ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ :=
  neg_mem_connectionDomain (star_mem_connectionDomain h)

end StarDomain

section Space

variable (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The real chamber activity space `K_k^x`** ([RN1, §2.2]; QED3.tex 31a47c5 L8542–8672): the
members of the analytic local activity space at the chamber weights `h_k = (e^{-1/4}, e^{-1/4+ε})`
on the connection domain `R̃_k × 𝔛_k` that lie in `K_k^{x,ℂ}` (`chamberActivitySpace`: balance and
the gauge, charge and lattice requirements) and are fixed by the reality map
`𝐊 𝓔(X; -ζ̄) = 𝓔(X; ζ)` for `𝐊 = conj ∘ map ϰ̄`, `ϰ = γ₅ 𝖢`, `𝖢 = i γ₂` (`realActivitySpace`
at `chamberReality (γ₅ (i γ₂))`, the reality clause of
`chamberContraction_mem_chamberActivitySpace`); an `ℝ`-subspace. -/
def chamberRealActivitySpace (e ε α κ R₀ : ℝ) :
    Submodule ℝ (holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1)) where
  carrier := {E | E ∈ realActivitySpace (chamberReality (chamberGammaFive *
      (Complex.I • chamberGamma 1))) _ κ (size K) _ _ _ ∧
    E.1 ∈ chamberActivitySpace n N M K e ε α κ R₀}
  add_mem' {E E'} hE hE' := by
    refine ⟨add_mem hE.1 hE'.1, ?_⟩
    rw [Submodule.coe_add]
    exact add_mem hE.2 hE'.2
  zero_mem' := by
    refine ⟨zero_mem _, ?_⟩
    rw [Submodule.coe_zero]
    exact zero_mem _
  smul_mem' c {E} hE := by
    refine ⟨Submodule.smul_mem _ c hE.1, ?_⟩
    rw [← Complex.coe_smul, Submodule.coe_smul]
    exact Submodule.smul_mem _ _ hE.2

variable {n N M K}

omit [NeZero M] [NeZero K] in
/-- **Membership in `K_k^x`**: the reality requirement and membership in `K_k^{x,ℂ}`. -/
theorem mem_chamberRealActivitySpace {e ε α κ R₀ : ℝ}
    {E : holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1)} :
    E ∈ chamberRealActivitySpace n N M K e ε α κ R₀ ↔
      E ∈ realActivitySpace (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          _ κ (size K) _ _ _ ∧
        E.1 ∈ chamberActivitySpace n N M K e ε α κ R₀ :=
  Iff.rfl

variable {e ε α κ R₀ : ℝ}
  [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
    0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]

omit [NeZero M] [NeZero K] in
/-- **`K_k^x` is closed in the activity space**: the reality requirement is closed
(`isClosed_realActivitySpace`); the gauge, charge and lattice requirements are intersections of
identities between evaluations (`isClosed_setOf_map_extendFamily_eq`) and balance is the vanishing
of fixed coefficients (`continuous_repr_extendFamily`), all preserved under limits. -/
theorem isClosed_chamberRealActivitySpace :
    IsClosed (chamberRealActivitySpace n N M K e ε α κ R₀ :
      Set (holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1))) := by
  refine IsSeqClosed.isClosed fun u E hu hlim ↦ mem_chamberRealActivitySpace.2 ⟨?_, ?_⟩
  · exact (isClosed_realActivitySpace _).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ (mem_chamberRealActivitySpace.1 (hu k)).1)
  have hc := fun k ↦ mem_chamberActivitySpace_iff.1 (mem_chamberRealActivitySpace.1 (hu k)).2
  refine mem_chamberActivitySpace_iff.2 ⟨E.2, ?_, ?_, ?_, ?_⟩
  · intro X lam lam' p hp p₁ hp₁ h₁ h₂
    exact (isClosed_setOf_map_extendFamily_eq _ X X p₁ p).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ (hc k).2.1 X lam lam' p hp p₁ hp₁ h₁ h₂)
  · intro X ζ hζ
    exact (isClosed_setOf_map_extendFamily_eq _ X X (-ζ) ζ).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ (hc k).2.2.1 X ζ hζ)
  · intro S hS r hr hSr a X ζ hζ
    exact ((isClosed_setOf_map_extendFamily_eq _ X _ ζ _).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ ((hc k).2.2.2.1 S hS r hr hSr a X ζ hζ).symm)).symm
  · intro X ζ T hT
    have h := (isClosed_eq (continuous_repr_extendFamily
        (w := fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) X ζ.1 T)
      continuous_const).mem_of_tendsto hlim (Eventually.of_forall fun k ↦ by
        change (Pi.basisFun ℂ _).ExteriorAlgebra.repr (extendFamily _ _ X ζ.1) T = 0
        rw [extendFamily_apply_of_mem _ ζ.2]
        exact (hc k).2.2.2.2 X ζ T hT)
    change (Pi.basisFun ℂ _).ExteriorAlgebra.repr (extendFamily _ _ X ζ.1) T = 0 at h
    rwa [extendFamily_apply_of_mem _ ζ.2] at h

omit [NeZero M] [NeZero K] in
/-- **`K_k^x` is a real Banach space** (the completeness used by Banach's theorem in the proof of
`thm:rgfl-terminal-zero-pair`, QED3.tex 31a47c5 L13680, L13697). -/
instance instCompleteSpaceChamberRealActivitySpace :
    CompleteSpace (chamberRealActivitySpace n N M K e ε α κ R₀) :=
  isClosed_chamberRealActivitySpace.completeSpace_coe

end Space

section Witness

variable {n M K : ℕ} [NeZero n] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The vacuum family belongs to `K_k^x`** (witness of `chamberRealActivitySpace`): for odd `n`
and `M`, `𝓔(X; ζ) = 1` lies in `K_k^{x,ℂ}` (`one_mem_chamberActivitySpace`) and is real, since
the reality map preserves the domain (`neg_star_mem_connectionDomain`) and fixes `1`. -/
theorem one_mem_chamberRealActivitySpace (hn : Odd n) (hM : Odd M) {e ε α κ R₀ : ℝ} :
    (⟨fun _ _ ↦ 1, (one_mem_chamberActivitySpace hn hM).1⟩ : holomorphicActivitySpace
        (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1)) ∈
      chamberRealActivitySpace n (M * K) M K e ε α κ R₀ := by
  refine mem_chamberRealActivitySpace.2 ⟨fun X ζ hζ ↦ ?_, one_mem_chamberActivitySpace hn hM⟩
  simp [extendFamily_apply_of_mem _ (neg_star_mem_connectionDomain hζ),
    extendFamily_apply_of_mem _ hζ]

end Witness

end AbelianGauge.Extraction
