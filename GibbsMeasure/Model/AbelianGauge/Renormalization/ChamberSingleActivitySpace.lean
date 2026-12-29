/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealActivitySpace

/-!
# The one-connection activity spaces `K_k^ℂ` and `K_k`

[RN1, §2.2] (QED3.tex 31a47c5 L8673–8674): "The spaces `K_k^ℂ, K_k` without the second connection
argument have the same definitions on `R̃_k`." The tuned flow of `thm:rgfl-terminal-zero-pair`
(proof L13669–13698) solves its fixed-point problem "on the product of the real mass coordinates
and the activity spaces `K_j`, with `𝒞 = 0`" (L13672–13673): these, not `K_j^x`, are the activity
coordinates of the flow (eq:rgfl-activity-recursion, L13533–13535, acts on `E_j = 𝓔_j|₀`).

* `IsGaugeCovariantSingle`: the local real gauge requirement with the second connection and its
  gauge function set to zero (home: `ActivityGauge`, next to `IsGaugeCovariant`);
* `chamberSingleActivitySpace`: `K_k^ℂ`, the families on the gauge domain `R̃_k`
  (`gaugeDomain`) in the analytic local space (`holomorphicActivitySpace`, reading the bonds
  meeting the polymer) that are gauge covariant, charge conjugate, lattice covariant and balanced
  (the requirements of `chamberActivitySpace` with one connection);
  `mem_chamberSingleActivitySpace_iff`;
* `chamberRealSingleActivitySpace`: `K_k`, its members fixed by the reality map
  `𝐊 E(X; -𝒜̄) = E(X; 𝒜)`; `mem_chamberRealSingleActivitySpace`;
* `isClosed_chamberRealSingleActivitySpace`, the instance
  `instCompleteSpaceChamberRealSingleActivitySpace`: `K_k` is a real Banach space;
* `neg_mem_gaugeDomain`, `neg_star_mem_gaugeDomain`, `connectionAct_blockSymm_mem_gaugeDomain`:
  the symmetries preserve `R̃_k`;
* `one_mem_chamberSingleActivitySpace`, `one_mem_chamberRealSingleActivitySpace`: the vacuum
  family lies in `K_k^ℂ` and in `K_k` (witnesses).

## References

* [RN1] *Relevant extraction and contraction of local interactions*, §2.2, at QED3.tex 31a47c5.
-/

@[expose] public section

noncomputable section

open Filter Topology Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian
  AbelianGauge.Polymer Matrix AffineSignedPerm AbelianGauge.OddCover

namespace AbelianGauge.Extraction

section GaugeSingle

variable {ι C G T : Type*} [AddCommGroup T]

/-- **The local real gauge requirement of a one-connection family** ([RN1, §2.2], QED3.tex
31a47c5 L8656–8664 with the second connection and its gauge function set to zero, L8673–8678):
for a real function `λ` on the sites and two connections `A, A₁` of `dom` with `A₁ = A - ∇λ` on
the bonds `near X`, `G_λ E(X; A₁) = E(X; A)`. -/
def IsGaugeCovariantSingle (e : ι → T) (q : ℝ) (sgn : G → ℤˣ) (site : G → T)
    (near : Finset C → Set (LatticeLink T ι)) (dom : Set (LatticeLink T ι → ℂ))
    (E : Finset C → (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)) : Prop :=
  ∀ (X : Finset C) (lam : T → ℝ), ∀ A ∈ dom, ∀ A₁ ∈ dom,
    (∀ l ∈ near X, A₁ l = A l - (gradient e lam l : ℂ)) →
    map (gaugeSubst q sgn site lam) (E X A₁) = E X A

end GaugeSingle

section DomainSymmetry

variable {n N M : ℕ} {R θ θ₁ θ₂ θ₃ : ℝ}

/-- **The gauge domain is symmetric**: `-B ∈ R̃_k` for `B ∈ R̃_k` (`IsSplitGaugeRegular.neg`). -/
theorem neg_mem_gaugeDomain {ι : Type*} [Fintype ι] [LinearOrder ι]
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : B ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃) :
    -B ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃ := by
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA⟩ := h
  exact ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA.neg⟩

/-- **The gauge domain is invariant under the reality map** `B ↦ -B̄`
(`IsSplitGaugeRegular.star`, `neg_mem_gaugeDomain`). -/
theorem neg_star_mem_gaugeDomain {ι : Type*} [Fintype ι] [LinearOrder ι]
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : B ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃) :
    -star B ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃ := by
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA⟩ := h
  exact neg_mem_gaugeDomain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA.star⟩

/-- **[RN1, RNM1.tex:599–601] for one connection**: for odd `n`, `M` and `M K = N`, every block
symmetry `blockSymm (n M) r a` maps the gauge domain `R̃_k` into itself (the first component of
`connectionPairAct_blockSymm_mem_connectionDomain`). -/
theorem connectionAct_blockSymm_mem_gaugeDomain {K : ℕ} [NeZero n] [NeZero M] [NeZero K]
    (hn : Odd n) (hM : Odd M) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    {B : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ}
    (h : B ∈ gaugeDomain n (M * K) M R θ θ₁ θ₂ θ₃) :
    connectionAct (blockSymm (n * M) r a) B ∈ gaugeDomain n (M * K) M R θ θ₁ θ₂ θ₃ := by
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA⟩ := h
  exact ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA.connectionAct _
    fun z₀ ↦ ⟨_, fun _ hy ↦ inv_smul_mem_enlargedCube hn hM r a z₀ hy⟩⟩

end DomainSymmetry

section Space

variable (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The one-connection activity space `K_k^ℂ`** ([RN1, §2.2], QED3.tex 31a47c5 L8673–8674: the
definitions of `K_k^{x,ℂ}` (`chamberActivitySpace`) without the second connection argument, on
`R̃_k`): the families on the gauge domain (`gaugeDomain`, radius `R₀`, `θᵢ = e^{-3/4+iε}`) in the
analytic local space at the weights `h_k = (e^{-1/4}, e^{-1/4+ε})`, reading the bonds meeting the
polymer, whose extension by zero is gauge covariant on the bonds at distance at most one
(`IsGaugeCovariantSingle`, `nearLinks n`), charge conjugate for `𝖢 = iγ₂`, lattice covariant for
RN1's group (`connectionAct` of the block symmetries) and balanced. -/
def chamberSingleActivitySpace (e ε α κ R₀ : ℝ) :
    Submodule ℂ (Finset (Fin 3 → ZMod K) →
      gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) where
  carrier := {E | E ∈ holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l) ∧
    IsGaugeCovariantSingle (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) K))
      (gaugeDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3)) (extendFamily _ E) ∧
    IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (gaugeDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3)) (extendFamily _ E) ∧
    (∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionAct (blockSymm (n * M) r a))
        (chamberLatticeSubst (blockSymm (n * M) r a)
          (latticeSymmetrySign (n * N) (blockSymm (n * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (gaugeDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3)) (extendFamily _ E)) ∧
    ∀ X A (T : Finset (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)),
      (T.filter fun g ↦ (ofLex g).2 = 0).card ≠ (T.filter fun g ↦ (ofLex g).2 = 1).card →
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X A) T = 0}
  add_mem' {E E'} hE hE' := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hE
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hE'
    refine ⟨add_mem h1 h1', fun X lam A hA A₁ hA₁ hl ↦ ?_, ?_, ?_, ?_⟩
    · simp only [map_add, Pi.add_apply, h2 X lam A hA A₁ hA₁ hl, h2' X lam A hA A₁ hA₁ hl]
    · rw [map_add]
      exact (chargeConjugate _ _).add_mem h3 h3'
    · intro S hS r hr hSr a X ζ hζ
      rw [map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        h4 S hS r hr hSr a X ζ hζ, h4' S hS r hr hSr a X ζ hζ, map_add]
    · intro X ζ T hT
      rw [Pi.add_apply, Pi.add_apply, map_add, Finsupp.add_apply, h5 X ζ T hT, h5' X ζ T hT,
        add_zero]
  zero_mem' := by
    refine ⟨zero_mem _, fun X lam A _ A₁ _ _ ↦ by simp, ?_, ?_, ?_⟩
    · rw [map_zero]
      exact (chargeConjugate _ _).zero_mem
    · intro S _ r _ _ a X ζ _
      simp
    · intro X ζ T _
      simp
  smul_mem' c {E} hE := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hE
    refine ⟨Submodule.smul_mem _ c h1, fun X lam A hA A₁ hA₁ hl ↦ ?_, ?_, ?_, ?_⟩
    · simp only [map_smul, Pi.smul_apply, h2 X lam A hA A₁ hA₁ hl]
    · rw [map_smul]
      exact (chargeConjugate _ _).smul_mem c h3
    · intro S hS r hr hSr a X ζ hζ
      rw [map_smul, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
        h4 S hS r hr hSr a X ζ hζ, map_smul]
    · intro X ζ T hT
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, Finsupp.smul_apply, h5 X ζ T hT, smul_zero]

variable {n N M K} in
omit [NeZero M] [NeZero K] in
/-- **Membership in `K_k^ℂ`** unfolded (the five requirements of `chamberSingleActivitySpace`). -/
theorem mem_chamberSingleActivitySpace_iff {e ε α κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod K) →
      gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)} :
    E ∈ chamberSingleActivitySpace n N M K e ε α κ R₀ ↔
    E ∈ holomorphicActivitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
          (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
        (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3))
        (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
        (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
          l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l) ∧
      IsGaugeCovariantSingle (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) K))
        (gaugeDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3)) (extendFamily _ E) ∧
      IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
        (gaugeDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
          (connectionThreshold e ε 3)) (extendFamily _ E) ∧
      (∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
        (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
          ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
        IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
            (blockSymm 1 r a)).finsetCongr
          (connectionAct (blockSymm (n * M) r a))
          (chamberLatticeSubst (blockSymm (n * M) r a)
            (latticeSymmetrySign (n * N) (blockSymm (n * M) r a))
            ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
          (gaugeDomain n N M R₀ α (connectionThreshold e ε 1) (connectionThreshold e ε 2)
            (connectionThreshold e ε 3)) (extendFamily _ E)) ∧
      ∀ X A (T : Finset (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)),
        (T.filter fun g ↦ (ofLex g).2 = 0).card ≠ (T.filter fun g ↦ (ofLex g).2 = 1).card →
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X A) T = 0 :=
  Iff.rfl

/-- **The real one-connection activity space `K_k`** ([RN1, §2.2], QED3.tex 31a47c5 L8665–8674):
the members of the analytic local space in `K_k^ℂ` (`chamberSingleActivitySpace`) fixed by the
reality map `𝐊 E(X; -𝒜̄) = E(X; 𝒜)`, `𝐊 = conj ∘ map ϰ̄`, `ϰ = γ₅ 𝖢`, `𝖢 = i γ₂`
(`realActivitySpace` at `chamberReality (γ₅ (i γ₂))`); an `ℝ`-subspace. -/
def chamberRealSingleActivitySpace (e ε α κ R₀ : ℝ) :
    Submodule ℝ (holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l)) where
  carrier := {E | E ∈ realActivitySpace (chamberReality (chamberGammaFive *
      (Complex.I • chamberGamma 1))) _ κ (size K) _ _ _ ∧
    E.1 ∈ chamberSingleActivitySpace n N M K e ε α κ R₀}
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
/-- **Membership in `K_k`**: the reality requirement and membership in `K_k^ℂ`. -/
theorem mem_chamberRealSingleActivitySpace {e ε α κ R₀ : ℝ}
    {E : holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l)} :
    E ∈ chamberRealSingleActivitySpace n N M K e ε α κ R₀ ↔
      E ∈ realActivitySpace (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
          _ κ (size K) _ _ _ ∧
        E.1 ∈ chamberSingleActivitySpace n N M K e ε α κ R₀ :=
  Iff.rfl

variable {e ε α κ R₀ : ℝ}
  [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
    0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]

omit [NeZero M] [NeZero K] in
/-- **`K_k` is closed in the activity space** (as `isClosed_chamberRealActivitySpace`): the
reality requirement is closed, the gauge, charge and lattice requirements are intersections of
identities between evaluations and balance is the vanishing of fixed coefficients. -/
theorem isClosed_chamberRealSingleActivitySpace :
    IsClosed (chamberRealSingleActivitySpace n N M K e ε α κ R₀ :
      Set (holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l))) := by
  refine IsSeqClosed.isClosed fun u E hu hlim ↦ mem_chamberRealSingleActivitySpace.2 ⟨?_, ?_⟩
  · exact (isClosed_realActivitySpace _).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ (mem_chamberRealSingleActivitySpace.1 (hu k)).1)
  have hc := fun k ↦
    mem_chamberSingleActivitySpace_iff.1 (mem_chamberRealSingleActivitySpace.1 (hu k)).2
  refine mem_chamberSingleActivitySpace_iff.2 ⟨E.2, ?_, ?_, ?_, ?_⟩
  · intro X lam A hA A₁ hA₁ h₁
    exact (isClosed_setOf_map_extendFamily_eq _ X X A₁ A).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ (hc k).2.1 X lam A hA A₁ hA₁ h₁)
  · intro X A hA
    exact (isClosed_setOf_map_extendFamily_eq _ X X (-A) A).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ (hc k).2.2.1 X A hA)
  · intro S hS r hr hSr a X A hA
    exact ((isClosed_setOf_map_extendFamily_eq _ X _ A _).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ ((hc k).2.2.2.1 S hS r hr hSr a X A hA).symm)).symm
  · intro X A T hT
    have h := (isClosed_eq (continuous_repr_extendFamily
        (w := fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) X A.1 T)
      continuous_const).mem_of_tendsto hlim (Eventually.of_forall fun k ↦ by
        change (Pi.basisFun ℂ _).ExteriorAlgebra.repr (extendFamily _ _ X A.1) T = 0
        rw [extendFamily_apply_of_mem _ A.2]
        exact (hc k).2.2.2.2 X A T hT)
    change (Pi.basisFun ℂ _).ExteriorAlgebra.repr (extendFamily _ _ X A.1) T = 0 at h
    rwa [extendFamily_apply_of_mem _ A.2] at h

omit [NeZero M] [NeZero K] in
/-- **`K_k` is a real Banach space** (the completeness used by Banach's theorem in the proof of
`thm:rgfl-terminal-zero-pair`, QED3.tex 31a47c5 L13680, L13697). -/
instance instCompleteSpaceChamberRealSingleActivitySpace :
    CompleteSpace (chamberRealSingleActivitySpace n N M K e ε α κ R₀) :=
  isClosed_chamberRealSingleActivitySpace.completeSpace_coe

end Space

section Witness

variable {n M K : ℕ} [NeZero n] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))]

/-- **The vacuum family belongs to `K_k^ℂ`** (witness of `chamberSingleActivitySpace`): for odd
`n` and `M`, `E(X; 𝒜) = 1` on the gauge domain of the torus of `M K` blocks. -/
theorem one_mem_chamberSingleActivitySpace (hn : Odd n) (hM : Odd M) {e ε α κ R₀ : ℝ} :
    (fun _ _ ↦ 1) ∈ chamberSingleActivitySpace n (M * K) M K e ε α κ R₀ := by
  set dom := gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
    (connectionThreshold e ε 2) (connectionThreshold e ε 3) with hdom
  have hext (X : Finset (Fin 3 → ZMod K)) {A} (hA : A ∈ dom) :
      extendFamily dom (fun (_ : Finset (Fin 3 → ZMod K)) (_ : dom) ↦
        (1 : ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)))
        X A = 1 :=
    extendFamily_apply_of_mem _ hA
  refine ⟨⟨fun X T ↦ ?_, fun X ζ ↦ Subalgebra.one_mem _, fun X T ↦ continuous_const, ?_,
    fun X ζ ζ' _ ↦ rfl⟩, fun X lam A hA A₁ hA₁ _ ↦ ?_, fun X A hA ↦ ?_,
    fun S _ r _ _ a X A hA ↦ ?_, fun X ζ T hT ↦ ?_⟩
  · exact (differentiableOn_const _).congr fun A hA ↦ by
      rw [hext X (interior_subset hA)]
  · refine lt_of_le_of_lt ((activityNorm_le_iff (B := ∑ Y : Finset (Fin 3 → ZMod K),
      Real.exp (κ * size K Y)) (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)).2 fun X ζ _ ↦ ?_)
      ENNReal.ofReal_lt_top
    rw [weightedCoeffNorm_one, neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀
      (Real.exp_pos _), one_mul]
    exact single_le_sum (f := fun Y ↦ Real.exp (κ * size K Y)) (fun Y _ ↦ (Real.exp_pos _).le)
      (mem_univ X)
  · rw [hext X hA, hext X hA₁, map_one]
  · rw [hext X (neg_mem_gaugeDomain hA), hext X hA, map_one]
  · rw [hext _ (connectionAct_blockSymm_mem_gaugeDomain hn hM r a hA), hext X hA, map_one]
  · refine repr_one_eq_zero fun h ↦ hT ?_
    simp [h]

/-- **The vacuum family belongs to `K_k`** (witness of `chamberRealSingleActivitySpace`): it lies
in `K_k^ℂ` (`one_mem_chamberSingleActivitySpace`) and is real, the reality map preserving the
gauge domain (`neg_star_mem_gaugeDomain`) and fixing `1`. -/
theorem one_mem_chamberRealSingleActivitySpace (hn : Odd n) (hM : Odd M) {e ε α κ R₀ : ℝ} :
    (⟨fun _ _ ↦ 1, (one_mem_chamberSingleActivitySpace hn hM).1⟩ : holomorphicActivitySpace
        (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l)) ∈
      chamberRealSingleActivitySpace n (M * K) M K e ε α κ R₀ := by
  refine mem_chamberRealSingleActivitySpace.2
    ⟨fun X A hA ↦ ?_, one_mem_chamberSingleActivitySpace hn hM⟩
  simp [extendFamily_apply_of_mem _ (neg_star_mem_gaugeDomain hA), extendFamily_apply_of_mem _ hA]

end Witness

/-! ### Restriction to the zero second connection -/

section Restriction

/-- **The restriction to the zero second connection** `𝓔|₀(X; 𝒜) = 𝓔(X; 𝒜, 0)` ([RN1, §2.2],
QED3.tex 31a47c5 L8675), on a domain `dom₁` of first connections, through the extension by zero
of `𝓔` off its domain `dom`. -/
def restrictZeroFamily {C D₁ D₂ G : Type*} [Zero D₂] (dom : Set (D₁ × D₂)) (dom₁ : Set D₁)
    (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)) :
    Finset C → dom₁ → ExteriorAlgebra ℂ (G → ℂ) :=
  fun X A ↦ extendFamily dom E X (A.1, 0)

/-- When `(𝒜, 0) ∈ dom` forces `𝒜 ∈ dom₁` (a product domain), the extension by zero of the
restriction is the extension of `𝓔` read at `(𝒜, 0)`. -/
theorem extendFamily_restrictZeroFamily {C D₁ D₂ G : Type*} [Zero D₂] {dom : Set (D₁ × D₂)}
    {dom₁ : Set D₁} (E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ))
    (hdom : ∀ A, (A, (0 : D₂)) ∈ dom → A ∈ dom₁) (X : Finset C) (A : D₁) :
    extendFamily dom₁ (restrictZeroFamily dom dom₁ E) X A = extendFamily dom E X (A, 0) := by
  by_cases hA : A ∈ dom₁
  · rw [extendFamily_apply_of_mem _ hA]
    rfl
  · rw [extendFamily_apply_of_notMem _ hA, extendFamily_apply_of_notMem _ fun h ↦ hA (hdom A h)]

/-- The zero connection lies in `𝔛_k` for a positive charge. -/
theorem zero_mem_differenceDomain_chamber {n N : ℕ} {e ε : ℝ} (he : 0 < e) :
    (0 : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ∈
      differenceDomain (ι := Fin 3) n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
  ⟨_, half_lt_self (Real.rpow_pos_of_pos he _), _, half_lt_self (Real.rpow_pos_of_pos he _),
    fun y μ ↦ by simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity,
    fun y α μ ↦ by simp only [Pi.zero_apply, sub_self, mul_zero, norm_zero]; positivity⟩

variable {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero M] [NeZero K]
  [LinearOrder (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2))] {e ε α κ R₀ : ℝ}

omit [NeZero M] [NeZero K] in
/-- **[RN1, §2.2] (QED3.tex 31a47c5 L8675–8678), the complex space**: for a positive charge the
restriction `𝓔|₀(X; 𝒜) = 𝓔(X; 𝒜, 0)` maps `K_k^{x,ℂ}` into `K_k^ℂ` (set the second connection and
its gauge function to zero in the defining properties), with `‖𝓔|₀‖_k ≤ ‖𝓔‖_k^x` (the smaller
supremum in the norm). -/
theorem restrictZeroFamily_mem_chamberSingleActivitySpace (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod K) →
      connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace n N M K e ε α κ R₀) :
    restrictZeroFamily _ (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) 𝓔 ∈
      chamberSingleActivitySpace n N M K e ε α κ R₀ ∧
    activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1).toNNReal : ℝ)) κ (size K) Set.univ
      (restrictZeroFamily _ (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) 𝓔) ≤
      activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1).toNNReal : ℝ)) κ (size K) Set.univ 𝓔 := by
  have h0 := zero_mem_differenceDomain_chamber (n := n) (N := N) (ε := ε) he
  have key := extendFamily_restrictZeroFamily (dom₁ := gaugeDomain (ι := Fin 3) n N M R₀ α
    (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    𝓔 (fun A h ↦ h.1)
  have hmem : ∀ A ∈ gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3),
      (A, 0) ∈ connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) := fun A hA ↦ ⟨hA, h0⟩
  have hval : ∀ X (A : gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3)),
      restrictZeroFamily _ _ 𝓔 X A = 𝓔 X ⟨(A.1, 0), hmem A.1 A.2⟩ := fun X A ↦
    extendFamily_apply_of_mem _ (hmem A.1 A.2)
  obtain ⟨⟨hA, hL, hC, hN, hR⟩, hG, hCg, hLat, hB⟩ := mem_chamberActivitySpace_iff.1 h𝓔
  have hnorm : activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1).toNNReal : ℝ)) κ (size K) Set.univ
        (restrictZeroFamily _ (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)) 𝓔) ≤
      activityNorm (fun g ↦ ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
        (ofLex g).1).toNNReal : ℝ)) κ (size K) Set.univ 𝓔 := by
    refine iSup_le fun X ↦ iSup_le fun A ↦ iSup_le fun _ ↦ ?_
    rw [hval X A]
    exact le_iSup_of_le X (le_iSup_of_le ⟨(A.1, 0), hmem A.1 A.2⟩
      (le_iSup_of_le (Set.mem_univ _) le_rfl))
  refine ⟨mem_chamberSingleActivitySpace_iff.2 ⟨⟨fun X S ↦ ?_, fun X A ↦ ?_, fun X S ↦ ?_,
    hnorm.trans_lt hN, fun X A A' hAA' ↦ ?_⟩, fun X lam A hA' A₁ hA₁ h₁ ↦ ?_,
    fun X A hA' ↦ ?_, fun S hS r hr hSr a X A hA' ↦ ?_, fun X A T hT ↦ ?_⟩, hnorm⟩
  · have hmaps : Set.MapsTo (fun A ↦ (A, (0 : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)))
        (interior (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)))
        (interior (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
          (e ^ (-1 + 3 * ε)))) := fun A hA' ↦ by
      rw [connectionDomain, interior_prod_eq, isOpen_differenceDomain.interior_eq]
      exact ⟨hA', h0⟩
    refine ((hA X S).comp (differentiableOn_id.prodMk (differentiableOn_const 0)) hmaps).congr
      fun A _ ↦ ?_
    simp only [Function.comp_apply, id]
    rw [key X A]
  · rw [hval X A]
    exact hL X _
  · have hf : (fun A : gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ↦
        (Pi.basisFun ℂ _).ExteriorAlgebra.repr (restrictZeroFamily _ _ 𝓔 X A) S) =
        (fun ζ ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X ζ) S) ∘
          fun A ↦ ⟨(A.1, 0), hmem A.1 A.2⟩ := funext fun A ↦ by
      rw [Function.comp_apply, hval X A]
    rw [hf]
    exact (hC X S).comp ((continuous_subtype_val.prodMk continuous_const).subtype_mk _)
  · rw [hval X A, hval X A']
    exact hR X _ _ fun l hl ↦ ⟨hAA' l hl, rfl⟩
  · rw [key, key]
    have h := hG X lam 0 (A, 0) (hmem A hA') (A₁, 0) (hmem A₁ hA₁) h₁ fun l _ ↦ by simp
    rwa [add_zero] at h
  · rw [key, key]
    have h := hCg X (A, 0) (hmem A hA')
    rwa [Prod.neg_mk, neg_zero] at h
  · rw [key, key]
    have h := hLat S hS r hr hSr a X (A, 0) (hmem A hA')
    rwa [show connectionPairAct (blockSymm (n * M) r a) (A, 0) =
      (connectionAct (blockSymm (n * M) r a) A, 0) from
        Prod.ext rfl (map_zero (connectionAct (blockSymm (n * M) r a)))] at h
  · rw [hval X A]
    exact hB X _ T hT

omit [NeZero M] [NeZero K] in
/-- **[RN1, §2.2] (QED3.tex 31a47c5 L8675–8678), the real space**: for a positive charge the
restriction maps `K_k^x` into `K_k` (the norm clause is `norm_restrictZeroFamily_le`). -/
theorem restrictZeroFamily_mem_chamberRealSingleActivitySpace (he : 0 < e)
    {𝓔 : holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1)}
    (h𝓔 : 𝓔 ∈ chamberRealActivitySpace n N M K e ε α κ R₀) :
    (⟨restrictZeroFamily _ (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)) 𝓔.1,
        (restrictZeroFamily_mem_chamberSingleActivitySpace he h𝓔.2).1.1⟩ :
      holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l)) ∈
      chamberRealSingleActivitySpace n N M K e ε α κ R₀ := by
  have h0 := zero_mem_differenceDomain_chamber (n := n) (N := N) (ε := ε) he
  have key := extendFamily_restrictZeroFamily (dom₁ := gaugeDomain (ι := Fin 3) n N M R₀ α
    (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    𝓔.1 (fun A h ↦ h.1)
  refine mem_chamberRealSingleActivitySpace.2 ⟨fun X A hA ↦ ?_,
    (restrictZeroFamily_mem_chamberSingleActivitySpace he h𝓔.2).1⟩
  change mapRingHom (starRingEnd ℂ) (map _ (extendFamily _ (restrictZeroFamily _ _ 𝓔.1) X
    (-star A))) = extendFamily _ (restrictZeroFamily _ _ 𝓔.1) X A
  rw [key, key]
  have h := (mem_chamberRealActivitySpace.1 h𝓔).1 X (A, 0) ⟨hA, h0⟩
  rwa [show -star ((A, 0) : (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) ×
    (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)) = (-star A, 0) from
      Prod.ext rfl (by simp)] at h

omit [NeZero M] [NeZero K] in
/-- **The restriction has norm at most one** ([RN1, §2.2], QED3.tex 31a47c5 L8676–8678, "take the
smaller supremum in the norm"): `‖𝓔|₀‖_k ≤ ‖𝓔‖_k^x` in the Banach norms, for `𝓔 ∈ K_k^{x,ℂ}` and a
positive charge (the weights are then positive, `fact_activityLegWeight_pos`). -/
theorem norm_restrictZeroFamily_le (he : 0 < e)
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    {𝓔 : holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (connectionDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (n * M) K) X ζ.1 ζ'.1)}
    (h𝓔 : 𝓔.1 ∈ chamberActivitySpace n N M K e ε α κ R₀) :
    ‖(⟨restrictZeroFamily _ (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)) 𝓔.1,
        (restrictZeroFamily_mem_chamberSingleActivitySpace he h𝓔).1.1⟩ :
      holomorphicActivitySpace
        (fun g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ (activityLegWeight
          (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size K)
      (gaugeDomain (ι := Fin 3) n N M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (n * N))).compLeft (Fin 3)) (n * M) K)
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A.1 l = A'.1 l))‖ ≤ ‖𝓔‖ := by
  rw [norm_holomorphicActivitySpace, norm_holomorphicActivitySpace]
  exact ENNReal.toReal_mono (activityNorm_lt_top 𝓔).ne
    (restrictZeroFamily_mem_chamberSingleActivitySpace he h𝓔).2

end Restriction

end AbelianGauge.Extraction
