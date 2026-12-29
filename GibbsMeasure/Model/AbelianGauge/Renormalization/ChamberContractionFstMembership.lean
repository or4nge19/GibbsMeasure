/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberContractionFst
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLatticeSign
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase

/-!
# The contraction of the normalized activity on `K_k`: the clauses of `K_{k+1}`

READING / OPEN: [RN1, prop:rg-activity-contraction] (QED3.tex
31a47c5 l.10013–10035) is printed for `𝓔 ∈ K_k^{x,ℂ}`; on the one-connection spaces `K_k` it is
the pair proof read at one connection (ChamberContractionFst). This file adds the clauses of
`K_{k+1}` for the one-connection output and states the proposition on `K_k` as ONE theorem.

* `IsGaugeCovariantFst.reblockFamily`, `isGaugeCovariantFst_chamberContraction`,
  `isGaugeCovariantFst_chamberContraction_unit`: the gauge requirement at zero second gauge passes
  through the reblocking and the contraction (twins of `IsGaugeCovariant.reblockFamily`,
  `isGaugeCovariant_chamberContraction` at `λ' = 0`);
* `IsGaugeCovariantFst.isGaugeCovariantSingle_apply_zero`: read at `(𝒜, 0)` it is the
  one-connection requirement;
* `IsChargeConjugate.extendFamily_fst`, `IsLatticeCovariant.extendFamily_fst`,
  `IsRealFamily.extendFamily_fst`: the first-connection lift keeps the charge, lattice and reality
  requirements;
* `restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn_of_mem`: the assembly of the
  requirements of `K_k^ℂ` with balance asked on the domain only;
* `chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace`: [RN1,
  prop:rg-activity-contraction] on `K_k` (READING / OPEN): for `E ∈ K_k^ℂ` the output lies in
  `K_{k+1}^ℂ`, with eq:rg-contraction-norm (both forms), eq:rg-contraction-window, the real
  subspaces preserved, and the last sentence (the pair map of every pair family with restriction
  `E` is, at `(𝒜', 0)`, the output).

## References

* RN1, now §RG of `QED3.tex` (31a47c5), prop:rg-activity-contraction and its proof.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer
  EuclideanSpace SimpleGraph AffineSignedPerm AbelianGauge.OddCover

open scoped Matrix

namespace AbelianGauge.Extraction

/-! ### The gauge requirement at zero second gauge through the contraction -/

section Gauge

/-- **The reblocked family keeps the gauge requirement at zero second gauge** (the twin of
`IsGaugeCovariant.reblockFamily` at `λ' = 0`): if a coarse gauge of the first connection near
the class `cls X` scales to the fine gauge `Λ λ` near `X` and leaves the second connection alone
(`hgrad`), and the scaling intertwines the gauge automorphisms (`hf`), the requirement passes from
the fine family to the reblocked family. -/
theorem IsGaugeCovariantFst.reblockFamily {C C' G J T T' ι ι' : Type*} [DecidableEq C']
    [Finite G] [LinearOrder G] [Finite J] [LinearOrder J] [AddCommGroup T] [AddCommGroup T']
    {e : ι → T} {e' : ι' → T'} {q q' : ℝ} {sgn : G → ℤˣ} {sgn' : J → ℤˣ} {site : G → T}
    {site' : J → T'} {near : Finset C → Set (LatticeLink T ι)}
    {near' : Finset C' → Set (LatticeLink T' ι')}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
    {dom' : Set ((LatticeLink T' ι' → ℂ) × (LatticeLink T' ι' → ℂ))}
    {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsGaugeCovariantFst e q sgn site near dom E) (𝒳 : Finset (Finset C))
    (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
    {scale : (LatticeLink T' ι' → ℂ) × (LatticeLink T' ι' → ℂ) →
      (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hdom : ∀ ζ ∈ dom', scale ζ ∈ dom) (Λ : (T' → ℝ) →+ (T → ℝ))
    (hgrad : ∀ X ∈ 𝒳, ∀ (lam : T' → ℝ) (p p₁ : (LatticeLink T' ι' → ℂ) ×
      (LatticeLink T' ι' → ℂ)),
      (∀ l ∈ near' (cls X), p₁.1 l = p.1 l - (gradient e' lam l : ℂ)) →
      (∀ l ∈ near' (cls X), p₁.2 l = p.2 l) →
      (∀ l ∈ near X, (scale p₁).1 l = (scale p).1 l - (gradient e (Λ lam) l : ℂ)) ∧
        ∀ l ∈ near X, (scale p₁).2 l = (scale p).2 l)
    (hf : ∀ lam, f ∘ₗ gaugeSubst q sgn site (Λ lam) = gaugeSubst q' sgn' site' lam ∘ₗ f) :
    IsGaugeCovariantFst e' q' sgn' site' near' dom' (reblockFamily 𝒳 cls f scale E) := by
  intro Y lam p hp p₁ hp₁ h₁ h₂
  simp only [Extraction.reblockFamily, map_sum]
  refine sum_congr rfl fun X hX ↦ ?_
  obtain ⟨hX𝒳, rfl⟩ := mem_filter.1 hX
  obtain ⟨h₁', h₂'⟩ := hgrad X hX𝒳 lam p p₁ h₁ h₂
  rw [← AlgHom.comp_apply, map_comp_map, ← hf, ← map_comp_map, AlgHom.comp_apply,
    hE X (Λ lam) _ (hdom p hp) _ (hdom p₁ hp₁) h₁' h₂']

/-- **Read at the zero second connection, the requirement at zero second gauge is the
one-connection requirement** (`IsGaugeCovariantSingle`; QED3.tex 31a47c5 l.8673–8678, "set the
second connection and its gauge function to zero"): if `(𝒜, 0) ∈ dom` for `𝒜 ∈ dom₀`. -/
theorem IsGaugeCovariantFst.isGaugeCovariantSingle_apply_zero {ι C G T : Type*} [Finite G]
    [LinearOrder G] [AddCommGroup T] {e : ι → T} {q : ℝ} {sgn : G → ℤˣ} {site : G → T}
    {near : Finset C → Set (LatticeLink T ι)} {dom₀ : Set (LatticeLink T ι → ℂ)}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
    (hdom : ∀ A ∈ dom₀, (A, (0 : LatticeLink T ι → ℂ)) ∈ dom)
    {F : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hF : IsGaugeCovariantFst e q sgn site near dom F) :
    IsGaugeCovariantSingle e q sgn site near dom₀ (fun X A ↦ F X (A, 0)) :=
  fun X lam A hA A₁ hA₁ h₁ ↦ hF X lam (A, 0) (hdom A hA) (A₁, 0) (hdom A₁ hA₁) h₁ fun _ _ ↦ rfl

end Gauge

section ChamberGauge

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

/-- **The gauge requirement at zero second gauge along the contraction, at any radii `R ≤ R'`**
(the twin of `isGaugeCovariant_chamberContraction` at `λ' = 0`): if `𝓔` has it at the charge `e` on
the bonds within `R` steps of its polymers on `dom`, and the connection scaling maps `dom'` into
`dom`, then `𝓛 (R𝓔)^{nat}` has it at `e_{k+1} = L^{1/2} e` on the bonds within `R'` steps on
`dom'`; the chain images transform at `λ' = 0` (`gaugeSubst_chamberChainImg`). -/
theorem isGaugeCovariantFst_chamberContraction (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc) {R R' : ℕ}
    (hR : R ≤ R') (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hG : IsGaugeCovariantFst (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R (cubeIndex (n * M) (L * Nc))) dom 𝓔) :
    IsGaugeCovariantFst (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R' (cubeIndex (L * n * M) Nc)) dom'
      (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  have h : L * n * Nu = n * (L * Nu) := by ring
  have hn (X : Finset (Fin 3 → ZMod (L * Nc)))
      {l : LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3)}
      (hl : l ∈ nearLinks R (cubeIndex (n * M) (L * Nc)) X) :
      (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3))).symm l ∈
        nearLinks R' (cubeIndex (L * n * M) Nc) (X.image (torusCoarse L Nc)) :=
    nearLinks_mono hR _ _ (linkCongr_symm_mem_nearLinks hMN h hl)
  refine IsGaugeCovariantFst.reblockFamily ((hG.remainderFamily Prod.fst (fun _ ↦ ⟨rfl, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl⟩) _ ν σ 0).adjustFamily _ fun X _ lam p _ p₁ _ h₁ h₂ g ↦ ?_) 𝒳 _ _ hdom
    (gaugeScale L n Nu) (fun X _ lam p p₁ h₁ h₂ ↦ ⟨fun l hl ↦ connectionScale_gradient p p₁ lam l
      (h₁ _ (hn X hl)), fun l hl ↦ ?_⟩)
    fun lam ↦ chamberLegScaling_comp_gaugeSubst _ h _ L α e _ lam
  · have h' := gaugeSubst_chamberChainImg R hK hT n e α σ lam 0 h₁
      (fun l hl ↦ by rw [h₂ l hl]; simp) g
    rwa [add_zero] at h'
  · exact congrArg (fun z ↦ (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * z) (h₂ _ (hn X hl))

/-- **The gauge requirement at zero second gauge of `K_{k+1}`** (the twin of
`isGaugeCovariant_chamberContraction_unit` at `λ' = 0`): RN1's bonds at distance at most one, `n`
steps at mesh `1/n` at level `k` and `L n` steps at level `k + 1`. -/
theorem isGaugeCovariantFst_chamberContraction_unit (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc)
    (e α ν : ℝ) (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hG : IsGaugeCovariantFst (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc))) dom 𝓔) :
    IsGaugeCovariantFst (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks (L * n) (cubeIndex (L * n * M) Nc)) dom'
      (chamberContraction hMN e α ν σ 𝒳 𝓔) :=
  isGaugeCovariantFst_chamberContraction hMN hK (Nat.le_mul_of_pos_left n (NeZero.pos L)) e α ν σ
    𝒳 hdom hG

end ChamberGauge

/-! ### The first-connection lift: charge, lattice, reality -/

section LiftRequirements

/-- **The first-connection lift is charge conjugate** (`IsChargeConjugate` on pairs) when the
one-connection family is. -/
theorem IsChargeConjugate.extendFamily_fst {C G D₁ D₂ : Type*} [Finite G] [LinearOrder G]
    [AddCommGroup D₁] [AddCommGroup D₂] {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom₀ : Set D₁}
    {dom : Set (D₁ × D₂)} (hdom : ∀ ζ ∈ dom, ζ.1 ∈ dom₀)
    {E : Finset C → dom₀ → ExteriorAlgebra ℂ (G → ℂ)}
    (hC : IsChargeConjugate cg dom₀ (extendFamily dom₀ E)) :
    IsChargeConjugate cg dom (fun X ζ ↦ extendFamily dom₀ E X ζ.1) :=
  fun X ζ hζ ↦ hC X ζ.1 (hdom ζ hζ)

/-- **The first-connection lift is lattice covariant** for a symmetry of pairs whose first
component is the symmetry of the first connection (`connectionPairAct`). -/
theorem IsLatticeCovariant.extendFamily_fst {C G D₁ D₂ : Type*} {φ : Finset C → Finset C}
    {g₁ : D₁ → D₁} {g : D₁ × D₂ → D₁ × D₂} (hg : ∀ ζ, (g ζ).1 = g₁ ζ.1)
    {a : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom₀ : Set D₁} {dom : Set (D₁ × D₂)}
    (hdom : ∀ ζ ∈ dom, ζ.1 ∈ dom₀) {E : Finset C → dom₀ → ExteriorAlgebra ℂ (G → ℂ)}
    (hL : IsLatticeCovariant φ g₁ a dom₀ (extendFamily dom₀ E)) :
    IsLatticeCovariant φ g a dom (fun X ζ ↦ extendFamily dom₀ E X ζ.1) := fun X ζ hζ ↦ by
  change extendFamily dom₀ E (φ X) (g ζ).1 = map a (extendFamily dom₀ E X ζ.1)
  rw [hg]
  exact hL X ζ.1 (hdom ζ hζ)

/-- **The first-connection lift is real** when the one-connection family is
(`-ζ̄` has first component `-𝒜̄`). -/
theorem IsRealFamily.extendFamily_fst {C G D₁ D₂ : Type*} [LinearOrder G] [AddCommGroup D₁]
    [StarAddMonoid D₁] [AddCommGroup D₂] [StarAddMonoid D₂]
    {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom₀ : Set D₁} {dom : Set (D₁ × D₂)}
    (hdom : ∀ ζ ∈ dom, ζ.1 ∈ dom₀) {E : Finset C → dom₀ → ExteriorAlgebra ℂ (G → ℂ)}
    (hr : IsRealFamily kr dom₀ (extendFamily dom₀ E)) :
    IsRealFamily kr dom (fun X ζ ↦ extendFamily dom₀ E X ζ.1) :=
  fun X ζ hζ ↦ hr X ζ.1 (hdom ζ hζ)

end LiftRequirements

/-! ### The assembly of `K_k^ℂ` with balance on the domain -/

section Assembly

/-- **The requirements of `K_k^ℂ` on the domain assemble into the membership**
(`restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn` with the balance asked only on the
gauge domain `D = R̃_k`, which is all the restriction reads): a family of one connection that is
analytic on `D`, leg-local, reads on `D` only the bonds meeting its polymer, has finite norm on
`D`, is gauge covariant, charge conjugate and lattice covariant on `D` and balanced on `D`,
restricts to an element of `chamberSingleActivitySpace` (odd `n`, `M`). -/
theorem restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn_of_mem {n M K : ℕ}
    [NeZero n] [NeZero M] [NeZero K]
    [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))] (hn : Odd n) (hM : Odd M)
    {e ε α κ R₀ : ℝ} (he : 0 < e) (hα : 0 ≤ α)
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (han : IsAnalyticOn (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hloc : IsLocal (activityLegs ((Int.castAddHom (ZMod (n * (M * K)))).compLeft (Fin 3))
      (n * M) K) E)
    (hrd : IsReadLocal (fun X A A' ↦
      A ∈ gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      A' ∈ gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) ∧
      ∀ l : LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (n * M) K ⁻¹' (X : Set (Fin 3 → ZMod K))) →
          A l = A' l) E)
    (hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size K) (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E < ⊤)
    (hgauge : IsGaugeCovariantSingle (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) K))
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hcharge : IsChargeConjugate (chamberChargeConj (Complex.I • chamberGamma 1))
      (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hlat : ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionAct (blockSymm (n * M) r a))
        (chamberLatticeSubst (blockSymm (n * M) r a)
          (latticeSymmetrySign (n * (M * K)) (blockSymm (n * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E)
    (hbal : ∀ X, ∀ A ∈ gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3),
      ∀ T : Finset (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2),
      (T.filter fun g ↦ (ofLex g).2 = 0).card ≠ (T.filter fun g ↦ (ofLex g).2 = 1).card →
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (E X A) T = 0) :
    restrictFamily (gaugeDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3)) E ∈
      chamberSingleActivitySpace n (M * K) M K e ε α κ R₀ := by
  have ho := isOpen_splitGaugeDomain (ι := Fin 3) (n := n) (N := M * K) (M := M) (R := R₀)
    (t₁ := connectionThreshold e ε 1) (t₂ := connectionThreshold e ε 2)
    (t₃ := connectionThreshold e ε 3) (u₁ := connectionThreshold e ε 1)
    (u₂ := connectionThreshold e ε 2) (u₃ := connectionThreshold e ε 3) hα
  have hw : ∀ g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  refine ⟨⟨han.isAnalyticOn_interior_extendFamily_restrictFamily ho, fun X A ↦ hloc X A.1,
    fun X S ↦ han.continuous_repr_restrictFamily X S, ?_,
    fun X A A' h ↦ hrd X A.1 A'.1 ⟨A.2, A'.2, h⟩⟩, hgauge.extendFamily_restrictFamily,
    hcharge.extendFamily_restrictFamily fun A hA ↦ neg_mem_gaugeDomain hA,
    fun S hS r hr hSr a ↦ (hlat S hS r hr hSr a).extendFamily_restrictFamily
      fun A hA ↦ connectionAct_blockSymm_mem_gaugeDomain hn hM r a hA,
    fun X A T hT ↦ hbal X A.1 A.2 T hT⟩
  simp only [hw, activityNorm_restrictFamily]
  exact hfin

end Assembly

/-! ### The proposition on `K_k` -/

section OneStatement

variable {n L M Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nc]
  [LinearOrder (ActivityLeg (n * (L * (M * Nc))) (n * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg (L * n * (M * Nc)) (L * n * M) (Fin 2 ⊕ Fin 2))]

/-- **[RN1, prop:rg-activity-contraction] on `K_k`, as one statement** (READING / OPEN:
the print states the proposition for `𝓔 ∈ K_k^{x,ℂ}`, QED3.tex 31a47c5 l.10013–10035, and
passes to `K_k` through l.10034–10035, l.8673–8678 and l.13546; here the pair proof read at one
connection). At the chamber objects and RN1's radii (`R̃_j` of radius `L M` at both levels), odd
`n`, `L`, `M`, the antiperiodic extraction signs `polymerLiftSign` and the wall-connected polymers
`𝒫_k` (`connectedPolymers`), under eq:rg-adjustment-charge-condition, eq:rg-contraction-parameters
and eq:rg-contraction-polymer-parameters (the hypotheses of the pair statement
`chamberContraction_mem_chamberActivitySpace`): for `E ∈ K_k^ℂ` (`chamberSingleActivitySpace`),
the family `𝓛E : Y, 𝒜' ↦ 𝓛 (R E)^{nat}(Y; 𝒜', 0)` of the first-connection lift
`(𝒜, 𝒞) ↦ E(𝒜)`, restricted to `R̃_{k+1}`,
* lies in `K_{k+1}^ℂ` (charge `e_{k+1} = L^{1/2} e`, torus side `ℓ / L`);
* satisfies eq:rg-contraction-norm, `‖𝓛E‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} ‖E‖_k ≤ c_fl L^{-1/4+2ε}
  ‖E‖_k`, `c_fl = 61 c_X K₀`, and eq:rg-contraction-window for the windows `w_j^E = e_j^{1/4-7ε}`;
* is real when `E` is (the real subspaces, `𝐊 = conj ∘ map (chamberReality (γ₅ (iγ₂)))`);
* is the restriction of the pair map (the proposition's last sentence): for every pair family `𝓔`
  with `𝓔(X; 𝒜, 0) = E(X; 𝒜)` (`E` extended by zero), `𝓛 (R𝓔)^{nat}(Y; 𝒜', 0) = 𝓛E(Y; 𝒜')`.
The linearity printed at l.10022 is not restated here. -/
theorem chamberContraction_extendFamily_fst_mem_chamberSingleActivitySpace (hn : Odd n)
    (hLo : Odd L) (hMo : Odd M) {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200)
    (hα : 1 - ε < α) (hα1 : α < 1) (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e)
    (he4 : e ^ ε ≤ 1 / 4) (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1) (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1)
    (hN : 13 * L ^ 2 * M ≤ L * (M * Nc)) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ)
    (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ} (hν : 0 < ν)
    {E : Finset (Fin 3 → ZMod (L * Nc)) →
      gaugeDomain (ι := Fin 3) n (L * (M * Nc)) M ((L : ℝ) * M) α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * (M * Nc))) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n (L * (M * Nc)) M (L * Nc) e ε α κ ((L : ℝ) * M)) :
    restrictFamily (gaugeDomain (ι := Fin 3) (L * n) (M * Nc) M ((L : ℝ) * M) α
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
        (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
      (fun Y A ↦ chamberContraction (rfl : M * Nc = M * Nc) e α ν
        (polymerLiftSign (n * M) (L * Nc)) (connectedPolymers (L * Nc))
        (fun X ζ ↦ extendFamily _ E X ζ.1) Y (A, 0)) ∈
      chamberSingleActivitySpace (L * n) (M * Nc) M Nc ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε α κ
        ((L : ℝ) * M) ∧
    activityNorm (fun j : ActivityLeg (L * n * (M * Nc)) (L * n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size Nc) Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * n) (M * Nc) M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (fun Y A ↦ chamberContraction (rfl : M * Nc = M * Nc) e α ν
          (polymerLiftSign (n * M) (L * Nc)) (connectedPolymers (L * Nc))
          (fun X ζ ↦ extendFamily _ E X ζ.1) Y (A, 0))) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) *
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κ (size (L * Nc)) Set.univ E ∧
    ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2)) *
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κ (size (L * Nc)) Set.univ E ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 2 * ε)) *
        activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1)
          κ (size (L * Nc)) Set.univ E ∧
    activityNorm (fun j : ActivityLeg (L * n * (M * Nc)) (L * n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1) κ (size Nc) Set.univ
      (restrictFamily (gaugeDomain (ι := Fin 3) (L * n) (M * Nc) M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (fun Y A ↦ chamberContraction (rfl : M * Nc = M * Nc) e α ν
          (polymerLiftSign (n * M) (L * Nc)) (connectedPolymers (L * Nc))
          (fun X ζ ↦ extendFamily _ E X ζ.1) Y (A, 0))) /
        ENNReal.ofReal (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε)) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 11 * ε / 2)) *
        (activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
          (ofLex g).1) κ (size (L * Nc)) Set.univ E / ENNReal.ofReal (e ^ (1 / 4 - 7 * ε))) ∧
    (IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) n (L * (M * Nc)) M ((L : ℝ) * M) α (connectionThreshold e ε 1)
          (connectionThreshold e ε 2) (connectionThreshold e ε 3)) (extendFamily _ E) →
      IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (gaugeDomain (ι := Fin 3) (L * n) (M * Nc) M ((L : ℝ) * M) α
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
          (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
        (extendFamily _ (restrictFamily (gaugeDomain (ι := Fin 3) (L * n) (M * Nc) M
            ((L : ℝ) * M) α (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3))
          (fun Y A ↦ chamberContraction (rfl : M * Nc = M * Nc) e α ν
            (polymerLiftSign (n * M) (L * Nc)) (connectedPolymers (L * Nc))
            (fun X ζ ↦ extendFamily _ E X ζ.1) Y (A, 0))))) ∧
    ∀ 𝓔 : Finset (Fin 3 → ZMod (L * Nc)) →
        (LatticeLink (Fin 3 → ZMod (n * (L * (M * Nc)))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (n * (L * (M * Nc)))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * (M * Nc))) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ),
      (∀ X A, 𝓔 X (A, 0) = extendFamily _ E X A) → ∀ Y A,
        chamberContraction (rfl : M * Nc = M * Nc) e α ν (polymerLiftSign (n * M) (L * Nc))
            (connectedPolymers (L * Nc)) 𝓔 Y (A, 0) =
          chamberContraction (rfl : M * Nc = M * Nc) e α ν (polymerLiftSign (n * M) (L * Nc))
            (connectedPolymers (L * Nc)) (fun X ζ ↦ extendFamily _ E X ζ.1) Y (A, 0) := by
  have hα0 : 0 ≤ α := by linarith
  have hL2400 := le_of_le_rpow_large hL
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast NeZero.one_le
  have hNR : (13 : ℝ) * L ^ 2 * M ≤ L * ((M * Nc : ℕ) : ℝ) := by exact_mod_cast hN
  have hM2 : ((M / 2 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.div_le_self M 2
  have hLM : (L : ℝ) ≤ L * M := le_mul_of_one_le_right (by linarith) hM1
  have hML : (M : ℝ) ≤ L * M := le_mul_of_one_le_left (by linarith) hL1
  have hR₀0 : (0 : ℝ) ≤ L * M := by positivity
  have hR' : ((M / 2 : ℕ) + (L : ℝ) * M) / L + 1 ≤ (L : ℝ) * M := by
    rw [div_add_one hL0.ne', div_le_iff₀ hL0]
    linarith [mul_le_mul_of_nonneg_right hL2400 hR₀0]
  have h13 : (13 : ℝ) * L * M ≤ ((M * Nc : ℕ) : ℝ) :=
    le_of_mul_le_mul_left (by linarith [hNR]) hL0
  have hNu : 2 * (((M / 2 : ℕ) + (L : ℝ) * M) / L + 1) ≤ ((M * Nc : ℕ) : ℝ) := by linarith
  have h13N : 13 * L ≤ Nc := by
    have h' : L * M * (13 * L) ≤ L * M * Nc := by
      calc L * M * (13 * L) = 13 * L ^ 2 * M := by ring
        _ ≤ L * (M * Nc) := hN
        _ = L * M * Nc := by ring
    exact Nat.le_of_mul_le_mul_left h' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))
  have hL1N := NeZero.one_le (n := L)
  have hK : 5 ≤ L * Nc := by nlinarith
  have hLN : 2 * (L + 2) ≤ L * Nc := by nlinarith
  have he' : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e := mul_pos (Real.rpow_pos_of_pos hL0 _) he
  have hσ : ∀ (X : Finset (Fin 3 → ZMod (L * Nc))) (v : ChamberSite (n * (L * (M * Nc)))),
      polymerLiftSign (n * M) (L * Nc) X v = 1 ∨ polymerLiftSign (n * M) (L * Nc) X v = -1 :=
    fun X v ↦ mul_self_eq_one_iff.1 (polymerLiftSign_mul_self _ _ X v)
  have h𝒳 : ∀ X ∈ connectedPolymers (L * Nc), ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected := fun X hX ↦ mem_connectedPolymers.1 hX
  have hc₀ : 0 ≤ 61 * (sizeConst * count₀) := by
    unfold sizeConst count₀
    positivity
  have hU : ∀ ζ ∈ connectionDomain (ι := Fin 3) (L * n) (M * Nc) M ((L : ℝ) * M) α
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)),
      connectionScale L n (M * Nc) ζ ∈ connectionDomain n (L * (M * Nc)) M ((L : ℝ) * M) α
        (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) := fun ζ hζ ↦
    (connectionScale_mem he (by linarith) hα0 (NeZero.pos M) hR₀0 hR' hNu hζ).2
  have h0 : (0 : (LatticeLink (Fin 3 → ZMod (n * (L * (M * Nc)))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * (M * Nc)))) (Fin 3) → ℂ)) ∈ connectionDomain n
        (L * (M * Nc)) M ((L : ℝ) * M) α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) :=
    zero_mem_connectionDomain n (L * (M * Nc)) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _)
  have hmaps : ∀ A ∈ gaugeDomain (ι := Fin 3) (L * n) (M * Nc) M ((L : ℝ) * M) α
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
      (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3),
      (A, (0 : LatticeLink (Fin 3 → ZMod (L * n * (M * Nc))) (Fin 3) → ℂ)) ∈
        connectionDomain (ι := Fin 3) (L * n) (M * Nc) M ((L : ℝ) * M) α
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) := fun A hA ↦ by
    rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three] at hA
    exact ⟨hA, zero_mem_differenceDomain_chamber he'⟩
  have hfst : ∀ ζ ∈ connectionDomain (ι := Fin 3) n (L * (M * Nc)) M ((L : ℝ) * M) α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε)),
      ζ.1 ∈ gaugeDomain (ι := Fin 3) n (L * (M * Nc)) M ((L : ℝ) * M) α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) := by
    intro ζ hζ
    rw [connectionThreshold_one, connectionThreshold_two, connectionThreshold_three]
    exact (Set.mem_prod.1 hζ).1
  have hw : ∀ g : ActivityLeg (n * (L * (M * Nc))) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      ((activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal : ℝ) =
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1 := fun g ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos he _).le
      (Real.rpow_pos_of_pos he _).le _)
  obtain ⟨h1, h2, h3, h4, -⟩ := mem_chamberSingleActivitySpace_iff.1 hE
  have hfinE : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * Nc)) Set.univ E < ⊤ := by
    simpa only [hw] using h1.2.2.2.1
  obtain ⟨hlift, -⟩ := extendFamily_fst_mem_activitySpace
    (isOpen_splitGaugeDomain (ι := Fin 3) (n := n) (N := L * (M * Nc)) (M := M)
      (R := (L : ℝ) * M) hα0)
    hfst (rd₀ := fun X B B' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (n * (L * (M * Nc)))) (Fin 3),
      l.Meets (Pi.single · 1) (cubeIndex (n * M) (L * Nc) ⁻¹' (X : Set (Fin 3 → ZMod (L * Nc)))) →
        B l = B' l)
    (rd := AgreeOnMeets (cubeIndex (n * M) (L * Nc))) (fun X ζ ζ' h l hl ↦ (h l hl).1) h1
  have hGl := IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst hfst h2
  have hGc := isGaugeCovariantFst_chamberContraction_unit (rfl : M * Nc = M * Nc) hK e α ν
    (polymerLiftSign (n * M) (L * Nc)) (connectedPolymers (L * Nc)) hU hGl
  have hT3 := activityNorm_restrictFamily_chamberContraction_extendFamily_fst_le hn hε hεbar hα
    hα1 hL he he4 h160 h9 h90 rfl hN h𝒳 hκ hLκ hν hσ hE
  have hT4 := activityNorm_restrictFamily_chamberContraction_extendFamily_fst_div_le hn hε hεbar
    hα hα1 hL he he4 h160 h9 h90 rfl hN h𝒳 hκ hLκ hν hσ hE
  have hd : Differentiable ℂ fun A : LatticeLink (Fin 3 → ZMod (L * n * (M * Nc))) (Fin 3) → ℂ ↦
      (A, (0 : LatticeLink (Fin 3 → ZMod (L * n * (M * Nc))) (Fin 3) → ℂ)) :=
    differentiable_id.prodMk (differentiable_const _)
  have hcc := isAnalyticOn_chamberContraction (rfl : M * Nc = M * Nc) e α ν
    (polymerLiftSign (n * M) (L * Nc)) (connectedPolymers (L * Nc)) (fun ζ hζ ↦ hU ζ hζ)
    hlift.1.1
  have hC : ∀ β γ, γ ≠ Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1) β →
      (Complex.I • chamberGamma 1) β γ = 0 := by
    intro β γ h
    rw [chamberGamma, Matrix.fromBlocks_smul, smul_zero, smul_neg, ← neg_smul]
    exact fromBlocks_smul_pauli_one_eq_zero _ _ β γ h
  refine ⟨restrictFamily_mem_chamberSingleActivitySpace_of_isAnalyticOn_of_mem (hLo.mul hn) hMo
    he' hα0 (fun Y S ↦ (hcc Y S).comp hd.differentiableOn fun A hA ↦ hmaps A hA)
    (fun Y A ↦ isLocal_chamberContraction (rfl : M * Nc = M * Nc) hK e α ν _ _ hlift.1.2 Y (A, 0))
    (fun Y A A' h ↦ isReadLocal_chamberContraction_of_mapsTo (rfl : M * Nc = M * Nc) hK e α ν _ _
      (fun ζ hζ ↦ hU ζ hζ) hlift.2.2 Y (A, 0) (A', 0)
      ⟨hmaps A h.1, hmaps A' h.2.1, fun l hl ↦ ⟨h.2.2 l hl, rfl⟩⟩) ?_
    (hGc.isGaugeCovariantSingle_apply_zero hmaps) (fun Y A hA ↦ ?_) ?_ ?_, hT3, ?_, hT4, ?_, ?_⟩
  · rw [← activityNorm_restrictFamily]
    exact hT3.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinE)
  · have h' := isChargeConjugate_chamberContraction (rfl : M * Nc = M * Nc) e α ν
      (polymerLiftSign (n * M) (L * Nc)) (connectedPolymers (L * Nc)) hU h0
      (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)) hC
      (IsChargeConjugate.extendFamily_fst hfst h3) Y (A, 0) (hmaps A hA)
    rwa [Prod.neg_mk, neg_zero] at h'
  · intro S hS r hr hSr a'
    have hE4 := h4 S hS r hr hSr ((L : ℤ) • a' + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)))
    rw [blockSymm_one_fineTranslation, ← blockSymm_mul_eq (hn.mul hMo) hLo,
      show L * (n * M) = L * n * M from (mul_assoc L n M).symm] at hE4
    have hP := isLatticeCovariant_chamberContraction_polymerLiftSign (rfl : M * Nc = M * Nc) hLN hLo
      (hn.mul hMo) e α ν r a' _ (connectedPolymers (L * Nc)) h𝒳
      (fun X ↦ by
        rw [mem_connectedPolymers, mem_connectedPolymers]
        exact connected_induce_finsetCongr_toPerm _ X)
      hU h0 (IsLatticeCovariant.extendFamily_fst (fun _ ↦ rfl) hfst hE4)
    intro Y A hA
    have h' := hP Y (A, 0) (hmaps A hA)
    simp only [connectionPairAct, LinearMap.prodMap_apply, map_zero] at h'
    exact h'
  · intro Y A hA T hT
    refine hGc.repr_eq_zero_of_sum_ne_zero he'.ne' Y (hmaps A hA) ?_
    rw [sum_barSign_eq_card_sub_card]
    omega
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (rpow_contraction_le hL1 hε.le) hc₀)) _
  · intro hr
    have hϰ : chamberGammaFive * (Complex.I • chamberGamma 1) =
        Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1) 0 := by
      simp only [chamberGammaFive, chamberGamma, Matrix.fromBlocks_smul,
        Matrix.fromBlocks_multiply]
      congr 1 <;> simp [neg_smul, smul_neg]
    rw [hϰ] at hr ⊢
    have hP := isRealFamily_chamberContraction (rfl : M * Nc = M * Nc) e α ν
      (polymerLiftSign (n * M) (L * Nc))
      (fun X ↦ funext fun v ↦ by rcases hσ X v with h | h <;> simp [h])
      (connectedPolymers (L * Nc)) hU h0 _ (fromBlocks_zero_smul_pauli_one_eq_zero _ _)
      (IsRealFamily.extendFamily_fst hfst hr)
    refine IsRealFamily.extendFamily_restrictFamily (fun Y A hA ↦ ?_)
      fun A hA ↦ neg_star_mem_gaugeDomain hA
    have h' := hP Y (A, 0) (hmaps A hA)
    rwa [show -star ((A, 0) : (LatticeLink (Fin 3 → ZMod (L * n * (M * Nc))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * (M * Nc))) (Fin 3) → ℂ)) = (-star A, 0) from
      Prod.ext rfl (by simp)] at h'
  · intro 𝓔 h𝓔 Y A
    refine chamberContraction_congr (rfl : M * Nc = M * Nc) e α ν _ _ (fun X ↦ ?_) (fun X ↦ ?_) Y
    · exact (congrArg (𝓔 X) Prod.mk_zero_zero.symm).trans (h𝓔 X 0)
    · exact (congrArg (𝓔 X) (connectionScale_fst_zero L n (M * Nc) (A, 0))).trans (h𝓔 X _)

end OneStatement

end AbelianGauge.Extraction
