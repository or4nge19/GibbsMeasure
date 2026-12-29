/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisLinkFold

/-!
# The twisted closing slab between two link planes along `x₁`

The closing slab of a twisted torus cut along `x₁` at link planes (the slab of `D(a, 2a, c)`
ending at the closing vector `a e₋ = a e₁ - a e₂`) has the step `t e₁ + d`, `d` of height `0`. On
the dual mirror space of the link level its slab operator is `diag(-g) V_d 𝔖[G]`, `𝔖[G]` the
standard link slab operator of the Grassmann insertion `G` (any parity), `g = ±1` the closing gauge
and `diag(-g) V_d` the unitary closing operator
(`AbelianGauge.axisLinkClosingOp`, `AbelianGauge.axisLinkShear_eq_comp`): the translation of the
upper mirror data in [LP1] `eq:slab-operator-rules`, as used by the second line of
`prop:slab-fold-holder`, and the printed closing operator `V_g⁻¹ U_f^{(1 + χ(g))/2}` of
`eq:slab-trace`.

* **The crossing modes translated along the mirrors**
  (`AffineSignedPerm.fockCharge_map_modeRelabel`, `AffineSignedPerm.slabCross_link_modeRelabel`):
  the charge of a translated Fock state is read through the translation of the cut links, and the
  crossing coefficients of a link level in the trivial field are invariant.
* **Block kernels relabeled on the output side** (`MeasureTheory.sigmaRelabelOp`,
  `MeasureTheory.transferOp_sigmaKernel_eq_sigmaRelabelOp_comp`): `𝔖[g'] = M_σ V_{ρ, f} 𝔖[g]`,
  `M_σ V_{ρ, f}` unitary (`MeasureTheory.sigmaRelabelOp_mem_unitary`).
* **The translation rule of the dual slab operators** (`AbelianGauge.dualSlabEntry_add_step`,
  `AbelianGauge.dualTranslateOp`, `AbelianGauge.transferOp_dualSlabKernel_add_step`): the slab of
  step `v + d` with `diag(ε)` on its upper Fock states is `diag(ε) V_d 𝔖_v`.
* **The sheared closing link slab** (`AbelianGauge.dualSlabKernel_axisLink_shear`,
  `AbelianGauge.axisLinkShear_eq_comp`): the closing gauge `g = ±1`, acting on the generators of
  the insertion, and the closing parity become the weights `-g` of the upper crossing modes.
* **The closing operator and the sheared closing slab along any normal**
  (`AbelianGauge.dualClosingOp`, `AbelianGauge.dualSlabOp_shear_eq_comp_of_gap`): the slab of
  step `v + d` from a class `c` to a class `c'` in `u · dg` with the closing parity is
  `diag(-g) V_d 𝔖_v`; the case `c' = c` (`AbelianGauge.dualSlabOp_shear_eq_comp`) and the
  link-plane closing (`axisLinkClosingOp`, `axisLinkShear_eq_comp`) are its instances.
* **The trace formula of a twisted straight chain along any normal**
  (`AbelianGauge.chamberFunctional_slabTwist_eq_tsum_inner`): `Z_𝕋[Φ] = Tr (diag(-g) V_d
  𝔖[F_{2k+1}] ⋯ 𝔖[F_0])`; the link-plane Grassmann case is its instance.
* **The trace formula of the twisted chain**
  (`AbelianGauge.integral_photonFermionWeight_axisLinkTwist_eq_tsum_inner`):
  `Z_𝕋[G] = Tr (diag(-G) V_d 𝔖[Y_{2k+1}] ⋯ 𝔖[Y_0])` in every countable Hilbert basis, for the
  twisted torus cut along `x₁` at link planes.
* **The trace formula of the twisted chain, Grassmann insertions**
  (`AbelianGauge.chamberFunctional_axisLinkTwist_eq_tsum_inner`):
  `Z_𝕋[Φ] = Tr (diag(-G) V_d 𝔖[F_{2k+1}] ⋯ 𝔖[F_0])` for insertions `F_l` of any parity, the
  closing gauge `G` acting on the generators of the last one.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-operator-rules`), §4.3 (`prop:slab-fold-holder`, `thm:slab-chessboard`,
  `eq:slab-chessboard-coordinate` with the walls at the link planes `x₁ ∈ ℤ + ½`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) {Sp : Type*} {d : X} (hd : h d = 0)

/-- The site of a crossing mode translated by `d` (height `0`) is the translated site. -/
theorem crossSite_modeRelabel {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2) :
    crossSite h m (modeRelabel (chainModeTranslate h m Sp hd o') q) =
      (((crossSite h m q).1.1 + d, (crossSite h m q).1.2), (crossSite h m q).2) := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  unfold crossSite
  by_cases hε : ε = 0 <;> simp [hε, modeRelabel, chainModeTranslate, keySiteTranslate]

/-- The partner of a crossing mode translated by `d` is the translated partner. -/
theorem crossPartner_modeRelabel {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2) :
    crossPartner h m (modeRelabel (chainModeTranslate h m Sp hd o') q) =
      (((crossPartner h m q).1.1 + d, (crossPartner h m q).1.2), (crossPartner h m q).2) := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  unfold crossPartner
  by_cases hε : ε = 0 <;> simp [hε, modeRelabel, chainModeTranslate, keySiteTranslate]

variable [DecidableEq X] (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite)

/-- **The charge of a crossing mode translated by `d`** (height `0`) is its charge read through
the translation of the cut links by `-d`. -/
theorem crossCharge_modeRelabel {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2)
    (b : cutCells (fun i ↦ p (Pi.single i 1)) hfin o' 1) :
    crossCharge h m p hfin (modeRelabel (chainModeTranslate h m Sp hd o') q) b =
      crossCharge h m p hfin q
        ((cutCellTranslate (fun i ↦ p (Pi.single i 1)) hfin hd o' 1).symm b) := by
  unfold crossCharge
  rw [crossSite_modeRelabel hd, crossPartner_modeRelabel hd]
  have e1 : chamberNeighbor p ((crossSite h m q).1.1 + d, (crossSite h m q).1.2)
      (Fin.last (n + 1)) = ((crossPartner h m q).1.1 + d, (crossPartner h m q).1.2) ↔
      chamberNeighbor p (crossSite h m q).1 (Fin.last (n + 1)) = (crossPartner h m q).1 := by
    rw [chamberNeighbor_add_fst, Prod.ext_iff, Prod.ext_iff, add_left_inj]
  have e2 : bondLink p ((crossSite h m q).1.1 + d, (crossSite h m q).1.2) = b.1 ↔
      bondLink p (crossSite h m q).1 =
        ((cutCellTranslate (fun i ↦ p (Pi.single i 1)) hfin hd o' 1).symm b).1 := by
    rw [bondLink_add]
    change _ ↔ _ = cellTranslate (-d) b.1
    constructor
    · rintro h
      rw [← h, cellTranslate_neg_cellTranslate]
    · rintro h
      rw [h, cellTranslate_cellTranslate_neg]
  simp only [e1, e2]

/-- **The charge of a Fock state translated by `d`** is its charge read through the translation of
the cut links by `-d` (`crossCharge_modeRelabel`). -/
theorem fockCharge_map_modeRelabel {o' : ℤ} (I : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    fockCharge h m p hfin (I.map (modeRelabel (chainModeTranslate h m Sp hd o')).toEmbedding) =
      fockCharge h m p hfin I ∘
        (cutCellTranslate (fun i ↦ p (Pi.single i 1)) hfin hd o' 1).symm := by
  funext b
  simp only [fockCharge, Finset.sum_map, Finset.sum_apply, Function.comp_apply,
    Equiv.coe_toEmbedding, crossCharge_modeRelabel p hd hfin]

end AffineSignedPerm

namespace AffineSignedPerm

section LinkRelabel

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X} (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
  {o' : ℤ} (hodd : ∀ x, h x ≠ o') [DecidableEq X] {Sp : Type*} [DecidableEq Sp]
  {γ : Fin (n + 1) → Matrix Sp Sp ℂ} {j : Sp → ℂ} (hJ : spinMatrix γ (unitNormal m) = diagonal j)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
  [∀ k, Fintype (keySite h m Sp k)] {d : X} (hd : h d = 0)

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)] in
include hm hh hodd hJ in
/-- **The crossing coefficients of a link level in the trivial field are invariant under the
translation of the modes along the mirrors** (`slabCross_link_apply`): they depend on a mode only
through the bond joining its pair of sites and their spins. -/
theorem slabCross_link_modeRelabel (v : X) (q : chainMode h m Sp o' ×ₗ Fin 2) :
    slabCross h m p γ w ρ M (fun _ ↦ 1) v (modeRelabel (chainModeTranslate h m Sp hd o') q) =
      slabCross h m p γ w ρ M (fun _ ↦ 1) v q := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [modeRelabel_toLex, chainModeTranslate_toLex, slabCross_link_apply hm hh hodd hJ w ρ M,
    slabCross_link_apply hm hh hodd hJ w ρ M]
  have hn : chamberNeighbor p (keySiteTranslate h m Sp hd _ zl).1.1 (Fin.last (n + 1)) =
      (keySiteTranslate h m Sp hd _ zu).1.1 ↔
        chamberNeighbor p zl.1.1 (Fin.last (n + 1)) = zu.1.1 :=
    chamberNeighbor_siteAdd_iff d zl.1 zu.1 _
  simp only [hn]
  rfl

end LinkRelabel

end AffineSignedPerm

namespace MeasureTheory

section SigmaTranslate

variable {O : Type*} {Z : O → Type*} [∀ q, MeasurableSpace (Z q)] [∀ q, Zero (Z q)]
  [DecidableEq O] {S : Type*} [MeasurableSpace S] (ζ : ∀ q, Measure (Z q))
  [∀ q, SigmaFinite (ζ q)]

omit [∀ q, Zero (Z q)] [DecidableEq O] in
/-- **The signed relabeling `M_σ V_{ρ, f}` of the disjoint union of the mirror spaces**
(`(M_σ V_{ρ, f} F)(z, K) = σ(K) F(ρ z, f K)` on the block `q` of `z`, `ρ` measure preserving, `f`
relabelings of the blocks, `|σ| = 1`): the operator `U` of the relabeling rule
`transferOp_sigmaKernel_eq_sigmaRelabelOp_comp`, e.g. the translation `V_v` of the mirror data in
[LP1] `eq:slab-operator-rules` with the mode signs. -/
noncomputable def sigmaRelabelOp [Finite O] {Φ : O → Type*} [MeasurableSpace (Σ q, Φ q)]
    [Countable (Σ q, Φ q)] [MeasurableSingletonClass (Σ q, Φ q)] (ρ : ∀ q, Z q ≃ᵐ Z q)
    (hρ : ∀ q, MeasurePreserving (ρ q) (ζ q) (ζ q)) (f : ∀ q, Φ q ≃ Φ q) (σ : ∀ q, Φ q → ℂ)
    (hσ : ∀ q x, ‖σ q x‖ = 1) :
    Lp ℂ 2 ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q))) :=
  (Lp.unitMulₗᵢ (fun p : (Σ q, Z q) × (Σ q, Φ q) ↦ σ p.2.1 p.2.2)
      ((measurable_of_countable fun I : Σ q, Φ q ↦ σ I.1 I.2).comp measurable_snd)
      fun _ ↦ hσ _ _).toContinuousLinearMap ∘L
    (Lp.compMeasurePreservingₗᵢ ℂ ((MeasurableEquiv.sigmaCongrRight ρ).prodCongr
      (MeasurableEquiv.ofCountable (Equiv.sigmaCongrRight f)))
      ((MeasurePreserving.sigmaCongrRight ρ hρ).prod (MeasurableEquiv.measurePreserving_count
        (MeasurableEquiv.ofCountable _)))).toContinuousLinearMap

omit [∀ q, Zero (Z q)] [DecidableEq O] in
/-- **The signed relabeling `M_σ V_{ρ, f}` is unitary**
(`unitMul_comp_compMeasurePreserving_mem_unitary`). -/
theorem sigmaRelabelOp_mem_unitary [Finite O] {Φ : O → Type*} [MeasurableSpace (Σ q, Φ q)]
    [Countable (Σ q, Φ q)] [MeasurableSingletonClass (Σ q, Φ q)] (ρ : ∀ q, Z q ≃ᵐ Z q)
    (hρ : ∀ q, MeasurePreserving (ρ q) (ζ q) (ζ q)) (f : ∀ q, Φ q ≃ Φ q) (σ : ∀ q, Φ q → ℂ)
    (hσ : ∀ q x, ‖σ q x‖ = 1) :
    sigmaRelabelOp ζ ρ hρ f σ hσ ∈
      unitary (Lp ℂ 2 ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma ζ).prod (Measure.count : Measure (Σ q, Φ q)))) :=
  unitMul_comp_compMeasurePreserving_mem_unitary _ _ _ _ _

/-- **The relabeling rule for block kernels on the disjoint union of the mirror spaces** (the
output-side translation of the mirror data in [LP1] `eq:slab-operator-rules`, for block kernels):
for block integrands `g(z, w, z') = (E(z, w, z') placed on (a, b))ᵀ` and `g'` likewise with `E'`,
where `E'(z, w, z')_{K K''} = σ(K'') E(z, w, ρ z')_{K, f K''}`, `ρ` measure preserving, `f`
relabelings of the blocks and `|σ| = 1`, the transfer operator of `g'` is `M_σ V_{ρ, f} 𝔖[g]`
(`sigmaRelabelOp`, unitary by `sigmaRelabelOp_mem_unitary`; `transferOp_eq_unitMul_comp`). -/
theorem transferOp_sigmaKernel_eq_sigmaRelabelOp_comp [Finite O] {Φ : O → Type*}
    [MeasurableSpace (Σ q, Φ q)] [Countable (Σ q, Φ q)] [MeasurableSingletonClass (Σ q, Φ q)]
    {ν : Measure S} [SigmaFinite ν] {a b : O} {E E' : Z a → S → Z b → Matrix (Φ a) (Φ b) ℂ}
    (ρ : ∀ q, Z q ≃ᵐ Z q) (hρ : ∀ q, MeasurePreserving (ρ q) (ζ q) (ζ q)) (f : ∀ q, Φ q ≃ Φ q)
    (σ : ∀ q, Φ q → ℂ) (hσ : ∀ q x, ‖σ q x‖ = 1)
    (hrel : ∀ z w z' K K'', E' z w z' K K'' = σ b K'' * E z w (ρ b z') K (f b K''))
    (hg : ∀ I I', Measurable fun q : (Z a × S) × Z b ↦
      (Matrix.sigmaBlock a b (E q.1.1 q.1.2 q.2))ᵀ I I')
    (h2 : ∫⁻ p, (∫⁻ w, ‖(Matrix.sigmaBlock a b (E p.2.1 w p.1.1))ᵀ p.1.2 p.2.2‖ₑ ∂ν) ^ 2
      ∂(((ζ b).prod (Measure.count : Measure (Σ q, Φ q))).prod ((ζ a).prod Measure.count)) ≠
        ⊤) :
    transferOp ν (Measure.sigma ζ)
        (sigmaKernel a b fun z w z' ↦ (Matrix.sigmaBlock a b (E' z w z'))ᵀ) =
      sigmaRelabelOp ζ ρ hρ f σ hσ ∘L transferOp ν (Measure.sigma ζ)
          (sigmaKernel a b fun z w z' ↦ (Matrix.sigmaBlock a b (E z w z'))ᵀ) := by
  classical
  set A : (Σ q, Z q) × (Σ q, Φ q) ≃ᵐ (Σ q, Z q) × (Σ q, Φ q) :=
    (MeasurableEquiv.sigmaCongrRight ρ).prodCongr
      (MeasurableEquiv.ofCountable (Equiv.sigmaCongrRight f)) with hAdef
  have hA : MeasurePreserving A ((Measure.sigma ζ).prod Measure.count)
      ((Measure.sigma ζ).prod Measure.count) :=
    (MeasurePreserving.sigmaCongrRight ρ hρ).prod
      (MeasurableEquiv.measurePreserving_count (MeasurableEquiv.ofCountable _))
  set s : (Σ q, Z q) × (Σ q, Φ q) → ℂ := fun p ↦ σ p.2.1 p.2.2 with hsdef
  have hs : Measurable s :=
    (measurable_of_countable fun I : Σ q, Φ q ↦ σ I.1 I.2).comp measurable_snd
  have h1 : ∀ y, ‖s y‖ = 1 := fun y ↦ hσ _ _
  have hrelS : ∀ x w x' I' I,
      sigmaKernel a b (fun z w z' ↦ (Matrix.sigmaBlock a b (E' z w z'))ᵀ) x w x' I' I =
        s (x', I') * sigmaKernel a b (fun z w z' ↦ (Matrix.sigmaBlock a b (E z w z'))ᵀ)
          x w (A (x', I')).1 (A (x', I')).2 I := by
    rintro ⟨c, z⟩ w ⟨c', z'⟩ ⟨d', K''⟩ ⟨d, K⟩
    have hAx : A (⟨c', z'⟩, ⟨d', K''⟩) = (⟨c', ρ c' z'⟩, ⟨d', f d' K''⟩) := rfl
    rw [hAx]
    change _ = σ d' K'' * _
    by_cases hc : c = a ∧ c' = b
    · obtain ⟨rfl, rfl⟩ := hc
      rw [sigmaKernel_mk, sigmaKernel_mk, Matrix.transpose_apply, Matrix.transpose_apply]
      by_cases hd : d = c ∧ d' = c'
      · obtain ⟨rfl, rfl⟩ := hd
        rw [Matrix.sigmaBlock_apply_mk, Matrix.sigmaBlock_apply_mk, hrel]
      · simp only [Matrix.sigmaBlock, Matrix.of_apply, hd, dite_false, mul_zero]
    · rw [sigmaKernel_of_not _ _ _ hc, sigmaKernel_of_not _ _ _ hc]
      simp
  have key := transferOp_eq_unitMul_comp A hA s hs h1 hrelS (measurable_sigmaKernel a b hg)
    ((lintegral_transferAbsKernel_sigmaKernel_sq ζ a b ν _).trans_ne h2)
  exact key

end SigmaTranslate

end MeasureTheory

namespace AbelianGauge

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {h : X →+ ℤ} {e : ι → X}
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {k : ℕ} {r : ℝ} {w : X} (hw : h w = 0)

include hw in
/-- **The Gaussian of a slab with the step `v + w`** is the Gaussian with the step `v`, `w` of
height `0` (the upper collar is translated onto itself; `slabWeight_add_step`). -/
theorem slabGauss_add_step (κ : ℝ) (v : X) (o' : ℤ) {o H : ℤ}
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) :
    slabGauss e hfin δ r κ (v + w) o' D = slabGauss e hfin δ r κ v o' D := by
  have hC : (∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-(κ * slabField e hfin δ r D (cellTranslate (v + w) c) ^ 2))) =
      ∏ c ∈ collarCells e hfin δ o' (k + 1),
        Real.exp (-(κ * slabField e hfin δ r D (cellTranslate v c) ^ 2)) := by
    refine Finset.prod_nbij' (fun c ↦ cellTranslate w c) (fun c ↦ cellTranslate (-w) c)
      (fun c hc ↦ (cellTranslate_mem_collarCells_iff hw c).2 hc)
      (fun c hc ↦ (cellTranslate_mem_collarCells_iff (map_neg_eq_zero_of_eq_zero hw) c).2 hc)
      (fun c _ ↦ cellTranslate_neg_cellTranslate w c)
      (fun c _ ↦ cellTranslate_cellTranslate_neg w c) fun c _ ↦ ?_
    rw [cellTranslate_cellTranslate, add_comm w v]
  simp only [slabGauss, hC]

end AbelianGauge

namespace AbelianGauge

section AddStep

open scoped ComplexConjugate

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {d : X} (hd : h d = 0)

/-- **The translation rule of the dual slab entries** (the entries of the translation rule of
[LP1] `eq:slab-operator-rules` along the mirrors): for `d` of height `0`, upper weights `α`
invariant under the translation of the modes by `d` and a split `θ` invariant under the
translation of the cells, the slab of step `v + d` with the diagonal matrix `diag(ε)` on its upper
Fock states has, between `I` and `I'`, the entry of the slab of step `v` with the matrix `1` between
`I` and the translate `τ_d I'` at the upper mirror variables translated by `-d`, times the mode
sign of `τ_d` on `I'` and the weights `ε` of `I'`, for every Grassmann insertion `G` of the
open slab (the two slabs have the same variables; `slabAssemble_add_step`, `slabWeight_add_step`,
`AffineSignedPerm.slabFock_add_step`, `lowerGram_add_step`, `fockCharge_map_modeRelabel`). -/
theorem dualSlabEntry_add_step {o o' H : ℤ} (v : X) (hH : H = h v + o')
    (hH' : H = h (v + d) + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ)
    (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (hα : ∀ q, α (modeRelabel (chainModeTranslate h m Sp hd o') q) = α q)
    (ε : chainMode h m Sp o' ×ₗ Fin 2 → ℂ) (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (hθ : ∀ c, θ (cellTranslate d c) = θ c)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (ξ : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o 1)
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H)
    (ξ' : CollarCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o' ×
      GramVar (fun i ↦ p (Pi.single i 1)) hfin o' 1)
    (I : Finset (chainMode h m Sp o ×ₗ Fin 2)) (I' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    dualSlabEntry h m p hfin r γ w ρ M (v + d) hH' hgap u β α (fockWeight ε) θ G ξ y ξ' I I' =
      ((relabelSign ℂ (chainModeTranslate h m Sp hd o') I' : ℤ) : ℂ) * (∏ q ∈ I', ε q) *
        dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α 1 θ G ξ y
          (collarTranslate (fun i ↦ p (Pi.single i 1)) hfin 0 hd ℝ ℤ 1 o' ξ'.1,
            gramTranslate (fun i ↦ p (Pi.single i 1)) hfin hd o' 1 ξ'.2) I
          (I'.map (modeRelabel (chainModeTranslate h m Sp hd o')).toEmbedding) := by
  unfold dualSlabEntry
  rw [slabAssemble_add_step hd v o o' H ξ.1 y ξ'.1]
  set D := slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y
    (collarTranslate (fun i ↦ p (Pi.single i 1)) hfin 0 hd ℝ ℤ 1 o' ξ'.1)
  have hF : ∀ (B : Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2))
      (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ) J J',
      (fockWeight β * B * fockWeight α) J J' = (∏ q ∈ J, β q) * B J J' * ∏ q ∈ J', α q :=
    fun B J J' ↦ by simp [fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [slabWeight_add_step hd r θ hθ v o' D,
    lowerGram_add_step hd r v o' (fockCharge h m p hfin I') D ξ'.2,
    ← fockCharge_map_modeRelabel p hd hfin, Matrix.mul_one, mul_fockWeight_apply, hF, hF,
    slabFock_add_step hd _ _ v hH hH' hgap, Finset.prod_map]
  simp only [Equiv.coe_toEmbedding, hα]
  ring

end AddStep

end AbelianGauge

namespace AbelianGauge

section AddStepOp

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) {d : X} (hd : h d = 0)

omit [DecidableEq X] [DecidableEq Sp] [∀ k, Fintype (keySite h m Sp k)] in
/-- The mode signs of a translation times unimodular weights have modulus one. -/
theorem norm_relabelSign_mul_prod {o : ℤ} {ε : chainMode h m Sp o ×ₗ Fin 2 → ℂ}
    (hε : ∀ q, ‖ε q‖ = 1) (K : Finset (chainMode h m Sp o ×ₗ Fin 2)) :
    ‖((relabelSign ℂ (chainModeTranslate h m Sp hd o) K : ℤ) : ℂ) * ∏ q ∈ K, ε q‖ = 1 := by
  rw [norm_mul, norm_prod, Finset.prod_congr rfl fun q _ ↦ hε q, Finset.prod_const_one, mul_one]
  rcases Int.units_eq_one_or (relabelSign ℂ (chainModeTranslate h m Sp hd o) K) with h | h <;>
    simp [h]

omit [DecidableEq X] [DecidableEq Sp] in
/-- **The translation `diag(ε) V_d` of the dual mirror spaces** (the translation by `d` of the
mirror data along the mirrors in [LP1] `eq:slab-operator-rules`, with unimodular weights `ε` of
the crossing modes): the signed relabeling `MeasureTheory.sigmaRelabelOp` of the translation of
the mirror variables (`dualMirrorTranslate`), the relabeling of the Fock states and the mode
signs times `∏_{q ∈ K} ε q`. -/
noncomputable def dualTranslateOp [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (ε : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hε : ∀ o q, ‖ε o q‖ = 1) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) :=
  sigmaRelabelOp (dualMirrorMeasure p hfin r ofs) (dualMirrorTranslate p hfin ofs hd)
    (measurePreserving_dualMirrorTranslate p hfin r ofs hd)
    (fun o ↦ Equiv.finsetCongr (modeRelabel (chainModeTranslate h m Sp hd (ofs o))))
    (fun o K ↦ ((relabelSign ℂ (chainModeTranslate h m Sp hd (ofs o)) K : ℤ) : ℂ) *
      ∏ q ∈ K, ε o q) (fun o K ↦ norm_relabelSign_mul_prod hd (hε o) K)

omit [DecidableEq X] [DecidableEq Sp] [DecidableEq O] in
/-- **The translation `diag(ε) V_d` is unitary** (`MeasureTheory.sigmaRelabelOp_mem_unitary`). -/
theorem dualTranslateOp_mem_unitary [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (ε : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hε : ∀ o q, ‖ε o q‖ = 1) :
    dualTranslateOp p hfin r ofs hd ε hε ∈
      unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))))) :=
  sigmaRelabelOp_mem_unitary _ _ _ _ _ _

/-- **The translation rule of the dual slab operators** (the translation of the upper mirror data
in [LP1] `eq:slab-operator-rules`, by `d` along the mirrors): under the hypotheses of
`dualSlabEntry_add_step`, with unimodular weights `ε`, the slab operator of step `v + d` with
`diag(ε)` on the upper Fock states is `diag(ε) V_d 𝔖_v` (`dualTranslateOp`, unitary), `𝔖_v` the
slab operator of step `v` with the matrix `1`
(`MeasureTheory.transferOp_sigmaKernel_eq_sigmaRelabelOp_comp`), for `𝔖_v` with a measurable and
Hilbert–Schmidt kernel (`hg`, `h2`; `measurable_dualSlabKernel_apply_of_gap`,
`lintegral_dualSlabKernel_sq_ne_top_of_gap`). -/
theorem transferOp_dualSlabKernel_add_step [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {c c' : O} {H : ℤ} (v : X) (hH : H = h v + ofs c') (hH' : H = h (v + d) + ofs c')
    (hgap : ofs c < H) [Fintype (chainBlockSite h m Sp (ofs c) H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ)
    (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (hα : ∀ q, α (modeRelabel (chainModeTranslate h m Sp hd (ofs c')) q) = α q)
    (ε : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) (hε : ∀ o q, ‖ε o q‖ = 1)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (hθ : ∀ c, θ (cellTranslate d c) = θ c)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (hg : ∀ I I', Measurable fun x : (DualMirrorVar p hfin ofs c ×
        InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H) ×
        DualMirrorVar p hfin ofs c' ↦
      dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap u β α 1 θ G x.1.1 x.1.2 x.2 I I')
    (h2 : ∫⁻ x, (∫⁻ y, ‖dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap u β α 1 θ G
        x.2.1 y x.1.1 x.1.2 x.2.2‖ₑ
          ∂(interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1
          (boxReal r 0) (Measure.count : Measure ℤ) (ofs c) H)) ^ 2
      ∂(((dualMirrorMeasure p hfin r ofs c').prod
          (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))).prod
        ((dualMirrorMeasure p hfin r ofs c).prod Measure.count)) ≠ ⊤) :
    transferOp (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
        Measure.count (ofs c) H) (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) c c'
          (dualSlabKernel h m p hfin r γ w ρ M ofs c c' (v + d) hH' hgap u β α
            (fockWeight (ε c')) θ G)) =
      dualTranslateOp p hfin r ofs hd ε hε ∘L transferOp (interiorMeasure
        (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count (ofs c) H)
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) c c'
          (dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap u β α 1 θ G)) := by
  have key := transferOp_sigmaKernel_eq_sigmaRelabelOp_comp (dualMirrorMeasure p hfin r ofs)
    (ν := interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
      (Measure.count : Measure ℤ) (ofs c) H) (a := c) (b := c')
    (Φ := fun o ↦ Finset (chainMode h m Sp (ofs o) ×ₗ Fin 2))
    (E := fun z y z' ↦ Matrix.of fun I I' ↦ dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α 1
      θ G z y z' I I')
    (E' := fun z y z' ↦ Matrix.of fun I I' ↦ dualSlabEntry h m p hfin r γ w ρ M (v + d) hH' hgap
      u β α (fockWeight (ε c')) θ G z y z' I I')
    (dualMirrorTranslate p hfin ofs hd) (measurePreserving_dualMirrorTranslate p hfin r ofs hd)
    (fun o ↦ Equiv.finsetCongr (modeRelabel (chainModeTranslate h m Sp hd (ofs o))))
    (fun o K ↦ ((relabelSign ℂ (chainModeTranslate h m Sp hd (ofs o)) K : ℤ) : ℂ) *
      ∏ q ∈ K, ε o q) (fun o K ↦ norm_relabelSign_mul_prod hd (hε o) K)
    (fun z y z' K K'' ↦ dualSlabEntry_add_step p hfin r γ w ρ M hd v hH hH' hgap u β α hα
      (ε c') θ hθ G z y z' K K'') hg h2
  exact key

omit [DecidableEq X] [DecidableEq Sp] in
/-- **The closing operator `diag(-g) V_d` of a sheared closing slab** (the printed closing
operator `V_g⁻¹ U_f^{(1 + χ(g))/2}` of [LP1] `eq:slab-trace` for a closing slab of step `v + d`,
`d` of height `0`, in the closing gauge `g = ±1`): the translation `dualTranslateOp` by `d` with
the weights `-g` of the upper crossing sites, read at the step `v + d`. -/
noncomputable def dualClosingOp [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (v : X) (g : X → Circle) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) :=
  dualTranslateOp p hfin r ofs hd
    (fun _ q ↦ -((g ((ofLex (ofLex q).1).1.1.1.1 + (v + d)) : Circle) : ℂ))
    (fun _ q ↦ by rw [norm_neg, Circle.norm_coe])

omit [DecidableEq X] [DecidableEq Sp] [DecidableEq O] in
/-- **The closing operator `diag(-g) V_d` is unitary** (`dualTranslateOp_mem_unitary`). -/
theorem dualClosingOp_mem_unitary [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    (v : X) (g : X → Circle) :
    dualClosingOp (m := m) (Sp := Sp) p hfin r ofs hd v g ∈ unitary _ :=
  dualTranslateOp_mem_unitary _ _ _ _ _ _ _

/-- **The sheared closing slab between two classes** (the translation of the upper mirror data in
[LP1] `eq:slab-operator-rules` used in the second line of `prop:slab-fold-holder`, QED3.tex
31a47c5 L1940–1985, along any normal `m`): the slab of step `v + d` (`d` of height `0`) from the
class `c` to the class `c'` in the background `u · dg` (`g = ±1`, trivial at the lower crossing
sites), with the closing parity and the insertion `G'` (`G` with every generator multiplied by `g`
at its photon site), has the slab operator `diag(-g) V_d 𝔖_v[G]` (`dualClosingOp`, unitary),
`𝔖_v[G]` the slab operator of step `v` in `u` (`dualSlabKernel_mul_gaugeLinkField_fockParity`,
`transferOp_dualSlabKernel_add_step`), for crossing weights `α c'` of the upper level invariant
under the translation of its modes, a split `θ` invariant under `d`, the gaps `hg2`, `hg2'` of
`measurable_dualSlabKernel_apply_of_gap` and an insertion `G` with measurable coefficients
dominated by the slab Gaussian. -/
theorem dualSlabOp_shear_eq_comp_of_gap [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [∀ o H, Fintype (chainBlockSite h m Sp o H)] (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r) {c c' : O}
    {H : ℤ} (v : X) (hH : H = h v + ofs c') (hH' : H = h (v + d) + ofs c') (hgap : ofs c < H)
    (hg2 : ofs c + 2 < H) (hg2' : ofs c' + 2 < h v + ofs c)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1) (hlow : ∀ z : keySite h m Sp (2 * ofs c + 1), g z.1.1.1 = 1)
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)
    (hα : ∀ q, α c' (modeRelabel (chainModeTranslate h m Sp hd (ofs c')) q) = α c' q)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (hθ : ∀ c, θ (cellTranslate d c) = θ c)
    {G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)}
    (hGG' : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (G D))
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v
        (ofs c') D ≤ CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c') D) :
    dualSlabOp h m p hfin r γ w ρ M ofs c c' (v + d) hH' hgap (u * gaugeLinkField p g) (β c)
        (α c') fockParity θ G' =
      dualClosingOp p hfin r ofs hd v g ∘L
        dualSlabOp h m p hfin r γ w ρ M ofs c c' v hH hgap u (β c) (α c') 1 θ G := by
  have key := transferOp_dualSlabKernel_add_step p hfin r γ w ρ M ofs hd (c := c) (c' := c') v
    hH hH' hgap u (β c) (α c') hα
    (fun _ q ↦ -((g ((ofLex (ofLex q).1).1.1.1.1 + (v + d)) : Circle) : ℂ))
    (fun _ q ↦ by rw [norm_neg, Circle.norm_coe]) θ hθ G
    (measurable_dualSlabKernel_apply_of_gap p hfin r γ w ρ M ofs α β hm v hH hgap hg2 hg2' u θ
      hGm)
    (lintegral_dualSlabKernel_sq_ne_top_of_gap p hfin r γ w ρ M ofs α β hm hr v hH hgap hg2 hg2'
      u θ G hκ hCG hG)
  unfold dualSlabOp
  rw [dualSlabKernel_mul_gaugeLinkField_fockParity p hfin r γ w ρ M ofs hm c c' (v + d) hH' hgap
    u hg hlow (β c) (α c') θ G G' hGG']
  exact key

/-- **The sheared closing slab** (the class `c` to itself; the instance `c' = c` of
`dualSlabOp_shear_eq_comp_of_gap`, used in the second line of [LP1] `prop:slab-fold-holder`,
QED3.tex 31a47c5 L1940–1985, along any normal `m`): the slab of step `v + d` in the background
`u · dg` with the closing parity and the insertion `G'` has the slab operator
`diag(-g) V_d 𝔖_v[G]`, for the gap `hg2` of `measurable_dualSlabKernel_apply_of_gap`. -/
theorem dualSlabOp_shear_eq_comp [Finite O]
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [∀ o H, Fintype (chainBlockSite h m Sp o H)] (hm : m ⬝ᵥ m ∣ 2) (hr : 0 < r) {c : O} {H : ℤ}
    (v : X) (hH : H = h v + ofs c) (hH' : H = h (v + d) + ofs c) (hgap : ofs c < H)
    (hg2 : ofs c + 2 < H) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1) (hlow : ∀ z : keySite h m Sp (2 * ofs c + 1), g z.1.1.1 = 1)
    (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)
    (hα : ∀ q, α c (modeRelabel (chainModeTranslate h m Sp hd (ofs c)) q) = α c q)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (hθ : ∀ c, θ (cellTranslate d c) = θ c)
    {G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)}
    (hGG' : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (G D))
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (G D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v
        (ofs c) D ≤ CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c) D) :
    dualSlabOp h m p hfin r γ w ρ M ofs c c (v + d) hH' hgap (u * gaugeLinkField p g) (β c)
        (α c) fockParity θ G' =
      dualClosingOp p hfin r ofs hd v g ∘L
        dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hgap u (β c) (α c) 1 θ G :=
  dualSlabOp_shear_eq_comp_of_gap p hfin r γ w ρ M ofs hd hm hr v hH hH' hgap hg2
    (lt_of_lt_of_eq hg2 hH) u hg hlow α β hα θ hθ hGG' hGm hκ hCG hG

end AddStepOp

end AbelianGauge

namespace AbelianGauge

section LinkShear

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ} (ht : 0 < t)
  {d : PlaneCylinder S} (hd : planeHeight hS d = 0)

include hd in
/-- The standard link slab has the height of its sheared copy. -/
theorem axisLinkHeight_add_step :
    planeHeight hS (axisStep (S := S) t) + 1 = planeHeight hS (axisStep t + d) + unitOfs 1 () := by
  rw [map_add, hd, add_zero]

variable [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]

omit [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
/-- **The closing gauge and parity of the sheared link slab are weights of its upper modes**: in
the background `τ' · dg` (`g = ±1`, `g = 1` below the height `2t`) with the closing parity and the
insertion `G'` (`G` with every generator multiplied by `g` at its photon site), the dual slab
kernel of the slab of step `t e₁ + d` is that in `τ'` with `diag(-g)` on the upper Fock states and
the insertion `G`, `g` read at the upper crossing sites (the instance of
`dualSlabKernel_mul_gaugeLinkField_fockParity`). -/
theorem dualSlabKernel_axisLink_shear (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    {g : PlaneCylinder S → Circle} (hg : ∀ x, g x = 1 ∨ g x = -1)
    (hlow : ∀ x, planeHeight hS x < 2 * t → g x = 1)
    (G G' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ))
    (hGG' : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (g z.1.1.1 : ℂ))) (G D)) :
    dualSlabKernel (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () (axisStep t + d) (axisLinkHeight_add_step hS hd)
        (one_lt_axisLinkHeight hS ht) (τ' * gaugeLinkField (planeCylinderHom S) g)
        (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) fockParity (fun _ ↦ 1 / 4) G' =
      dualSlabKernel (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () (axisStep t + d) (axisLinkHeight_add_step hS hd)
        (one_lt_axisLinkHeight hS ht) τ' (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1)
        (fockWeight fun q ↦ -((g ((ofLex (ofLex q).1).1.1.1.1 + (axisStep t + d)) : Circle) :
          ℂ)) (fun _ ↦ 1 / 4) G := by
  have hlow' : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * unitOfs 1 () + 1),
      g z.1.1.1 = 1 := fun z ↦ hlow _ (by
        rw [planeHeight_eq_two_of_chamberKey hS (z := z.1.1) (by rw [z.2]; rfl)]
        omega)
  exact dualSlabKernel_mul_gaugeLinkField_fockParity (planeCylinderHom S) hfin r frameGamma w ρ M
    (unitOfs 1) axisNormal_dvd_two () () (axisStep t + d) (axisLinkHeight_add_step hS hd)
    (one_lt_axisLinkHeight hS ht) τ' hg hlow' (axisLinkSign hS w ρ M 1)
    (axisLinkRoot hS w ρ M 1) (fun _ ↦ 1 / 4) G G' hGG'

variable (t) in
/-- **The closing operator `diag(-G) V_d` of a twisted chain between link planes** (the printed
closing operator `V_g⁻¹ U_f^{(1 + χ(g))/2}` of [LP1] `eq:slab-trace` for a chain along `x₁` cut at
link planes whose closing step is `t e₁ + d`, `d` of height `0`, in the closing gauge `G`): the
instance `dualClosingOp` of the link mirror at the step `t e₁`. -/
noncomputable abbrev axisLinkClosingOp
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] (G : PlaneCylinder S → Circle) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
        (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
          (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
        (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
          (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))) :=
  dualClosingOp (planeCylinderHom S) hfin r (unitOfs 1) hd (h := planeHeight hS)
    (m := axisNormal) (Sp := Fin 2 ⊕ Fin 2) (O := Unit) (axisStep t) G

omit [DecidableEq (PlaneCylinder S)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] in
variable (t) in
/-- **The closing operator `diag(-G) V_d` is unitary** (`dualClosingOp_mem_unitary`). -/
theorem axisLinkClosingOp_mem_unitary
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] (G : PlaneCylinder S → Circle) :
    axisLinkClosingOp hS hfin r t hd G ∈ unitary _ :=
  dualClosingOp_mem_unitary _ _ _ _ _ _ _

omit [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
/-- **The crossing weights of the link level are invariant under the translations along the
mirror**: `√|c|` of the trivial field at the link level `1`, the translated modes having the
crossing coefficients of the modes (`AffineSignedPerm.slabCross_link_modeRelabel`). -/
theorem axisLinkRoot_modeRelabel (q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
    (unitOfs 1 ()) ×ₗ Fin 2) :
    axisLinkRoot hS w ρ M 1 (modeRelabel (chainModeTranslate (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) hd (unitOfs 1 ())) q) = axisLinkRoot hS w ρ M 1 q := by
  have hodd : ∀ x, planeHeight hS x ≠ unitOfs 1 () := fun x hx ↦ by
    obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS x
    change planeHeight hS x = 1 at hx
    omega
  change (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
    (fun _ ↦ 1) 0 (modeRelabel (chainModeTranslate (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      hd (unitOfs 1 ())) q)‖ : ℂ) = (√‖slabCross (planeHeight hS) axisNormal
        (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)
  rw [slabCross_link_modeRelabel axisNormal_dvd_two (planeHeight_planeCylinderHom hS) hodd
    spinMatrix_pauliFrame_axisNormal w ρ M hd 0 q]

/-- **The sheared closing slab between two link planes** (the closing slab of a twisted torus cut
along `x₁` at link planes, e.g. `D(a, 2a, c)` with the closing vector `a e₋ = a e₁ - a e₂`; the
translation of the upper mirror data in [LP1] `eq:slab-operator-rules`, as used in the second
line of `prop:slab-fold-holder`): the slab from the link level `1` to `2t + 1` with the step
`t e₁ + d` (`d` of height `0`), in the background `τ' · dg` (`g = ±1`, `1` below the height `2t`),
with the closing parity and the insertion `G'` (the Grassmann insertion `G`, of any parity, with
every generator multiplied by `g` at its photon site; `G` with measurable coefficients dominated
by the slab Gaussian), has the slab operator `diag(-g) V_d 𝔖[G]` (`axisLinkClosingOp`, unitary),
`𝔖[G]` the standard link slab operator in `τ'` (`dualSlabKernel_axisLink_shear`,
`transferOp_dualSlabKernel_add_step`, `AffineSignedPerm.slabCross_link_modeRelabel`). -/
theorem axisLinkShear_eq_comp (hr : 0 < r) (ht1 : 1 < t)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) {g : PlaneCylinder S → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1) (hlow : ∀ x, planeHeight hS x < 2 * t → g x = 1)
    {G G' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGG' : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (g z.1.1.1 : ℂ))) (G D))
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D) :
    transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
        (boxReal r 0) Measure.count 1 (planeHeight hS (axisStep (S := S) t) + 1))
      (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (unitOfs 1)))
      (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (unitOfs 1)) () ()
        (dualSlabKernel (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ
          M (unitOfs 1) () () (axisStep t + d) (axisLinkHeight_add_step hS hd)
          (one_lt_axisLinkHeight hS ht) (τ' * gaugeLinkField (planeCylinderHom S) g)
          (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) fockParity (fun _ ↦ 1 / 4) G')) =
      axisLinkClosingOp hS hfin r t hd g ∘L axisLinkSlabOp hS hfin r ht w ρ M τ' 1 G := by
  have hlow' : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * unitOfs 1 () + 1),
      g z.1.1.1 = 1 := fun z ↦ hlow _ (by
        rw [planeHeight_eq_two_of_chamberKey hS (z := z.1.1) (by rw [z.2]; rfl)]
        omega)
  exact dualSlabOp_shear_eq_comp (planeCylinderHom S) hfin r frameGamma w ρ M (unitOfs 1) hd
    axisNormal_dvd_two hr (c := ()) (axisStep t) rfl (axisLinkHeight_add_step hS hd)
    (one_lt_axisLinkHeight hS ht) (axisLinkHeight_gap hS ht1) τ' hg hlow'
    (fun _ ↦ axisLinkRoot hS w ρ M 1) (fun _ ↦ axisLinkSign hS w ρ M 1)
    (axisLinkRoot_modeRelabel hS hd w ρ M) (fun _ ↦ 1 / 4) (fun _ ↦ rfl) hGG' hGm hκ hCG hG

end LinkShear

end AbelianGauge

/-- A product over `Fin (n + 1)` whose first factor is `u` times the first factor of another and
whose other factors agree is `u` times the other product. -/
theorem List.prod_ofFn_eq_mul_prod_ofFn_of_succ {M : Type*} [Monoid M] {n : ℕ}
    {F F' : Fin (n + 1) → M} (u : M) (h0 : F 0 = u * F' 0)
    (hs : ∀ i : Fin n, F i.succ = F' i.succ) : (List.ofFn F).prod = u * (List.ofFn F').prod := by
  rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, h0, mul_assoc]
  simp only [hs]

namespace AbelianGauge

/-! ### The trace formula of a twisted straight chain along any normal -/

section SlabTwist

open scoped InnerProductSpace

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {O : Type*} [DecidableEq O] [Finite O]
  (ofs : O → ℤ) [DecidableEq X] [DecidableEq T] [Fintype T] {Sp : Type*} [Fintype Sp]
  [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)] [∀ o H, Fintype (chainBlockSite h m Sp o H)]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ) {d : X} (hd : h d = 0)

/-- **The trace formula of a twisted straight chain** (reduction of [LP1] `eq:slab-trace`,
QED3.tex 31a47c5 L1836–1841, for a twisted straight chain along any normal `m`, as used in the
second line of `prop:slab-fold-holder`, L1950–1988, to the chain data `hker`, `hαβ`, `hα`, `hu`;
the printed closing operator `V_g⁻¹ U_f^{(1 + χ(g))/2}` is the unitary `diag(-g) V_d`,
`dualClosingOp`): let the chain `s` of the torus (`π`, kernel `ℤ (s_{2k+2} - s_0)`) consist of
`2k + 2` slabs of the class `c` with the step `v`, the last one with the step `v + d` (`d` of
height `0`), whose crossings split as `α c * β c`, with `α c` invariant under the translation of
the modes by `d`, and let the background read on the window of the slab `l` be `u`, and `u · dg`
on the last slab (`g = ±1`, trivial at the lower crossing sites). For insertions `F_l` with
measurable coefficients dominated by a slab Gaussian, placed on the torus by `Φ` with the closing
gauge `g` multiplying the generators of the last one,
`Z[Φ] = Tr (diag(-g) V_d 𝔖[F_{2k+1}] ⋯ 𝔖[F_0])` in every countable Hilbert basis of the dual
mirror space (`chamberFunctional_eq_tsum_inner_dual_of_step`, `dualSlabOp_shear_eq_comp`). -/
theorem chamberFunctional_slabTwist_eq_tsum_inner (hr : 0 < r)
    (hm : m ⬝ᵥ m ∣ 2) (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
    (hδe : ∑ i, |h (p (Pi.single i 1))| ≤ 1 + 1) (hsurj : Function.Surjective π) {k : ℕ}
    {s : Fin (2 * k + 2 + 1) → X}
    (hker : ∀ x, π x = 0 → ∃ j : ℤ, x = j • (s (Fin.last (2 * k + 2)) - s 0))
    (hπ : π (s (Fin.last (2 * k + 2)) - s 0) = 0) (c : O)
    (hgap : ∀ j : Fin (2 * k + 2), h (s j.castSucc) + ofs c + 2 < h (s j.succ) + ofs c)
    (hαβ : ∀ l : Fin (2 * k + 2), slabCross h m p γ w ρ M (readLinkField π (s l.castSucc) τ)
      (s l.succ - s l.castSucc) (o' := ofs c) = α c * β c)
    (hα : ∀ q, α c (modeRelabel (chainModeTranslate h m Sp hd (ofs c)) q) = α c q)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (hθ : ∀ c, θ (cellTranslate d c) = θ c)
    {v : X} {H : ℤ} (hv : ∀ l : Fin (2 * k + 2),
      s l.succ - s l.castSucc = v + if l = Fin.last (2 * k + 1) then d else 0)
    (hH : H = h v + ofs c) (hHg : ofs c < H) (hg2 : ofs c + 2 < H)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1) (hlow : ∀ z : keySite h m Sp (2 * ofs c + 1), g z.1.1.1 = 1)
    (hu : ∀ l : Fin (2 * k + 2), ∀ b ∈ slabWindowCells (fun i ↦ p (Pi.single i 1)) hfin 0
      (ofs c) H 1, readLinkField π (s l.castSucc) τ b =
        (if l = Fin.last (2 * k + 1) then u * gaugeLinkField p g else u) b)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
      Fin 2)).ExteriorAlgebra.repr (F l D) K‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r
        θ v (ofs c) D ≤ CF * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c) D)
    {Φ : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell T (Fin (n + 1)) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (π.comp p) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (π.comp p) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l ↦ map (Function.ExtendByZero.linearMap ℂ ℂ
          (lexMap fun a : chainBlockSite h m Sp (ofs c) H ↦
            (chamberProj π (s l.castSucc) a.1.1, a.1.2)))
            ((if l = Fin.last (2 * k + 1) then fun D ↦ map (pairMap
                (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
                (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (F l D)
              else F l)
              (readSlab π (fun i ↦ p (Pi.single i 1)) hfin 0 (s l.castSucc) (ofs c) H
                (A, z)))).prod)
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
      (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))))) :
    chamberFunctional (π.comp p) γ w ρ M τ r Φ =
      ∑' i, ⟪b i, (dualClosingOp (m := m) (Sp := Sp) p hfin r ofs hd v g *
        (List.ofFn fun l : Fin (2 * k + 2) ↦
          dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ (F l.rev)).prod)
            (b i)⟫_ℂ := by
  have hdl : ∀ l : Fin (2 * k + 2), h (if l = Fin.last (2 * k + 1) then d else 0) = 0 :=
    fun l ↦ by
      split_ifs
      · exact hd
      · exact map_zero _
  have hθl : ∀ (l : Fin (2 * k + 2)) (c : CubicalCell X (Fin (n + 1)) (1 + 1)),
      θ (cellTranslate (if l = Fin.last (2 * k + 1) then d else 0) c) = θ c := fun l c ↦ by
    split_ifs
    · exact hθ c
    · rw [cellTranslate_zero]
  have hH' : ∀ l : Fin (2 * k + 2),
      H = h (v + if l = Fin.last (2 * k + 1) then d else 0) + ofs c := fun l ↦ by
    rw [map_add, hdl l, add_zero]
    exact hH
  -- the closing gauge on the generators of the last insertion
  refine (ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le (ExteriorAlgebra.map (pairMap
    (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
    (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ)))).toLinearMap).elim
    fun Cg hCg ↦ ?_
  have key := dualSlabOp_shear_eq_comp p hfin r γ w ρ M ofs hd hm hr (c := c) v hH
    (by rw [map_add, hd, add_zero]; exact hH) hHg hg2 u hg hlow α β hα θ hθ
    (G := F (Fin.last (2 * k + 1))) (G' := fun D ↦ map (pairMap
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ)))
        (F (Fin.last (2 * k + 1)) D)) (fun _ ↦ rfl) (hFm _) hκ hCF (hF _)
  have hbridge := chamberFunctional_eq_tsum_inner_dual_of_step p π hfin r ofs
    (q := fun _ ↦ c) γ w ρ M τ α β hr hm hh hδe hsurj hker hπ rfl hgap hαβ θ
    (fun l ↦ v + if l = Fin.last (2 * k + 1) then d else 0) (fun _ ↦ H) hv hH' (fun _ ↦ hHg)
    (fun l ↦ if l = Fin.last (2 * k + 1) then u * gaugeLinkField p g else u) hu
    (G := fun l ↦ if l = Fin.last (2 * k + 1) then fun D ↦ map (pairMap
        (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (F l D)
      else F l)
    (fun l K ↦ iteInduction (motive := fun
        (F' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
          ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)) ↦
        Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
          Fin 2)).ExteriorAlgebra.repr (F' D) K)
      (fun _ ↦ ExteriorAlgebra.measurable_repr_semilinearMap measurable_id
        (ExteriorAlgebra.map (pairMap
          (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
          (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ)))).toLinearMap
        (hFm l) K)
      (fun _ ↦ hFm l K))
    hκ (add_nonneg hCF (mul_nonneg hCg.1 hCF))
    (fun l D K ↦ by
      rw [slabWeight_add_step (hdl l) r θ (hθl l), slabGauss_add_step (hdl l)]
      have hg0 := slabGauss_nonneg (r := r) κ (v := v) (o' := ofs c) D
      refine iteInduction (motive := fun
          (F' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
            ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)) ↦
          ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ
            Fin 2)).ExteriorAlgebra.repr (F' D) K‖ *
            slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r θ v (ofs c) D ≤
            (CF + Cg * CF) * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ v (ofs c) D)
        (fun _ ↦ ?_) (fun _ ↦ ?_)
      · refine (hCg.2 _ (slabWeight_nonneg (r := r) _ D) (fun S ↦ hF l D S) K).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCF) hg0
      · exact (hF l D K).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (mul_nonneg hCg.1 hCF)) hg0))
    hΦ b
  -- the closing slab is `diag(-g) V_d 𝔖[F_last]`, the others are the slabs of step `v`
  have gen : ∀ l : Fin (2 * k + 2), l = Fin.last (2 * k + 1) → ∀ v' : X, v' = v + d →
      ∀ (hH'' : H = h v' + ofs c) (u' : CubicalCell X (Fin (n + 1)) 1 → Circle),
      u' = u * gaugeLinkField p g → ∀ P' : Matrix (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
        (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ, P' = fockParity →
      ∀ F' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
          ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ),
      F' = (fun D ↦ map (pairMap
        (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (F l D)) →
      dualSlabOp h m p hfin r γ w ρ M ofs c c v' hH'' hHg u' (β c) (α c) P' θ F' =
        dualClosingOp (m := m) (Sp := Sp) p hfin r ofs hd v g *
          dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ (F l) := by
    rintro l rfl v' rfl hH'' u' rfl P' rfl F' rfl
    exact key
  have gen' : ∀ l : Fin (2 * k + 2), l ≠ Fin.last (2 * k + 1) → ∀ v' : X, v' = v →
      ∀ (hH'' : H = h v' + ofs c) (u' : CubicalCell X (Fin (n + 1)) 1 → Circle), u' = u →
      ∀ P' : Matrix (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
        (Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) ℂ, P' = 1 →
      ∀ F' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
          ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ), F' = F l →
      dualSlabOp h m p hfin r γ w ρ M ofs c c v' hH'' hHg u' (β c) (α c) P' θ F' =
        dualSlabOp h m p hfin r γ w ρ M ofs c c v hH hHg u (β c) (α c) 1 θ (F l) := by
    rintro l - v' rfl hH'' u' rfl P' rfl F' rfl
    rfl
  have h0 : (0 : Fin (2 * k + 2)).rev = Fin.last (2 * k + 1) := Fin.rev_zero _
  have hs : ∀ i : Fin (2 * k + 1), i.succ.rev ≠ Fin.last (2 * k + 1) := fun i ↦ by
    rw [Fin.rev_succ]
    exact (Fin.castSucc_lt_last _).ne
  refine hbridge.trans (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ)
    (List.prod_ofFn_eq_mul_prod_ofFn_of_succ (dualClosingOp (m := m) (Sp := Sp) p hfin r ofs hd
      v g) ?_
      fun i ↦ ?_))
  · refine gen _ h0 _ ?_ _ _ ?_ _ ?_ _ (ite_eq_left h0)
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
  · refine gen' _ (hs i) _ ?_ _ _ ?_ _ ?_ _ (ite_eq_right (hs i))
    · simp only [hs i, ↓reduceIte, add_zero]
    · simp only [hs i, ↓reduceIte]
    · simp only [hs i, ↓reduceIte]

end SlabTwist

/-! ### The trace formula of the twisted chain of link planes -/

section TwistTrace

open scoped InnerProductSpace

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  {d : PlaneCylinder S} (hd : planeHeight hS d = 0) {g : Fin 3 → ℤ}
  (hgd : planeCylinderHom S g = (2 * k + 2) • axisStep t + d)
  (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) {G : PlaneCylinder S → Circle}
  (hG : ∀ x, G x = 1 ∨ G x = -1) (hGlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
  (hlt : ∀ j : ℕ, ((j : ℤ) + 1) * t < a → ∀ b ∈ slabWindowCells
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (planeHeight hS (axisStep (S := S) t) + 1) 1,
      readLinkField (planeProj hSΓ) (j • axisStep t) τ b = τ' b)
  (hlast : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
    (planeHeight hS (axisStep (S := S) t) + 1) 1,
      readLinkField (planeProj hSΓ) ((2 * k + 1) • axisStep t) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S) G) b)
  (hcut : ∀ j : ℕ, j < 2 * k + 2 → ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1))
    hfin 1 1, readLinkField (planeProj hSΓ) (j • axisStep t) τ b = 1)

include ha hd hgd hlt hlast hcut hG hGlow in
/-- **The trace formula for the twisted torus between link planes** (the instance of [LP1]
`eq:slab-trace` for a chain along `x₁` with walls at the link planes `x₁ = j t + 1/2` and a sheared
closing; the printed closing operator `V_g⁻¹ U_f^{(1 + χ(g))/2}` is here the unitary `diag(-G) V_d`
(`axisLinkClosingOp`), the translation by `d` with the mode signs, the closing parity and the gauge
`G`, `axisLinkShear_eq_comp`): let `𝕋 = ℤ³ / Γ` have the cross-section `S = Γ ∩ {x₁ = 0}` and the
closing vector `g`, `[g] = a e₁ + d` on the cylinder (`d` of height `0`, `a = (2k + 2) t`, `t > 1`),
and let the background `τ` read `τ'` on the slabs `j t + 1/2 ≤ x₁ ≤ (j + 1) t + 1/2` below the last
one, `τ' · dG` on the last one (`G = ±1`, `1` below the height `2t`), and be trivial on the links
along `e₁` cut by the link planes. For `w ≥ 0`, `|ρ| ≤ 1`, insertions `Y_l` of the standard link
slab dominated by a slab Gaussian and an observable `G_D` reading `Y_l` on the slab `l`, `Z_𝕋[G_D] =
Tr (diag(-G) V_d 𝔖[Y_{2k+1}] ⋯ 𝔖[Y_0])` in every countable Hilbert basis of the dual mirror space
(`integral_photonFermionWeight_eq_tsum_inner_dual_of_step`, the closing slab by
`axisLinkShear_eq_comp`). -/
theorem integral_photonFermionWeight_axisLinkTwist_eq_tsum_inner
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    {Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : ∀ l, Measurable (Y l))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj hSΓ)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ((l : ℕ) • axisStep t) 1
          (planeHeight hS (axisStep (S := S) t) + 1) x))
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι'] (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma
      (dualMirrorMeasure (planeCylinderHom S) hfin r (unitOfs 1))).prod (Measure.count :
        Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
          (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
      GD (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (axisLinkClosingOp hS hfin r t hd G * (List.ofFn fun l : Fin (2 * k + 2) ↦
        axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M τ' 1
          (fun D ↦ algebraMap ℂ _ (Y l.rev D : ℂ))).prod) (b i)⟫_ℂ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hlast' := axisTwistChain_last_sub_eq k hgd
  have hg0 := closing_apply_zero (hS := hS) k ha hd hgd
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ g ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct, hg0]
    exact hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisTwistChain (S := S) t (2 * k + 2)
      d (Fin.last (2 * k + 2)) - axisTwistChain t (2 * k + 2) d 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast', hn]⟩
  have hπ : planeProj hSΓ (axisTwistChain (S := S) t (2 * k + 2) d (Fin.last (2 * k + 2)) -
      axisTwistChain t (2 * k + 2) d 0) = 0 := by
    rw [hlast']
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hgap : ∀ j : Fin (2 * k + 2), planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d
      j.castSucc) + unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.castSucc) + 2 <
      planeHeight hS (axisTwistChain t (2 * k + 2) d j.succ) +
        unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.succ) := fun j ↦ by
    have := axisTwistChain_gap hd ht1 (2 * k) j
    simp only at this ⊢
    omega
  have hdl : ∀ l : Fin (2 * k + 2),
      planeHeight hS (if l = Fin.last (2 * k + 1) then d else 0) = 0 := fun l ↦ by
    split_ifs
    · exact hd
    · exact map_zero _
  have hH : ∀ l : Fin (2 * k + 2), planeHeight hS (axisStep (S := S) t) + 1 =
      planeHeight hS (axisStep t + if l = Fin.last (2 * k + 1) then d else 0) +
        unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) (finRotate (2 * k + 2) l).castSucc) :=
    fun l ↦ by rw [map_add, hdl l, add_zero]
  -- the crossings of every level split symmetrically
  have hαβ : ∀ l : Fin (2 * k + 2), slabCross (planeHeight hS) axisNormal (planeCylinderHom S)
      (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
      (readLinkField (planeProj hSΓ) (axisTwistChain t (2 * k + 2) d l.castSucc) τ)
      (axisTwistChain t (2 * k + 2) d l.succ - axisTwistChain t (2 * k + 2) d l.castSucc)
        (o' := unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc)) =
      (fun _ ↦ axisLinkRoot hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) *
        (fun _ ↦ axisLinkSign hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) := fun l ↦ by
    refine slabCross_axisLink_eq_mul hS hfin w ρ M hw hρ _ fun b hb ↦ ?_
    change τ (cellProj (planeProj hSΓ) (cellTranslate (axisTwistChain t (2 * k + 2) d l.castSucc)
      (cellTranslate _ b))) = 1
    rw [cellTranslate_cellTranslate, sub_add_cancel, cellProj_cellTranslate_succ hπ l,
      axisTwistChain_castSucc]
    exact hcut _ (finRotate (2 * k + 2) l).isLt b hb
  -- the background on the windows of the slabs
  have hu : ∀ l : Fin (2 * k + 2), ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 0 (unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) l.castSucc))
      ((fun _ ↦ planeHeight hS (axisStep (S := S) t) + 1) l) 1,
      readLinkField (planeProj hSΓ) (axisTwistChain t (2 * k + 2) d l.castSucc) τ b =
      (fun l : Fin (2 * k + 2) ↦ if l = Fin.last (2 * k + 1) then
        τ' * gaugeLinkField (planeCylinderHom S) G else τ') l b := fun l b hb ↦ by
    rw [axisTwistChain_castSucc]
    by_cases hl : l = Fin.last (2 * k + 1)
    · subst hl
      simp only [↓reduceIte]
      rw [Fin.val_last]
      exact hlast b hb
    · simp only [hl, ↓reduceIte]
      have hlt' : ((l : ℕ) : ℤ) + 1 ≤ 2 * k + 1 := by
        have := Fin.val_lt_last hl
        omega
      refine hlt l ?_ b hb
      rw [ha]
      nlinarith
  have hY' : ∀ (l : Fin (2 * k + 2)) D, |Y l D| * slabWeight
      (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
      (axisStep t + if l = Fin.last (2 * k + 1) then d else 0)
      (unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) (finRotate (2 * k + 2) l).castSucc)) D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ
          (axisStep t + if l = Fin.last (2 * k + 1) then d else 0)
          (unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) (finRotate (2 * k + 2) l).castSucc))
            D := fun l D ↦ by
    rw [slabWeight_add_step (hdl l) r (fun _ ↦ 1 / 4) (fun _ ↦ rfl),
      slabGauss_add_step (hdl l)]
    exact hY l D
  have hYG' : ∀ x, GD (torusField r (fun i ↦ (planeProj hSΓ).comp (planeCylinderHom S)
      (Pi.single i 1)) x) = ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj hSΓ)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
        (axisTwistChain t (2 * k + 2) d l.castSucc)
        (unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) l.castSucc))
        ((fun _ ↦ planeHeight hS (axisStep (S := S) t) + 1) l) x) := fun x ↦ by
    refine (hYG x).trans (Finset.prod_congr rfl fun l _ ↦ ?_)
    rw [axisTwistChain_castSucc]
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have key := axisLinkShear_eq_comp hS hfin r ht0 hd w ρ M hr ht1 τ' hG hGlow
    (G := fun D ↦ algebraMap ℂ _ (Y (Fin.last (2 * k + 1)) D : ℂ))
    (G' := fun D ↦ algebraMap ℂ _ (Y (Fin.last (2 * k + 1)) D : ℂ))
    (fun _ ↦ ((ExteriorAlgebra.map _).commutes _).symm)
    (fun K ↦ measurable_repr_algebraMap (Complex.measurable_ofReal.comp (hYm _)) K) hκ hCY
    fun D K ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) _ D) (hY _ D) K
  have hbridge := integral_photonFermionWeight_eq_tsum_inner_dual_of_step (planeCylinderHom S)
    (planeProj hSΓ) hfin r (L := 2 * k) (s := axisTwistChain t (2 * k + 2) d) (unitOfs 1)
    (q := fun _ ↦ ()) pauliFrame w ρ M τ (fun _ ↦ axisLinkRoot hS w ρ M 1)
    (fun _ ↦ axisLinkSign hS w ρ M 1) hr axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ rfl
    hgap hαβ isHermitian_pauliFrame (fun _ ↦ 1 / 4)
    (fun l ↦ axisStep t + if l = Fin.last (2 * k + 1) then d else 0)
    (fun _ ↦ planeHeight hS (axisStep (S := S) t) + 1) (axisTwistChain_succ_sub t d) hH
    (fun _ ↦ one_lt_axisLinkHeight hS ht0) _ hu (Y := Y) hYm hκ hCY hY' hYG' b
  -- the closing slab is `diag(-G) V_d 𝔖[Y_last]`, the others are the standard link slabs
  have gen : ∀ l : Fin (2 * k + 2), l = Fin.last (2 * k + 1) → ∀ v' : PlaneCylinder S,
      v' = axisStep t + d →
      ∀ (hH' : planeHeight hS (axisStep (S := S) t) + 1 = planeHeight hS v' + unitOfs 1 ())
        (u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle),
      u' = τ' * gaugeLinkField (planeCylinderHom S) G → ∀ P' : Matrix
        (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))
        (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))
        ℂ, P' = fockParity →
      transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
          (boxReal r 0) Measure.count 1 (planeHeight hS (axisStep (S := S) t) + 1))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (unitOfs 1)))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (unitOfs 1)) () ()
          (dualSlabKernel (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ
            M (unitOfs 1) () () v' hH' (one_lt_axisLinkHeight hS ht0) u'
            (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) P' (fun _ ↦ 1 / 4)
              (fun D ↦ algebraMap ℂ _ (Y l D : ℂ)))) =
        axisLinkClosingOp hS hfin r t hd G * axisLinkSlabOp hS hfin r ht0 w ρ M τ' 1
          (fun D ↦ algebraMap ℂ _ (Y l D : ℂ)) := by
    rintro l rfl v' rfl hH' u' rfl P' rfl
    exact key
  have gen' : ∀ l : Fin (2 * k + 2), l ≠ Fin.last (2 * k + 1) → ∀ v' : PlaneCylinder S,
      v' = axisStep t →
      ∀ (hH' : planeHeight hS (axisStep (S := S) t) + 1 = planeHeight hS v' + unitOfs 1 ())
        (u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle), u' = τ' → ∀ P' : Matrix
        (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))
        (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))
        ℂ, P' = 1 →
      transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
          (boxReal r 0) Measure.count 1 (planeHeight hS (axisStep (S := S) t) + 1))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (unitOfs 1)))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (unitOfs 1)) () ()
          (dualSlabKernel (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ
            M (unitOfs 1) () () v' hH' (one_lt_axisLinkHeight hS ht0) u'
            (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) P' (fun _ ↦ 1 / 4)
              (fun D ↦ algebraMap ℂ _ (Y l D : ℂ)))) =
        axisLinkSlabOp hS hfin r ht0 w ρ M τ' 1 (fun D ↦ algebraMap ℂ _ (Y l D : ℂ)) := by
    rintro l - v' rfl hH' u' rfl P' rfl
    rfl
  have h0 : (0 : Fin (2 * k + 2)).rev = Fin.last (2 * k + 1) := Fin.rev_zero _
  have hs : ∀ i : Fin (2 * k + 1), i.succ.rev ≠ Fin.last (2 * k + 1) := fun i ↦ by
    rw [Fin.rev_succ]
    exact (Fin.castSucc_lt_last _).ne
  refine Eq.trans ?_ (hbridge.trans (congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ)
    (List.prod_ofFn_eq_mul_prod_ofFn_of_succ (axisLinkClosingOp hS hfin r t hd G) ?_
      fun i ↦ ?_)))
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    exact congrArg (· * GD (fieldStrength _ r 1 c))
      (photonFermionWeight_pauliFrame _ _ _ _ _ c).symm
  · refine gen _ h0 _ ?_ _ _ ?_ _ ?_
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
  · refine gen' _ (hs i) _ ?_ _ _ ?_ _ ?_
    · simp only [hs i, ↓reduceIte, add_zero]
    · simp only [hs i, ↓reduceIte]
    · simp only [hs i, ↓reduceIte]

include ha hd hgd hlt hlast hcut hG hGlow in
/-- **The trace formula for the twisted torus between link planes, Grassmann insertions** (the
instance of [LP1] `eq:slab-trace` for a chain along `x₁` with walls at the link planes
`x₁ = j t + 1/2`, a sheared closing and Grassmann insertions `F_l` of any parity; the printed
closing operator `V_g⁻¹ U_f^{(1 + χ(g))/2}` is the unitary `diag(-G) V_d`, `axisLinkClosingOp`,
`axisLinkShear_eq_comp`): on the twisted torus of
`integral_photonFermionWeight_axisLinkTwist_eq_tsum_inner`, with the spin frame of `e₁`
(`pauliFrame`), for insertions `F_l` of the standard link slab with measurable coefficients
dominated by a slab Gaussian, and an observable `Φ` placing `F_l` on the slab `l` along its sites,
the closing gauge `G` multiplying the generators of the last insertion (the insertion `F_{2k+1}`
read in the gauge of `τ'`, `dualSlabKernel_axisLink_shear`),
`Z_𝕋[Φ] = Tr (diag(-G) V_d 𝔖[F_{2k+1}] ⋯ 𝔖[F_0])` in every countable Hilbert basis of the dual
mirror space (`chamberFunctional_eq_tsum_inner_dual_of_step`). -/
theorem chamberFunctional_axisLinkTwist_eq_tsum_inner
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {F : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
      1 (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hFm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (F l D) K)
    {κ CF : ℝ} (hκ : 0 < κ) (hCF : 0 ≤ CF)
    (hF : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (F l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CF * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦ (G z.1.1.1 : ℂ))) (F l D)
            else F l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι'] (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma
      (dualMirrorMeasure (planeCylinderHom S) hfin r (unitOfs 1))).prod (Measure.count :
        Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
          (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M τ r Φ =
      ∑' i, ⟪b i, (axisLinkClosingOp hS hfin r t hd G * (List.ofFn fun l : Fin (2 * k + 2) ↦
        axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M τ' 1 (F l.rev)).prod) (b i)⟫_ℂ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hlast' := axisTwistChain_last_sub_eq k hgd
  have hg0 := closing_apply_zero (hS := hS) k ha hd hgd
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ g ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct, hg0]
    exact hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisTwistChain (S := S) t (2 * k + 2)
      d (Fin.last (2 * k + 2)) - axisTwistChain t (2 * k + 2) d 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast', hn]⟩
  have hπ : planeProj hSΓ (axisTwistChain (S := S) t (2 * k + 2) d (Fin.last (2 * k + 2)) -
      axisTwistChain t (2 * k + 2) d 0) = 0 := by
    rw [hlast']
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hgap : ∀ j : Fin (2 * k + 2), planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d
      j.castSucc) + unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.castSucc) + 2 <
      planeHeight hS (axisTwistChain t (2 * k + 2) d j.succ) +
        unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.succ) := fun j ↦ by
    have := axisTwistChain_gap hd ht1 (2 * k) j
    simp only at this ⊢
    omega
  -- the crossings of every level split symmetrically
  have hαβ : ∀ l : Fin (2 * k + 2), slabCross (planeHeight hS) axisNormal (planeCylinderHom S)
      (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
      (readLinkField (planeProj hSΓ) (axisTwistChain t (2 * k + 2) d l.castSucc) τ)
      (axisTwistChain t (2 * k + 2) d l.succ - axisTwistChain t (2 * k + 2) d l.castSucc)
        (o' := unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc)) =
      (fun _ ↦ axisLinkRoot hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) *
        (fun _ ↦ axisLinkSign hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) := fun l ↦ by
    refine slabCross_axisLink_eq_mul hS hfin w ρ M hw hρ _ fun b hb ↦ ?_
    change τ (cellProj (planeProj hSΓ) (cellTranslate (axisTwistChain t (2 * k + 2) d l.castSucc)
      (cellTranslate _ b))) = 1
    rw [cellTranslate_cellTranslate, sub_add_cancel, cellProj_cellTranslate_succ hπ l,
      axisTwistChain_castSucc]
    exact hcut _ (finRotate (2 * k + 2) l).isLt b hb
  -- the background on the windows of the slabs
  have hu : ∀ l : Fin (2 * k + 2), ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 0 (unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) l.castSucc))
      ((fun _ ↦ planeHeight hS (axisStep (S := S) t) + 1) l) 1,
      readLinkField (planeProj hSΓ) (axisTwistChain t (2 * k + 2) d l.castSucc) τ b =
      (fun l : Fin (2 * k + 2) ↦ if l = Fin.last (2 * k + 1) then
        τ' * gaugeLinkField (planeCylinderHom S) G else τ') l b := fun l b hb ↦ by
    rw [axisTwistChain_castSucc]
    by_cases hl : l = Fin.last (2 * k + 1)
    · subst hl
      simp only [↓reduceIte]
      rw [Fin.val_last]
      exact hlast b hb
    · simp only [hl, ↓reduceIte]
      have hlt' : ((l : ℕ) : ℤ) + 1 ≤ 2 * k + 1 := by
        have := Fin.val_lt_last hl
        omega
      refine hlt l ?_ b hb
      rw [ha]
      nlinarith
  have hGlow' : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (2 * unitOfs 1 () + 1), G z.1.1.1 = 1 := fun z ↦ hGlow _ (by
        rw [planeHeight_eq_two_of_chamberKey hS (z := z.1.1) (by rw [z.2]; rfl)]
        omega)
  exact chamberFunctional_slabTwist_eq_tsum_inner (planeCylinderHom S) (planeProj hSΓ) hfin r
    (unitOfs 1) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M τ
    (fun _ ↦ axisLinkRoot hS w ρ M 1) (fun _ ↦ axisLinkSign hS w ρ M 1) hd hr axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _)
    (k := k) (s := axisTwistChain t (2 * k + 2) d) hker hπ () hgap hαβ
    (axisLinkRoot_modeRelabel hS hd w ρ M) (fun _ ↦ 1 / 4) (fun _ ↦ rfl)
    (v := axisStep t) (H := planeHeight hS (axisStep (S := S) t) + 1)
    (axisTwistChain_succ_sub t d) rfl (one_lt_axisLinkHeight hS ht0) (axisLinkHeight_gap hS ht1)
    τ' hG hGlow' hu hFm hκ hCF hF
    (fun A z ↦ (hΦ A z).trans (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ by
      rw [axisTwistChain_castSucc])))) b

end TwistTrace

end AbelianGauge
