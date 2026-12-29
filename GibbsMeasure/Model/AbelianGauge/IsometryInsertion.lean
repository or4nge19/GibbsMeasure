/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.LocalInsertion
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.IsometryInverse
public import GibbsMeasure.Model.ChamberDirac.ChamberChainReflection

/-!
# Insertions along lattice isometries and gauge transformations

A lattice isometry `φ : X → Y` with a linear spin intertwiner `(S, S')`, `S S' = 1`, of its linear
part carries the even insertions of `X` to those of `Y`: `G ↦ ℓ (G ∘ φ*)`, `ℓ` the generator
substitution (`AbelianGauge.isometrySubst`) and `φ*` the pullback of the configurations. It is a
multiplicative equivalence (`AffineSignedPerm.isometryIns`): the pullback of the configurations
is invertible (`AbelianGauge.pullbackConfigInv`), and so is the substitution
(`AffineSignedPerm.isometrySubstInv`). The chamber functional of `X` in a pulled-back background
is that of `Y` of the transported insertion (`AffineSignedPerm.chamberFunctional_isometryIns`).
The gauge transformations act on the insertions as well (`AffineSignedPerm.gaugeAut`,
`AffineSignedPerm.chamberFunctional_gaugeAut`).

Local insertions stay local: a map of the configurations whose cell data are a local measurable
function of the cell data, followed by a linear substitution moving the supports, carries local
insertions to local insertions (`AffineSignedPerm.IsLocalIns.transport`); so do the isometries,
their inverses and the gauge transformations (`IsLocalIns.isometryIns`,
`IsLocalIns.isometryIns_symm`, `IsLocalIns.gaugeAut`).

The reflections of the insertions (`LatticeReflection.reflectAut`) are natural: an isometry with
`φ ∘ θ = θ' ∘ φ`, a unitary spin intertwiner `S`, `S' = Sᴴ`, and `S γ_{m̂} S' = γ_{m̂'}` carries
`Θ_{θ, m}` to `Θ_{θ', m'}` (`AffineSignedPerm.isometryIns_reflectAut`, through
`AbelianGauge.isometrySubst_grassmannReflection` on the generators,
`AbelianGauge.reflect_pullbackConfig_of_trans_eq` on the configurations and
`AbelianGauge.pullbackConfig_trans`), and `Θ (g G) = (g ∘ θ) (Θ G)` for a gauge transformation
(`LatticeReflection.reflectAut_gaugeAut`, through
`AffineSignedPerm.grassmannReflection_gaugeSubst`).

The translations of the insertions are natural as well: `g (T_a G) = T_a ((g ∘ (· + a)) G)` for a
gauge transformation (`AffineSignedPerm.gaugeAut_shiftAut_apply`), and an isometry with
`φ (x + a) = φ x + b` carries `T_a` to `T_b` (`AffineSignedPerm.isometryIns_shiftAut_apply`,
through `AbelianGauge.isometrySubst_comp_siteRelabel_siteShift` on the generators and
`AbelianGauge.pullbackConfig_translate_comm` on the configurations).

## Main definitions

* `AbelianGauge.pullData`, `AbelianGauge.pullbackConfigInv`.
* `AffineSignedPerm.isometryIns`, `AffineSignedPerm.gaugeAut`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.1 (lattice isometry covariance).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra

open scoped Kronecker

namespace AbelianGauge

/-! ### Cell data along a lattice isometry -/

section Data

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y} {r : ℝ}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

/-- The cell data pulled back along `φ`, with the orientation signs. -/
def pullData (q : CellData n Y r) : CellData n X r :=
  (fun b ↦ orientation (R := ℤ) φ.dirs φ.sign (b.dirs : Finset (Fin (n + 1))) • q.1 (φ.cellMap b),
    fun σ ↦ orientation (R := ℝ) φ.dirs φ.sign (σ.dirs : Finset (Fin (n + 1))) *
      q.2 (φ.cellMap σ))

/-- The inverse of `pullData`. -/
def pullDataInv (q : CellData n X r) : CellData n Y r :=
  (fun d ↦ orientation (R := ℤ) φ.dirs φ.sign ((φ.cellInv d).dirs : Finset (Fin (n + 1))) •
      q.1 (φ.cellInv d),
    fun d ↦ orientation (R := ℝ) φ.dirs φ.sign ((φ.cellInv d).dirs : Finset (Fin (n + 1))) *
      q.2 (φ.cellInv d))

theorem measurable_pullData : Measurable (pullData (r := r) φ) := by
  refine (Measurable.of_eval fun b ↦ ?_).prodMk (Measurable.of_eval fun σ ↦ ?_)
  · exact (continuous_zsmul _).measurable.comp ((measurable_pi_apply _).comp measurable_fst)
  · exact measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)

theorem measurable_pullDataInv : Measurable (pullDataInv (r := r) φ) := by
  refine (Measurable.of_eval fun b ↦ ?_).prodMk (Measurable.of_eval fun σ ↦ ?_)
  · exact (continuous_zsmul _).measurable.comp ((measurable_pi_apply _).comp measurable_fst)
  · exact measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)

theorem pullDataInv_pullData (q : CellData n Y r) : pullDataInv φ (pullData φ q) = q := by
  refine Prod.ext (funext fun d ↦ ?_) (funext fun d ↦ ?_)
  · simp only [pullDataInv, pullData, φ.cellMap_cellInv, smul_smul, φ.orientation_mul_self,
      one_smul]
  · simp only [pullDataInv, pullData, φ.cellMap_cellInv, ← mul_assoc, φ.orientation_mul_self,
      one_mul]

/-- **The cell data of the pulled-back configuration** are the pulled-back cell data. -/
theorem cellData_pullbackConfig (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1) :
    cellData (pullbackConfig φ r 1 c) = pullData φ (cellData c) := by
  refine Prod.ext (funext fun b ↦ ?_) (funext fun σ ↦ ?_)
  · simp only [cellData, pullData, phase_pullbackConfig]
  · simp only [cellData, pullData, fieldStrength_pullbackConfig, φ.pullback_eq]

/-- **The inverse of the pullback of the configurations.** -/
def pullbackConfigInv (r : ℝ) (k : ℕ) :
    Configuration (fun μ ↦ p (Pi.single μ 1)) r k →+
      Configuration (fun μ ↦ p' (Pi.single μ 1)) r k :=
  QuotientAddGroup.map _ _ (pullbackRep φ k).symm.toAddMonoidHom fun q hq ↦
    (pullbackRep_mem_range_iff φ ((pullbackRep φ k).symm q)).1
      (by rwa [AddEquiv.apply_symm_apply])

theorem pullbackConfig_pullbackConfigInv {k : ℕ}
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r k) :
    pullbackConfig φ r k (pullbackConfigInv φ r k c) = c := by
  induction c using QuotientAddGroup.induction_on with
  | H q => exact congrArg _ ((pullbackRep φ k).apply_symm_apply q)

theorem pullbackConfigInv_pullbackConfig {k : ℕ}
    (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r k) :
    pullbackConfigInv φ r k (pullbackConfig φ r k c) = c := by
  induction c using QuotientAddGroup.induction_on with
  | H q => exact congrArg _ ((pullbackRep φ k).symm_apply_apply q)

/-- **The cell data of the inverse pullback** are the inversely pulled-back cell data. -/
theorem cellData_pullbackConfigInv (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    cellData (pullbackConfigInv φ r 1 c) = pullDataInv φ (cellData c) := by
  have h := cellData_pullbackConfig φ (pullbackConfigInv φ r 1 c)
  rw [pullbackConfig_pullbackConfigInv] at h
  rw [h, pullDataInv_pullData]

end Data

end AbelianGauge

namespace AffineSignedPerm

open AbelianGauge

/-! ### Transport of local insertions -/

section Transport

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [AddCommGroup Y]
  [DecidableEq Y] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y} {r : ℝ}

omit [DecidableEq X] [DecidableEq Y] [DecidableEq s] in
/-- **Transport of a local insertion** along a map `P` of the configurations whose cell data are a
measurable function `D` of the cell data, local from `(R₁', R₂')` to `(R₁, R₂)`, followed by a
linear substitution `L` of the generators carrying the algebra of `U` into that of `U'`. -/
theorem IsLocalIns.transport
    (L : (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Y × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
    (P : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1 →
      Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    (D : CellData n Y r → CellData n X r) (hD : Measurable D)
    (hP : ∀ c, cellData (P c) = D (cellData c))
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)} {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : Set (X × SignedPerm (Fin (n + 1)))} {R₁' : Set (CubicalCell Y (Fin (n + 1)) 1)}
    {R₂' : Set (CubicalCell Y (Fin (n + 1)) (1 + 1))} {U' : Set (Y × SignedPerm (Fin (n + 1)))}
    (hR : ∀ q q', AgreeOn R₁' R₂' q q' → AgreeOn R₁ R₂ (D q) (D q'))
    (hU : ∀ x ∈ supportAlg ℂ (siteComps (s := s) U),
      map L x ∈ supportAlg ℂ (siteComps (s := s) U'))
    {G : ConfigEven s p r} (hG : IsLocalIns R₁ R₂ U G) :
    IsLocalIns R₁' R₂' U' (fun c ↦ ⟨map L (G (P c) : ExteriorAlgebra ℂ _),
      map_mem_even _ (G (P c)).2⟩ : ConfigEven s p' r) := by
  obtain ⟨Φ, hΦ, hloc, hs, he, hm, K, hb⟩ := hG
  obtain ⟨hm', K', hb'⟩ := ChamberMirror.measurable_bounded_repr_map L
    (Φ := fun q ↦ Φ (D q)) (fun S ↦ (hm S).comp hD) (fun q S ↦ hb _ S)
  refine ⟨fun q ↦ map L (Φ (D q)), fun c ↦ ?_, fun q q' h ↦ congrArg _ (hloc _ _ (hR q q' h)),
    fun q ↦ hU _ (hs _), fun q ↦ map_mem_even _ (he _), hm', K', hb'⟩
  change map L (G (P c) : ExteriorAlgebra ℂ _) = _
  rw [hΦ, hP]

omit [AddCommGroup X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- A Kronecker product `1 ⊗ A` couples only the spinor components of one chamber site. -/
theorem fst_eq_of_one_kronecker_ne_zero {A : Matrix s s ℂ}
    {k j : (X × SignedPerm (Fin (n + 1))) × s}
    (h : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ A)
      k j ≠ 0) : k.1 = j.1 := by
  classical
  by_contra hkj
  exact h (by rw [kronecker_apply, one_apply_ne hkj, zero_mul])

omit [AddCommGroup X] [DecidableEq s] in
/-- A Kronecker substitution `pairMap (1 ⊗ A) (1 ⊗ B)` keeps the chamber sites of the generators. -/
theorem pairMap_one_kronecker_mem_supportSpan (A B : Matrix s s ℂ)
    {U : Set (X × SignedPerm (Fin (n + 1)))} {v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ (siteComps (s := s) U)) :
    pairMap (((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ A)ᵀ)
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ B) v ∈
      supportSpan ℂ (siteComps (s := s) U) := by
  classical
  refine pairMap_mem_supportSpan _ _ (fun j hj k hk ↦ ?_) hv
  change k.1 ∈ U
  rcases hk with hk | hk
  · rw [transpose_apply] at hk
    rw [← fst_eq_of_one_kronecker_ne_zero hk]
    exact hj
  · rw [fst_eq_of_one_kronecker_ne_zero hk]
    exact hj

end Transport

/-! ### Insertions along a lattice isometry -/

section Isometry

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [AddCommGroup Y]
  [DecidableEq Y] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y} {r : ℝ}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))
  {S S' : Matrix s s ℂ}

variable (S S') in
/-- **The inverse generator substitution** of `isometrySubst φ S S'`. -/
def isometrySubstInv :
    (((Y × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  pairMap ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S)ᵀ
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S') ∘ₗ
    (relabel ((chamberEquiv φ.toEquiv φ.signedPerm).prodCongr (Equiv.refl s))).symm.toLinearMap

omit [DecidableEq Y] [Fintype Y] [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
theorem isometrySubstInv_comp_isometrySubst (hSS' : S * S' = 1) :
    isometrySubstInv φ S S' ∘ₗ isometrySubst φ S S' = LinearMap.id := by
  have h' : S' * S = 1 := mul_eq_one_comm.1 hSS'
  refine LinearMap.ext fun v ↦ ?_
  simp only [isometrySubstInv, isometrySubst, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.id_apply]
  rw [← LinearMap.comp_apply (pairMap _ _), pairMap_comp_pairMap, ← transpose_mul,
    ← mul_kronecker_mul, Matrix.one_mul, h', one_kronecker_one, transpose_one, pairMap_one_one,
    LinearMap.id_apply]

omit [DecidableEq Y] [Fintype Y] [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
theorem isometrySubst_comp_isometrySubstInv (hSS' : S * S' = 1) :
    isometrySubst φ S S' ∘ₗ isometrySubstInv φ S S' = LinearMap.id := by
  have h' : S' * S = 1 := mul_eq_one_comm.1 hSS'
  refine LinearMap.ext fun v ↦ ?_
  simp only [isometrySubstInv, isometrySubst, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.id_apply]
  rw [← LinearMap.comp_apply (pairMap _ _), pairMap_comp_pairMap, ← transpose_mul,
    ← mul_kronecker_mul, Matrix.one_mul, hSS', one_kronecker_one, transpose_one, pairMap_one_one,
    LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- **The transport of the insertions along a lattice isometry** with a spin intertwiner
`(S, S')`, `S S' = 1`: `G ↦ ℓ (G ∘ φ*)`, a multiplicative equivalence. -/
def isometryIns (hSS' : S * S' = 1) : ConfigEven s p r ≃* ConfigEven s p' r where
  toFun G c := ⟨map (isometrySubst φ S S') (G (pullbackConfig φ r 1 c) : ExteriorAlgebra ℂ _),
    map_mem_even _ (G _).2⟩
  invFun G c := ⟨map (isometrySubstInv φ S S')
    (G (pullbackConfigInv φ r 1 c) : ExteriorAlgebra ℂ _), map_mem_even _ (G _).2⟩
  left_inv G := funext fun c ↦ Subtype.ext (by
    change map (isometrySubstInv φ S S') (map (isometrySubst φ S S')
      (G (pullbackConfig φ r 1 (pullbackConfigInv φ r 1 c)) : ExteriorAlgebra ℂ _)) = _
    rw [pullbackConfig_pullbackConfigInv, ← AlgHom.comp_apply, map_comp_map,
      isometrySubstInv_comp_isometrySubst φ hSS', ExteriorAlgebra.map_id, AlgHom.id_apply])
  right_inv G := funext fun c ↦ Subtype.ext (by
    change map (isometrySubst φ S S') (map (isometrySubstInv φ S S')
      (G (pullbackConfigInv φ r 1 (pullbackConfig φ r 1 c)) : ExteriorAlgebra ℂ _)) = _
    rw [pullbackConfigInv_pullbackConfig, ← AlgHom.comp_apply, map_comp_map,
      isometrySubst_comp_isometrySubstInv φ hSS', ExteriorAlgebra.map_id, AlgHom.id_apply])
  map_mul' G H := funext fun c ↦ Subtype.ext (map_mul _ _ _)

omit [DecidableEq Y] [Fintype Y] [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
theorem isometryIns_apply (hSS' : S * S' = 1) (G : ConfigEven s p r)
    (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r 1) :
    (isometryIns φ hSS' G c : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (isometrySubst φ S S')
        (G (pullbackConfig φ r 1 c) : ExteriorAlgebra ℂ _) :=
  rfl

omit [DecidableEq Y] [Fintype Y] [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
theorem isometryIns_symm_apply (hSS' : S * S' = 1) (G : ConfigEven s p' r)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ((isometryIns φ hSS').symm G c : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (isometrySubstInv φ S S')
        (G (pullbackConfigInv φ r 1 c) : ExteriorAlgebra ℂ _) :=
  rfl

/-- **Covariance of the functional for the transported insertions**:
`Z_{φ* τ}[G] = Z_τ[isometryIns G]`. -/
theorem chamberFunctional_isometryIns {γ : Fin (n + 1) → Matrix s s ℂ} (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ : CubicalCell Y (Fin (n + 1)) 1 → Circle) (hr : 0 < r) (hSS' : S * S' = 1)
    (hS : ∀ v, S * spinMatrix γ v * S' = spinMatrix γ (φ.signedPerm • v)) (G : ConfigEven s p r) :
    chamberFunctional p γ w ρ M (pullbackLinkField φ τ) r
        (fun c ↦ (G c : ExteriorAlgebra ℂ _)) =
      chamberFunctional p' γ w ρ M τ r fun c ↦ (isometryIns φ hSS' G c : ExteriorAlgebra ℂ _) :=
  chamberFunctional_pullbackConfig φ w ρ M τ hr hSS' hS _

omit [DecidableEq Y] in
/-- **The transported local insertions are local** in the image cells and sites. -/
theorem IsLocalIns.isometryIns (hSS' : S * S' = 1) {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {G : ConfigEven s p r} (hG : IsLocalIns R₁ R₂ U G) :
    IsLocalIns (φ.cellInv ⁻¹' R₁) (φ.cellInv ⁻¹' R₂)
      {y | (chamberEquiv φ.toEquiv φ.signedPerm).symm y ∈ U} (isometryIns φ hSS' G) := by
  classical
  refine hG.transport (isometrySubst φ S S') (pullbackConfig φ r 1) (pullData φ)
    (measurable_pullData φ) (cellData_pullbackConfig φ) (fun q q' h ↦ ⟨fun b hb ↦ ?_,
      fun σ hσ ↦ ?_⟩) (fun x hx ↦ map_mem_supportAlg _ (fun v hv ↦ ?_) hx)
  · simp only [pullData]
    rw [h.1 _ (by rwa [Set.mem_preimage, φ.cellInv_cellMap])]
  · simp only [pullData]
    rw [h.2 _ (by rwa [Set.mem_preimage, φ.cellInv_cellMap])]
  · refine relabel_mem_supportSpan _ (fun c hc ↦ ?_)
      (pairMap_one_kronecker_mem_supportSpan S' S hv)
    change (chamberEquiv φ.toEquiv φ.signedPerm).symm
      ((chamberEquiv φ.toEquiv φ.signedPerm) c.1) ∈ U
    rwa [Equiv.symm_apply_apply]

omit [DecidableEq Y] in
/-- **The inversely transported local insertions are local** in the preimage cells and sites. -/
theorem IsLocalIns.isometryIns_symm (hSS' : S * S' = 1)
    {R₁ : Set (CubicalCell Y (Fin (n + 1)) 1)} {R₂ : Set (CubicalCell Y (Fin (n + 1)) (1 + 1))}
    {U : Set (Y × SignedPerm (Fin (n + 1)))} {G : ConfigEven s p' r}
    (hG : IsLocalIns R₁ R₂ U G) :
    IsLocalIns (φ.cellMap ⁻¹' R₁) (φ.cellMap ⁻¹' R₂)
      {x | chamberEquiv φ.toEquiv φ.signedPerm x ∈ U}
        ((AffineSignedPerm.isometryIns φ hSS').symm G) := by
  classical
  refine hG.transport (isometrySubstInv φ S S') (pullbackConfigInv φ r 1) (pullDataInv φ)
    (measurable_pullDataInv φ) (cellData_pullbackConfigInv φ) (fun q q' h ↦ ⟨fun d hd ↦ ?_,
      fun d hd ↦ ?_⟩) (fun x hx ↦ map_mem_supportAlg _ (fun v hv ↦ ?_) hx)
  · simp only [pullDataInv]
    rw [h.1 _ (by rwa [Set.mem_preimage, φ.cellMap_cellInv])]
  · simp only [pullDataInv]
    rw [h.2 _ (by rwa [Set.mem_preimage, φ.cellMap_cellInv])]
  · refine pairMap_one_kronecker_mem_supportSpan (X := X) S S'
      (relabel_mem_supportSpan _ (fun c hc ↦ ?_) hv)
    change (chamberEquiv φ.toEquiv φ.signedPerm)
      ((chamberEquiv φ.toEquiv φ.signedPerm).symm c.1) ∈ U
    rwa [Equiv.apply_symm_apply]

end Isometry

/-! ### Gauge transformations of the insertions -/

section Gauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

variable (s p r) in
/-- **The gauge transformation of the insertions** by `g`: `G ↦ (g⁻¹)·G` on the generators, the
substitution of `chamberFunctional_mul_gaugeLinkField`. -/
def gaugeAut (g : X → Circle) : MulAut (ConfigEven s p r) where
  toFun G c := ⟨map (gaugeSubst fun x ↦ (g x.1)⁻¹) (G c : ExteriorAlgebra ℂ _),
    map_mem_even _ (G c).2⟩
  invFun G c := ⟨map (gaugeSubst fun x ↦ g x.1) (G c : ExteriorAlgebra ℂ _),
    map_mem_even _ (G c).2⟩
  left_inv G := funext fun c ↦ Subtype.ext (by
    change ExteriorAlgebra.map (gaugeSubst fun x ↦ g x.1)
      (ExteriorAlgebra.map (gaugeSubst fun x ↦ (g x.1)⁻¹) (G c).1) = (G c).1
    exact map_gaugeSubst_map_gaugeSubst_inv _ _)
  right_inv G := funext fun c ↦ Subtype.ext (by
    change ExteriorAlgebra.map (gaugeSubst fun x ↦ (g x.1)⁻¹)
      (ExteriorAlgebra.map (gaugeSubst fun x ↦ g x.1) (G c).1) = (G c).1
    have h := map_gaugeSubst_map_gaugeSubst_inv (s := s)
      (fun x : X × SignedPerm (Fin (n + 1)) ↦ (g x.1)⁻¹) (G c).1
    have hg : (fun x : X × SignedPerm (Fin (n + 1)) ↦ (g x.1)⁻¹)⁻¹ = fun x ↦ g x.1 :=
      funext fun x ↦ inv_inv _
    rwa [hg] at h)
  map_mul' G H := funext fun c ↦ Subtype.ext (map_mul _ _ _)

omit [DecidableEq X] [DecidableEq s] in
theorem gaugeAut_apply (g : X → Circle) (G : ConfigEven s p r)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (gaugeAut s p r g G c : ExteriorAlgebra ℂ _) =
      ExteriorAlgebra.map (gaugeSubst (s := s) fun x : X × SignedPerm (Fin (n + 1)) ↦ (g x.1)⁻¹)
        (G c : ExteriorAlgebra ℂ _) :=
  rfl

/-- **Gauge covariance of the functional**: `Z_{τ · dg}[G] = Z_τ[gaugeAut g G]`. -/
theorem chamberFunctional_gaugeAut {γ : Fin (n + 1) → Matrix s s ℂ} (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (g : X → Circle)
    (G : ConfigEven s p r) :
    chamberFunctional p γ w ρ M (τ * gaugeLinkField p g) r (fun c ↦ (G c : ExteriorAlgebra ℂ _)) =
      chamberFunctional p γ w ρ M τ r fun c ↦ (gaugeAut s p r g G c : ExteriorAlgebra ℂ _) :=
  chamberFunctional_mul_gaugeLinkField p γ w ρ M τ g r _

omit [DecidableEq s] [DecidableEq X] in
/-- **The gauge transformations keep the local insertions local.** -/
theorem IsLocalIns.gaugeAut (g : X → Circle) {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {G : ConfigEven s p r} (hG : IsLocalIns R₁ R₂ U G) :
    IsLocalIns R₁ R₂ U (AffineSignedPerm.gaugeAut s p r g G) := by
  classical
  have hU : ∀ x ∈ supportAlg ℂ (siteComps (s := s) U),
      ExteriorAlgebra.map (gaugeSubst fun x ↦ (g x.1)⁻¹) x ∈ supportAlg ℂ (siteComps (s := s) U) :=
    fun x hx ↦ map_mem_supportAlg _ (fun v hv ↦ pairMap_mem_supportSpan _ _ (fun j hj k hk ↦ by
      by_cases hkj : k = j
      · exact hkj ▸ hj
      · exfalso
        rcases hk with hk | hk <;> exact hk (by simp [Matrix.diagonal, hkj])) hv) hx
  exact hG.transport (U' := U) (gaugeSubst fun x ↦ (g x.1)⁻¹) id id measurable_id
    (fun _ ↦ rfl) (fun _ _ h ↦ h) hU

omit [DecidableEq X] [DecidableEq s] in
/-- The inverse gauge transformation is the gauge transformation by the inverse gauge. -/
theorem gaugeAut_symm_apply (g : X → Circle) (G : ConfigEven s p r) :
    (AffineSignedPerm.gaugeAut s p r g).symm G = AffineSignedPerm.gaugeAut s p r g⁻¹ G := by
  funext c
  refine Subtype.ext ?_
  change ExteriorAlgebra.map (gaugeSubst (s := s) fun x : X × SignedPerm (Fin (n + 1)) ↦ g x.1)
      (G c : ExteriorAlgebra ℂ _) =
    ExteriorAlgebra.map (gaugeSubst (s := s) fun x : X × SignedPerm (Fin (n + 1)) ↦ (g⁻¹ x.1)⁻¹)
      (G c : ExteriorAlgebra ℂ _)
  simp only [Pi.inv_apply, inv_inv]

omit [DecidableEq s] [DecidableEq X] in
/-- **The inverse gauge transformations keep the local insertions local.** -/
theorem IsLocalIns.gaugeAut_symm (g : X → Circle) {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {G : ConfigEven s p r} (hG : IsLocalIns R₁ R₂ U G) :
    IsLocalIns R₁ R₂ U ((AffineSignedPerm.gaugeAut s p r g).symm G) := by
  rw [gaugeAut_symm_apply]
  exact hG.gaugeAut _

end Gauge

end AffineSignedPerm

/-! ### Lattice isometries intertwining reflections -/

namespace CubicalCochain.LatticeIsometry

variable {n : ℕ} {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y} {p'' : (Fin (n + 1) → ℤ) →+ Z}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

/-- **The linear part of a composite** is the product of the linear parts. -/
theorem signedPerm_trans
    (ψ : LatticeIsometry (fun μ ↦ p' (Pi.single μ 1)) (fun μ ↦ p'' (Pi.single μ 1))) :
    (φ.trans ψ).signedPerm = ψ.signedPerm * φ.signedPerm := by
  refine SemidirectProduct.ext (funext fun j ↦ ?_) rfl
  rw [SignedPerm.mul_left_apply]
  change φ.sign (φ.dirs.symm (ψ.dirs.symm j)) * ψ.sign (φ.dirs (φ.dirs.symm (ψ.dirs.symm j))) =
    ψ.sign (ψ.dirs.symm j) * φ.sign (φ.dirs.symm (ψ.dirs.symm j))
  rw [Equiv.apply_symm_apply, mul_comm]

end CubicalCochain.LatticeIsometry

namespace AbelianGauge

section Intertwining

open AffineSignedPerm

variable {n : ℕ} {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y} {p'' : (Fin (n + 1) → ℤ) →+ Z}
  {r : ℝ} (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

/-- **Functoriality of the pullback of the configurations**: `(ψ ∘ φ)* = φ* ∘ ψ*`. -/
theorem pullbackConfig_trans
    (ψ : LatticeIsometry (fun μ ↦ p' (Pi.single μ 1)) (fun μ ↦ p'' (Pi.single μ 1))) {k : ℕ}
    (c : Configuration (fun μ ↦ p'' (Pi.single μ 1)) r k) :
    pullbackConfig (φ.trans ψ) r k c = pullbackConfig φ r k (pullbackConfig ψ r k c) := by
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [pullbackConfig_mk, pullbackConfig_mk, pullbackConfig_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · exact φ.pullback_trans ψ q.1
    · exact φ.pullback_trans ψ (q.2 : CubicalCell Z (Fin (n + 1)) (k + 1) → ℤ)

variable {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  {θ' : LatticeReflection fun μ ↦ p' (Pi.single μ 1)}
  (h : θ.toLatticeIsometry.trans φ = φ.trans θ'.toLatticeIsometry)

include h in
/-- **An isometry intertwining two reflections intertwines the reflections of the
configurations**: for `φ ∘ θ = θ' ∘ φ`, `θ* φ* = φ* θ'*`. -/
theorem reflect_pullbackConfig_of_trans_eq {k : ℕ}
    (c : Configuration (fun μ ↦ p' (Pi.single μ 1)) r k) :
    reflect θ r k (pullbackConfig φ r k c) = pullbackConfig φ r k (reflect θ' r k c) := by
  rw [← pullbackConfig_toLatticeIsometry θ, ← pullbackConfig_toLatticeIsometry θ',
    ← pullbackConfig_trans, ← pullbackConfig_trans, h]

include h in
/-- **An isometry intertwining two reflections intertwines their lifts to the chamber sites**:
`Φ (θ x) = θ' (Φ x)`, `Φ = chamberEquiv φ R`. -/
theorem chamberEquiv_chamberReflect_of_trans_eq (x : X × SignedPerm (Fin (n + 1))) :
    chamberEquiv φ.toEquiv φ.signedPerm (chamberReflect θ x) =
      chamberReflect θ' (chamberEquiv φ.toEquiv φ.signedPerm x) := by
  have hto : φ.toEquiv (θ.toFun x.1) = θ'.toFun (φ.toEquiv x.1) :=
    congrArg (fun ψ : LatticeIsometry _ _ ↦ ψ.toEquiv x.1) h
  have hsp : φ.signedPerm * θ.signedPerm = θ'.signedPerm * φ.signedPerm := by
    have h' := congrArg LatticeIsometry.signedPerm h
    rwa [LatticeIsometry.signedPerm_trans, LatticeIsometry.signedPerm_trans,
      θ.signedPerm_toLatticeIsometry, θ'.signedPerm_toLatticeIsometry] at h'
  refine Prod.ext hto ?_
  change φ.signedPerm * (θ.signedPerm * x.2) = θ'.signedPerm * (φ.signedPerm * x.2)
  rw [← mul_assoc, hsp, mul_assoc]

end Intertwining

end AbelianGauge

/-! ### The Grassmann reflection along isometries and gauge transformations -/

namespace AbelianGauge

section SubstGenerators

open AffineSignedPerm

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
  [DecidableEq Y] [Fintype X] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  {p : (Fin (n + 1) → ℤ) →+ X} {p' : (Fin (n + 1) → ℤ) →+ Y}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))

omit [Fintype Y] in
/-- **The substitution of a lattice isometry on a generator `ψ`**:
`ψ_{(x, β)} ↦ ∑_α S'_{βα} ψ_{(Φ x, α)}`, `Φ = chamberEquiv φ R`. -/
theorem isometrySubst_fieldPsi (S S' : Matrix s s ℂ) (x : (X × SignedPerm (Fin (n + 1))) × s) :
    isometrySubst φ S S' (fieldPsi x) =
      ∑ α, S' x.2 α • fieldPsi (chamberEquiv φ.toEquiv φ.signedPerm x.1, α) := by
  ext q
  obtain ⟨⟨⟨z, τ⟩, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rw [isometrySubst, LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_apply, Finset.sum_apply]
  rcases hc with rfl | rfl
  · rw [pairMap_apply_toLex_zero, Finset.sum_eq_single x (fun j _ hj ↦ by
      simp [fieldPsi, hj]) (by simp), Finset.sum_eq_single τ (fun α _ hα ↦ by
      simp [fieldPsi, Ne.symm hα]) (by simp)]
    rcases eq_or_ne (chamberEquiv φ.toEquiv φ.signedPerm x.1) z with rfl | hz
    · simp [fieldPsi, Matrix.one_apply]
    · have hz' : x.1 ≠ (chamberEquiv φ.toEquiv φ.signedPerm).symm z := fun h ↦
        hz (by rw [h, Equiv.apply_symm_apply])
      simp [fieldPsi, Matrix.one_apply, hz', Ne.symm hz]
  · simp [pairMap_apply_toLex_one, fieldPsi]

omit [Fintype Y] in
/-- **The substitution of a lattice isometry on a generator `ψ̄`**:
`ψ̄_{(x, α)} ↦ ∑_β S_{βα} ψ̄_{(Φ x, β)}`, `Φ = chamberEquiv φ R`. -/
theorem isometrySubst_fieldPsiBar (S S' : Matrix s s ℂ)
    (x : (X × SignedPerm (Fin (n + 1))) × s) :
    isometrySubst φ S S' (fieldPsiBar x) =
      ∑ β, S β x.2 • fieldPsiBar (chamberEquiv φ.toEquiv φ.signedPerm x.1, β) := by
  ext q
  obtain ⟨⟨⟨z, τ⟩, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rw [isometrySubst, LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_apply, Finset.sum_apply]
  rcases hc with rfl | rfl
  · simp [pairMap_apply_toLex_zero, fieldPsiBar]
  · rw [pairMap_apply_toLex_one, Finset.sum_eq_single x (fun j _ hj ↦ by
      simp [fieldPsiBar, hj]) (by simp), Finset.sum_eq_single τ (fun β _ hβ ↦ by
      simp [fieldPsiBar, Ne.symm hβ]) (by simp)]
    rcases eq_or_ne (chamberEquiv φ.toEquiv φ.signedPerm x.1) z with rfl | hz
    · simp [fieldPsiBar, Matrix.one_apply]
    · have hz' : (chamberEquiv φ.toEquiv φ.signedPerm).symm z ≠ x.1 := fun h ↦
        hz (by rw [← h, Equiv.apply_symm_apply])
      simp [fieldPsiBar, Matrix.one_apply, hz', Ne.symm hz]

/-- **The substitution of a lattice isometry intertwines Grassmann reflections on the
generators**: for site involutions with `Φ ∘ θ = θ' ∘ Φ` (`Φ = chamberEquiv φ R`), a unitary `S`,
`S' = Sᴴ`, and `J' = S J S'`, `ℓ (Θ₀ v) = Θ₀' (ℓ v)`. -/
theorem isometrySubst_grassmannReflection
    {θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))}
    {θ' : Y × SignedPerm (Fin (n + 1)) → Y × SignedPerm (Fin (n + 1))}
    (hΦ : ∀ x, chamberEquiv φ.toEquiv φ.signedPerm (θ x) =
      θ' (chamberEquiv φ.toEquiv φ.signedPerm x))
    {S S' J J' : Matrix s s ℂ} (hS' : Sᴴ = S') (hSS' : S * S' = 1) (hJ : S * J * S' = J')
    (v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :
    isometrySubst φ S S' (grassmannReflection θ J v) =
      grassmannReflection θ' J' (isometrySubst φ S S' v) := by
  have hS'S : S' * S = 1 := mul_eq_one_comm.1 hSS'
  have h0 (δ α : s) : ∑ β, S δ β * J β α = ∑ β, J' δ β * star (S' α β) := by
    have e : J' * S = S * J := by rw [← hJ, Matrix.mul_assoc, hS'S, Matrix.mul_one]
    have h := congrFun (congrFun e δ) α
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    rw [← h, ← hS']
    simp only [conjTranspose_apply, star_star]
  have h1 (α γ : s) : ∑ β, J α β * S' β γ = ∑ β, star (S β α) * J' β γ := by
    have e : Sᴴ * J' = J * S' := by
      rw [hS', ← hJ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hS'S, Matrix.one_mul]
    have h := congrFun (congrFun e α) γ
    rw [Matrix.mul_apply, Matrix.mul_apply] at h
    simp only [conjTranspose_apply] at h
    exact h.symm
  have hv : v = ∑ q, v q • Pi.single q 1 := by
    ext q'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smulₛₗ, RingHom.id_apply]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg _ ?_
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · change isometrySubst φ S S' (grassmannReflection θ J (fieldPsi a)) =
      grassmannReflection θ' J' (isometrySubst φ S S' (fieldPsi a))
    rw [grassmannReflection_fieldPsi, isometrySubst_fieldPsi]
    simp only [map_neg, map_sum, map_smul, map_smulₛₗ, isometrySubst_fieldPsiBar,
      grassmannReflection_fieldPsi, hΦ, Finset.smul_sum, smul_neg, smul_smul,
      Finset.sum_neg_distrib, starRingEnd_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun δ _ ↦ ?_)
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_congr rfl fun β _ ↦ mul_comm (J β a.2) (S δ β), h0]
    exact Finset.sum_congr rfl fun β _ ↦ mul_comm _ _
  · change isometrySubst φ S S' (grassmannReflection θ J (fieldPsiBar a)) =
      grassmannReflection θ' J' (isometrySubst φ S S' (fieldPsiBar a))
    rw [grassmannReflection_fieldPsiBar, isometrySubst_fieldPsiBar]
    simp only [map_neg, map_sum, map_smul, map_smulₛₗ, isometrySubst_fieldPsi,
      grassmannReflection_fieldPsiBar, hΦ, Finset.smul_sum, smul_neg, smul_smul,
      Finset.sum_neg_distrib, starRingEnd_apply]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun γ _ ↦ ?_)
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1
    exact h1 a.2 γ

end SubstGenerators

end AbelianGauge

namespace AffineSignedPerm

open AbelianGauge

section ReflectIsometry

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [AddCommGroup Y]
  [DecidableEq Y] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y} {r : ℝ}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))
  {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  {θ' : LatticeReflection fun μ ↦ p' (Pi.single μ 1)}
  (h : θ.toLatticeIsometry.trans φ = φ.trans θ'.toLatticeIsometry)
  {m m' : Fin (n + 1) → ℤ} {γ : Fin (n + 1) → Matrix s s ℂ} {S S' : Matrix s s ℂ}
  (hS' : Sᴴ = S') (hSS' : S * S' = 1)
  (hJ : S * spinMatrix γ (unitNormal m) * S' = spinMatrix γ (unitNormal m'))

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
include h hS' hSS' hJ in
/-- **The substitution of a lattice isometry intertwines the Grassmann reflections** of
intertwined mirrors: for `φ ∘ θ = θ' ∘ φ`, a unitary spin intertwiner `S`, `S' = Sᴴ`, and
`S γ_{m̂} S' = γ_{m̂'}`, `ℓ (Θ ξ) = Θ' (ℓ ξ)`. -/
theorem map_isometrySubst_grassmannReflect
    (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    map (isometrySubst φ S S') (θ.grassmannReflect m γ ξ) =
      θ'.grassmannReflect m' γ (map (isometrySubst φ S S') ξ) := by
  have key : (ExteriorAlgebra.map (isometrySubst φ S S')).toRingHom.comp
      (mapSemilinear (grassmannReflection (chamberReflect θ) (spinMatrix γ (unitNormal m)))) =
      (mapSemilinear (grassmannReflection (chamberReflect θ')
        (spinMatrix γ (unitNormal m')))).comp (ExteriorAlgebra.map (isometrySubst φ S S')).toRingHom
      := by
    apply ringHom_ext
    · intro c
      simp
    · intro v
      simp [isometrySubst_grassmannReflection φ (chamberEquiv_chamberReflect_of_trans_eq φ h)
        hS' hSS' hJ]
  rw [LatticeReflection.grassmannReflect, LatticeReflection.grassmannReflect, map_reverse]
  congr 1
  exact RingHom.congr_fun key ξ

omit [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
include h hS' hJ in
/-- **The transport along a lattice isometry intertwines the reflections of the insertions** of
intertwined mirrors: `φ_* (Θ G) = Θ' (φ_* G)` for `φ ∘ θ = θ' ∘ φ`, a unitary spin intertwiner
`S`, `S' = Sᴴ`, and `S γ_{m̂} S' = γ_{m̂'}`. -/
theorem isometryIns_reflectAut (hm : m ⬝ᵥ m ∣ 2) (hm' : m' ⬝ᵥ m' ∣ 2)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (G : ConfigEven s p r) :
    isometryIns φ hSS' (θ.reflectAut hm hγ hγγ G) =
      θ'.reflectAut hm' hγ hγγ (isometryIns φ hSS' G) := by
  funext c
  refine Subtype.ext ?_
  change map (isometrySubst φ S S') (θ.grassmannReflect m γ
      (G (reflect θ r 1 (pullbackConfig φ r 1 c)) : ExteriorAlgebra ℂ _)) =
    θ'.grassmannReflect m' γ (map (isometrySubst φ S S')
      (G (pullbackConfig φ r 1 (reflect θ' r 1 c)) : ExteriorAlgebra ℂ _))
  rw [reflect_pullbackConfig_of_trans_eq φ h, map_isometrySubst_grassmannReflect φ h hS' hSS' hJ]

end ReflectIsometry

section ReflectGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

omit [AddCommGroup X] in
/-- **The gauge substitution on a generator `ψ`**: `ψ_a ↦ g(a) ψ_a`. -/
theorem gaugeSubst_fieldPsi (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    gaugeSubst g (fieldPsi a) = (g a.1 : ℂ) • fieldPsi a := by
  ext q
  obtain ⟨⟨b, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [gaugeSubst, diagSubst, pairMap_apply_toLex_zero]
    by_cases hb : b = a
    · subst hb
      simp [fieldPsi, diagonal_apply]
    · simp [fieldPsi, diagonal_apply, hb]
  · rw [gaugeSubst, diagSubst, pairMap_apply_toLex_one]
    simp [fieldPsi]

omit [AddCommGroup X] in
/-- **The gauge substitution on a generator `ψ̄`**: `ψ̄_a ↦ g(a)⁻¹ ψ̄_a`. -/
theorem gaugeSubst_fieldPsiBar (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    gaugeSubst g (fieldPsiBar a) = ((g a.1 : ℂ))⁻¹ • fieldPsiBar a := by
  ext q
  obtain ⟨⟨b, c⟩, rfl⟩ := toLex.surjective q
  have hc : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  rcases hc with rfl | rfl
  · rw [gaugeSubst, diagSubst, pairMap_apply_toLex_zero]
    simp [fieldPsiBar]
  · rw [gaugeSubst, diagSubst, pairMap_apply_toLex_one]
    by_cases hb : b = a
    · subst hb
      simp [fieldPsiBar, diagonal_apply]
    · simp [fieldPsiBar, diagonal_apply, hb]

omit [AddCommGroup X] in
/-- **The Grassmann reflection conjugates a gauge substitution to the reflected one** on the
generators: `Θ₀ (g v) = (g ∘ θ) (Θ₀ v)` for an involution `θ` (`Θ₀` is antilinear and `ḡ = g⁻¹`
on the circle). -/
theorem grassmannReflection_gaugeSubst
    {θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))} (hθ : Function.Involutive θ)
    (J : Matrix s s ℂ) (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :
    grassmannReflection θ J (gaugeSubst g v) = gaugeSubst (g ∘ θ) (grassmannReflection θ J v) := by
  have hc (z : Circle) : star (z : ℂ) = (z : ℂ)⁻¹ := by
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rfl
  have hv : v = ∑ q, v q • Pi.single q 1 := by
    ext q'
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  simp only [map_sum, map_smulₛₗ, RingHom.id_apply]
  refine Finset.sum_congr rfl fun q _ ↦ congrArg _ ?_
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  fin_cases c
  · change grassmannReflection θ J (gaugeSubst g (fieldPsi a)) =
      gaugeSubst (g ∘ θ) (grassmannReflection θ J (fieldPsi a))
    simp only [map_smul, map_smulₛₗ, gaugeSubst_fieldPsi, grassmannReflection_fieldPsi, map_neg,
      map_sum, gaugeSubst_fieldPsiBar, Function.comp_apply, hθ a.1, smul_neg, Finset.smul_sum,
      smul_smul, starRingEnd_apply, hc]
    ring_nf
  · change grassmannReflection θ J (gaugeSubst g (fieldPsiBar a)) =
      gaugeSubst (g ∘ θ) (grassmannReflection θ J (fieldPsiBar a))
    simp only [map_smul, map_smulₛₗ, gaugeSubst_fieldPsiBar, grassmannReflection_fieldPsiBar,
      map_neg, map_sum, gaugeSubst_fieldPsi, Function.comp_apply, hθ a.1, smul_neg,
      Finset.smul_sum, smul_smul, starRingEnd_apply, star_inv₀, hc, inv_inv]
    ring_nf

/-- **The Grassmann reflection conjugates a gauge substitution to the reflected one**:
`Θ (g ξ) = (g ∘ θ) (Θ ξ)`. -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_map_gaugeSubst
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ) (g : X × SignedPerm (Fin (n + 1)) → Circle)
    (ξ : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    θ.grassmannReflect m γ (map (gaugeSubst g) ξ) =
      map (gaugeSubst (g ∘ chamberReflect θ)) (θ.grassmannReflect m γ ξ) := by
  have key : (mapSemilinear (grassmannReflection (chamberReflect θ)
      (spinMatrix γ (unitNormal m)))).comp (ExteriorAlgebra.map (gaugeSubst (s := s) g)).toRingHom =
      (ExteriorAlgebra.map (gaugeSubst (g ∘ chamberReflect θ))).toRingHom.comp
        (mapSemilinear (grassmannReflection (chamberReflect θ) (spinMatrix γ (unitNormal m)))) := by
    apply ringHom_ext
    · intro c
      simp
    · intro v
      simp [grassmannReflection_gaugeSubst (chamberReflect_involutive θ)]
  rw [LatticeReflection.grassmannReflect, LatticeReflection.grassmannReflect, map_reverse]
  congr 1
  exact RingHom.congr_fun key ξ

/-- **The reflection of the insertions conjugates a gauge transformation to the reflected one**:
`Θ (g G) = (g ∘ θ) (Θ G)`. -/
theorem _root_.CubicalCochain.LatticeReflection.reflectAut_gaugeAut
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2)
    {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (g : X → Circle)
    (G : ConfigEven s p r) :
    θ.reflectAut hm hγ hγγ (gaugeAut s p r g G) =
      gaugeAut s p r (g ∘ θ.toFun) (θ.reflectAut hm hγ hγγ G) := by
  funext c
  refine Subtype.ext ?_
  change θ.grassmannReflect m γ (map (gaugeSubst fun x ↦ (g x.1)⁻¹)
      (G (reflect θ r 1 c) : ExteriorAlgebra ℂ _)) =
    map (gaugeSubst fun x ↦ (g (θ.toFun x.1))⁻¹)
      (θ.grassmannReflect m γ (G (reflect θ r 1 c) : ExteriorAlgebra ℂ _))
  rw [θ.grassmannReflect_map_gaugeSubst]
  rfl

end ReflectGauge

end AffineSignedPerm

/-! ### Translations through gauge transformations and lattice isometries -/

namespace AffineSignedPerm

open AbelianGauge

section ShiftIntertwining

/-- **A Kronecker product `1 ⊗ S` is invariant under the relabelings of its first factor.** -/
theorem _root_.Matrix.reindex_prodCongr_one_kronecker {X s R : Type*} [DecidableEq X]
    [CommSemiring R] (P : X ≃ X) (S : Matrix s s R) :
    reindex (P.prodCongr (Equiv.refl s)) (P.prodCongr (Equiv.refl s))
      ((1 : Matrix X X R) ⊗ₖ S) = 1 ⊗ₖ S := by
  ext ⟨x, σ⟩ ⟨y, τ⟩
  simp [Matrix.one_apply]

/-- **A relabeling of the chamber sites commutes with the spin substitutions** `1 ⊗ S`. -/
theorem siteRelabel_comp_pairMap_one_kronecker {n : ℕ} {X : Type*}
    [DecidableEq X] [Fintype X] {s : Type*} [Fintype s]
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1))) (S S' : Matrix s s ℂ) :
    siteRelabel (s := s) P ∘ₗ pairMap ((1 : Matrix (X × SignedPerm (Fin (n + 1)))
        (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ (1 ⊗ₖ S) =
      pairMap ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
        S')ᵀ (1 ⊗ₖ S) ∘ₗ siteRelabel P := by
  let _ : LinearOrder ((X × SignedPerm (Fin (n + 1))) × s) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h := relabel_comp_pairMap (P.prodCongr (Equiv.refl s))
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ
    (1 ⊗ₖ S)
  rw [← transpose_reindex, reindex_prodCongr_one_kronecker,
    reindex_prodCongr_one_kronecker] at h
  exact h

/-- **The substitution of a lattice isometry with the spin matrices `1` intertwines the site
translations** `x ↦ x + a` and `y ↦ y + b` when `φ (x + a) = φ x + b`. -/
theorem _root_.AbelianGauge.siteRelabel_siteShift_comp_isometrySubst {n : ℕ}
    {T Y : Type*} [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [Fintype T]
    {s : Type*} [DecidableEq s] [Fintype s] {p : (Fin (n + 1) → ℤ) →+ T}
    {p' : (Fin (n + 1) → ℤ) →+ Y}
    (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1))) {a : T}
    {b : Y} (hφ : ∀ x, φ.toEquiv (x + a) = φ.toEquiv x + b) :
    siteRelabel (s := s) (siteShift b) ∘ₗ isometrySubst φ 1 1 =
      isometrySubst φ 1 1 ∘ₗ siteRelabel (siteShift a) := by
  have key : ∀ y, (chamberEquiv φ.toEquiv φ.signedPerm).symm ((siteShift b).symm y) =
      (siteShift a).symm ((chamberEquiv φ.toEquiv φ.signedPerm).symm y) := fun y ↦ by
    have h : (siteShift a).trans (chamberEquiv φ.toEquiv φ.signedPerm) =
        (chamberEquiv φ.toEquiv φ.signedPerm).trans (siteShift b) :=
      Equiv.ext fun x ↦ by
        simp only [Equiv.trans_apply, siteShift_apply, chamberEquiv_apply, chamberMap, hφ]
    have h' := congrArg (fun e ↦ e.symm y) h
    simp only [Equiv.symm_trans_apply] at h'
    exact h'.symm
  refine LinearMap.ext fun v ↦ funext fun q ↦ ?_
  obtain ⟨⟨⟨y, c⟩, i⟩, rfl⟩ := toLex.surjective q
  simp only [LinearMap.coe_comp, Function.comp_apply, isometrySubst, Matrix.one_kronecker_one,
    Matrix.transpose_one, pairMap_one_one, LinearMap.id_apply, LinearEquiv.coe_coe,
    siteRelabel_apply, relabel_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq, key]

/-- **The substitution of a lattice isometry intertwines the site translations** `x ↦ x + a`
and `y ↦ y + b` when `φ (x + a) = φ x + b`, for all spin matrices `S, S'`
(`siteRelabel_siteShift_comp_isometrySubst` is the case `S = S' = 1`). -/
theorem _root_.AbelianGauge.isometrySubst_comp_siteRelabel_siteShift {n : ℕ} {T Y : Type*}
    [AddCommGroup T] [AddCommGroup Y] [DecidableEq T] [Fintype T] {s : Type*} [Fintype s]
    {p : (Fin (n + 1) → ℤ) →+ T} {p' : (Fin (n + 1) → ℤ) →+ Y}
    (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1))) {a : T}
    {b : Y} (hφ : ∀ x, φ.toEquiv (x + a) = φ.toEquiv x + b) (S S' : Matrix s s ℂ) :
    isometrySubst φ S S' ∘ₗ siteRelabel (siteShift a) =
      siteRelabel (s := s) (siteShift b) ∘ₗ isometrySubst φ S S' := by
  classical
  have h1 : ∀ w, isometrySubst φ S S' w = isometrySubst φ 1 1 (pairMap
      ((1 : Matrix (T × SignedPerm (Fin (n + 1))) (T × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ S')ᵀ
      (1 ⊗ₖ S) w) := fun w ↦ by
    simp only [isometrySubst, LinearMap.comp_apply, Matrix.one_kronecker_one,
      Matrix.transpose_one, pairMap_one_one, LinearMap.id_apply]
  refine LinearMap.ext fun v ↦ ?_
  have hc := LinearMap.congr_fun (siteRelabel_comp_pairMap_one_kronecker (siteShift a) S S') v
  have hd := LinearMap.congr_fun (siteRelabel_siteShift_comp_isometrySubst (s := s) φ hφ)
    (pairMap ((1 : Matrix (T × SignedPerm (Fin (n + 1))) (T × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      S')ᵀ (1 ⊗ₖ S) v)
  simp only [LinearMap.comp_apply] at hc hd ⊢
  rw [h1, h1, ← hc]
  exact hd.symm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

omit [AddCommGroup X] [DecidableEq X] [DecidableEq s] in
/-- **A relabeling of the chamber sites after a gauge substitution** is the substitution of the
relabeled gauge before it: `P_* ∘ g_* = (g ∘ P⁻¹)_* ∘ P_*`. -/
theorem siteRelabel_comp_gaugeSubst
    (P : X × SignedPerm (Fin (n + 1)) ≃ X × SignedPerm (Fin (n + 1)))
    (g : X × SignedPerm (Fin (n + 1)) → Circle) :
    siteRelabel (s := s) P ∘ₗ gaugeSubst g = gaugeSubst (g ∘ P.symm) ∘ₗ siteRelabel P := by
  unfold siteRelabel gaugeSubst diagSubst
  rw [relabel_comp_pairMap, reindex_apply, reindex_apply, submatrix_diagonal_equiv,
    submatrix_diagonal_equiv]
  rfl

omit [DecidableEq X] [DecidableEq s] in
/-- **A gauge transformation after a translation** is the translation after the gauge
transformation by the translated gauge: `g · (T_a G) = T_a ((g ∘ (· + a)) · G)`. -/
theorem gaugeAut_shiftAut_apply (g : X → Circle) (a : X) (G : ConfigEven s p r) :
    gaugeAut s p r g (shiftAut a G) = shiftAut a (gaugeAut s p r (fun x ↦ g (x + a)) G) := by
  funext c
  refine Subtype.ext ?_
  simp only [gaugeAut_apply, shiftAut_apply, shiftFun]
  have hg : ((fun x : X × SignedPerm (Fin (n + 1)) ↦ (g (x.1 + a))⁻¹) ∘ (siteShift a).symm) =
      fun x ↦ (g x.1)⁻¹ := funext fun x ↦ by simp [siteShift]
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ExteriorAlgebra.map_comp_map, siteRelabel_comp_gaugeSubst, hg]

omit [DecidableEq X] [Fintype X] in
/-- **The pullbacks of a lattice isometry and of the translations it intertwines commute**: for
`φ (x + a) = φ x + b`, `τ_a^* (φ^* c) = φ^* (τ_b^* c)` on the configurations. -/
theorem _root_.AbelianGauge.pullbackConfig_translate_comm {Y : Type*} [AddCommGroup Y]
    {p' : (Fin (n + 1) → ℤ) →+ Y} {k : ℕ}
    (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1))) {a : X}
    {b : Y} (hφ : ∀ x, φ.toEquiv (x + a) = φ.toEquiv x + b)
    (c : AbelianGauge.Configuration (fun μ ↦ p' (Pi.single μ 1)) r k) :
    AbelianGauge.pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r k
        (AbelianGauge.pullbackConfig φ r k c) =
      AbelianGauge.pullbackConfig φ r k (AbelianGauge.pullbackConfig
        (LatticeIsometry.translate (fun μ ↦ p' (Pi.single μ 1)) b) r k c) := by
  have hc : ∀ {j : ℕ} (d : CubicalCell X (Fin (n + 1)) j), φ.cellMap ⟨d.site + a, d.dirs⟩ =
      ⟨(φ.cellMap d).site + b, (φ.cellMap d).dirs⟩ := fun d ↦ by
    refine CubicalCell.ext ?_ rfl
    simp only [LatticeIsometry.cellMap_site]
    change φ.toEquiv (d.site + a) - _ = φ.toEquiv d.site - _ + b
    rw [hφ]
    abel
  induction c using QuotientAddGroup.induction_on with
  | H q =>
    rw [AbelianGauge.pullbackConfig_mk, AbelianGauge.pullbackConfig_mk,
      AbelianGauge.pullbackConfig_mk, AbelianGauge.pullbackConfig_mk]
    congr 1
    refine Prod.ext ?_ (Subtype.ext ?_)
    · ext d
      simp only [AbelianGauge.pullbackRep_apply]
      rw [AbelianGauge.pullback_translate, LatticeIsometry.pullback_eq,
        LatticeIsometry.pullback_eq, AbelianGauge.pullback_translate, hc]
    · ext d
      simp only [AbelianGauge.pullbackRep_apply]
      rw [AbelianGauge.pullback_translate, LatticeIsometry.pullback_eq,
        LatticeIsometry.pullback_eq, AbelianGauge.pullback_translate, hc]

/-- **The transport along a lattice isometry intertwines the translations**: for
`φ (x + a) = φ x + b`, `φ_* (T_a G) = T_b (φ_* G)` (`isometrySubst_comp_siteRelabel_siteShift`,
`pullbackConfig_translate_comm`). -/
theorem isometryIns_shiftAut_apply {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] {p' : (Fin (n + 1) → ℤ) →+ Y}
    (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))
    {S S' : Matrix s s ℂ} (hSS' : S * S' = 1) {a : X} {b : Y}
    (hφ : ∀ x, φ.toEquiv (x + a) = φ.toEquiv x + b) (G : ConfigEven s p r) :
    isometryIns φ hSS' (shiftAut a G) = shiftAut b (isometryIns φ hSS' G) := by
  funext c
  refine Subtype.ext ?_
  simp only [isometryIns_apply, shiftAut_apply, shiftFun]
  rw [AbelianGauge.pullbackConfig_translate_comm φ hφ, ← AlgHom.comp_apply, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map, ExteriorAlgebra.map_comp_map,
    AbelianGauge.isometrySubst_comp_siteRelabel_siteShift φ hφ S S']

end ShiftIntertwining

end AffineSignedPerm
