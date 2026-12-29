/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisDualFold
public import GibbsMeasure.Model.AbelianGauge.AxisTwistChain

/-!
# The twisted reflection rule of a chain of two slabs

A chain of two slabs whose closing step is sheared, `s₂ - s₁ = v' + d` with `d` of height `0`
(the closing vector of a torus not normal to the mirrors: `a e₋ = a e₁ - a e₂` for the link planes
of `D(a, 2a, c)` at odd `a`, `n e₁ = (n/2) m + (n/2) e₊` for `C(n)` along `ℓ₋`), reflected by a
reflection `θ` carrying the straight step `v'` onto the first slab, has a second slab operator
`U 𝔖₀⋆`, `𝔖₀` the first and `U` unitary: the reflection composed with the translation by `d` in
[LP1] `eq:slab-operator-rules`.

* **The generic twisted rule** (`dualEntry_shear`, `exists_transferOp_dualKernel_shear`, with the
  Gram and collar translations `gramTranslate`, `lowerGram_add_step`, `dualMirrorTranslate`,
  `slabMirrorVar_dualSlab_shear`, `slabWeight_slabMirrorVar_shear`) is in `DualChainReflection`,
  where the straight rules are its instances with `d = 0`.
* **The fermion side** (`AffineSignedPerm.symSlabFock_shear_apply`): a gauge `G = ±1`, trivial at
  the lower crossing sites, moves onto the upper crossing modes; the step `v' + d` translates them
  (`AffineSignedPerm.slabFock_add_step`); from the adjointness of the straight slab, the entries of
  the sheared slab with the closing parity are those of the adjoint at the translated modes, with
  the mode signs and the weights `-G`.
* **The chain site → link → site along `e₁`** (`symSlabFock_axisLink_shear_apply`,
  `exists_transferOp_dualKernel_axisLink_shear`): the instance of the twisted rule.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-operator-rules`), §4.3 (`prop:slab-fold-holder`,
  `eq:slab-three-untwistings`, including the link planes of `D(a, 2a, c)` for odd `a`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra

/-! ### The sheared closing slab: the fermion side -/

namespace AffineSignedPerm

section ShearFock

open scoped ComplexConjugate

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  {p : (Fin (n + 1) → ℤ) →+ X} [DecidableEq X] {Sp : Type*} [DecidableEq Sp]
  (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

/-- **The sheared slab with the closing parity** (reduction of the fermion side of [LP1]
`eq:slab-operator-rules`, sheared form, to `hkey`): if the slab from `o` to
`H' = h v' + o'` in the field `u₁` and the slab from `o'` to `H = h v + o` in `u₀` have adjoint
symmetric slab Fock matrices `β₁ 𝔑 α₀`, `β₀ 𝔑 α₁` (`hkey`), and the weights `α₀` of the level `o'`
are invariant under the translation of the modes by `d` (`h d = 0`), then the slab with the step
`v' + d` in the field `u₁ · dG` (`G = ±1`, `1` at the lower crossing sites) with the closing parity
has the entries of the adjoint at the upper modes translated by `d`, with the mode signs and the
weights `-G` of the upper modes. -/
theorem symSlabFock_shear_apply {o o' H H' : ℤ} {v v' d : X} (hd : h d = 0)
    (hH : H = h v + o) (hgap : o' < H) (hH' : H' = h (v' + d) + o') (hHv : H' = h v' + o')
    (hgap' : o < H') [Fintype (chainBlockSite h m Sp o' H)]
    [Fintype (chainBlockSite h m Sp o H')] (u₀ u₁ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {G : X → Circle} (hG : ∀ x, G x = 1 ∨ G x = -1)
    (hlow : ∀ z : keySite h m Sp (2 * o + 1), G z.1.1.1 = 1)
    (α₀ β₀ : chainMode h m Sp o' ×ₗ Fin 2 → ℂ) (α₁ β₁ : chainMode h m Sp o ×ₗ Fin 2 → ℂ)
    (hα₀ : ∀ q, α₀ (modeRelabel (chainModeTranslate h m Sp hd o') q) = α₀ q)
    (hkey : fockWeight β₁ * slabFock h m (slabBlockMatrix h m p γ w ρ M u₁ o H') 1 v' hHv hgap' *
        fockWeight α₀ =
      (fockWeight β₀ * slabFock h m (slabBlockMatrix h m p γ w ρ M u₀ o' H) 1 v hH hgap *
        fockWeight α₁)ᴴ)
    (K : Finset (chainMode h m Sp o ×ₗ Fin 2)) (K' : Finset (chainMode h m Sp o' ×ₗ Fin 2)) :
    (fockWeight β₁ * slabFock h m (slabBlockMatrix h m p γ w ρ M (u₁ * gaugeLinkField p G) o H') 1
        (v' + d) hH' hgap' * fockWeight α₀ * fockParity :
          Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
        K K' =
      ((relabelSign ℂ (chainModeTranslate h m Sp hd o') K' : ℤ) : ℂ) *
        (∏ q ∈ K', -((G ((ofLex (ofLex q).1).1.1.1.1 + (v' + d)) : Circle) : ℂ)) *
        conj ((fockWeight β₀ * slabFock h m (slabBlockMatrix h m p γ w ρ M u₀ o' H) 1 v hH hgap *
          fockWeight α₁) (K'.map (modeRelabel (chainModeTranslate h m Sp hd o')).toEmbedding)
            K) := by
  rw [slabFock_mul_gaugeLinkField_eq_mul_fockWeight γ w ρ M (v' + d) hH' hgap' u₁ hG hlow 1 1
    (map_one _).symm]
  set L := K'.map (modeRelabel (chainModeTranslate h m Sp hd o')).toEmbedding with hL
  have key := congrFun (congrFun hkey K) L
  have e1 : ∀ {o₁ o₂ : ℤ} (β : chainMode h m Sp o₁ ×ₗ Fin 2 → ℂ)
      (B : Matrix (Finset (chainMode h m Sp o₁ ×ₗ Fin 2)) (Finset (chainMode h m Sp o₂ ×ₗ Fin 2)) ℂ)
      (α : chainMode h m Sp o₂ ×ₗ Fin 2 → ℂ) I I',
      (fockWeight β * B * fockWeight α) I I' = (∏ q ∈ I, β q) * B I I' * ∏ q ∈ I', α q :=
    fun β B α I I' ↦ by simp [fockWeight, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [Matrix.conjTranspose_apply, e1] at key
  have hα : ∏ q ∈ L, α₀ q = ∏ q ∈ K', α₀ q := by
    rw [hL, Finset.prod_map]
    exact Finset.prod_congr rfl fun q _ ↦ hα₀ q
  have hW : fockWeight (fun q : chainMode h m Sp o' ×ₗ Fin 2 ↦
      ((G ((ofLex (ofLex q).1).1.1.1.1 + (v' + d)) : Circle) : ℂ)) * fockWeight α₀ * fockParity =
      fockWeight (fun q ↦ ((G ((ofLex (ofLex q).1).1.1.1.1 + (v' + d)) : Circle) : ℂ) * α₀ q *
        -1) := by
    rw [← fockWeight_neg_one, fockWeight_mul, fockWeight_mul]
    rfl
  have hM : ∀ (A : Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2))
      (Finset (chainMode h m Sp o ×ₗ Fin 2)) ℂ)
      (B : Matrix (Finset (chainMode h m Sp o ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
      (C E F : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2))
        (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ),
      A * (B * C) * E * F = A * B * (C * E * F) := fun A B C E F ↦ by
    simp only [Matrix.mul_assoc]
  rw [hα] at key
  rw [hM, hW, e1, slabFock_add_step hd _ _ v' hHv hH' hgap' K K', ← Complex.star_def, ← key]
  simp only [Finset.prod_mul_distrib, Finset.prod_neg, Finset.prod_const]
  ring

end ShearFock

end AffineSignedPerm

namespace AbelianGauge

/-! ### The sheared closing slab: the fermion side -/

section LinkShearFock

open scoped ComplexConjugate

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **The sheared closing slab across a link plane**: the slab from the link level to the site
level along `t e₁ + d` (`d` of height `0`) in the background `τ' · dG` on its window (`G = ±1`,
`G = 1` below the height `2 t`), with the closing parity, has the entries of the adjoint of the
symmetric slab Fock matrix of the first slab at the reflected variables, the upper modes
translated by `d`, with the mode signs and the weights `-G` of the upper modes. -/
theorem symSlabFock_axisLink_shear_apply (hr : r ≠ 0) {t : ℤ} (ht : 2 ≤ t) {d : PlaneCylinder S}
    (hd : planeHeight hS d = 0) {v v'' : PlaneCylinder S} (hv : v = axisStep (t - 1))
    (hv'' : v'' = axisStep t + d) {H H' : ℤ} (hH : H = planeHeight hS v + 1) (hgap : 0 < H)
    (hH' : H' = planeHeight hS v'' + 0) (hgap' : 1 < H') (hoH : 0 + H' = 2 * t)
    (hHo : H + 1 = 2 * t) (τ' u u' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 H 1,
      u b = τ' b)
    {G : PlaneCylinder S → Circle} (hG : ∀ x, G x = 1 ∨ G x = -1)
    (hlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 H' 1,
      u' b = (τ' * gaugeLinkField (planeCylinderHom S) G) b)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1 H')
    (K : Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2))
    (K'' : Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) :
    (fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2 ↦
          -frameSign (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS) axisNormal
            (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 0 r u' D)
          1 H') 1 v'' hH' hgap' *
        fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2 ↦
          (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
            (fun _ ↦ 1) 0 q‖ : ℂ)) * fockParity :
        Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2))
          (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2)) ℂ) K K'' =
      ((relabelSign ℂ (chainModeTranslate (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) hd 0) K'' :
          ℤ) : ℂ) * (∏ q ∈ K'', -((G ((ofLex (ofLex q).1).1.1.1.1 + v'') : Circle) : ℂ)) *
        conj ((fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ
            Fin 2 ↦ -frameSign (ofLex (ofLex q).1).2.1.2 * (√‖slabCross (planeHeight hS)
              axisNormal (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
          slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
            (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 0 r u
              (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
            0 H) 1 v hH hgap *
          fockWeight (fun q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2 ↦
            (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
              (fun _ ↦ 1) 0 q‖ : ℂ)) :
          Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 ×ₗ Fin 2))
            (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1 ×ₗ Fin 2)) ℂ)
          (K''.map (modeRelabel (chainModeTranslate (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
            hd 0)).toEmbedding) K) := by
  subst hv hv''
  have hHv : H' = planeHeight hS (axisStep (S := S) t) + 0 := by rw [hH', map_add, hd, add_zero]
  have hlow' : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * 1 + 1),
      G z.1.1.1 = 1 := fun z ↦ hlow _ (by
        rw [planeHeight_eq_two_of_chamberKey hS (z := z.1.1) (by rw [z.2]; rfl)]; omega)
  rw [slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u' D)
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ' D *
      gaugeLinkField (planeCylinderHom S) G) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu' b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb), Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 0 r u
      (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
    (u' := slabLinkField (planeCylinderHom S) hfin 0 r τ'
      (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS) hoH hHo D))
      fun b hb ↦ by
        simp only [slabLinkField, slabLinkFieldOf,
          hu b (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]]
  exact symSlabFock_shear_apply frameGamma w ρ M hd hH hgap hH' hHv hgap' _ _ hG hlow' _ _ _ _
    (fun q ↦ by
      rw [slabCross_level_modeRelabel hd axisNormal_dvd_two (planeHeight_planeCylinderHom hS)
        QuotientAddGroup.mk_surjective (signedPerm_planeRefl axisNormal_dvd_two hS) ⟨0, map_zero _⟩
        (planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS) spinMatrix_pauliFrame_axisNormal
        w ρ M (fun _ ↦ 1) 0 q])
    (symSlabFock_axisLink hS hfin r w ρ M hr rfl rfl hH hgap hHv hgap' hoH hHo τ' hτ' D) K K''

end LinkShearFock

/-! ### The twisted reflection rule -/

section LinkShear

open scoped ComplexConjugate

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ)
  [DecidableEq (PlaneCylinder S)] {T : Type*} [AddCommGroup T] {t : ℤ}
  {s : Fin (0 + 2 + 1) → PlaneCylinder S} {d : PlaneCylinder S} (hd : planeHeight hS d = 0)

variable (π : PlaneCylinder S →+ T) (w : Fin 4 → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin 3) 1 → Circle)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]

include hd in
/-- **The twisted reflection rule of the slab operators across a link plane** ([LP1]
`eq:slab-operator-rules`, the reflection composed with the translation by `d`): for the chain
site → link → site along `e₁` whose second step is `t e₁ + d`, with the background `τ'` on the
window of the first slab and `τ' · dG` on that of the second, the slab operator of the second slab
on the dual mirror spaces is `U 𝔖₀⋆`, `𝔖₀` the slab operator of the first and `U` unitary (the mode
signs and weights times the translation by `d` of the site mirror). -/
theorem exists_transferOp_dualKernel_axisLink_shear (hr : 0 < r) (ht : 2 ≤ t)
    (hs1 : s 1 - s 0 = axisStep (t - 1)) (hs2 : s 2 - s 1 = axisStep t + d)
    (hgap : ∀ j : Fin (0 + 2), planeHeight hS (s j.castSucc) + twoClassOfs 1 (twoClass
      j.castSucc) + 2 < planeHeight hS (s j.succ) + twoClassOfs 1 (twoClass j.succ))
    (hoH : twoClassOfs 1 (twoClass 0) + (chainHeight (h := planeHeight hS) s 1 +
      twoClassOfs 1 (twoClass 2)) = 2 * t)
    (hHo : chainHeight (h := planeHeight hS) s 0 + twoClassOfs 1 (twoClass 1) +
      twoClassOfs 1 (twoClass 1) = 2 * t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS t) τ' = τ')
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0
      (chainHeight (h := planeHeight hS) s 0 + 1) 1, readLinkField π (s 0) τ b = τ' b)
    {G : PlaneCylinder S → Circle} (hG : ∀ x, G x = 1 ∨ G x = -1)
    (hlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
    (hu' : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
      (chainHeight (h := planeHeight hS) s 1 + 0) 1, readLinkField π (s 1) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S) G) b)
    {Y : (l : Fin (0 + 2)) → ChainSlabVar (planeCylinderHom S) (twoClassOfs 1) hfin 0 s
      twoClass l → ℝ} (hYm : ∀ l, Measurable (Y l))
    (hY : ∀ D, Y 1 D = Y 0 (slabMirrorVar (axisSlabRefl hS t) r (planeHeight_axisSlabRefl hS)
      hoH hHo D))
    {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY0 : ∀ D, |Y 0 D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (s 1 - s 0) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) 1 D)
    [MeasurableSpace (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      (twoClassOfs 1 c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2))] :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
        (twoClassOfs 1))).prod
        (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1))).prod
          (Measure.count : Measure (Σ c : Fin 2, Finset (chainMode (planeHeight hS) axisNormal
            (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2))))),
      transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1
          (boxReal r 0) Measure.count (twoClassOfs 1 (twoClass (Fin.castSucc 1)))
          (chainHeight (h := planeHeight hS) s 1 + twoClassOfs 1 (twoClass (Fin.succ 1))))
        (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1)))
        (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs 1))
          (twoClass (Fin.castSucc 1)) (twoClass (finRotate (0 + 2) 1).castSucc)
          (dualKernel (planeHeight hS) axisNormal (planeCylinderHom S) π hfin r (twoClassOfs 1)
            frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M)
            (q := twoClass) rfl hgap (fun _ ↦ 1 / 4) (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 1)) =
        U ∘L ContinuousLinearMap.adjoint (transferOp (interiorMeasure
          (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
            (twoClassOfs 1 (twoClass (Fin.castSucc 0)))
            (chainHeight (h := planeHeight hS) s 0 + twoClassOfs 1 (twoClass (Fin.succ 0))))
          (Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (twoClassOfs 1)))
          (sigmaKernel (Z := DualMirrorVar (planeCylinderHom S) hfin (twoClassOfs 1))
            (twoClass (Fin.castSucc 0)) (twoClass (finRotate (0 + 2) 0).castSucc)
            (dualKernel (planeHeight hS) axisNormal (planeCylinderHom S) π hfin r (twoClassOfs 1)
              frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M)
              (q := twoClass) rfl hgap (fun _ ↦ 1 / 4)
                (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) 0))) := by
  have hgap0 := lt_chainHeight_add_of_gap (twoClassOfs 1) hgap 0
  have hempty : collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 0 3 = ∅ :=
    Finset.eq_empty_of_forall_notMem fun c hc ↦ by
      have hc1 := mem_collarCells_one_of_zero hc
      rw [collarCells_three_eq_empty hS hfin] at hc1
      exact Finset.notMem_empty c hc1
  refine exists_transferOp_dualKernel_shear (planeCylinderHom S) π hfin r (twoClassOfs 1) hd
    frameGamma w ρ M τ (axisLinkRoot hS w ρ M) (axisLinkSign hS w ρ M) (axisSlabRefl hS t)
    (planeHeight_axisSlabRefl hS) hoH hHo rfl hgap hr hs2
    (fun n c hc ↦ cellMap_axisSlabRefl_of_mem_collarCells hS hfin
      (mem_collarCells_one_of_zero hc))
    (fun n c hc ↦ by
      change c ∈ collarCells _ hfin 0 1 n at hc
      rw [collarCells_zero_one_eq_empty hS] at hc
      exact absurd hc (Finset.notMem_empty c))
    hempty (collarCells_zero_one_eq_empty hS 3)
    (fun c ↦ Equiv.finsetCongr (modeRelabel (chainModeTranslate (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) hd (twoClassOfs 1 c))))
    (fun x ↦ ((relabelSign ℂ (chainModeTranslate (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) hd
      (twoClassOfs 1 x.1)) x.2 : ℤ) : ℂ) *
        ∏ q ∈ x.2, -((G ((ofLex (ofLex q).1).1.1.1.1 + (s 2 - s 1)) : Circle) : ℂ))
    (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (fun D K K'' ↦ chainSymFock_algebraMap_apply_eq_mul_conj (hY D) ?_)
    (fun c D η ↦ upperGram_eq_lowerGram_axisLink hS hfin r hs1 hoH hHo c D η)
    (fun D K' η ↦ lowerGram_eq_upperGram_zero hS hfin r _ _ _ D _ η _) (fun x ↦ ?_)
    (fun l S ↦ ExteriorAlgebra.measurable_repr_algebraMap
      (Complex.measurable_ofReal.comp (hYm l)) S) hκ hCY
    (fun D S ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
      (slabWeight_nonneg (r := r) _ D) (hY0 D) S)
  · refine (Matrix.sigmaBlock_apply_mk (Φ := fun c : Fin 2 ↦ Finset (chainMode (planeHeight hS)
      axisNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)) (twoClass (Fin.castSucc 1))
        (twoClass (finRotate (0 + 2) 1).castSucc) _ K K'').trans ?_
    refine (symSlabFock_axisLink_shear_apply hS hfin r w ρ M hr.ne' ht hd hs1 hs2 rfl hgap0
      (chainHeight_add_eq (twoClassOfs 1) (q := twoClass) rfl 1)
      (lt_chainHeight_add_of_gap (twoClassOfs 1) hgap 1) hoH hHo τ' _ _ hτ' hu hG hlow hu' D K
        K'').trans ?_
    refine congrArg (fun z ↦ ((relabelSign ℂ (chainModeTranslate (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) hd 0) K'' : ℤ) : ℂ) * (∏ q ∈ K'', -((G ((ofLex (ofLex q).1).1.1.1.1 +
        (s 2 - s 1)) : Circle) : ℂ)) * conj z) ?_
    exact (congrFun (congrFun (Matrix.mul_one _) _) K).symm.trans
      (Matrix.sigmaBlock_apply_mk (Φ := fun c : Fin 2 ↦ Finset (chainMode (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) (twoClassOfs 1 c) ×ₗ Fin 2)) (twoClass (Fin.castSucc 0))
          (twoClass (finRotate (0 + 2) 0).castSucc) _ _ K).symm
  · rw [norm_mul, norm_prod]
    rcases Int.units_eq_one_or (relabelSign ℂ (chainModeTranslate (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) hd (twoClassOfs 1 x.1)) x.2) with h | h <;> simp [h]

end LinkShear

end AbelianGauge
