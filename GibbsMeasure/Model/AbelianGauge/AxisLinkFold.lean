/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisDualHolder
public import GibbsMeasure.Model.AbelianGauge.DualChainStep
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.BasisRepr

/-!
# The reflection of a slab between two link planes along `x₁`

On the cylinder `ℤ³ / S` of a cross-section along `e₁` the heights are even, so the odd levels
are link planes. The standard link slab runs from the link level `1` to the link level `2t + 1`
(step `t e₁`, the window of half-width `0`, cut cells at both levels). Its reflection in the upper
link plane, read from the base point of the slab above, is `x ↦ θ x + (t + 1) e₁`
(`axisSlabRefl (t + 1)`, `h (θ x) = 2 (t + 1) - h x`).

* **The fermion side** (`AffineSignedPerm.symSlabFock_reflectLinkField_link_link`): two slabs
  between link levels, reflected into one another, have adjoint symmetric slab Fock matrices
  `β 𝔑 α` with the weights `α = √|c|`, `β = -j_σ √|c|` of the trivial field at both levels
  ([LP1] `eq:slab-matrix-adjoint` across a link level, both levels link levels).
* **A gauge transformation of the background** (`dualSlabEntry_mul_gaugeLinkField`): a gauge
  `g = ±1` trivial at the lower crossing sites of a slab moves onto the weights of the crossing
  modes of its upper level.
* **The slab reflection rule** (`axisLinkSlabOp_axisLinkMirror`): `𝔖[Y ∘ Θ] = 𝔖[Y]⋆` for the
  standard link slab ([LP1] `eq:slab-operator-rules`).
* **The fold identity** (`integral_photonFermionWeight_axisLinkFold_eq`): on the straightened
  torus of period `a = 2 (k + 1) t` along `x₁`, with walls at the link planes, the partition
  function of the fold of `Y` is `Tr ((𝔖[Y]⋆ 𝔖[Y])^{k+1})` (the first line of [LP1]
  `prop:slab-fold-holder` in the case of link-plane walls and slabs of height `t > 1`; [LP1]
  allows every admissible `c ∈ ½|n|²ℤ`, `LPM1.tex:1531–1542`: site walls are
  `integral_photonFermionWeight_axisFold_eq`, slabs of height `≤ 1` are owed, Divergences
  LP1-SHEAR); the closing slab carries the seam gauge and the closing parity, which cancel
  (`axisLinkSlabOp_closing`); the fold identity is the link-plane instance of
  `integral_photonFermionWeight_slabFold_eq_tsum_inner` (the fold product
  `prod_ofFn_dualSlabOp_fold` of the generic dual slab operators).
* **The Grassmann fold identity** (`chamberFunctional_axisLinkFold_eq`): the same for a
  Grassmann insertion `G` of any parity, `Z_{𝕋⁰}[fold G] = Tr ((𝔖[G]⋆ 𝔖[G])^{k+1})`; the fold
  carries the seam gauge on the generators of the top site layer of its last slab, the sign
  `χ(g⁰) = -1` of the lifts of [LP1] outside the fundamental domain of the carrier's seam
  (the instance of `chamberFunctional_slabFold_eq_tsum_inner`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §2.3 (`eq:reg-crossing-modes`), §4.2 (`eq:slab-matrix-adjoint`,
  `eq:slab-operator-rules`), §4.3 (`prop:slab-fold-holder`, `thm:slab-chessboard`, the cells
  `eq:slab-cells` with half-integer offsets, `LPM1.tex:1899–1961`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra

namespace AffineSignedPerm

/-! ### The reflection of a slab between two link levels -/

section LinkLink

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X} (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
  {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) {c : ℤ} (hθh : ∀ x, h (θ.toFun x) = c - h x)
  [DecidableEq X] {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  {γ : Fin (n + 1) → Matrix Sp Sp ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {j : Sp → ℂ}
  (hJ : spinMatrix γ (unitNormal m) = diagonal j) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

include hm hh hθ hθh hγ hγγ hJ in
/-- **[LP1] `eq:slab-matrix-adjoint` across a link level, between two link levels, with the
symmetric weights**: for the slab from the link level `a` to the link level `a'` above
`b = h v + a'` and the slab from `a'` to `a` above `b' = h v' + a` (no photon site at the heights
`a`, `a'`), reflected into one another by `θ` (`h (θ x) = c - h x`, `a + b' = c = a' + b`), with
`θ (x + p m) = x + v` at the height `a' - 1` and `θ (x + p m) = x + v'` at the height `a - 1`,
the symmetric slab Fock matrices `β 𝔑 α` with `α = √|c|`, `β = -j_σ √|c|` at both levels (`c`
the crossing coefficients of the level in the trivial field) of the reflected link field and of
the link field, with an insertion `x` of the slab and its reflection `Θ x` (`slabReflectIns`), are
adjoint. -/
theorem symSlabFock_reflectLinkField_link_link (hj : ∀ σ, j σ = 1 ∨ j σ = -1) {v v' : X}
    {a a' b b' : ℤ} (hodd : ∀ x, h x ≠ a) (hodd' : ∀ x, h x ≠ a') (ha : a + b' = c)
    (hb : a' + b = c) (hθl : ∀ x, h x = a' - 1 → θ.toFun (x + p m) = x + v)
    (hθl' : ∀ x, h x = a - 1 → θ.toFun (x + p m) = x + v')
    (hH : b = h v + a') (hgap : a < b) (hH' : b' = h v' + a) (hgap' : a' < b')
    [Fintype (chainBlockSite h m Sp a b)] [Fintype (chainBlockSite h m Sp a' b')]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : ExteriorAlgebra ℂ (chainBlockSite h m Sp a b ×ₗ Fin 2 → ℂ))
    (x' : ExteriorAlgebra ℂ (chainBlockSite h m Sp a' b' ×ₗ Fin 2 → ℂ))
    (hx : x' = slabReflectIns hm hθ hθh Sp (diagonal j) ha hb x) :
    fockWeight (fun q : chainMode h m Sp a' ×ₗ Fin 2 ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M (reflectLinkField θ u) a' b') x' v' hH'
          hgap' *
        fockWeight (fun q : chainMode h m Sp a ×ₗ Fin 2 ↦
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) =
      (fockWeight (fun q : chainMode h m Sp a ×ₗ Fin 2 ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M u a b) x v hH hgap *
        fockWeight (fun q : chainMode h m Sp a' ×ₗ Fin 2 ↦
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  have hjj : ∀ σ, j σ * j σ = 1 := fun σ ↦ by rcases hj σ with h' | h' <;> rw [h'] <;> norm_num
  have hstar : ∀ σ, star (j σ) = j σ := fun σ ↦ by
    rcases hj σ with h' | h' <;> rw [h'] <;> simp
  have hroot : ∀ {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2),
      (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ) ≠ 0 →
        slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q ≠ 0 :=
    fun q hq hc ↦ hq (by rw [hc, norm_zero, Real.sqrt_zero, Complex.ofReal_zero])
  refine fockWeight_mul_slabFock_reflectLinkField_mul_fockWeight hm hθ hθh Sp hγ hγγ hJ w ρ M
    hjj ha hb hH hgap hH' hgap' u x x' hx
    ?_ ?_ ?_ ?_
  · intro q
    simp only [Complex.star_def, Complex.conj_ofReal]
    linear_combination (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ) * hjj _
  · intro q
    by_cases hc : slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q = 0
    · simp [hc]
    · have hq := chamberReflect_link_of_slabCross_ne_zero hm hh hodd hJ w ρ M hθ hθl' 0 hc
      have hs : (ofLex (ofLex q).1).2.1.2 = (ofLex (ofLex q).1).1.1.2 := by
        have h2 := congrArg Prod.snd hq
        exact h2
      simp only [star_mul', star_neg, hstar, Complex.star_def, Complex.conj_ofReal, hs]
      ring
  · intro q hq
    refine Subtype.ext ?_
    rw [chainBlockReflect_apply]
    exact chamberReflect_link_of_slabCross_ne_zero hm hh hodd' hJ w ρ M hθ hθl 0 (hroot q hq)
  · intro q hq
    have hq' := chamberReflect_link_of_slabCross_ne_zero hm hh hodd hJ w ρ M hθ hθl' 0
      (hroot q (by rintro h0; exact hq (by rw [h0, mul_zero])))
    refine Subtype.ext ?_
    rw [chainBlockReflect_apply]
    change (chamberReflect θ ((ofLex (ofLex q).1).1.1.1.1 + v',
      (ofLex (ofLex q).1).1.1.1.2), (ofLex (ofLex q).1).1.1.2) = (ofLex (ofLex q).1).2.1
    have h1 : ((ofLex (ofLex q).1).1.1.1.1 + v', (ofLex (ofLex q).1).1.1.1.2) =
        chamberReflect θ (ofLex (ofLex q).1).2.1.1 := by
      have e := congrArg Prod.fst hq'
      exact e.symm
    have h2 : (ofLex (ofLex q).1).1.1.2 = (ofLex (ofLex q).1).2.1.2 := by
      have e := congrArg Prod.snd hq'
      exact e.symm
    rw [h1, h2, chamberReflect_chamberReflect]

end LinkLink

end AffineSignedPerm

namespace AbelianGauge

/-! ### A gauge transformation of the background of a slab -/

section Gauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

/-- **A gauge transformation of the background of a slab moves onto the weights of its upper
crossing modes**: for a gauge `g = ±1` trivial at the lower crossing sites of the slab, the dual
slab entries in the background `u · dg` with the matrix `P` on the upper Fock states and the
insertion `G'` (`G` with every generator multiplied by `g` at its photon site) are those in the
background `u` with `diag(g) P` and the insertion `G`, `g` read at the site below the upper level
of each mode, translated by the step `v`
(`AffineSignedPerm.slabFock_mul_gaugeLinkField_eq_mul_fockWeight`). -/
theorem dualSlabEntry_mul_gaugeLinkField (hm : m ⬝ᵥ m ∣ 2) {o o' H : ℤ} (v : X)
    (hH : H = h v + o') (hgap : o < H) [Fintype (chainBlockSite h m Sp o H)]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {g : X → Circle}
    (hg : ∀ x, g x = 1 ∨ g x = -1) (hlow : ∀ z : keySite h m Sp (2 * o + 1), g z.1.1.1 = 1)
    (β : chainMode h m Sp o ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp o' ×ₗ Fin 2 → ℂ)
    (P : Matrix (Finset (chainMode h m Sp o' ×ₗ Fin 2)) (Finset (chainMode h m Sp o' ×ₗ Fin 2)) ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 o H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp o H ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp o H ↦ (g z.1.1.1 : ℂ))) (G D)) :
    dualSlabEntry h m p hfin r γ w ρ M v hH hgap (u * gaugeLinkField p g) β α P θ G' =
      dualSlabEntry h m p hfin r γ w ρ M v hH hgap u β α
        (fockWeight (fun q : chainMode h m Sp o' ×ₗ Fin 2 ↦
          (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ)) * P) θ G := by
  funext ξ y ξ' I I'
  simp only [dualSlabEntry]
  set D := slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v o o' H ξ.1 y ξ'.1
  rw [slabBlockMatrix_congr γ w ρ M hm
    (u := slabLinkField p hfin 0 r (u * gaugeLinkField p g) D)
    (u' := slabLinkField p hfin 0 r u D * gaugeLinkField p g) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf, Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabFock_mul_gaugeLinkField_eq_mul_fockWeight γ w ρ M v hH hgap _ hg hlow (G D) (G' D)
      (hG D)]
  have hc : fockWeight (fun q : chainMode h m Sp o' ×ₗ Fin 2 ↦
      (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ)) * fockWeight α =
      fockWeight α * fockWeight (fun q : chainMode h m Sp o' ×ₗ Fin 2 ↦
        (g ((ofLex (ofLex q).1).1.1.1.1 + v) : ℂ)) := by
    rw [fockWeight_mul, fockWeight_mul]
    congr 1
    exact mul_comm _ _
  rw [Matrix.mul_assoc (fockWeight β), Matrix.mul_assoc _ _ (fockWeight α), hc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ P]

/-- **The closing gauge and the closing parity of a slab are weights of its upper modes**, along
any normal `m` (`m ⬝ᵥ m ∣ 2`) and at any levels: for a gauge `g = ±1` trivial at the lower
crossing sites of the slab of step `v`, the dual slab kernel in the background `u · dg` with the
closing parity on the upper Fock states and the insertion `G'` (`G` with every generator multiplied
by `g` at its photon site) is that in `u` with `diag(-g)` on the upper Fock states and the
insertion `G`, `g` read at the upper crossing sites (`dualSlabEntry_mul_gaugeLinkField`,
`fockWeight_neg_one`). The link-plane closings along `x₁` are instances
(`dualSlabKernel_axisLink_closing`, `dualSlabKernel_axisLink_shear`). -/
theorem dualSlabKernel_mul_gaugeLinkField_fockParity {O : Type*} [DecidableEq O] (ofs : O → ℤ)
    (hm : m ⬝ᵥ m ∣ 2) (c c' : O) {H : ℤ} (v : X) (hH : H = h v + ofs c') (hgap : ofs c < H)
    [Fintype (chainBlockSite h m Sp (ofs c) H)] (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    {g : X → Circle} (hg : ∀ x, g x = 1 ∨ g x = -1)
    (hlow : ∀ z : keySite h m Sp (2 * ofs c + 1), g z.1.1.1 = 1)
    (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp (ofs c') ×ₗ Fin 2 → ℂ)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ)
    (G G' : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite h m Sp (ofs c) H ↦ (g z.1.1.1 : ℂ))) (G D)) :
    dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap (u * gaugeLinkField p g) β α
        fockParity θ G' =
      dualSlabKernel h m p hfin r γ w ρ M ofs c c' v hH hgap u β α
        (fockWeight fun q ↦ -((g ((ofLex (ofLex q).1).1.1.1.1 + v) : Circle) : ℂ)) θ G := by
  have hE := dualSlabEntry_mul_gaugeLinkField p hfin r γ w ρ M hm v hH hgap u hg hlow β α
    fockParity θ G G' hG
  have hP : fockWeight (fun q : chainMode h m Sp (ofs c') ×ₗ Fin 2 ↦
      ((g ((ofLex (ofLex q).1).1.1.1.1 + v) : Circle) : ℂ)) * fockParity = fockWeight fun q ↦
        -((g ((ofLex (ofLex q).1).1.1.1.1 + v) : Circle) : ℂ) := by
    rw [← fockWeight_neg_one, fockWeight_mul]
    congr 1
    funext q
    simp
  rw [hP] at hE
  unfold dualSlabKernel
  rw [hE]

end Gauge

/-! ### The standard link slab and its reflection -/

section LinkSlab

open scoped ComplexConjugate ENNReal

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ} (ht : 0 < t)

include ht in
theorem one_lt_axisLinkHeight : (1 : ℤ) < planeHeight hS (axisStep (S := S) t) + 1 := by
  rw [planeHeight_axisStep]
  omega

theorem axisLinkHeight_oH :
    (1 : ℤ) + (planeHeight hS (axisStep (S := S) t) + 1) = 2 * (t + 1) := by
  rw [planeHeight_axisStep]
  ring

theorem axisLinkHeight_Ho : planeHeight hS (axisStep (S := S) t) + 1 + 1 = 2 * (t + 1) := by
  rw [planeHeight_axisStep]
  ring

/-- **The reflected variables of the standard link slab**: the variables of the slab above its
upper link plane, reflected onto the slab by `x ↦ θ x + (t + 1) e₁`. -/
noncomputable abbrev axisLinkMirror
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1)) :
    SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) :=
  slabMirrorVar (axisSlabRefl hS (t + 1)) r (planeHeight_axisSlabRefl hS) (axisLinkHeight_oH hS)
    (axisLinkHeight_Ho hS) D

variable [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]

/-- **The reflection `Θ` of an insertion of the standard link slab** ([LP1] `Θ_{c'}` on the open
slab, `slabReflectIns`): the reflection `x ↦ θ x + (t + 1) e₁` on the generators, the conjugation
and the reversal, with the spin signs `-j` of `e₁` in the frame. -/
noncomputable abbrev axisLinkReflIns
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)) :
    ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ) :=
  slabReflectIns axisNormal_dvd_two (signedPerm_axisSlabRefl hS (t + 1))
    (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2) (diagonal (Sum.elim (fun i ↦ pauli 2 i i)
      fun i ↦ -pauli 2 i i)) (axisLinkHeight_oH hS) (axisLinkHeight_oH hS) x

omit [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
/-- **The reflection of a scalar insertion is its conjugate.** -/
theorem axisLinkReflIns_algebraMap (z : ℂ) :
    axisLinkReflIns hS (t := t) (algebraMap ℂ _ z) = algebraMap ℂ _ (conj z) :=
  slabReflectIns_algebraMap _ _ _ _ _ _ z

/-- **The slab operator of the standard link slab** on the dual mirror space of a link level,
`dualSlabOp` at the data of the slab from the link level `1` to the link level `2 t + 1`: the
background `τ'` on its window, the weights `-j √|c|` and `√|c|` of the crossing modes of its two
levels, the matrix `P` on the upper Fock states (`1`, or the closing parity), the split `θ = 1/4`
and the Grassmann insertion `G`. -/
noncomputable abbrev axisLinkSlabOp (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (P : Matrix (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ
      Fin 2)) (Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ
        Fin 2)) ℂ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)) :
    Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (unitOfs 1))).prod
      (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r (unitOfs 1))).prod
        (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))) :=
  dualSlabOp (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
    (unitOfs 1) () () (axisStep t) rfl (one_lt_axisLinkHeight hS ht) τ'
    (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) P (fun _ ↦ 1 / 4) G

omit [DecidableEq (PlaneCylinder S)]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
/-- The standard link slab and its return slab in the two-slab chain `0, t e₁, 2t e₁` are more
than `2` apart (`t > 1`), the gaps of `measurable_dualSlabKernel_apply_of_gap`. -/
theorem axisLinkHeight_gap (ht1 : 1 < t) :
    (1 : ℤ) + 2 < planeHeight hS (axisStep (S := S) t) + 1 := by
  rw [planeHeight_axisStep]
  omega

include ht in
/-- **The reflection rule of the standard link slab** (the case of [LP1] `eq:slab-operator-rules`,
`𝔖[Θ G] = 𝔖[G]⋆`, for the slab between the link levels `1` and `2t + 1`, `t > 1`): for a background
`τ'` invariant under the reflection `x ↦ θ x + (t + 1) e₁` and a Grassmann insertion `G` with
measurable coefficients dominated by the slab Gaussian, the slab operator of the reflected
insertion `Θ G` (`axisLinkReflIns` at the reflected variables) is the adjoint of the slab operator
of `G` (`dualSlabOp_reflect_of_gap`). The link levels hold no cell
(`collarCells_zero_one_eq_empty`), the symmetric slab transfer matrices are adjoint
(`AffineSignedPerm.symSlabFock_reflectLinkField_link_link`) and the cut cells of both levels are
fixed with orientation `-1` (`upperGram_eq_lowerGram_slabMirrorVar`). -/
theorem axisLinkSlabOp_axisLinkMirror (hr : 0 < r) (ht1 : 1 < t)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS (t + 1)) τ' = τ')
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D) :
    axisLinkSlabOp hS hfin r ht w ρ M τ' 1
        (fun D ↦ axisLinkReflIns hS (G (axisLinkMirror hS hfin r D))) =
      ContinuousLinearMap.adjoint (axisLinkSlabOp hS hfin r ht w ρ M τ' 1 G) := by
  have hS1 : ∀ x : PlaneCylinder S, planeHeight hS x ≠ 1 := fun x hx ↦ by
    obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS x
    omega
  have hθs := signedPerm_axisSlabRefl hS (t + 1)
  have hθh : ∀ x, planeHeight hS ((axisSlabRefl hS (t + 1)).toFun x) =
      2 * (t + 1) - planeHeight hS x := planeHeight_axisSlabRefl hS
  have hstep : axisStep (S := S) (t + 1 - 1) = axisStep t := by rw [add_sub_cancel_right]
  have hθl : ∀ x, planeHeight hS x = 1 - 1 →
      (axisSlabRefl hS (t + 1)).toFun (x + planeCylinderHom S axisNormal) = x + axisStep t :=
    fun x hx ↦ by
      rw [axisSlabRefl_add_single_zero hS (t + 1) x (by omega), hstep]
  have hcut : ∀ n, ∀ σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 n,
      (axisSlabRefl hS (t + 1)).cellMap (cellTranslate (axisStep t) σ) = σ ∧
        cellSign (axisSlabRefl hS (t + 1)) (cellTranslate (axisStep t) σ) = -1 :=
    fun _ σ hσ ↦ by
      rw [← hstep]
      exact cellMap_axisSlabRefl_of_mem_cutCells hS (t + 1) hσ
  have hface : ∀ σ ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 (1 + 1),
      coboundary (fun i ↦ planeCylinderHom S (Pi.single i 1)) 1
        (reversalIndicator hfin (axisSlabRefl hS (t + 1)) 0 1
          (planeHeight hS (axisStep (S := S) t) + 1) 1) (cellTranslate (axisStep t) σ) = 0 :=
    fun σ hσ ↦ coboundary_reversalIndicator_eq_zero (axisSlabRefl hS (t + 1)) fun j b hw ↦ by
      rw [← hstep] at hw ⊢
      exact cellSign_face_axisSlabRefl_of_mem_window hS (t + 1) hσ j b hw
  have hG₁ : ∀ (c : cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 → ℤ)
      (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
        (planeHeight hS (axisStep (S := S) t) + 1))
      (η : GramVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1),
      upperGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin r (axisStep t) 1 c
          (axisLinkMirror hS hfin r D) η :=
    upperGram_eq_lowerGram_slabMirrorVar (axisSlabRefl hS (t + 1)) r hθh
      (axisLinkHeight_oH hS) (axisLinkHeight_Ho hS) hcut hface
  have hempty : ∀ k, collarCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 1 k = ∅ :=
    collarCells_zero_one_eq_empty hS
  refine dualSlabOp_reflect_of_gap (planeCylinderHom S) hfin r frameGamma w ρ M (unitOfs 1)
    (fun _ ↦ axisLinkRoot hS w ρ M 1) (fun _ ↦ axisLinkSign hS w ρ M 1) axisNormal_dvd_two hr
    () () (axisSlabRefl hS (t + 1)) hθh rfl (one_lt_axisLinkHeight hS ht) rfl
    (one_lt_axisLinkHeight hS ht) (axisLinkHeight_oH hS) (axisLinkHeight_Ho hS)
    (axisLinkHeight_gap hS ht1) (axisLinkHeight_gap hS ht1)
    (fun k x hx ↦ by rw [hempty] at hx; simp at hx) (fun k x hx ↦ by rw [hempty] at hx; simp at hx)
    (hempty 3) (hempty 3) τ' τ' _ _ 1 hGm hκ hCG hG
    (fun D ↦ axisLinkReflIns hS (G (axisLinkMirror hS hfin r D))) (fun D ↦ ?_) hG₁
    (fun c D η ↦ ?_)
  · rw [Matrix.mul_one, Matrix.mul_one,
      slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
        (u := slabLinkField (planeCylinderHom S) hfin 0 r τ' D)
        (u' := reflectLinkField (axisSlabRefl hS (t + 1))
          (slabLinkField (planeCylinderHom S) hfin 0 r τ' (axisLinkMirror hS hfin r D)))
        fun b hb ↦ slabLinkField_slabMirrorVar hS hfin r hθh hr.ne' τ' hτ' (axisLinkHeight_oH hS)
          (axisLinkHeight_Ho hS) D (mem_slabWindowCells_of_mem_heightWindow le_rfl hb)]
    exact symSlabFock_reflectLinkField_link_link axisNormal_dvd_two
      (planeHeight_planeCylinderHom hS) hθs hθh isHermitian_frameGamma frameGamma_mul_add
      spinMatrix_pauliFrame_axisNormal w ρ M pauli_two_diag_eq_one_or (a := 1) (a' := 1)
      (b := planeHeight hS (axisStep (S := S) t) + 1)
      (b' := planeHeight hS (axisStep (S := S) t) + 1) hS1 hS1 (axisLinkHeight_oH hS)
      (axisLinkHeight_oH hS) hθl hθl rfl (one_lt_axisLinkHeight hS ht) rfl
      (one_lt_axisLinkHeight hS ht) _ _ _ rfl
  · have h := upperGram_eq_lowerGram_slabMirrorVar (axisSlabRefl hS (t + 1)) r hθh
      (axisLinkHeight_oH hS) (axisLinkHeight_Ho hS) hcut hface c (axisLinkMirror hS hfin r D) η
    rw [h, slabMirrorVar_slabMirrorVar]

end LinkSlab

/-! ### The slab Gaussian of the reflected variables -/

section MirrorGauss

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [Fintype ι] {h : X →+ ℤ} {e : ι → X}
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {k : ℕ}
  (θ : LatticeReflection e) (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

include hθ in
/-- **The slab Gaussian of the reflected variables** of a slab whose two levels hold no
`(k + 1)`-cell is the slab Gaussian of the variables of the mirror slab: the interior cells are
reflected onto one another, the field strength changing at most its sign. -/
theorem slabGauss_slabMirrorVar (hδ0 : 0 ≤ δ) (κ : ℝ) {v v' : X} {o o' H H' : ℤ}
    (hoH : o + H' = 2 * a) (hHo : H + o' = 2 * a)
    (hc : collarCells e hfin δ o (k + 1) = ∅) (hc' : collarCells e hfin δ o' (k + 1) = ∅)
    (D : SlabCellVar e hfin δ ℝ ℤ k o' H') :
    slabGauss e hfin δ r κ v o' (slabMirrorVar θ r hθ hoH hHo D) =
      slabGauss e hfin δ r κ v' o D := by
  simp only [slabGauss, hc, hc', Finset.prod_empty, mul_one]
  rw [← prod_interiorCells_cellMap θ hθ hoH hHo
    (fun σ ↦ Real.exp (-(κ * slabField e hfin δ r D σ ^ 2)))]
  refine Finset.prod_congr rfl fun σ hσ ↦ ?_
  have hs : ((cellSign θ σ : ℤ) : ℝ) ^ 2 = 1 := by
    rw [sq]
    exact_mod_cast cellSign_mul_self θ σ
  rw [slabField_slabMirrorVar θ r hθ hoH hHo D (mem_slabWindowCells_of_mem_interiorCells hδ0 hσ),
    mul_pow, hs, one_mul]

end MirrorGauss

/-! ### The fold of the standard link slab -/

section FoldIns

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ}

/-- **The insertions of the fold of `G`** along the chain of link planes (`slabFoldIns` with the
mirror `axisLinkMirror`): `G` on the even slabs and its reflection `Θ (G ∘ mirror)` on the odd
ones, `Θ` the reflection of the values (`axisLinkReflIns` on Grassmann insertions, the identity on
real photon insertions). -/
noncomputable abbrev axisLinkFoldIns {E : Type*} (Θ : E → E)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → E) (l : ℕ) :
    SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → E :=
  slabFoldIns (axisLinkMirror hS hfin r) Θ G l

/-- **The fold insertions are measurable** for a measurable `G` and a measurable reflection. -/
theorem measurable_axisLinkFoldIns {E : Type*} [MeasurableSpace E] {Θ : E → E}
    (hΘ : Measurable Θ)
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → E} (hGm : Measurable G) (l : ℕ) :
    Measurable (axisLinkFoldIns hS hfin r Θ G l) :=
  measurable_slabFoldIns (measurable_slabMirrorVar _ r _ _ _) hΘ hGm l

/-- The fold insertion of an even slab is `G`. -/
theorem axisLinkFoldIns_of_even {E : Type*} (Θ : E → E) {l : ℕ} (hl : Even l)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → E) :
    axisLinkFoldIns hS hfin r Θ G l = G :=
  slabFoldIns_of_even _ Θ G hl

/-- The fold insertion of an odd slab is `Θ (G ∘ mirror)`. -/
theorem axisLinkFoldIns_of_not_even {E : Type*} (Θ : E → E) {l : ℕ} (hl : ¬Even l)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → E) :
    axisLinkFoldIns hS hfin r Θ G l = fun D ↦ Θ (G (axisLinkMirror hS hfin r D)) :=
  slabFoldIns_of_not_even _ Θ G hl

/-- **The fold insertions are dominated by the slab Gaussian** if `Y` is: the slab weight and the
slab Gaussian of the standard link slab are invariant under the reflection (no cell lies in a link
level). -/
theorem axisLinkFoldIns_le (ht : 0 < t)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} {κ CY : ℝ}
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    (l : ℕ) (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1)) :
    |axisLinkFoldIns hS hfin r id Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1))
      hfin 0 r (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1
          D := by
  unfold axisLinkFoldIns slabFoldIns
  split_ifs
  · exact hY D
  · have hempty := collarCells_zero_one_eq_empty (hfin := hfin) hS
    have hW := slabWeight_slabMirrorVar (axisSlabRefl hS (t + 1)) r (planeHeight_axisSlabRefl hS)
      le_rfl (v := axisStep t) (v' := axisStep t) rfl rfl (axisLinkHeight_oH hS)
      (axisLinkHeight_Ho hS) (by rw [planeHeight_axisStep]; omega)
      (fun c hc ↦ by rw [hempty] at hc; simp at hc) (fun c hc ↦ by rw [hempty] at hc; simp at hc)
      (hempty 3) (hempty 3) D
    have hG := slabGauss_slabMirrorVar (axisSlabRefl hS (t + 1)) r (planeHeight_axisSlabRefl hS)
      le_rfl κ (v := axisStep t) (v' := axisStep t) (axisLinkHeight_oH hS) (axisLinkHeight_Ho hS)
      (hempty 2) (hempty 2) D
    have := hY (axisLinkMirror hS hfin r D)
    rw [hW, hG] at this
    exact this

end FoldIns

/-! ### The crossings and the seam at the link levels of the chain -/

section LinkLevels

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)

include hS in
/-- **The seam of `x₁ mod a` is trivial on the links cut by a link level at `B e₁`**, `a ∤ B + 1`:
they run from `x₁ = B` to `B + 1`, and the seam sits on the link from `a - 1` to `a`. -/
theorem readLinkField_axisCoordSeam_of_mem_cutCells {a : ℕ} (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    {B : ℤ} (hB : ¬(a : ℤ) ∣ B + 1) {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1) :
    readLinkField (planeProj hSΓ) (axisStep B) (axisCoordSeam 0 hΓa) b = 1 := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  have h0 := (site_of_mem_cutCells_one hS hb).1
  change planeHeight hS x = 0 at h0
  rw [readLinkField_axisCoordSeam_linkEquiv hS hSΓ, ite_eq_right_iff]
  rintro ⟨-, hdvd⟩
  rw [map_add, h0, planeHeight_axisStep hS, zero_add, Int.mul_ediv_cancel_left _ two_ne_zero]
    at hdvd
  exact absurd hdvd hB

variable [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)

omit hSΓ in
/-- **The crossing coefficients of a link level split as `√|c| (-j_σ √|c|)`** (the hypothesis
`hαβ` of the trace formula, `wᵢ ≥ 0`, `|ρ| ≤ 1`) when the link field is trivial on the links cut
by the level (`slabCross_congr_cut`, `slabCross_link_eq_mul_norm`). -/
theorem slabCross_axisLink_eq_mul (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    {u : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle} (v : PlaneCylinder S)
    (hcut : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      u (cellTranslate v b) = 1) :
    slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M u v (o' := 1) =
      axisLinkRoot hS w ρ M 1 * axisLinkSign hS w ρ M 1 := by
  have hodd : ∀ x, planeHeight hS x ≠ 1 := fun x hx ↦ by
    obtain ⟨y, hy⟩ := exists_planeHeight_eq_two_mul hS x
    omega
  rw [slabCross_congr_cut (planeCylinderHom S) frameGamma w ρ M axisNormal_dvd_two
    (planeHeight_planeCylinderHom hS) hfin (u' := fun _ ↦ 1) v hcut,
    slabCross_link_eq axisNormal_dvd_two (planeHeight_planeCylinderHom hS) hodd
      spinMatrix_pauliFrame_axisNormal w ρ M v 0]
  funext q
  have key := slabCross_link_eq_mul_norm axisNormal_dvd_two (planeHeight_planeCylinderHom hS)
    hodd spinMatrix_pauliFrame_axisNormal w ρ M (hw _) hρ pauli_two_diag_eq_one_or
    (0 : PlaneCylinder S) q
  have hs := Real.mul_self_sqrt (norm_nonneg (slabCross (planeHeight hS) axisNormal
    (planeCylinderHom S) frameGamma w ρ M (fun _ ↦ 1) 0 q))
  change _ = (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
      (fun _ ↦ 1) 0 q‖ : ℂ) * (-frameSign (ofLex (ofLex q).1).2.1.2 *
      (√‖slabCross (planeHeight hS) axisNormal (planeCylinderHom S) frameGamma w ρ M
        (fun _ ↦ 1) 0 q‖ : ℂ))
  refine key.trans ?_
  conv_lhs => rw [← hs]
  push_cast
  ring

end LinkLevels

/-! ### The closing slab of the straight chain of link planes -/

section Closing

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ} (ht : 0 < t)
  [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]

/-- **The closing slab of a chain of link planes is the standard link slab**: in the background
`τ' · dg`, `g = -1` from the height `2 t` on (the seam of the closing), with the closing parity,
the dual slab kernel with the insertion `G'` (`G` with every generator multiplied by `g` at its
photon site) is that of `τ'` without parity with the insertion `G`. The gauge `g` is trivial at the
lower crossing sites (height `2`) and `-1` at the upper ones (height `2 t`); it moves onto the
upper crossing modes as `diag(-1) = U_f`, which cancels the closing parity (the instance of
`dualSlabKernel_mul_gaugeLinkField_fockParity`). -/
theorem dualSlabKernel_axisLink_closing (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G G' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
      (G D)) :
    dualSlabKernel (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () (axisStep t) rfl (one_lt_axisLinkHeight hS ht)
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t)))
        (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) fockParity (fun _ ↦ 1 / 4) G' =
      dualSlabKernel (planeHeight hS) axisNormal (planeCylinderHom S) hfin r frameGamma w ρ M
        (unitOfs 1) () () (axisStep t) rfl (one_lt_axisLinkHeight hS ht) τ'
        (axisLinkSign hS w ρ M 1) (axisLinkRoot hS w ρ M 1) 1 (fun _ ↦ 1 / 4) G := by
  have hlow : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * unitOfs 1 () + 1),
      planeSeamGauge hS (2 * t) z.1.1.1 = 1 := fun z ↦ by
    have h2 := planeHeight_eq_two_of_chamberKey hS (z := z.1.1) (by rw [z.2]; rfl)
    rw [planeSeamGauge, h2]
    simp only [show ¬2 * t ≤ 2 by omega, ↓reduceIte]
  have hhigh (q : chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ
      Fin 2) :
      -((planeSeamGauge hS (2 * t) ((ofLex (ofLex q).1).1.1.1.1 + axisStep t) : Circle) : ℂ) =
        1 := by
    have h0 := planeHeight_eq_zero_of_chamberKey hS (z := (ofLex (ofLex q).1).1.1.1)
      (Or.inl (by rw [(ofLex (ofLex q).1).1.2]; rfl))
    rw [planeSeamGauge, map_add, h0, planeHeight_axisStep hS]
    simp only [show 2 * t ≤ 0 + 2 * t by omega, ↓reduceIte, Circle.coe_neg, Circle.coe_one,
      neg_neg]
  rw [dualSlabKernel_mul_gaugeLinkField_fockParity (planeCylinderHom S) hfin r frameGamma w ρ M
    (unitOfs 1) axisNormal_dvd_two () () (axisStep t) rfl (one_lt_axisLinkHeight hS ht) τ'
    (planeSeamGauge_eq_one_or hS (2 * t)) hlow (axisLinkSign hS w ρ M 1)
    (axisLinkRoot hS w ρ M 1) (fun _ ↦ 1 / 4) G G' hG]
  simp only [hhigh, fockWeight_one]

end Closing

/-! ### The fold product of the standard link slab operators -/

section FoldProduct

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) {t : ℤ}
variable (ht : 0 < t) [DecidableEq (PlaneCylinder S)] (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]

/-- **The closing slab operator is the standard link slab operator**, the seam gauge acting on the
generators of the insertion (`dualSlabKernel_axisLink_closing`). -/
theorem axisLinkSlabOp_closing (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G G' : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ))
    (hG : ∀ D, G' D = ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
      (G D)) :
    axisLinkSlabOp hS hfin r ht w ρ M
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) fockParity G' =
      axisLinkSlabOp hS hfin r ht w ρ M τ' 1 G := by
  unfold axisLinkSlabOp dualSlabOp
  rw [dualSlabKernel_axisLink_closing hS hfin r ht w ρ M ht1 τ' G G' hG]

/-- **The closing slab operator of a scalar insertion is the standard link slab operator** (the
scalar instance of `axisLinkSlabOp_closing`). -/
theorem axisLinkSlabOp_closing_algebraMap (ht1 : 1 < t)
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ) :
    axisLinkSlabOp hS hfin r ht w ρ M
        (τ' * gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) fockParity
        (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) =
      axisLinkSlabOp hS hfin r ht w ρ M τ' 1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) :=
  axisLinkSlabOp_closing hS hfin r ht w ρ M ht1 τ' (fun D ↦ algebraMap ℂ _ (Y D : ℂ))
    (fun D ↦ algebraMap ℂ _ (Y D : ℂ)) fun D ↦ by simp only [AlgHom.commutes]

/-- **The reflection rule of the standard link slab for a scalar insertion**: `𝔖[Y ∘ Θ] = 𝔖[Y]⋆`
(the scalar instance of `axisLinkSlabOp_axisLinkMirror`, `Θ (Y) = Ȳ = Y` for a real `Y`). -/
theorem axisLinkSlabOp_axisLinkMirror_algebraMap (hr : 0 < r) (ht1 : 1 < t)
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (hτ' : reflectLinkField (axisSlabRefl hS (t + 1)) τ' = τ')
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {κ CY : ℝ}
    (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1
          D) :
    axisLinkSlabOp hS hfin r ht w ρ M τ' 1
        (fun D ↦ algebraMap ℂ _ (Y (axisLinkMirror hS hfin r D) : ℂ)) =
      ContinuousLinearMap.adjoint
        (axisLinkSlabOp hS hfin r ht w ρ M τ' 1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) := by
  have h : axisLinkSlabOp hS hfin r ht w ρ M τ' 1 (fun D ↦ axisLinkReflIns hS (t := t)
      (algebraMap ℂ _ (Y (axisLinkMirror hS hfin r D) : ℂ))) =
      ContinuousLinearMap.adjoint
        (axisLinkSlabOp hS hfin r ht w ρ M τ' 1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) :=
    axisLinkSlabOp_axisLinkMirror hS hfin r ht w ρ M hr ht1 τ' hτ'
      (G := fun D ↦ algebraMap ℂ _ (Y D : ℂ))
      (fun K ↦ measurable_repr_algebraMap (Complex.measurable_ofReal.comp hYm) K) hκ hCY
      (fun D K ↦ norm_repr_algebraMap_ofReal_mul_le (slabWeight_nonneg (r := r) _ D) (hY D) K)
  have hc : ∀ D, axisLinkReflIns hS (t := t)
      (algebraMap ℂ _ (Y (axisLinkMirror hS hfin r D) : ℂ)) =
        algebraMap ℂ _ (Y (axisLinkMirror hS hfin r D) : ℂ) := fun D ↦ by
    rw [axisLinkReflIns_algebraMap, Complex.conj_ofReal]
  exact (congrArg (axisLinkSlabOp hS hfin r ht w ρ M τ' 1) (funext hc)).symm.trans h

omit [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
/-- **The coefficients of the Grassmann fold insertions are measurable** if those of `G` are. -/
theorem measurable_repr_axisLinkFoldIns
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K) (l : ℕ)
    (K : Finset (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)) :
    Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D) K := by
  unfold axisLinkFoldIns slabFoldIns
  split_ifs
  · exact hGm K
  · obtain ⟨f, hf⟩ := exists_semilinearMap_eq_slabReflectIns axisNormal_dvd_two
      (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
      (diagonal (Sum.elim (fun i ↦ pauli 2 i i) fun i ↦ -pauli 2 i i)) (axisLinkHeight_oH hS)
      (axisLinkHeight_oH hS)
    have h := ExteriorAlgebra.measurable_repr_semilinearMap Complex.continuous_conj.measurable f
      (x := fun D ↦ G (axisLinkMirror hS hfin r D))
      (fun S ↦ (hGm S).comp (measurable_slabMirrorVar _ r _ _ _)) K
    rw [hf] at h
    exact h

omit [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
/-- **The Grassmann fold insertions of an even insertion are even.** -/
theorem axisLinkFoldIns_mem_even
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGe : ∀ D, G D ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (chainBlockSite (planeHeight hS)
      axisNormal (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)))
    (l : ℕ) (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1)) :
    axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D ∈
      CliffordAlgebra.even (0 : QuadraticForm ℂ (chainBlockSite (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)) := by
  unfold axisLinkFoldIns slabFoldIns
  split_ifs
  · exact hGe D
  · have h := mapSemilinear_mem_even pairConj (hGe (axisLinkMirror hS hfin r D))
    rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h
    exact map_mem_even _ (map_mem_even _ (by
      rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule]
      exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h))

omit [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
include ht in
/-- **The Grassmann fold insertions are dominated by the slab Gaussian** if `G` is, with one
constant for all slabs: the reflection is conjugate-linear
(`ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le`) and the slab weight and the slab
Gaussian of the standard link slab are invariant under the reflection (as `axisLinkFoldIns_le`). -/
theorem exists_norm_repr_axisLinkFoldIns_mul_le
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)} {κ CG : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D) :
    ∃ C, 0 ≤ C ∧ ∀ (l : ℕ) D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D := by
  obtain ⟨f, hf⟩ := exists_semilinearMap_eq_slabReflectIns axisNormal_dvd_two
      (signedPerm_axisSlabRefl hS (t + 1)) (planeHeight_axisSlabRefl hS) (Fin 2 ⊕ Fin 2)
      (diagonal (Sum.elim (fun i ↦ pauli 2 i i) fun i ↦ -pauli 2 i i)) (axisLinkHeight_oH hS)
      (axisLinkHeight_oH hS)
  obtain ⟨Cf, hCf0, hCf⟩ := ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le f
  refine ⟨CG + Cf * CG, add_nonneg hCG (mul_nonneg hCf0 hCG), fun l D K ↦ ?_⟩
  have hg := slabGauss_nonneg (r := r) κ (v := axisStep t) (o' := 1) D
  unfold axisLinkFoldIns slabFoldIns
  split_ifs
  · exact (hG D K).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hCf0 hCG)) hg)
  · have hempty := collarCells_zero_one_eq_empty (hfin := hfin) hS
    have hW := slabWeight_slabMirrorVar (axisSlabRefl hS (t + 1)) r (planeHeight_axisSlabRefl hS)
      le_rfl (v := axisStep t) (v' := axisStep t) rfl rfl (axisLinkHeight_oH hS)
      (axisLinkHeight_Ho hS) (by rw [planeHeight_axisStep]; omega)
      (fun c hc ↦ by rw [hempty] at hc; simp at hc) (fun c hc ↦ by rw [hempty] at hc; simp at hc)
      (hempty 3) (hempty 3) D
    have hGa := slabGauss_slabMirrorVar (axisSlabRefl hS (t + 1)) r (planeHeight_axisSlabRefl hS)
      le_rfl κ (v := axisStep t) (v' := axisStep t) (axisLinkHeight_oH hS) (axisLinkHeight_Ho hS)
      (hempty 2) (hempty 2) D
    have h := hCf (G (axisLinkMirror hS hfin r D))
      (slabWeight_nonneg (r := r) _ (axisLinkMirror hS hfin r D))
      (fun S ↦ hG (axisLinkMirror hS hfin r D) S) K
    rw [hW, hGa, hf] at h
    refine h.trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCG) hg

omit [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
/-- **The coefficients of the seam-gauged fold insertions are measurable** if those of `G` are
(the seam gauge `g = planeSeamGauge (2 t)` on the generators is linear). -/
theorem measurable_repr_map_axisLinkFoldIns
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K) (l : ℕ)
    (K : Finset (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)) :
    Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ↦
            (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
      (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D)) K :=
  ExteriorAlgebra.measurable_repr_semilinearMap measurable_id
    (ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))).toLinearMap
    (measurable_repr_axisLinkFoldIns hS hfin r hGm l) K

omit [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))] in
include ht in
/-- **The Grassmann fold insertions and their seam-gauged forms are dominated by the slab
Gaussian** if `G` is, with one constant (`exists_norm_repr_axisLinkFoldIns_mul_le`, the seam gauge
on the generators being linear). -/
theorem exists_norm_repr_axisLinkFoldIns_seam_mul_le
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)} {κ CG : ℝ} (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D) :
    ∃ C, 0 ≤ C ∧ ∀ (l : ℕ) D K,
      ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
          Fin 2)).ExteriorAlgebra.repr (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D ∧
      ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
        (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
          Fin 2)).ExteriorAlgebra.repr (ExteriorAlgebra.map (pairMap
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦
              (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
          (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D)) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_repr_axisLinkFoldIns_mul_le hS hfin r ht hCG hG
  obtain ⟨Cg, hCg0, hCg⟩ := ExteriorAlgebra.exists_norm_repr_semilinearMap_mul_le
    (ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦
          (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))).toLinearMap
  refine ⟨C + Cg * C, add_nonneg hC0 (mul_nonneg hCg0 hC0), fun l D K ↦ ⟨?_, ?_⟩⟩
  · exact (hC l D K).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (mul_nonneg hCg0 hC0))
      (slabGauss_nonneg (r := r) κ (v := axisStep t) (o' := 1) D))
  · refine (hCg _ (slabWeight_nonneg (r := r) _ D) (fun S ↦ hC l D S) K).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC0)
      (slabGauss_nonneg (r := r) κ (v := axisStep t) (o' := 1) D)

end FoldProduct

/-! ### The fold identity at link planes -/

section Fold

open scoped InnerProductSpace

variable {Γ S : AddSubgroup (Fin 3 → ℤ)} [Fintype ((Fin 3 → ℤ) ⧸ Γ)]
  [DecidableEq ((Fin 3 → ℤ) ⧸ Γ)] [DecidableEq (PlaneCylinder S)]
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ Γ)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht1 : 1 < t) (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
  (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0) (τS : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  (hτt : ∀ (n : ℤ) b, readLinkField (planeProj hSΓ) 0 τS (cellTranslate (axisStep n) b) =
    readLinkField (planeProj hSΓ) 0 τS b)

include hτt ha in
/-- **The folded partition function of the straightened torus between link planes is the Schatten
norm of the slab operator** (the first line of [LP1] `prop:slab-fold-holder` in the case of walls
along `x₁` at the link planes `x₁ = j t + 1/2`, the half-integer offsets of `eq:slab-cells`, and
slabs of height `t > 1`; [LP1] allows every admissible `c ∈ ½|n|²ℤ`, `LPM1.tex:1531–1542`, site
walls being `integral_photonFermionWeight_axisFold_eq` and slabs of height `≤ 1` owed, Divergences
LP1-SHEAR):
`Z_{𝕋⁰}[fold Y] = ‖𝔖[Y]‖_{2(k+1)}^{2(k+1)}`. Let `𝕋⁰ = ℤ³ / Γ` have the cross-section
`S = Γ ∩ {x₁ = 0}` and the straight closing vector `a e₁`, `a = 2 (k + 1) t`, `t > 1`, and carry
the background `τ_S · σ₁`, `σ₁` the seam of `x₁ mod a`, the pullback `τ'` of `τ_S` invariant under
the translations along `e₁` and the reflection `x₁ ↦ -x₁` and trivial on the links along `e₁`
cut by the link plane `x₁ = 1/2`. For `w ≥ 0`, `|ρ| ≤ 1`, a measurable insertion `Y` of the
standard link slab dominated by a slab Gaussian, and an observable `G` reading the fold of `Y`
(`Y` on the slabs `j t + 1/2 ≤ x₁ ≤ (j + 1) t + 1/2` of even `j`, `Y ∘ Θ` on the odd ones), in every
countable Hilbert basis of the dual mirror space, `Z_{𝕋⁰}[G] = Tr ((𝔖[Y]⋆ 𝔖[Y])^{k+1})`. -/
theorem integral_photonFermionWeight_axisLinkFold_eq (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : ![(a : ℤ), 0, 0] ∈ Γ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΓ) 0 τS) = readLinkField (planeProj hSΓ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΓ) 0 τS b = 1)
    {Y : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) → ℝ} (hYm : Measurable Y) {κ CY : ℝ}
    (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ D, |Y D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r
      (fun _ ↦ 1 / 4) (axisStep t) 1 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
    {G : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ}
    (hYG : ∀ x, G (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), axisLinkFoldIns hS hfin r id Y l
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
          ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) x))
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M (τS * axisCoordSeam 0 hΓa) c *
        G (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (axisLinkSlabOp hS hfin r
          (zero_lt_one.trans ht1) w ρ M (readLinkField (planeProj hSΓ) 0 τS) 1
            (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) *
        axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M
          (readLinkField (planeProj hSΓ) 0 τS) 1 (fun D ↦ algebraMap ℂ _ (Y D : ℂ))) ^ (k + 1))
        (b i)⟫_ℂ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hτ' := reflectLinkField_axisSlabRefl_of_translate hτt hτθ (t + 1)
  have hlast : axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0 = planeCylinderHom S ![(a : ℤ), 0, 0] := by
    rw [axisStepChain_last_sub, ha]
    push_cast
    rfl
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ ![(a : ℤ), 0, 0] ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct]
    simpa using hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisStepChain (S := S) t (2 * k + 2)
      (Fin.last (2 * k + 2)) - axisStepChain t (2 * k + 2) 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hgap : ∀ j : Fin (2 * k + 2), planeHeight hS (axisStepChain (S := S) t (2 * k + 2)
      j.castSucc) + unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.castSucc) + 2 <
      planeHeight hS (axisStepChain t (2 * k + 2) j.succ) +
        unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.succ) := fun j ↦ by
    have := planeHeight_axisStepChain_gap hS ht1 j
    simp only at this ⊢
    omega
  -- the step and the base of the slab `l`
  have hbase : ∀ l : Fin (2 * k + 2), axisStepChain (S := S) t (2 * k + 2) l.castSucc =
      axisStep (((l : ℕ) : ℤ) * t) := fun l ↦ nsmul_axisStep _ t
  have hnext : ∀ l : Fin (2 * k + 2), (axisStepChain (S := S) t (2 * k + 2) l.succ -
      axisStepChain t (2 * k + 2) l.castSucc) + axisStepChain t (2 * k + 2) l.castSucc =
      axisStep ((((l : ℕ) : ℤ) + 1) * t) := fun l ↦ by
    rw [sub_add_cancel, axisStepChain, nsmul_axisStep, Fin.val_succ]
    push_cast
    rfl
  -- the crossings of every level split symmetrically
  have hαβ : ∀ l : Fin (2 * k + 2), slabCross (planeHeight hS) axisNormal (planeCylinderHom S)
      (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
      (readLinkField (planeProj hSΓ) (axisStepChain t (2 * k + 2) l.castSucc)
        (τS * axisCoordSeam 0 hΓa))
      (axisStepChain t (2 * k + 2) l.succ - axisStepChain t (2 * k + 2) l.castSucc)
        (o' := unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc)) =
      (fun _ ↦ axisLinkRoot hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) *
        (fun _ ↦ axisLinkSign hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) := fun l ↦ by
    refine slabCross_axisLink_eq_mul hS hfin w ρ M hw hρ _ fun b hb ↦ ?_
    have hB : ¬(a : ℤ) ∣ (((l : ℕ) : ℤ) + 1) * t + 1 := fun hd ↦ by
      rw [ha] at hd
      have h1 : t ∣ 1 := (dvd_add_right (dvd_mul_left t _)).1 ((dvd_mul_left t _).trans hd)
      have := Int.eq_one_of_dvd_one ht0.le h1
      omega
    change readLinkField (planeProj hSΓ) _ τS (cellTranslate _ b) *
      readLinkField (planeProj hSΓ) _ (axisCoordSeam 0 hΓa) (cellTranslate _ b) = 1
    simp only [readLinkField, cellTranslate_cellTranslate]
    rw [hnext l]
    have e1 := readLinkField_nsmul_axisStep hSΓ τS hτt (v := axisStep ((((l : ℕ) : ℤ) + 1) * t))
      rfl b
    have e2 := readLinkField_axisCoordSeam_of_mem_cutCells hS hSΓ hfin hΓa hB hb
    simp only [readLinkField] at e1 e2
    rw [e1, e2, mul_one]
    exact hτc b hb
  -- the background on the windows of the slabs
  have hu : ∀ l : Fin (2 * k + 2), ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 0 (unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) l.castSucc))
      ((fun _ ↦ planeHeight hS (axisStep (S := S) t) + 1) l) 1,
      readLinkField (planeProj hSΓ) (axisStepChain t (2 * k + 2) l.castSucc)
        (τS * axisCoordSeam 0 hΓa) b =
      (fun l : Fin (2 * k + 2) ↦ if l = Fin.last (2 * k + 1) then
        readLinkField (planeProj hSΓ) 0 τS *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))
        else readLinkField (planeProj hSΓ) 0 τS) l b := fun l b hb ↦ by
    have hl0 : (0 : ℤ) ≤ (l : ℕ) := by positivity
    by_cases hl : l = Fin.last (2 * k + 1)
    · simp only [hl, ↓reduceIte]
      refine readLinkField_axisFold_last hS hSΓ τS hτt hΓa (hbase _) ?_ ?_ ?_ (hl ▸ hb)
      · rw [Fin.val_last, ha]
        push_cast
        ring
      · dsimp only [unitOfs]
        have : (0 : ℤ) ≤ ((Fin.last (2 * k + 1) : ℕ) : ℤ) * t := by positivity
        omega
      · dsimp only
        rw [planeHeight_axisStep]
        omega
    · simp only [hl, ↓reduceIte]
      have hlt : ((l : ℕ) : ℤ) + 1 ≤ 2 * k + 1 := by
        have := Fin.val_lt_last hl
        omega
      have hlt0 : (0 : ℤ) ≤ ((l : ℕ) : ℤ) * t := by positivity
      refine readLinkField_axisFold_of_lt hS hSΓ τS hτt hΓa (hbase l)
        (by dsimp only [unitOfs]; omega) ?_ hb
      dsimp only
      rw [planeHeight_axisStep, ha]
      nlinarith
  have hYb := axisLinkFoldIns_le hS hfin r ht0 hY
  refine Eq.trans ?_ (integral_photonFermionWeight_slabFold_eq_tsum_inner (planeCylinderHom S)
    (planeProj hSΓ) hfin r (unitOfs 1) pauliFrame w ρ M (τS * axisCoordSeam 0 hΓa)
    (k := k) (s := axisStepChain t (2 * k + 2))
    (fun _ ↦ axisLinkRoot hS w ρ M 1) (fun _ ↦ axisLinkSign hS w ρ M 1) hr axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ ()
    hgap hαβ isHermitian_pauliFrame (fun _ ↦ 1 / 4) (v := axisStep t)
    (H := planeHeight hS (axisStep (S := S) t) + 1) (axisStepChain_succ_sub t) rfl
    (one_lt_axisLinkHeight hS ht0) (readLinkField (planeProj hSΓ) 0 τS)
    (readLinkField (planeProj hSΓ) 0 τS *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) hu
    (axisLinkMirror hS hfin r) Y
    (axisLinkSlabOp_axisLinkMirror_algebraMap hS hfin r ht0 w ρ M hr ht1 _ hτ' hYm hκ hCY hY)
    (axisLinkSlabOp_closing_algebraMap hS hfin r ht0 w ρ M ht1 _
      fun D ↦ Y (axisLinkMirror hS hfin r D))
    (fun l ↦ axisLinkFoldIns hS hfin r id Y l) (fun _ ↦ rfl)
    (fun l ↦ measurable_axisLinkFoldIns hS hfin r measurable_id hYm l) hκ hCY (fun l D ↦ hYb l D)
    hYG b)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
  exact congrArg (· * G (fieldStrength _ r 1 c))
    (photonFermionWeight_pauliFrame _ _ _ _ _ c).symm

include hτt ha in
/-- **The folded partition function of a Grassmann insertion between link planes is the Schatten
norm of its slab operator** (the first line of [LP1] `prop:slab-fold-holder`, LPM1.tex:1856–1878,
for a Grassmann integrand `G` of any parity of the standard link slab, in the case of walls along
`x₁` at the link planes `x₁ = j t + 1/2` and slabs of height `t > 1`; site walls are
`chamberFunctional_axisFold_eq`, slabs of height `≤ 1` owed, Divergences LP1-SHEAR):
`Z_{𝕋⁰}[fold G] = ‖𝔖[G]‖_{2(k+1)}^{2(k+1)}`, in every countable Hilbert basis of the dual mirror
space. The torus is that of `integral_photonFermionWeight_axisLinkFold_eq` (the photon case),
the spin frame that of `e₁` (`pauliFrame`). The observable `Φ` places on the slab `j` the fold
insertion of `G` (`G` on the even slabs, `Θ G ∘ mirror`, `axisLinkReflIns`, on the odd ones) and,
on the last slab, multiplies its generators by the seam gauge `g = planeSeamGauge (2 t)`, which is
`-1` exactly on its top site layer `x₁ = a`. This is the source's `fold G`: the source's generators
are those of the lifts in the period `1 ≤ x₁ ≤ a` of the fold, `ψ(x + g⁰) = χ(g⁰) ψ(x)`
(LPM1.tex:599–606, the fold on `[a, a + p]`, LPM1.tex:1869–1871), while the carrier indexes the
torus sites in the fundamental domain `0 ≤ x₁ < a` of its seam `σ₁` (`axisCoordSeam`), so the lift
`x₁ = a` of a site carries `χ(g⁰) = -1`. -/
theorem chamberFunctional_axisLinkFold_eq (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S)
    (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : ![(a : ℤ), 0, 0] ∈ Γ)
    (hτθ : reflectLinkField (planeRefl axisNormal_dvd_two hS)
      (readLinkField (planeProj hSΓ) 0 τS) = readLinkField (planeProj hSΓ) 0 τS)
    (hτc : ∀ b ∈ cutCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1,
      readLinkField (planeProj hSΓ) 0 τS b = 1)
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
      (planeHeight hS (axisStep (S := S) t) + 1) →
        ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)}
    (hGm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (G D) K)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
      (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (G D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
          (axisStep t) 1 D ≤
        CG * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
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
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
                (planeHeight hS (axisStep (S := S) t) + 1) ↦
                  (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
              (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D)
            else axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0
              ((l : ℕ) • axisStep t) 1 (planeHeight hS (axisStep (S := S) t) + 1) (A, z)))).prod)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure (planeCylinderHom S) hfin r
      (unitOfs 1))).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (unitOfs 1 ()) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M (τS * axisCoordSeam 0 hΓa) r Φ =
      ∑' i, ⟪b i, ((ContinuousLinearMap.adjoint (axisLinkSlabOp hS hfin r
          (zero_lt_one.trans ht1) w ρ M (readLinkField (planeProj hSΓ) 0 τS) 1 G) *
        axisLinkSlabOp hS hfin r (zero_lt_one.trans ht1) w ρ M
          (readLinkField (planeProj hSΓ) 0 τS) 1 G) ^ (k + 1)) (b i)⟫_ℂ := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  have hSec : ∀ v, v ∈ S ↔ v ∈ Γ ∧ axisNormal ⬝ᵥ v = 0 := fun v ↦
    ⟨fun hv ↦ ⟨hSΓ hv, hS v hv⟩, fun hv ↦ hΓS v hv.1 (by
      rw [← axisNormal_dotProduct v]
      exact hv.2)⟩
  have hτ' := reflectLinkField_axisSlabRefl_of_translate hτt hτθ (t + 1)
  have hlast : axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0 = planeCylinderHom S ![(a : ℤ), 0, 0] := by
    rw [axisStepChain_last_sub, ha]
    push_cast
    rfl
  have hgΓ : ∀ γ ∈ Γ, axisNormal ⬝ᵥ ![(a : ℤ), 0, 0] ∣ axisNormal ⬝ᵥ γ := fun γ hγ ↦ by
    rw [axisNormal_dotProduct, axisNormal_dotProduct]
    simpa using hΓa γ hγ
  have hker : ∀ x, planeProj hSΓ x = 0 → ∃ n : ℤ, x = n • (axisStepChain (S := S) t (2 * k + 2)
      (Fin.last (2 * k + 2)) - axisStepChain t (2 * k + 2) 0) := fun x hx ↦ by
    obtain ⟨n, hn⟩ := exists_eq_zsmul_of_planeProj_eq_zero hSec hg hgΓ x hx
    exact ⟨n, by rw [hlast, hn]⟩
  have hπ : planeProj hSΓ (axisStepChain (S := S) t (2 * k + 2) (Fin.last (2 * k + 2)) -
      axisStepChain t (2 * k + 2) 0) = 0 := by
    rw [hlast]
    exact planeProj_planeCylinderHom_of_mem _ hg
  have hgap : ∀ j : Fin (2 * k + 2), planeHeight hS (axisStepChain (S := S) t (2 * k + 2)
      j.castSucc) + unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.castSucc) + 2 <
      planeHeight hS (axisStepChain t (2 * k + 2) j.succ) +
        unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) j.succ) := fun j ↦ by
    have := planeHeight_axisStepChain_gap hS ht1 j
    simp only at this ⊢
    omega
  -- the step and the base of the slab `l`
  have hbase : ∀ l : Fin (2 * k + 2), axisStepChain (S := S) t (2 * k + 2) l.castSucc =
      axisStep (((l : ℕ) : ℤ) * t) := fun l ↦ nsmul_axisStep _ t
  have hnext : ∀ l : Fin (2 * k + 2), (axisStepChain (S := S) t (2 * k + 2) l.succ -
      axisStepChain t (2 * k + 2) l.castSucc) + axisStepChain t (2 * k + 2) l.castSucc =
      axisStep ((((l : ℕ) : ℤ) + 1) * t) := fun l ↦ by
    rw [sub_add_cancel, axisStepChain, nsmul_axisStep, Fin.val_succ]
    push_cast
    rfl
  -- the crossings of every level split symmetrically
  have hαβ : ∀ l : Fin (2 * k + 2), slabCross (planeHeight hS) axisNormal (planeCylinderHom S)
      (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
      (readLinkField (planeProj hSΓ) (axisStepChain t (2 * k + 2) l.castSucc)
        (τS * axisCoordSeam 0 hΓa))
      (axisStepChain t (2 * k + 2) l.succ - axisStepChain t (2 * k + 2) l.castSucc)
        (o' := unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc)) =
      (fun _ ↦ axisLinkRoot hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) *
        (fun _ ↦ axisLinkSign hS w ρ M 1) ((fun _ : Fin (2 * k + 2 + 1) ↦ ())
          (finRotate (2 * k + 2) l).castSucc) := fun l ↦ by
    refine slabCross_axisLink_eq_mul hS hfin w ρ M hw hρ _ fun b hb ↦ ?_
    have hB : ¬(a : ℤ) ∣ (((l : ℕ) : ℤ) + 1) * t + 1 := fun hd ↦ by
      rw [ha] at hd
      have h1 : t ∣ 1 := (dvd_add_right (dvd_mul_left t _)).1 ((dvd_mul_left t _).trans hd)
      have := Int.eq_one_of_dvd_one ht0.le h1
      omega
    change readLinkField (planeProj hSΓ) _ τS (cellTranslate _ b) *
      readLinkField (planeProj hSΓ) _ (axisCoordSeam 0 hΓa) (cellTranslate _ b) = 1
    simp only [readLinkField, cellTranslate_cellTranslate]
    rw [hnext l]
    have e1 := readLinkField_nsmul_axisStep hSΓ τS hτt (v := axisStep ((((l : ℕ) : ℤ) + 1) * t))
      rfl b
    have e2 := readLinkField_axisCoordSeam_of_mem_cutCells hS hSΓ hfin hΓa hB hb
    simp only [readLinkField] at e1 e2
    rw [e1, e2, mul_one]
    exact hτc b hb
  -- the background on the windows of the slabs
  have hu : ∀ l : Fin (2 * k + 2), ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 0 (unitOfs 1 ((fun _ : Fin (2 * k + 2 + 1) ↦ ()) l.castSucc))
      ((fun _ ↦ planeHeight hS (axisStep (S := S) t) + 1) l) 1,
      readLinkField (planeProj hSΓ) (axisStepChain t (2 * k + 2) l.castSucc)
        (τS * axisCoordSeam 0 hΓa) b =
      (fun l : Fin (2 * k + 2) ↦ if l = Fin.last (2 * k + 1) then
        readLinkField (planeProj hSΓ) 0 τS *
          gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))
        else readLinkField (planeProj hSΓ) 0 τS) l b := fun l b hb ↦ by
    have hl0 : (0 : ℤ) ≤ (l : ℕ) := by positivity
    by_cases hl : l = Fin.last (2 * k + 1)
    · simp only [hl, ↓reduceIte]
      refine readLinkField_axisFold_last hS hSΓ τS hτt hΓa (hbase _) ?_ ?_ ?_ (hl ▸ hb)
      · rw [Fin.val_last, ha]
        push_cast
        ring
      · dsimp only [unitOfs]
        have : (0 : ℤ) ≤ ((Fin.last (2 * k + 1) : ℕ) : ℤ) * t := by positivity
        omega
      · dsimp only
        rw [planeHeight_axisStep]
        omega
    · simp only [hl, ↓reduceIte]
      have hlt : ((l : ℕ) : ℤ) + 1 ≤ 2 * k + 1 := by
        have := Fin.val_lt_last hl
        omega
      have hlt0 : (0 : ℤ) ≤ ((l : ℕ) : ℤ) * t := by positivity
      refine readLinkField_axisFold_of_lt hS hSΓ τS hτt hΓa (hbase l)
        (by dsimp only [unitOfs]; omega) ?_ hb
      dsimp only
      rw [planeHeight_axisStep, ha]
      nlinarith
  refine (exists_norm_repr_axisLinkFoldIns_seam_mul_le hS hfin r ht0 hCG hG).elim
    fun C hC ↦ ?_
  exact chamberFunctional_slabFold_eq_tsum_inner (planeCylinderHom S) (planeProj hSΓ) hfin r
    (unitOfs 1) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0 (-pauliFrame μ)) w ρ M
    (k := k) (s := axisStepChain t (2 * k + 2))
    (τS * axisCoordSeam 0 hΓa) (fun _ ↦ axisLinkRoot hS w ρ M 1)
    (fun _ ↦ axisLinkSign hS w ρ M 1) hr axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v)
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ ()
    hgap hαβ (fun _ ↦ 1 / 4) (v := axisStep t) (H := planeHeight hS (axisStep (S := S) t) + 1)
    (axisStepChain_succ_sub t) rfl (one_lt_axisLinkHeight hS ht0)
    (readLinkField (planeProj hSΓ) 0 τS)
    (readLinkField (planeProj hSΓ) 0 τS *
      gaugeLinkField (planeCylinderHom S) (planeSeamGauge hS (2 * t))) hu
    (axisLinkMirror hS hfin r) (axisLinkReflIns hS) (ExteriorAlgebra.map (pairMap
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
      (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
        (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))))
    G (axisLinkSlabOp_axisLinkMirror hS hfin r ht0 w ρ M hr ht1 _ hτ' hGm hκ hCG hG)
    (axisLinkSlabOp_closing hS hfin r ht0 w ρ M ht1 _
      (fun D ↦ axisLinkReflIns hS (G (axisLinkMirror hS hfin r D))) _ fun _ ↦ rfl)
    (fun l ↦ if l = Fin.last (2 * k + 1) then fun D ↦
        ExteriorAlgebra.map (pairMap
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ))
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
            (planeHeight hS (axisStep (S := S) t) + 1) ↦ (planeSeamGauge hS (2 * t) z.1.1.1 : ℂ)))
          (axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l D)
      else axisLinkFoldIns hS hfin r (axisLinkReflIns hS) G l)
    (fun _ ↦ rfl)
    (fun l K ↦ iteInduction (motive := fun
        (F : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
          (planeHeight hS (axisStep (S := S) t) + 1) →
            ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)) ↦
        Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 1 (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ
            Fin 2)).ExteriorAlgebra.repr (F D) K)
      (fun _ ↦ measurable_repr_map_axisLinkFoldIns hS hfin r hGm _ K)
      (fun _ ↦ measurable_repr_axisLinkFoldIns hS hfin r hGm _ K))
    hκ hC.1
    (fun l D K ↦ iteInduction (motive := fun
        (F : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1 1
          (planeHeight hS (axisStep (S := S) t) + 1) →
            ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
              (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2 → ℂ)) ↦
        ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 1
          (planeHeight hS (axisStep (S := S) t) + 1) ×ₗ Fin 2)).ExteriorAlgebra.repr (F D) K‖ *
          slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
            (axisStep t) 1 D ≤
          C * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 r κ (axisStep t) 1 D)
      (fun _ ↦ (hC.2 _ D K).2) (fun _ ↦ (hC.2 _ D K).1))
    hΦ b

end Fold

end AbelianGauge
