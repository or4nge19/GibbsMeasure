/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisShear
public import GibbsMeasure.Model.AbelianGauge.DiagTorusAxisGauge
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.Schatten.HilbertSchmidtFold

/-!
# The twisted chain along `x₁`

A torus `ℤ³ / Γ` with the cross-section `S = Γ ∩ {x₁ = 0}` and a closing vector
`a e₁ + d`, `d` of height `0` (for `D(a, 2a, c)`: `a e₋ = a e₁ - a e₂`), is cut along the twisted
chain `s_j = j t e₁` (`j ≤ 2k + 1`), `s_{2k+2} = a e₁ + d` (`axisTwistChain`, `a = (2k + 2) t`)
into `2k + 1` straight slabs of step `t e₁` and one sheared slab of step `t e₁ + d`. If the
background reads `τ'` on the window of every straight slab and `τ' · dG` on the window of the
sheared one (`G = ±1`, `1` below the height `2t`), the trace of the chain slab integrands is the
trace of the standard symmetric slab integrands on the straight slabs and of the sheared
symmetric slab integrand, with the weights `ε = -G` of its upper crossing modes, on the last one
(`trace_chainSlabIntegrand_axisTwistChain`): the gauge `G` moves onto the upper crossing modes of
the sheared slab (`slabFock_mul_gaugeLinkField_eq_mul_fockWeight`), where it absorbs the closing
parity.
The insertions are Grassmann insertions of any parity (`G Ψ` on the last slab): the chamber
functional of a Grassmann observable of the twisted torus is the trace of the product of the slab
operators of the chain (`chamberFunctional_axisTwist_eq_tsum_inner`; the photon case
`integral_photonFermionWeight_axisTwist_eq_tsum_inner`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.2–4.3,
  `eq:slab-trace`, `prop:slab-fold-holder`.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm LatticeGauge
  ExteriorAlgebra
open scoped InnerProductSpace

namespace AbelianGauge

/-! ### The twisted chain -/

section Chain

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)

/-- **The twisted chain along `e₁`**: `s_j = j t e₁` for `j < N`, `s_N = N t e₁ + d`. -/
def axisTwistChain (t : ℤ) (N : ℕ) (d : PlaneCylinder S) : Fin (N + 1) → PlaneCylinder S :=
  fun j ↦ (j : ℕ) • axisStep t + if j = Fin.last N then d else 0

theorem axisTwistChain_castSucc (t : ℤ) {N : ℕ} (d : PlaneCylinder S) (j : Fin N) :
    axisTwistChain t N d j.castSucc = (j : ℕ) • axisStep t := by
  simp [axisTwistChain, (Fin.castSucc_lt_last j).ne]

theorem axisTwistChain_succ_sub (t : ℤ) {M : ℕ} (d : PlaneCylinder S) (j : Fin (M + 1)) :
    axisTwistChain t (M + 1) d j.succ - axisTwistChain t (M + 1) d j.castSucc =
      axisStep t + if j = Fin.last M then d else 0 := by
  rw [axisTwistChain_castSucc]
  have hj : (j.succ = Fin.last (M + 1)) ↔ j = Fin.last M := by
    rw [← Fin.succ_last, Fin.succ_inj]
  simp only [axisTwistChain, Fin.val_succ, succ_nsmul, hj]
  abel

theorem axisTwistChain_last_sub (t : ℤ) (M : ℕ) (d : PlaneCylinder S) :
    axisTwistChain t (M + 1) d (Fin.last (M + 1)) - axisTwistChain t (M + 1) d 0 =
      (M + 1) • axisStep t + d := by
  have h0 : (0 : Fin (M + 2)) ≠ Fin.last (M + 1) := (Fin.last_pos).ne
  simp [axisTwistChain, h0]

variable {hS}

theorem planeHeight_axisTwistChain {d : PlaneCylinder S} (hd : planeHeight hS d = 0) (t : ℤ)
    {N : ℕ} (j : Fin (N + 1)) :
    planeHeight hS (axisTwistChain (S := S) t N d j) = 2 * ((j : ℕ) * t) := by
  rw [axisTwistChain, map_add, nsmul_axisStep, planeHeight_axisStep]
  split_ifs <;> simp [hd]

/-- The levels of the twisted chain with one class of offset `0` are more than `2` apart. -/
theorem axisTwistChain_gap {d : PlaneCylinder S} (hd : planeHeight hS d = 0) {t : ℤ}
    (ht1 : 1 < t) (L : ℕ) (j : Fin (L + 2)) :
    planeHeight hS (axisTwistChain (S := S) t (L + 2) d j.castSucc) +
        (fun _ : Unit ↦ (0 : ℤ)) ((fun _ : Fin (L + 2 + 1) ↦ ()) j.castSucc) + 2 <
      planeHeight hS (axisTwistChain t (L + 2) d j.succ) +
        (fun _ : Unit ↦ (0 : ℤ)) ((fun _ : Fin (L + 2 + 1) ↦ ()) j.succ) := by
  rw [planeHeight_axisTwistChain hd, planeHeight_axisTwistChain hd, Fin.val_succ,
    Fin.val_castSucc]
  push_cast
  nlinarith

/-- The slabs of the twisted chain have the height `2t` of the standard slab. -/
theorem planeHeight_axisTwistChain_succ_sub {d : PlaneCylinder S} (hd : planeHeight hS d = 0)
    (t : ℤ) {M : ℕ} (j : Fin (M + 1)) :
    planeHeight hS (axisTwistChain (S := S) t (M + 1) d j.succ -
        axisTwistChain t (M + 1) d j.castSucc) + 0 = planeHeight hS (axisStep (S := S) t) + 0 := by
  rw [axisTwistChain_succ_sub, map_add]
  split_ifs <;> simp [hd]

/-- The twisted chain closes along a closing vector `g` with `[g] = (2k+2) t e₁ + d`. -/
theorem axisTwistChain_last_sub_eq {t : ℤ} (k : ℕ) {d : PlaneCylinder S} {g : Fin 3 → ℤ}
    (hgd : planeCylinderHom S g = (2 * k + 2) • axisStep t + d) :
    axisTwistChain (S := S) t (2 * k + 2) d (Fin.last (2 * k + 2)) -
      axisTwistChain t (2 * k + 2) d 0 = planeCylinderHom S g := by
  rw [axisTwistChain_last_sub, hgd]

/-- The closing vector of the twisted chain has the first coordinate `a = (2k+2) t`. -/
theorem closing_apply_zero {t : ℤ} (k : ℕ) {a : ℕ} (ha : (a : ℤ) = (2 * k + 2) * t)
    {d : PlaneCylinder S} (hd : planeHeight hS d = 0) {g : Fin 3 → ℤ}
    (hgd : planeCylinderHom S g = (2 * k + 2) • axisStep t + d) : g 0 = a := by
  have h := congrArg (planeHeight hS) hgd
  rw [planeHeight_axis_mk, map_add, hd, map_nsmul, planeHeight_axisStep] at h
  have h' : 2 * g 0 = 2 * ((2 * k + 2) * t) := by
    rw [h]
    ring
  rw [ha]
  omega

end Chain

/-! ### The closing slab of the twisted chain -/

section Slab

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0)
  (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht : 0 < t) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)

/-- **The closing slab of the twisted chain**: a slab of step `v = t e₁ + d` with the background
`u = τ' · dG` on the window of the standard slab (`G = ±1`, `1` below the height `2t`) has, with
the closing parity, the symmetric slab Fock matrix of the sheared slab in the background `τ'` with
the weights `ε = -G` of its upper crossing modes, the insertion `x'` of the open slab being `G x`
(every generator of the insertion `x` of the standard slab multiplied by `G` at its photon site).
-/
theorem symSlabFock_shear_mul_fockParity_of_step_eq {H : ℤ} {v : PlaneCylinder S}
    (hv : v = axisStep t + d) (hH : H = planeHeight hS v + 0) (hgap : 0 < H)
    (hHs : H = planeHeight hS (axisStep (S := S) t) + 0)
    (u τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) {G : PlaneCylinder S → Circle}
    (hG : ∀ x, G x = 1 ∨ G x = -1) (hGlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
    (hu : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) 1,
        u b = (τ' * gaugeLinkField (planeCylinderHom S) G) b)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 H)
    (x' : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ
      Fin 2 → ℂ))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (hx : HEq x' (ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) x)) :
    fockWeight (siteCrossSign hS w ρ M) *
        slabFock (planeHeight hS) axisNormal (slabBlockMatrix (planeHeight hS) axisNormal
          (planeCylinderHom S) frameGamma w ρ M (slabLinkField (planeCylinderHom S) hfin 1 r u D)
          0 H) x' v hH hgap * fockWeight (siteCrossRoot hS w ρ M) * fockParity =
      axisShearFock hS hfin r w ρ M ht hd τ'
        (fun q ↦ -G ((ofLex (ofLex q).1).1.1.1.1 + (axisStep t + d)))
        (slabVarCast (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 hHs D) x := by
  subst hv hHs
  obtain rfl := eq_of_heq hx
  have hlow : ∀ z : keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) (2 * 0 + 1),
      G z.1.1.1 = 1 := fun z ↦ by
    have h0 := planeHeight_eq_zero_of_chamberKey hS (z := z.1.1) (Or.inl (by rw [z.2]; rfl))
    exact hGlow _ (by rw [h0]; omega)
  rw [slabVarCast_rfl, slabBlockMatrix_congr frameGamma w ρ M axisNormal_dvd_two
    (u := slabLinkField (planeCylinderHom S) hfin 1 r u D)
    (u' := slabLinkField (planeCylinderHom S) hfin 1 r τ' D *
      gaugeLinkField (planeCylinderHom S) G) fun b hb ↦ by
      simp only [slabLinkField, slabLinkFieldOf,
        hu b (mem_slabWindowCells_of_mem_heightWindow zero_le_one hb), Pi.mul_apply]
      exact mul_right_comm _ _ _,
    slabFock_mul_gaugeLinkField_eq_mul_fockWeight frameGamma w ρ M _ hH hgap _ hG hlow x _ rfl,
    axisShearFock, ← fockWeight_neg_one]
  simp only [Matrix.mul_assoc, fockWeight_mul]
  congr 3
  funext q
  simp only [Pi.mul_apply, Circle.coe_neg]
  ring

end Slab

/-! ### The trace of the twisted chain -/

section Trace

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht : 0 < t) (k : ℕ) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)

/-- **The insertions of the twisted chain**, the insertion `Y l` of the standard slab on the slab
`l`, read through `slabVarCast`. -/
noncomputable def axisTwistIns
    (Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ℝ) (l : Fin (2 * k + 2))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisTwistChain t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc) + 0)) : ℝ :=
  Y l (slabVarCast _ hfin 1 (planeHeight_axisTwistChain_succ_sub hd t l) D)

/-- **The symmetric slab integrands of the twisted chain**: the standard symmetric slab integrand
of the Grassmann insertion `Ψ l` on the straight slabs, the sheared one with the weights `ε = -G`
of its upper crossing modes on the last slab. -/
noncomputable def axisTwistIntegrand (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (G : PlaneCylinder S → Circle)
    (Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)) (l : Fin (2 * k + 2)) :
    SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
        (planeHeight hS (axisStep (S := S) t) + 0) →
      Matrix (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
        ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))
        (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
          ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)) ℂ :=
  if l = Fin.last (2 * k + 1) then
    axisShearIntegrand hS hfin r w ρ M ht hd τ'
      (fun q ↦ -G ((ofLex (ofLex q).1).1.1.1.1 + (axisStep t + d))) (Ψ l)
  else axisSymIntegrand hS hfin r w ρ M ht τ' (Ψ l)

omit [DecidableEq (PlaneCylinder S)]
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)] in
/-- The slab weight does not see the cast of the slab variables. -/
theorem slabWeight_slabVarCast_eq {H H' : ℤ} (hH : H = H')
    (θ : CubicalCell (PlaneCylinder S) (Fin 3) (1 + 1) → ℝ) (v : PlaneCylinder S) (o' : ℤ)
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 H) :
    slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r θ v o'
        (slabVarCast _ hfin 1 hH D) =
      slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r θ v o' D := by
  subst hH
  rfl

variable {Γ : AddSubgroup (Fin 3 → ℤ)} (hSΓ : S ≤ Γ) {a : ℕ}
  (τ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → Circle)
  (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) {G : PlaneCylinder S → Circle}
  (hG : ∀ x, G x = 1 ∨ G x = -1) (hGlow : ∀ x, planeHeight hS x < 2 * t → G x = 1)
  (hlt : ∀ j : ℕ, ((j : ℤ) + 1) * t < a → ∀ b ∈ slabWindowCells
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0 (planeHeight hS (axisStep (S := S) t) + 0)
      1, readLinkField (planeProj hSΓ) (j • axisStep t) τ b = τ' b)
  (hlast : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
    (planeHeight hS (axisStep (S := S) t) + 0) 1,
      readLinkField (planeProj hSΓ) ((2 * k + 1) • axisStep t) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S) G) b)

include hlt hlast hG hGlow in
/-- **The symmetric slab transfer matrices of the twisted chain**: the standard symmetric slab
Fock matrix in the background `τ'` on the straight slabs, the sheared one with the weights
`ε = -G` on the last slab, where the gauge `G` absorbs the closing parity; the Grassmann insertion
`ξ` of the slab is read on the standard slab as `x` (as `G x` on the last slab). -/
theorem chainSymFock_axisTwistChain (ht1 : 1 < t) (ha : (a : ℤ) = (2 * k + 2) * t)
    (l : Fin (2 * k + 2))
    (D : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisTwistChain t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc) + 0))
    (ξ : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisTwistChain t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc) + 0) ×ₗ Fin 2 → ℂ))
    (x : ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ))
    (hξ : HEq ξ (if l = Fin.last (2 * k + 1) then
      ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) x
      else x)) :
    chainSymFock (planeHeight hS) axisNormal (planeCylinderHom S) (planeProj hSΓ) hfin 1 r
        frameGamma w ρ M τ (ofs := fun _ : Unit ↦ (0 : ℤ))
        (fun _ ↦ siteCrossRoot hS w ρ M) (fun _ ↦ siteCrossSign hS w ρ M)
        (q := fun _ ↦ ()) rfl (axisTwistChain_gap hd ht1 (2 * k)) l D ξ =
      Matrix.sigmaBlock () () (if l = Fin.last (2 * k + 1) then
        axisShearFock hS hfin r w ρ M (zero_lt_one.trans ht1) hd τ'
          (fun q ↦ -G ((ofLex (ofLex q).1).1.1.1.1 + (axisStep t + d)))
          (slabVarCast _ hfin 1 (planeHeight_axisTwistChain_succ_sub hd t l) D) x
      else axisSymFock hS hfin r w ρ M (zero_lt_one.trans ht1) τ'
        (slabVarCast _ hfin 1 (planeHeight_axisTwistChain_succ_sub hd t l) D) x) := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  rw [chainSymFock]
  by_cases hl : l = Fin.last (2 * k + 1)
  · rw [ite_eq_left hl, ite_eq_left hl]
    rw [ite_eq_left hl] at hξ
    refine congrArg (Matrix.sigmaBlock () ()) ?_
    have hv : axisTwistChain (S := S) t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc = axisStep t + d := by
      rw [axisTwistChain_succ_sub, ite_eq_left hl]
    have hs : axisTwistChain (S := S) t (2 * k + 2) d l.castSucc =
        (2 * k + 1) • axisStep t := by
      rw [axisTwistChain_castSucc, hl, Fin.val_last]
    exact symSlabFock_shear_mul_fockParity_of_step_eq hS hfin r w ρ M ht0 hd hv _ _
      (planeHeight_axisTwistChain_succ_sub hd t l) _ τ' hG hGlow
      (fun b hb ↦ by rw [hs]; exact hlast b hb) D ξ x hξ
  · rw [ite_eq_right hl, ite_eq_right hl, Matrix.mul_one]
    rw [ite_eq_right hl] at hξ
    refine congrArg (Matrix.sigmaBlock () ()) ?_
    have hv : axisTwistChain (S := S) t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc = axisStep t := by
      rw [axisTwistChain_succ_sub, ite_eq_right hl, add_zero]
    have hl' : ((l : ℕ) : ℤ) + 1 ≤ 2 * k + 1 := by
      have := Fin.val_lt_last hl
      omega
    exact symSlabFock_of_step_eq hS hfin r w ρ M ht0 hv _ _ _ τ'
      (fun b hb ↦ by
        rw [axisTwistChain_castSucc]
        exact hlt l (by rw [ha]; nlinarith) b hb) D ξ x hξ

include hlt hlast hG hGlow in
/-- **The trace of the slab integrands of the twisted chain is the trace of its symmetric slab
integrands** (`axisTwistIntegrand`), pointwise in the slab variables `D_l`, read on the standard
slab as `D'_l`, for Grassmann insertions `X_l` of the slabs of any parity read on the standard
slab as `Ψ_l` (as `G Ψ_l` on the last slab, `G` the twist gauge). -/
theorem trace_chainSlabIntegrand_axisTwistChain (ht1 : 1 < t) (ha : (a : ℤ) = (2 * k + 2) * t)
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (X : (l : Fin (2 * k + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 0 (planeHeight hS (axisTwistChain t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc) + 0) → ExteriorAlgebra ℂ (chainBlockSite
          (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisTwistChain t
            (2 * k + 2) d l.succ - axisTwistChain t (2 * k + 2) d l.castSucc) + 0) ×ₗ Fin 2 → ℂ))
    (Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ))
    (D : (l : Fin (2 * k + 2)) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 0 (planeHeight hS (axisTwistChain t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc) + 0))
    (D' : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      ℝ ℤ 1 0 (planeHeight hS (axisStep (S := S) t) + 0))
    (hD : ∀ l, slabVarCast _ hfin 1 (planeHeight_axisTwistChain_succ_sub hd t l) (D l) = D' l)
    (hX : ∀ l, HEq (X l (D l)) (if l = Fin.last (2 * k + 1) then
      ExteriorAlgebra.map (pairMap
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
        (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (Ψ l (D' l))
      else Ψ l (D' l))) :
    trace (List.ofFn fun l : Fin (2 * k + 2) ↦ chainSlabIntegrand (planeHeight hS) axisNormal
        (planeCylinderHom S) (planeProj hSΓ) hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) frameGamma w ρ M
        τ (q := fun _ ↦ ()) rfl (axisTwistChain_gap hd ht1 (2 * k)) (fun _ ↦ 1 / 4) X l.rev
        (D l.rev)).prod =
      trace (List.ofFn fun l : Fin (2 * k + 2) ↦ axisTwistIntegrand hS hfin r w ρ M
        (zero_lt_one.trans ht1) k hd τ' G Ψ l.rev (D' l.rev)).prod := by
  have ht0 : (0 : ℤ) < t := zero_lt_one.trans ht1
  refine Matrix.trace_list_ofFn_rev_eq_of_transpose_smul
    (G := fun l ↦ chainSlabIntegrand (planeHeight hS) axisNormal
      (planeCylinderHom S) (planeProj hSΓ) hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) frameGamma w ρ M
      τ (q := fun _ ↦ ()) rfl (axisTwistChain_gap hd ht1 (2 * k)) (fun _ ↦ 1 / 4) X l (D l))
    (G' := fun l ↦ axisTwistIntegrand hS hfin r w ρ M ht0 k hd τ' G Ψ l (D' l))
    (c := fun l ↦ ((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisTwistChain t (2 * k + 2) d l.succ -
        axisTwistChain t (2 * k + 2) d l.castSucc) 0 (D l) : ℝ) : ℂ))
    (F := fun l ↦ chainFock (planeHeight hS) axisNormal (planeCylinderHom S) (planeProj hSΓ) hfin
      1 r frameGamma w ρ M τ (ofs := fun _ : Unit ↦ (0 : ℤ)) (q := fun _ ↦ ()) rfl
      (axisTwistChain_gap hd ht1 (2 * k)) l (D l) (X l (D l)))
    (c' := fun l ↦ ((slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 (D' l) : ℝ) : ℂ))
    (F' := fun l ↦ Matrix.sigmaBlock () () (if l = Fin.last (2 * k + 1) then
        axisShearFock hS hfin r w ρ M ht0 hd τ'
          (fun q ↦ -G ((ofLex (ofLex q).1).1.1.1.1 + (axisStep t + d))) (D' l) (Ψ l (D' l))
      else axisSymFock hS hfin r w ρ M ht0 τ' (D' l) (Ψ l (D' l))))
    (fun l ↦ rfl) (fun l ↦ ?_) ?_ ?_
  · simp only [axisTwistIntegrand]
    split_ifs
    · rw [axisShearIntegrand, slabWeight_add_step hd r (fun _ ↦ 1 / 4) (fun _ ↦ rfl),
        Matrix.sigmaBlock_smul]
    · rw [axisSymIntegrand, Matrix.sigmaBlock_smul]
  · refine Finset.prod_congr rfl fun l _ ↦ ?_
    have key : ∀ (v : PlaneCylinder S) {H : ℤ}
        (E : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 H),
        v = axisStep t + (if l = Fin.last (2 * k + 1) then d else 0) →
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4) v 0 E =
          slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
            (axisStep t) 0 E := by
      intro v H E hv
      subst hv
      split_ifs
      · exact slabWeight_add_step hd r (fun _ ↦ 1 / 4) (fun _ ↦ rfl) _ 0 E
      · rw [add_zero]
    rw [← hD l, slabWeight_slabVarCast_eq, key _ (D l) (axisTwistChain_succ_sub t d l)]
  · rw [trace_chainFock_eq_trace_chainSymFock (planeCylinderHom S) (planeProj hSΓ) hfin 1 r
      (ξ := fun l ↦ X l (D l)) frameGamma w ρ M τ (ofs := fun _ : Unit ↦ (0 : ℤ))
      (fun _ ↦ siteCrossRoot hS w ρ M) (fun _ ↦ siteCrossSign hS w ρ M) (q := fun _ ↦ ()) rfl
      (axisTwistChain_gap hd ht1 (2 * k)) D fun l ↦ slabCross_level_eq_mul axisNormal_dvd_two
        (planeHeight_planeCylinderHom hS) QuotientAddGroup.mk_surjective
        (signedPerm_planeRefl axisNormal_dvd_two hS) ⟨0, map_zero _⟩
        (planeRefl_of_planeHeight_eq_zero axisNormal_dvd_two hS)
        spinMatrix_pauliFrame_axisNormal w ρ M hw hρ pauli_two_diag_eq_one_or _ _]
    exact congrArg (fun f ↦ trace (List.ofFn f).prod) (funext fun l ↦ by
      rw [chainSymFock_axisTwistChain (hlt := hlt) (hlast := hlast) (hG := hG) (hGlow := hGlow)
        (ht1 := ht1) (ha := ha) (D := D l) (hξ := hX l), hD l])

end Trace

/-! ### The slab operators of the twisted chain -/

section Op

variable {S : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [DecidableEq (PlaneCylinder S)] (r : ℝ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [∀ k, Fintype (keySite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) k)]
  [∀ o H, Fintype (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) o H)]
  {t : ℤ} (ht : 0 < t) (k : ℕ) {d : PlaneCylinder S} (hd : planeHeight hS d = 0)
  (τ' : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle) (G : PlaneCylinder S → Circle)

/-- The symmetric slab integrands of the twisted chain, assembled from the collars with the step
of their slab, are measurable. -/
theorem measurable_axisTwistIntegrand_slabAssemble
    {Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)}
    (hΨm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (Ψ l D) K) (l : Fin (2 * k + 2))
    (I I' : (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))) :
    Measurable fun q : (CollarCellVar (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 × InteriorCellVar (fun i ↦ planeCylinderHom S
        (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 (planeHeight hS (axisStep (S := S) t) + 0)) ×
          CollarCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0 ↦
      axisTwistIntegrand hS hfin r w ρ M ht k hd τ' G Ψ l (slabAssemble
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
        (axisStep t + if l = Fin.last (2 * k + 1) then d else 0) 0 0 (planeHeight hS (axisStep (S
          := S) t) + 0) q.1.1 q.1.2 q.2)
        I I' := by
  unfold axisTwistIntegrand
  split_ifs
  · exact measurable_axisShearIntegrand_slabAssemble hS hfin r w ρ M ht hd τ' _ (hΨm l) I I'
  · rw [show axisStep (S := S) t + 0 = axisStep t from add_zero _]
    exact measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' (hΨm l) I I'

variable [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
    (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]

/-- The kernels of the symmetric slab integrands of the twisted chain are square integrable. -/
theorem lintegral_axisTwistIntegrand_sq_ne_top (hr : 0 < r) (ht1 : 1 < t)
    {Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)}
    {κ CΨ : ℝ} (hκ : 0 < κ) (hCΨ : 0 ≤ CΨ)
    (hΨ : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CΨ * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    (l : Fin (2 * k + 2)) :
    ∫⁻ p, (∫⁻ z, ‖axisTwistIntegrand hS hfin r w ρ M ht k hd τ' G Ψ l
        (slabAssemble (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          (axisStep t + if l = Fin.last (2 * k + 1) then d else 0)
          ((fun _ : Unit ↦ (0 : ℤ)) ()) ((fun _ : Unit ↦ (0 : ℤ)) ())
          (planeHeight hS (axisStep (S := S) t) + 0) p.2.1 z p.1.1) p.1.2 p.2.2‖ₑ
        ∂(interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ()) (planeHeight hS (axisStep (S := S) t) +
            0))) ^ 2
      ∂(((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod
          (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin
            2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))).prod
        ((collarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
          Measure.count ((fun _ : Unit ↦ (0 : ℤ)) ())).prod Measure.count)) ≠ ⊤ := by
  unfold axisTwistIntegrand
  split_ifs
  · exact lintegral_axisShearIntegrand_sq_ne_top hS hfin r w ρ M ht hd hr ht1 τ' _
      (G := Ψ l) hκ hCΨ (hΨ l)
  · rw [show axisStep (S := S) t + 0 = axisStep t from add_zero _]
    exact lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ' (G := Ψ l) hκ hCΨ
      (hΨ l)

/-- **The slab operators of the twisted chain**: the transfer operators of its symmetric slab
integrands with the steps of their slabs, `𝔖[Ψ_l]` on the straight slabs and the sheared
`𝔖_shear[Ψ_last]` on the last one, for Grassmann insertions `Ψ_l` of the standard slab. -/
noncomputable def axisTwistOp
    (Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)) (l : Fin (2 * k + 2)) :
    Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
      (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) (Measure.count : Measure ℤ)).prod
        (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2
          ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
        (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) (Measure.count : Measure ℤ)).prod
          (Measure.count : Measure (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin
            2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))) :=
  transferOp (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
      (boxReal r 0) Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
    (sigmaCollarMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1
      (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0) Measure.count)
    (sigmaSlabKernel (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisStep t + if l = Fin.last (2 * k + 1) then d else 0) () ()
      (axisTwistIntegrand hS hfin r w ρ M ht k hd τ' G Ψ l))

/-- **The slab operators of the twisted chain are Hilbert–Schmidt.** -/
theorem tsum_enorm_axisTwistOp_apply_sq_ne_top (hr : 0 < r) (ht1 : 1 < t)
    {Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)}
    (hΨm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (Ψ l D) K)
    {κ CΨ : ℝ} (hκ : 0 < κ) (hCΨ : 0 ≤ CΨ)
    (hΨ : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CΨ * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    (l : Fin (2 * k + 2)) {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0)
        (Measure.count : Measure ℤ)).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
          (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))))) :
    ∑' i, ‖axisTwistOp hS hfin r w ρ M ht k hd τ' G Ψ l (b i)‖ₑ ^ 2 ≠ ⊤ := by
  have hg := measurable_sigmaSlabKernel (ofs := fun _ : Unit ↦ (0 : ℤ))
    (axisStep t + if l = Fin.last (2 * k + 1) then d else 0) () ()
    (measurable_axisTwistIntegrand_slabAssemble hS hfin r w ρ M ht k hd τ' G hΨm l)
  have h2 := (lintegral_transferAbsKernel_sigmaSlabKernel_sq (μ₁ := boxReal r 0)
    (μ₂ := Measure.count) (ofs := fun _ : Unit ↦ (0 : ℤ))
    (axisStep t + if l = Fin.last (2 * k + 1) then d else 0) () ()
      (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
        Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (axisTwistIntegrand hS hfin r w ρ M ht k hd τ' G Ψ l)).trans_ne
        (lintegral_axisTwistIntegrand_sq_ne_top hS hfin r w ρ M ht k hd τ' G hr ht1 hκ hCΨ hΨ l)
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hg h2)
    (memLp_transferKernel hg h2) b

/-- **The standard slab operator of a Grassmann insertion is Hilbert–Schmidt.** -/
theorem tsum_enorm_axisSlabOp_apply_sq_ne_top (hr : 0 < r) (ht1 : 1 < t)
    {X : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
      (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
          (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)}
    (hXm : ∀ K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (X D) K)
    {κ CX : ℝ} (hκ : 0 < κ) (hCX : 0 ≤ CX)
    (hX : ∀ D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (X D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CX * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {ι : Type*}
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0)
        (Measure.count : Measure ℤ)).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
          (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))))) :
    ∑' i, ‖axisSlabOp hS hfin r w ρ M ht τ' X (b i)‖ₑ ^ 2 ≠ ⊤ := by
  have hg := measurable_sigmaSlabKernel (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
    (measurable_axisSymIntegrand_slabAssemble hS hfin r w ρ M ht τ' hXm)
  have h2 := (lintegral_transferAbsKernel_sigmaSlabKernel_sq (μ₁ := boxReal r 0)
    (μ₂ := Measure.count) (ofs := fun _ : Unit ↦ (0 : ℤ)) (axisStep t) () ()
      (interiorMeasure (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 1 (boxReal r 0)
        Measure.count 0 (planeHeight hS (axisStep (S := S) t) + 0))
      (axisSymIntegrand hS hfin r w ρ M ht τ' X)).trans_ne
        (lintegral_axisSymIntegrand_sq_ne_top hS hfin r w ρ M ht hr ht1 τ' hκ hCX hX)
  exact tsum_enorm_apply_sq_ne_top_of_hasL2Kernel (hasL2Kernel_transferOp hg h2)
    (memLp_transferKernel hg h2) b

omit [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕
  Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
/-- The slab operators of the straight slabs of the twisted chain are the standard ones. -/
theorem axisTwistOp_of_ne
    (Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)) {l : Fin (2 * k + 2)}
    (hl : l ≠ Fin.last (2 * k + 1)) :
    axisTwistOp hS hfin r w ρ M ht k hd τ' G Ψ l = axisSlabOp hS hfin r w ρ M ht τ' (Ψ l) := by
  unfold axisTwistOp axisTwistIntegrand axisSlabOp
  simp only [hl, ↓reduceIte]
  rw [show axisStep (S := S) t + 0 = axisStep t from add_zero _]

omit [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕
  Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] in
/-- The slab operator of the closing slab of the twisted chain is the sheared one, with the
weights `ε = -G` of its upper crossing modes. -/
theorem axisTwistOp_last
    (Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)) :
    axisTwistOp hS hfin r w ρ M ht k hd τ' G Ψ (Fin.last (2 * k + 1)) =
      axisShearOp hS hfin r w ρ M ht hd τ'
        (fun q ↦ -G ((ofLex (ofLex q).1).1.1.1.1 + (axisStep t + d)))
        (Ψ (Fin.last (2 * k + 1))) := by
  unfold axisTwistOp axisTwistIntegrand axisShearOp
  simp only [↓reduceIte]

/-- **Every slab of the twisted chain has the fold of the straight slab**:
`𝔖_l⋆ 𝔖_l = 𝔖[Ψ_l]⋆ 𝔖[Ψ_l]` (the last slab by `adjoint_comp_axisShearOp`), for Grassmann
insertions `Ψ_l` of any parity. -/
theorem adjoint_mul_axisTwistOp (hr : 0 < r) (ht1 : 1 < t)
    {Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)}
    (hΨm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (Ψ l D) K)
    {κ CΨ : ℝ} (hκ : 0 < κ) (hCΨ : 0 ≤ CΨ)
    (hΨ : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CΨ * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    (l : Fin (2 * k + 2)) :
    ContinuousLinearMap.adjoint (axisTwistOp hS hfin r w ρ M ht k hd τ' G Ψ l) *
        axisTwistOp hS hfin r w ρ M ht k hd τ' G Ψ l =
      ContinuousLinearMap.adjoint (axisSlabOp hS hfin r w ρ M ht τ' (Ψ l)) *
        axisSlabOp hS hfin r w ρ M ht τ' (Ψ l) := by
  by_cases hl : l = Fin.last (2 * k + 1)
  · subst hl
    exact (congrArg (fun T ↦ ContinuousLinearMap.adjoint T * T)
      (axisTwistOp_last hS hfin r w ρ M ht k hd τ' G Ψ)).trans
        (adjoint_comp_axisShearOp hS hfin r w ρ M ht hd hr ht1 τ' _ (hΨm _) hκ hCΨ (hΨ _))
  · exact congrArg (fun T ↦ ContinuousLinearMap.adjoint T * T)
      (axisTwistOp_of_ne hS hfin r w ρ M ht k hd τ' G Ψ hl)

end Op

/-! ### The chamber functional of the twisted torus as the trace of the twisted chain -/

section Integral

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
    (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0 (planeHeight hS (axisStep (S := S) t) +
      0) 1,
      readLinkField (planeProj hSΓ) (j • axisStep t) τ b = τ' b)
  (hlast : ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 0
    (planeHeight hS (axisStep (S := S) t) + 0) 1,
      readLinkField (planeProj hSΓ) ((2 * k + 1) • axisStep t) τ b =
        (τ' * gaugeLinkField (planeCylinderHom S) G) b)

include ha hgd hlt hlast hG hGlow in
/-- **The chamber functional of the twisted torus as the integral of the trace of the symmetric
slab integrands of the twisted chain**: for an observable `G_D` of the field strength reading the
insertion `Y_l` of the standard slab on the slab `l` (`G_D(F(x)) = ∏_l Y_l(D_l)`),
`Z[G_D] = ∫ tr ∏_l G'_l(D_l) dx` ([LP1] `eq:slab-trace`). -/
theorem integral_photonFermionWeight_axisTwist_eq_integral_trace
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (hg : g ∈ Γ)
    (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    (Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ℝ)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hGD : Measurable GD)
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj hSΓ)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0 (planeHeight
          hS (axisStep (S := S) t) + 0) x)) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
        GD (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∫ x, trace (List.ofFn fun l : Fin (2 * k + 2) ↦ axisTwistIntegrand hS hfin r w ρ M
          (zero_lt_one.trans ht1) k hd τ' G (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l.rev
          (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
            (axisTwistChain t (2 * k + 2) d l.rev.castSucc) 0 (planeHeight hS (axisStep (S := S)
              t) + 0) x)).prod
        ∂((Measure.pi fun _ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 ↦ boxReal r 0).prod
          (Measure.pi fun _ : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) ↦
            (Measure.count : Measure ℤ))) := by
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
  have hpf : ∀ c : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1,
      photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c =
        photonFermionWeight (QuotientAddGroup.mk' Γ) pauliFrame w ρ M τ c :=
    fun c ↦ (photonFermionWeight_pauliFrame _ _ _ _ _ c).symm
  simp only [hpf]
  let : LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) :=
    LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have hYGch : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), axisTwistIns hS hfin k hd Y l
        (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
          (axisTwistChain t (2 * k + 2) d l.castSucc) 0
          (planeHeight hS (axisTwistChain t (2 * k + 2) d l.succ -
            axisTwistChain t (2 * k + 2) d l.castSucc) + 0) x) := fun x ↦ by
    refine (hYG x).trans (Finset.prod_congr rfl fun l _ ↦ ?_)
    rw [axisTwistIns, slabVarCast_readSlab, axisTwistChain_castSucc]
  have hgap : ∀ j : Fin (2 * k + 2), planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d
      j.castSucc) + (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.castSucc) + 2 * 1 <
      planeHeight hS (axisTwistChain t (2 * k + 2) d j.succ) +
        (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.succ) := fun j ↦ by
    have := axisTwistChain_gap hd ht1 (2 * k) j
    simp only at this ⊢
    omega
  refine (integral_photonFermionWeight_eq_integral_trace (planeCylinderHom S) (planeProj hSΓ)
    hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) pauliFrame w ρ M τ
    (s := axisTwistChain t (2 * k + 2) d) (q := fun _ ↦ ()) axisNormal_dvd_two
    (fun v ↦ planeHeight_planeCylinderHom hS v) le_rfl
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ rfl
    hgap isHermitian_pauliFrame (fun _ ↦ 1 / 4) (axisTwistIns hS hfin k hd Y) hGD hYGch).trans ?_
  have hc : ∀ {H H' : ℤ} (_ : H = H') (c : ℂ), HEq (algebraMap ℂ (ExteriorAlgebra ℂ
      (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ Fin 2 → ℂ)) c)
      (algebraMap ℂ (ExteriorAlgebra ℂ
        (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 H' ×ₗ Fin 2 → ℂ)) c) := by
    intro H H' h c
    subst h
    rfl
  exact integral_congr_ae (ae_of_all _ fun x ↦ trace_chainSlabIntegrand_axisTwistChain
    (hS := hS) (hfin := hfin) (r := r) (w := w) (ρ := ρ) (M := M) (k := k) (hd := hd)
    (hSΓ := hSΓ) (τ := τ) (τ' := τ') (hG := hG) (hGlow := hGlow) (hlt := hlt) (hlast := hlast)
    (ht1 := ht1) (ha := ha) (hw := hw) (hρ := hρ)
    (X := fun l D ↦ algebraMap ℂ _ (axisTwistIns hS hfin k hd Y l D : ℂ))
    (Ψ := fun l D ↦ algebraMap ℂ _ (Y l D : ℂ))
    (D := fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisTwistChain t (2 * k + 2) d l.castSucc) 0 (planeHeight hS (axisTwistChain t (2 * k + 2)
        d l.succ - axisTwistChain t (2 * k + 2) d l.castSucc) + 0) x)
    (D' := fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisTwistChain t (2 * k + 2) d l.castSucc) 0 (planeHeight hS (axisStep (S := S) t) + 0) x)
    (hD := fun l ↦ slabVarCast_readSlab (planeProj hSΓ) _ hfin 1 _ _ x) fun l ↦ by
      rw [AlgHom.commutes, ite_self, axisTwistIns, slabVarCast_readSlab]
      exact hc (planeHeight_axisTwistChain_succ_sub hd t l) _)

include ha hgd hlt hlast hG hGlow in
/-- **The trace formula for the twisted torus** (the case of [LP1] `eq:slab-trace` of a chain
along `x₁` with site walls and a sheared closing): the chamber functional is the trace of the
product of the slab operators of the twisted chain, `Z[G_D] = Tr (𝔖_{2k+1} ⋯ 𝔖_0)`, the last one
sheared (`axisTwistOp`), in every countable Hilbert basis of the collar space of a site plane. -/
theorem integral_photonFermionWeight_axisTwist_eq_tsum_inner
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    {Y : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ℝ} (hYm : ∀ l, Measurable (Y
        l)) {κ CY : ℝ} (hκ : 0 < κ) (hCY : 0 ≤ CY)
    (hY : ∀ l D, |Y l D| * slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r
      (fun _ ↦ 1 / 4) (axisStep t) 0 D ≤
        CY * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {GD : (CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) (1 + 1) → ℝ) → ℝ} (hGD : Measurable GD)
    (hYG : ∀ x, GD (torusField r (fun i ↦ (QuotientAddGroup.mk' Γ) (Pi.single i 1)) x) =
      ∏ l : Fin (2 * k + 2), Y l (readSlab (planeProj hSΓ)
        (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ((l : ℕ) • axisStep t) 0 (planeHeight
          hS (axisStep (S := S) t) + 0) x))
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))] {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0)
        (Measure.count : Measure ℤ)).prod (Measure.count : Measure (Σ _ : Unit, Finset (chainMode
          (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
      ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))))) :
    ((∫ c, photonFermionWeight (QuotientAddGroup.mk' Γ) pauli w ρ M τ c *
        GD (fieldStrength _ r 1 c) : ℝ) : ℂ) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (2 * k + 2) ↦ axisTwistOp hS hfin r w ρ M
        (zero_lt_one.trans ht1) k hd τ' G (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l.rev).prod
          (b i)⟫_ℂ := by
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
  have hP : 0 < planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d (Fin.last (2 * k + 2)) -
      axisTwistChain t (2 * k + 2) d 0) := by
    have h2k : (0 : ℤ) < 2 * k + 2 := by positivity
    have ha0 : (0 : ℤ) < a := by rw [ha]; exact mul_pos h2k ht0
    rw [hlast', planeHeight_axis_mk, hg0]
    omega
  have hgap : ∀ j : Fin (2 * k + 2), planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d
      j.castSucc) + (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.castSucc) + 2 * 1 <
      planeHeight hS (axisTwistChain t (2 * k + 2) d j.succ) +
        (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.succ) := fun j ↦ by
    have := axisTwistChain_gap hd ht1 (2 * k) j
    simp only at this ⊢
    omega
  have hH : ∀ j : Fin (2 * k + 2), (planeHeight hS (axisStep (S := S) t) +
    0) = planeHeight hS (axisStep t +
      if j = Fin.last (2 * k + 1) then d else 0) + (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.succ) :=
    fun j ↦ by
      simp only
      split_ifs
      · exact planeHeight_axisStep_add hS hd t
      · rw [add_zero, add_zero, add_zero]
  refine (integral_photonFermionWeight_axisTwist_eq_integral_trace hS hSΓ hfin r w ρ M ht1 k ha hd
    hgd τ τ' hG hGlow hlt hlast hΓS hw hρ hg hΓa Y hGD hYG).trans ?_
  refine (integral_trace_readSlab_eq_tsum_inner_sigma_of_step (boxReal r 0) Measure.count
    (fun _ : Unit ↦ (0 : ℤ)) (s := axisTwistChain t (2 * k + 2) d) (o := fun _ ↦ ())
    (π := planeProj hSΓ) (δ := 1) (h := planeHeight hS)
    (e := fun i ↦ planeCylinderHom S (Pi.single i 1)) (hfin := hfin)
    (surjective_planeProj _) hker hπ hP zero_le_one
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) rfl hgap
    (fun l ↦ axisStep t + if l = Fin.last (2 * k + 1) then d else 0) (fun _ ↦ (planeHeight hS
      (axisStep (S := S) t) + 0))
    (fun l ↦ axisTwistChain_succ_sub t d l) hH
    (fun l ↦ axisTwistIntegrand hS hfin r w ρ M ht0 k hd τ' G
      (fun l D ↦ algebraMap ℂ _ (Y l D : ℂ)) l)
    (fun l I I' ↦ measurable_axisTwistIntegrand_slabAssemble hS hfin r w ρ M ht0 k hd τ' G
      (fun l K ↦ ExteriorAlgebra.measurable_repr_algebraMap
        (Complex.measurable_ofReal.comp (hYm l)) K) l I I')
    ?h2 b).trans ?_
  case h2 =>
    intro l
    exact lintegral_axisTwistIntegrand_sq_ne_top hS hfin r w ρ M ht0 k hd τ' G hr ht1 hκ hCY
      (fun l D K ↦ ExteriorAlgebra.norm_repr_algebraMap_ofReal_mul_le
        (slabWeight_nonneg (r := r) _ D) (hY l D) K) l
  refine congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ)
    (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_)))
  unfold axisTwistOp
  rfl

include ha hgd hlt hlast hG hGlow in
/-- **The trace formula for the twisted torus on a Grassmann observable** (the case of [LP1]
`eq:slab-trace` of a chain along `x₁` with site walls and a sheared closing, for Grassmann
insertions `Ψ_l` of the standard slab of any parity): if the observable `Φ` places on the slab `l`
the insertion `Ψ_l` of the slab read on the torus (`chamberProj` at `l t e₁`, extension by zero),
its generators multiplied by the twist gauge `G` on the last slab, then
`Z_𝕋[Φ] = Tr (𝔖_{2k+1} ⋯ 𝔖_0)`, the last slab operator sheared (`axisTwistOp`), in every
countable Hilbert basis of the collar space of a site plane. -/
theorem chamberFunctional_axisTwist_eq_tsum_inner
    (hΓS : ∀ v ∈ Γ, v 0 = 0 → v ∈ S) (hr : 0 < r) (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (hg : g ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ 0)
    [LinearOrder ((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {Ψ : Fin (2 * k + 2) → SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1
      0 (planeHeight hS (axisStep (S := S) t) + 0) → ExteriorAlgebra ℂ (chainBlockSite
        (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0)
          ×ₗ Fin 2 → ℂ)}
    (hΨm : ∀ l K, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
        Fin 2)).ExteriorAlgebra.repr (Ψ l D) K)
    {κ CΨ : ℝ} (hκ : 0 < κ) (hCΨ : 0 ≤ CΨ)
    (hΨ : ∀ l D K, ‖(Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
      (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2)).ExteriorAlgebra.repr (Ψ l D) K‖ *
        slabWeight (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r (fun _ ↦ 1 / 4)
          (axisStep t) 0 D ≤
        CΨ * slabGauss (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 r κ (axisStep t) 0 D)
    {Φ : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((((Fin 3 → ℤ) ⧸ Γ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ
        Fin 2 → ℂ)}
    (hΦ : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΓ) ((l : ℕ) • axisStep t) a.1.1, a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (Ψ l D)
            else Ψ l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              ((l : ℕ) • axisStep t) 0 (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod)
    [MeasurableSpace (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ _ : Unit, Finset (chainMode (planeHeight hS) axisNormal
      (Fin 2 ⊕ Fin 2) ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2))]
    {ι' : Type*} [Countable ι']
    (b : HilbertBasis ι' ℂ (Lp ℂ 2 ((sigmaCollarMeasure (fun i ↦ planeCylinderHom S
      (Pi.single i 1)) hfin 1 1 (fun _ : Unit ↦ (0 : ℤ)) (boxReal r 0)
        (Measure.count : Measure ℤ)).prod (Measure.count : Measure (Σ _ : Unit,
          Finset (chainMode (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2)
            ((fun _ ↦ (0 : ℤ)) ()) ×ₗ Fin 2)))))) :
    chamberFunctional (QuotientAddGroup.mk' Γ) (fun μ ↦ fromBlocks (pauliFrame μ) 0 0
        (-pauliFrame μ)) w ρ M τ r Φ =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (2 * k + 2) ↦ axisTwistOp hS hfin r w ρ M
        (zero_lt_one.trans ht1) k hd τ' G Ψ l.rev).prod (b i)⟫_ℂ := by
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
  have hP : 0 < planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d (Fin.last (2 * k + 2)) -
      axisTwistChain t (2 * k + 2) d 0) := by
    have h2k : (0 : ℤ) < 2 * k + 2 := by positivity
    have ha0 : (0 : ℤ) < a := by rw [ha]; exact mul_pos h2k ht0
    rw [hlast', planeHeight_axis_mk, hg0]
    omega
  have hgap : ∀ j : Fin (2 * k + 2), planeHeight hS (axisTwistChain (S := S) t (2 * k + 2) d
      j.castSucc) + (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.castSucc) + 2 * 1 <
      planeHeight hS (axisTwistChain t (2 * k + 2) d j.succ) +
        (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.succ) := fun j ↦ by
    have := axisTwistChain_gap hd ht1 (2 * k) j
    simp only at this ⊢
    omega
  have hH : ∀ j : Fin (2 * k + 2), (planeHeight hS (axisStep (S := S) t) +
    0) = planeHeight hS (axisStep t +
      if j = Fin.last (2 * k + 1) then d else 0) + (fun _ : Unit ↦ (0 : ℤ)) ((fun _ ↦ ()) j.succ) :=
    fun j ↦ by
      simp only
      split_ifs
      · exact planeHeight_axisStep_add hS hd t
      · rw [add_zero, add_zero, add_zero]
  have hΦ' : ∀ (A : CubicalCell ((Fin 3 → ℤ) ⧸ Γ) (Fin 3) 1 → ℝ)
      (z : cocycles ℤ (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) (1 + 1)),
      Φ ((A, z) : Configuration (fun μ ↦ (QuotientAddGroup.mk' Γ) (Pi.single μ 1)) r 1) =
        (List.ofFn fun l : Fin (2 * k + 2) ↦ ExteriorAlgebra.map
          (Function.ExtendByZero.linearMap ℂ ℂ (lexMap fun a : chainBlockSite (planeHeight hS)
            axisNormal (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ↦
              (chamberProj (planeProj hSΓ) (axisTwistChain t (2 * k + 2) d l.castSucc) a.1.1,
                a.1.2)))
          ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
              (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
                (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (Ψ l D)
            else Ψ l)
            (readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
              (axisTwistChain t (2 * k + 2) d l.castSucc) 0
                (planeHeight hS (axisStep (S := S) t) + 0) (A, z)))).prod := fun A z ↦
    (hΦ A z).trans (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ by
      rw [axisTwistChain_castSucc])))
  have hbridge := chamberFunctional_eq_integral_trace_of_height (planeCylinderHom S)
    (planeProj hSΓ) hfin 1 r (fun _ : Unit ↦ (0 : ℤ)) frameGamma w ρ M τ
    (s := axisTwistChain t (2 * k + 2) d) (q := fun _ ↦ ())
    axisNormal_dvd_two (fun v ↦ planeHeight_planeCylinderHom hS v) le_rfl
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) (surjective_planeProj _) hker hπ rfl
    hgap (fun _ ↦ 1 / 4) (fun _ ↦ planeHeight hS (axisStep (S := S) t) + 0)
    (planeHeight_axisTwistChain_succ_sub hd t)
    (G := fun l ↦ (if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (Ψ l D)
        else Ψ l))
    (fun l K ↦ iteInduction (motive := fun
        (F : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1 ℝ ℤ 1 0
          (planeHeight hS (axisStep (S := S) t) + 0) →
            ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
              (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ Fin 2 → ℂ)) ↦
        Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite (planeHeight hS) axisNormal
          (Fin 2 ⊕ Fin 2) 0 (planeHeight hS (axisStep (S := S) t) + 0) ×ₗ
            Fin 2)).ExteriorAlgebra.repr (F D) K)
      (fun _ ↦ ExteriorAlgebra.measurable_repr_semilinearMap measurable_id
        (ExteriorAlgebra.map (pairMap
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ)))).toLinearMap (hΨm l) K)
      (fun _ ↦ hΨm l K))
    (G' := fun l D ↦ cast (congrArg (fun H ↦ ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS)
        axisNormal (Fin 2 ⊕ Fin 2) 0 H ×ₗ Fin 2 → ℂ)) (planeHeight_axisTwistChain_succ_sub hd t
          l).symm)
      ((if l = Fin.last (2 * k + 1) then fun D ↦ ExteriorAlgebra.map (pairMap
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))
          (diagonal fun z : chainBlockSite (planeHeight hS) axisNormal (Fin 2 ⊕ Fin 2) 0
            (planeHeight hS (axisStep (S := S) t) + 0) ↦ (G z.1.1.1 : ℂ))) (Ψ l D)
        else Ψ l)
        (slabVarCast _ hfin 1 (planeHeight_axisTwistChain_succ_sub hd t l) D)))
    (fun l D ↦ cast_heq _ _) hΦ'
  refine Eq.trans ?_ (hbridge.trans ?_)
  · rfl
  refine (integral_congr_ae (ae_of_all _ fun x ↦ trace_chainSlabIntegrand_axisTwistChain
    (hS := hS) (hfin := hfin) (r := r) (w := w) (ρ := ρ) (M := M) (k := k) (hd := hd)
    (hSΓ := hSΓ) (τ := τ) (τ' := τ') (hG := hG) (hGlow := hGlow) (hlt := hlt) (hlast := hlast)
    (ht1 := ht1) (ha := ha) (hw := hw) (hρ := hρ) (Ψ := Ψ)
    (D := fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisTwistChain t (2 * k + 2) d l.castSucc) 0 (planeHeight hS (axisTwistChain t (2 * k + 2)
        d l.succ - axisTwistChain t (2 * k + 2) d l.castSucc) + 0) x)
    (D' := fun l ↦ readSlab (planeProj hSΓ) (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 1
      (axisTwistChain t (2 * k + 2) d l.castSucc) 0 (planeHeight hS (axisStep (S := S) t) + 0) x)
    (hD := fun l ↦ slabVarCast_readSlab (planeProj hSΓ) _ hfin 1 _ _ x)
    (hX := fun l ↦ ?_))).trans ?_
  · refine (cast_heq _ _).trans (heq_of_eq ?_)
    rw [slabVarCast_readSlab]
    by_cases hl : l = Fin.last (2 * k + 1)
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
  refine (integral_trace_readSlab_eq_tsum_inner_sigma_of_step (boxReal r 0) Measure.count
    (fun _ : Unit ↦ (0 : ℤ)) (s := axisTwistChain t (2 * k + 2) d) (o := fun _ ↦ ())
    (π := planeProj hSΓ) (δ := 1) (h := planeHeight hS)
    (e := fun i ↦ planeCylinderHom S (Pi.single i 1)) (hfin := hfin)
    (surjective_planeProj _) hker hπ hP zero_le_one
    (sum_abs_planeHeightHom_single_le axisNormal_dvd_two) rfl hgap
    (fun l ↦ axisStep t + if l = Fin.last (2 * k + 1) then d else 0) (fun _ ↦ (planeHeight hS
      (axisStep (S := S) t) + 0))
    (fun l ↦ axisTwistChain_succ_sub t d l) hH
    (fun l ↦ axisTwistIntegrand hS hfin r w ρ M ht0 k hd τ' G Ψ l)
    (fun l I I' ↦ measurable_axisTwistIntegrand_slabAssemble hS hfin r w ρ M ht0 k hd τ' G
      hΨm l I I')
    ?h2 b).trans ?_
  case h2 =>
    exact fun l ↦ lintegral_axisTwistIntegrand_sq_ne_top hS hfin r w ρ M ht0 k hd τ' G hr ht1 hκ
      hCΨ hΨ l
  refine congrArg (fun T : _ →L[ℂ] _ ↦ ∑' i, ⟪b i, T (b i)⟫_ℂ)
    (congrArg List.prod (congrArg List.ofFn (funext fun l ↦ ?_)))
  unfold axisTwistOp
  rfl

end Integral

end AbelianGauge
