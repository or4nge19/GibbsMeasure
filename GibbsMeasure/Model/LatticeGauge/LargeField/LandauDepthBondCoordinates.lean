/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauDepthFibre
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsJet

/-!
# The Wilson equation in bond coordinates of a real colour space

The columns are elementary fields in the given basis. Reconstructing the
derivative from the retained rows of the level matrix removes exactly one
cell volume. This works also for a proper colour space, without extending
its basis to the ambient algebra.
-/

@[expose] public section

open Finset Filter Topology Matrix Complex ScaledSup

namespace LatticeGauge.LargeField

open Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [FiniteDimensional ℂ A] [Nontrivial A] [Fintype κ]
  {L : ℕ} [NeZero L]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- The equation on every complex vector of the kernel of the sum-normalised
bond matrix. On real inputs the chart must preserve the colour space and
straighten the retained constraint locally at the point being tested. -/
theorem exists_star_dotProduct_wilsonActionC_eq_zero_of_colour
    {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (hL : 2 ≤ L) :
    ∃ ν : ℕ, ∃ ϱ₀ : ℝ, ∃ ε > 0, ∃ a > 0,
    ∀ {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
    ν ≤ N → ϱ₀ ≤ ϱ → IsDomainSequence L N K Mc ϱ Ω →
    let X := ι → ZMod (towerSize L N K)
    let Y := FineField ι A L N K
    let I := (X × ι) × κ
    let J := LevelBond (univ : Finset X) L K Ω × κ
    let e := fun c : I ↦ Pi.single (⟨c.1.1, c.1.2⟩ : LatticeLink X ι)
      (⟨(b c.2 : A), h𝔤 (b c.2).2⟩ : selfAdjoint A)
    ∀ W : LatticeLink X ι → unitary A,
    (∀ p : LatticePlaquette X ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        ε / layerScale L K Ω p.site ^ 2) →
    ∀ hQ : ∀ i c l, (towerBlockSumAverage contourFamily W i (e c) l : A) ∈ 𝔤,
    let q := fun i c l ↦ (⟨_, hQ i c l⟩ : 𝔤)
    let P : Matrix J I ℂ := Matrix.of fun r c ↦
      let i := K - r.1.1.1.1
      let l := LatticeLink.mk (towerIndex L N K i r.1.1.1.2) r.1.1.2
      ((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) * b.repr (q i c l) r.2 : ℝ)
    let C := {y : Y | ∀ l, (y l : A) ∈ 𝔤}
    let data := fun (y : Y) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) ↦
      towerNewCoord contourFamily W i y l.1
    ∀ {T : Type*} [Fintype T] (S : ScaledSupData ℂ (LatticeLink X ι) T A),
    let Φ := fun z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (toFun z)
    let Q := fderiv ℂ Φ 0
    ∀ (χ : ScaledSup S → ScaledSup S) (x : ScaledSup S),
    DifferentiableAt ℂ χ x → (∀ l, toFun x l ∈ 𝔤) →
    (∀ᶠ u in 𝓝 x, (∀ l, toFun u l ∈ 𝔤) → (∀ l, toFun (χ u) l ∈ 𝔤) ∧ Φ (χ u) = Q u) →
    ∀ y : Y, toFun (χ x) = (fun l ↦ (y l : A)) →
    (∀ l, layerScale L K Ω l.site * ‖(y l : A)‖ < a) →
    (∀ i l, (data y i l : A) = Q x i l) ∧
    ∀ (τ : A →L[ℂ] ℂ), (∀ u, τ (star u) = star (τ u)) →
    IsCriticalConfiguration id (fun w ↦ plaquetteAction (Pi.single · 1)
      (reCLM ∘L τ.restrictScalars ℝ) univ (twistField W w)) data C (data y) y →
    ∀ {B : Type*} [Fintype B] (M : Matrix I I ℂ) (D : Matrix I B ℂ)
      (R : Matrix B B ℂ) (U : Matrix J J ℂ) (z : I → ℂ), R *ᵥ (Dᴴ *ᵥ z) = 0 →
    let F := fun w ↦ weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W (toFun (χ w))
    let f := fun c : I ↦ fderiv ℂ F x
      (ofFun S (Pi.single ⟨c.1.1, c.1.2⟩ (b c.2 : A))) - (M *ᵥ z) c
    ∀ d, P *ᵥ d = 0 → star d ⬝ᵥ ((M + D * R * Dᴴ + Pᴴ * U * P) *ᵥ z + f) = 0 := by
  classical
  obtain ⟨ν, ϱ₀, ε, hε, a, ha, H⟩ :=
    exists_star_dotProduct_wilsonActionC_eq_zero_of_retained (ι := ι) A hL
  obtain ⟨δ, hδ, ν', ϱ', H'⟩ :=
    exists_fderiv_structureNewCoordC_eq_towerBlockSumAverage_of_layer (ι := ι) (A := A) hL
  refine ⟨max ν ν', max ϱ₀ ϱ', min ε δ, lt_min hε hδ, a, ha, ?_⟩
  intro N K Mc _ ϱ Ω hN hϱ hΩ X Y I J e W hW hQ q P C data T _ S Φ Q χ x hχ hx he y hy hs
  obtain ⟨hdata, eqn⟩ := H (le_of_max_le_left hN) (le_of_max_le_left hϱ) hΩ W
    (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    𝔤 h𝔤 y hs
  have hxy := (he.self_of_nhds hx).2
  change structureNewCoordC _ W _ (toFun (χ x)) = Q x at hxy
  rw [hy] at hxy
  refine ⟨fun i l ↦ (hdata i l).trans (congrFun (congrFun hxy i) l), ?_⟩
  intro τ hτ hc B _ M D R U z hz
  let w := fun c : I ↦ ofFun S fun l ↦ (e c l : A)
  let v : (I → ℂ) →ₗ[ℂ] ScaledSup S :=
    { toFun := fun d ↦ ∑ c, d c • w c
      map_add' := by intros; simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum,
        RingHom.id_apply] }
  have hw (c : I) : v (Pi.single c 1) = ofFun S (Pi.single ⟨c.1.1, c.1.2⟩ (b c.2 : A)) := by
    have hu : v (Pi.single c 1) = w c := by
      change ∑ j, (Pi.single c (1 : ℂ) : I → ℂ) j • w j = w c
      rw [sum_eq_single c]
      · simp
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_smul]
      · simp
    rw [hu]
    apply (ScaledSup.equiv S).injective
    funext l
    simp [w, e, Pi.single_apply, apply_ite Subtype.val]
  have hP : P.map (starRingEnd ℂ) = P := by
    ext r c
    simp [P]
  have hcol (c : I) (i : Fin (K + 1)) (l : ↥(retainedBonds L N K Ω i)) :
      Q (w c) i l = (q i c l.1 : A) := by
    have h := H' N K Mc (le_of_max_le_right hN) ϱ Ω hΩ (le_of_max_le_right hϱ)
      W (min ε δ) (le_min hε.le hδ.le) (min_le_right _ _) hW T S (w c)
    change Q (w c) = _ at h
    rw [h]
    simp only [w, toFun_ofFun, selfAdjoint.realPart_coe, selfAdjoint.imaginaryPart_coe,
      ← Pi.zero_def, map_zero, Pi.zero_apply, ZeroMemClass.coe_zero, smul_zero, add_zero]
    rfl
  have hv (d : I → ℂ) (hd : P *ᵥ d = 0) (hr : star d = d) :
      (∀ l, toFun (v d) l ∈ 𝔤) ∧ Q (v d) = 0 := by
    constructor
    · intro l
      change ScaledSup.equiv S (∑ c, d c • w c) l ∈ 𝔤
      rw [map_sum, Finset.sum_apply]
      refine 𝔤.sum_mem fun c _ ↦ ?_
      rw [map_smul, Pi.smul_apply]
      have hreal : ((d c).re : ℂ) = d c :=
        Complex.conj_eq_iff_re.mp (congrFun hr c)
      rw [← hreal, Complex.coe_smul]
      apply 𝔤.smul_mem
      change (e c l : A) ∈ 𝔤
      unfold e
      rw [Pi.single_apply]
      split
      · exact (b c.2).2
      · exact 𝔤.zero_mem
    · funext i l
      let t := (L : ℂ) ^ (Fintype.card ι * (K - (i : ℕ)))
      have ht : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne L))
      have hrow (c : I) (j : κ) :
          P (retainedLevelBond hΩ i l, j) c = t * (b.repr (q i c l.1) j : ℂ) := by
        have hi := Nat.le_of_lt_succ i.2
        let g (m : ℕ) := (b.repr (q m c
          ⟨towerIndex L N K m (towerCorner L N K i l.1.site), l.1.dir⟩) j : ℂ)
        have hg := congrArg g (Nat.sub_sub_self hi)
        simpa only [P, of_apply, retainedLevelBond, t, g, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_natCast, towerIndex_towerCorner hi] using
          congrArg (t * ·) hg
      have hcoord (j : κ) : ∑ c, d c * (b.repr (q i c l.1) j : ℂ) = 0 := by
        apply mul_left_cancel₀ ht
        rw [mul_zero, mul_sum]
        refine Eq.trans ?_ (congrFun hd (retainedLevelBond hΩ i l, j))
        rw [mulVec, dotProduct]
        exact sum_congr rfl fun c _ ↦ by rw [hrow]; ring
      have hsum (c : I) : (q i c l.1 : A) =
          ∑ j, (b.repr (q i c l.1) j : ℂ) • (b j : A) := by
        simpa only [Complex.coe_smul, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
          using congrArg (fun u : 𝔤 ↦ (u : A)) (b.sum_repr (q i c l.1)).symm
      change Q (∑ c, d c • w c) i l = 0
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, hcol, hsum,
        smul_sum, ← mul_smul]
      rw [sum_comm]
      exact sum_eq_zero fun j _ ↦ by rw [← sum_smul, hcoord, zero_smul]
  have hd := (ScaledSup.equiv S).differentiableAt.comp x hχ
  have h := eqn τ hτ hc (ScaledSup.equiv S).toLinearEquiv.toLinearMap
    (fun u ↦ toFun (χ u)) x Q.toLinearMap hd hy hx he v P
    (fun d hd ↦ by rw [mulVec_star_of_map_starRingEnd_eq hP, hd, star_zero])
    hv M D R U z hz
  simpa only [hw] using h

end LatticeGauge.LargeField
