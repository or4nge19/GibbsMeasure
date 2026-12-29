/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerFlatVariationalHStencil
public import GibbsMeasure.Model.LatticeGauge.RetainedLevelBondRange
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatVariationalKronecker

/-!
# Retained sources on a full observation stencil

The tower lift inserts the block volume exactly once. Moving the observation to a stencil
site costs two corner offsets and the fine graph distance. This fixes the kernel constant
before choosing the outer collar, even when the observation changes layer.
-/

@[expose] public section

open Finset Matrix SimpleGraph

universe u

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N]
  {ϱ : ℝ}

local notation "T" => towerSize L N K
local notation "X" => ι → ZMod T

/-- At a whole root, the volume-weighted data on retained rows determine the entire
line-sum vector. The identity works with any family of colour coordinates. -/
theorem map_towerFlatVariationalH_eq_mulVec_of_retainedLevelBond
    {A κ : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype κ] [DecidableEq κ]
    {Ω : ℕ → Finset (X)} (hΩ : IsDomainSequence L N K M ϱ Ω) (h0 : Ω 0 = univ)
    (o : List ι) (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (φ : κ → A →ₗ[ℂ] ℂ) (B : LevelBond (univ : Finset (X)) L K Ω × κ → ℂ)
    (hB : ∀ j b i, B (retainedLevelBond hΩ j b, i) =
      ((L : ℂ) ^ (K - (j : ℕ))) ^ Fintype.card ι * φ i (w j b))
    (l : LatticeLink (X) ι) (i : κ) :
    φ i (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w) l) =
      (flatVariationalH κ o L K Ω *ᵥ B) ⟨((l.site, l.dir), i), Or.inl (mem_univ _)⟩ := by
  rw [towerFlatVariationalH_apply hΩ o w l, mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [map_sum, map_smul, smul_eq_mul, flatVariationalH_apply_eq_ite (κ := κ),
    ite_mul, zero_mul, Fintype.sum_ite_eq]
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (retainedLevelBond_bijective hΩ h0)),
    Fintype.sum_sigma]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun b _ ↦ ?_
  simp only [Equiv.ofBijective_apply, hB]
  ring

omit [NeZero L] in
/-- Moving a layer anchor costs at most two corner offsets and the fine distance. -/
theorem Multiscale.layerDist_layerCorner_le_add_torusDist {Ω : ℕ → Finset (ι → ZMod N)}
    (hΩ : IsMultiscaleGeometry L K Ω) (x y a : ι → ZMod N) :
    layerDist (cubeWallGraph ι (ZMod N)) L K Ω (layerCorner L K Ω x) a ≤
      2 * Fintype.card ι + torusDist x y +
        layerDist (cubeWallGraph ι (ZMod N)) L K Ω (layerCorner L K Ω y) a := by
  have ht := layerDist_triangle (G := cubeWallGraph ι (ZMod N)) (k := K) (Ω := Ω)
    torus_connected (Nat.cast_nonneg L)
  have hc := layerDist_layerCorner_le hΩ.one_le hΩ.nested hΩ.block
  have hd := layerDist_le_mul_torusDist (k := K) (Ω := Ω) hΩ.one_le (z := x) (y := y)
    (m := 0) (fun _ _ ↦ Nat.zero_le _)
  rw [pow_zero, mul_one] at hd
  have hy := hc y
  rw [layerDist_comm (Nat.cast_nonneg L)] at hy
  linarith [hc x, ht (layerCorner L K Ω x) x a, ht x y a, ht y (layerCorner L K Ω y) a]

variable (ι L) in
/-- A single near or far estimate at the centre gives all three readouts of (164) at
each site in its two-step stencil. The coefficient is independent of the collar. -/
theorem exists_stencil_le_towerFlatVariationalH_of_layerDist [Nonempty ι] (hL : 2 ≤ L)
    {J : ℝ} (hJ : 0 ≤ J) :
    ∃ B ρ ϱ₀ : ℝ, 1 ≤ B ∧ 4 * Fintype.card ι ≤ B ∧ 0 ≤ ρ ∧
    ∀ {N K M : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))},
      ϱ₀ ≤ ϱ → IsDomainSequence L N K M ϱ Ω → ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
    ∀ {A : Type u} [CStarAlgebra A] [FiniteDimensional ℂ A]
      (w : (i : Fin (K + 1)) → retainedBonds L N K Ω i → A)
      (x : ι → ZMod (towerSize L N K)) {ε₀ ε₁ : ℝ}, 0 ≤ ε₀ → 0 ≤ ε₁ →
      (∀ (i : Fin (K + 1)) (b : retainedBonds L N K Ω i),
              let z := towerCorner L N K i b.1.site
              let a := if layer K Ω z = K - i then z else z + L ^ (K - (i : ℕ)) •
                (Pi.single b.1.dir 1 : ι → ZMod (towerSize L N K))
              let d := layerDist (cubeWallGraph ι (ZMod (towerSize L N K))) L K Ω
                (layerCorner L K Ω x) a
              ‖w i b‖ ≤ J * (d + 1) * ε₁ ∨ (‖w i b‖ ≤ J * (d + 1) * ε₀ ∧ ρ ≤ d)) →
      let H := ScaledSup.toFun (towerFlatVariationalH A L K N Ω o w)
      let t := max (B * ε₁) (ε₀ / 2) / 4
      let e := fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))
      let U := (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, torusDist x l.site ≤ 2 →
        ∀ σ : ℝ, (layerScale L K Ω l.site)⁻¹ ≤ L * σ →
        ‖H l‖ ≤ t * σ ∧ (∀ μ, ‖covariantGrad e 1 U H μ l‖ ≤ t * σ ^ 2) ∧
          ‖curlAdjointCurl e U 1 H l‖ ≤ t * σ ^ 3 := by
  obtain ⟨B₀, δ, ϱ₀, S, hB₀, hδ, hS, hH⟩ :=
    exists_le_quarter_mul_max_towerFlatVariationalH.{u} ι L hL
  let r : ℝ := 2 * Fintype.card ι + 2
  let J' := J * (r + 1)
  let b := 4 * ((L : ℝ) ^ 3 * B₀ * J') * S
  let ρ := 2 * (2 * b + 1) / δ
  have hr : 0 ≤ r := by unfold r; positivity
  have hj : 0 ≤ J' := by unfold J'; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have htail : b * Real.exp (-(δ / 2 * ρ)) ≤ 1 / 2 := by
    have he : δ / 2 * ρ = 2 * b + 1 := by unfold ρ; field_simp
    rw [he, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (2 * b + 1)]
  let B := max (max 1 (4 * (Fintype.card ι : ℝ))) b
  refine ⟨B, ρ + r, ϱ₀, le_max_of_le_left (le_max_left _ _),
    le_max_of_le_left (le_max_right _ _), add_nonneg hρ hr, ?_⟩
  intro N K M _ ϱ Ω hϱ hΩ o ho ho' A _ _ w x ε₀ ε₁ h₀ h₁ hw H t e U l hl σ hσ
  let a := fun (s : Σ i : Fin (K + 1), retainedBonds L N K Ω i) ↦
    let z := towerCorner L N K s.1 s.2.1.site
    if layer K Ω z = K - s.1 then z else z + L ^ (K - (s.1 : ℕ)) • e s.2.1.dir
  let D := fun y s ↦ layerDist (cubeWallGraph ι (ZMod (towerSize L N K))) L K Ω
    (layerCorner L K Ω y) (a s)
  let inner := fun (s : Σ i : Fin (K + 1), retainedBonds L N K Ω i) ↦
     ‖w s.1 s.2‖ ≤ J * (D x s + 1) * ε₁
  have shift (s) : D x s ≤ r + D l.site s := by
    have h := layerDist_layerCorner_le_add_torusDist hΩ.isMultiscaleGeometry x l.site (a s)
    exact h.trans (add_le_add_left (add_le_add_right hl _) _)
  have grow (s) {ε : ℝ} (hε : 0 ≤ ε) :
      J * (D x s + 1) * ε ≤ J' * 1 * (D l.site s + 1) * ε := by
    rw [mul_one, show J' = J * (r + 1) from rfl, mul_assoc J (r + 1)]
    have hn : 0 ≤ D l.site s := layerDist_nonneg (Nat.cast_nonneg L) _ _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by nlinarith [shift s]) hJ) hε
  have ho₂ (s) (hs : ¬ inner s) :
      ‖w s.1 s.2‖ ≤ J' * 1 * (D l.site s + 1) * ε₀ ∧ ρ ≤ D l.site s := by
    have h : ‖w s.1 s.2‖ ≤ J * (D x s + 1) * ε₀ ∧ ρ + r ≤ D x s :=
      (hw s.1 s.2).resolve_left hs
    exact ⟨h.1.trans (grow s h₀), by linarith [shift s, h.2]⟩
  have hc := hH ϱ hϱ N K M Ω hΩ o ho ho' A w l.site (D l.site) (fun _ ↦ rfl)
    inner ((L : ℝ) ^ 3) J' ρ 1 ε₀ ε₁ b (by positivity) hj zero_le_one h₀ h₁
    (fun s hs ↦ LE.le.trans hs (grow s h₁)) ho₂ rfl htail l.dir
  have hm : 0 ≤ max (b * ε₁) (ε₀ / 2) := le_max_of_le_left (by positivity)
  have hLp : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site
  have step {p : ℕ} (hp : p ≤ 3) {v : ℝ}
      (hv : (L : ℝ) ^ 3 * v ≤ 1 / 4 * 1 * max (b * ε₁) (ε₀ / 2) *
        (layerScale L K Ω l.site ^ p)⁻¹) : v ≤ t * σ ^ p := by
    have hs : 0 ≤ σ :=
      (pos_of_mul_pos_right ((inv_pos.mpr hℓ).trans_le hσ) (Nat.cast_nonneg L)).le
    apply (le_div_four_mul_pow_of_pow_three_mul_le hp hLp hm hℓ hσ hv).trans
    unfold t
    gcongr
    exact le_max_right _ _
  refine ⟨?_, fun μ ↦ step (by decide : 2 ≤ 3) (hc μ).2.1, step le_rfl (hc l.dir).2.2⟩
  simpa only [pow_one] using step (by decide : 1 ≤ 3)
    (v := ‖H l‖) (by rw [pow_one]; exact (hc l.dir).1)

end LatticeGauge
