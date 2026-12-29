/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugePlaquette

/-!
# Local gauges at a site from the plaquettes near it

The local Coulomb gauge of `exists_local_gauge_of_norm_plaquette_le` at a site `x` reads only the
plaquettes of a box of side of order `ℓ(x)` around `x`. The forms here ask the plaquette bound
`‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` only there, as the regularity condition (3.35) of T. Bałaban, CMP 99
(1985), 389, p. 396, gives it on a domain `Ω₀` and not on the whole torus.

* `exists_local_gauge_of_norm_plaquette_le_of_near`: the local gauges from the plaquettes within
  `d (3 ⌈r₀⌉ + 8) ℓ(x)` of `x`;
* `exists_local_adjoint_gauge_of_norm_plaquette_le_of_near`: the adjoint colour gauges likewise.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

section Local

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **The local gauges at a site from the plaquettes near it**: the statement of
`exists_local_gauge_of_norm_plaquette_le` with the plaquette bound `‖U(∂p) - 1‖ ≤ ε ℓ(p)⁻²` asked at
the site `x` only for the plaquettes within `d (3 ⌈r₀⌉ + 8) ℓ(x)` of `x` (the box of the local
Coulomb gauge). -/
theorem exists_local_gauge_of_norm_plaquette_le_of_near (A : Type*) [CStarAlgebra A]
    [FiniteDimensional ℂ A] {L : ℕ} (hL : 1 ≤ L) (r₀ : ℝ) :
    ∃ ε₁ > 0, ∃ C ≥ 0, ∃ ϱ₁ : ℝ, ∃ ν₁ : ℕ, ∀ (n : ℕ) [NeZero n] (k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)), (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ν₁ * L ^ k ≤ n →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      ∀ x : ι → ZMod n, (∀ p : LatticePlaquette (ι → ZMod n) ι,
        torusDist x p.site ≤ (Fintype.card ι : ℝ) * (3 * (⌈r₀⌉₊ : ℝ) + 8) * layerScale L k Ω x →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∃ g : (ι → ZMod n) → unitary A,
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤ r₀ * layerScale L k Ω x →
          ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U l :
            unitary A) : A) - 1‖ ≤ C * ε / layerScale L k Ω x) ∧
        ∀ z, torusDist x z ≤ r₀ * layerScale L k Ω x →
          ‖divergence (Pi.single · 1) (fun l ↦ ((gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g U l : unitary A) : A)) z‖ ≤
            C * ε / layerScale L k Ω x ^ 2 := by
  classical
  set d := Fintype.card ι
  set R := ⌈r₀⌉₊
  obtain ⟨ε₀, hε₀, C₀, hC₀, h⟩ := exists_local_gauge_linkDivergence_le A (ι := ι) R
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set r₁ : ℝ := d * (3 * R + 8)
  refine ⟨min (ε₀ / L ^ 2) (1 / L ^ 2), by positivity, C₀ * L ^ 2, by positivity, 2 * r₁ * L,
    2 * (R + 2) + 4, fun n _ k Ω hΩ hsep hn U ε hε0 hε x hU ↦ ?_⟩
  set m : ℕ := L ^ layer k Ω x
  have hm : 1 ≤ m := Nat.one_le_pow _ _ (by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmR : (m : ℝ) = layerScale L k Ω x := by simp [m, layerScale]
  have hmk : m ≤ L ^ k := Nat.pow_le_pow_right (by omega) (layer_le k Ω x)
  have hk1 : 1 ≤ L ^ k := Nat.one_le_pow _ _ (by omega)
  have hn' : 2 * ((R + 2) * m) + 4 ≤ n := by nlinarith only [hn, hmk, hk1]
  have hε1 : L ^ 2 * ε ≤ ε₀ := by
    have := hε.trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hε2 : L ^ 2 * ε ≤ 1 := by
    have := hε.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hbox : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox (fun ν ↦ x ν - (((R + 2) * m : ℕ) : ZMod n)) (2 * ((R + 2) * m) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ L ^ 2 * ε / m ^ 2 := by
    intro p hp
    have h1 := torusDist_site_le_of_inCornerBox_sub hp
    have hp' : torusDist x p.site ≤ r₁ * layerScale L k Ω x := by
      rw [← hmR]
      push_cast at h1
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      simp only [r₁]
      nlinarith only [h1, hd, hm1]
    refine (hU p hp').trans ?_
    rw [hmR]
    exact div_layerScale_sq_le_of_torusDist_le hL hΩ hsep (by positivity) le_rfl hp' hε0
  obtain ⟨g, hg1, hg2⟩ := h n m hm hn' x U (L ^ 2 * ε) (by positivity) hε1 hbox
  have hx := layerScale_pos (k := k) (Ω := Ω) (by omega : 0 < L) x
  refine ⟨g, fun l hl ↦ ?_, fun z hz ↦ ?_⟩
  · have hl' : torusDist l.site x ≤ R * m + 1 := by
      rw [torusDist_comm, hmR]
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil r₀) hx.le
      linarith only [hl, this]
    refine (hg1 l hl').trans (le_of_eq ?_)
    rw [hmR]
    ring
  · have hz' : torusDist z x ≤ R * m := by
      rw [torusDist_comm, hmR]
      have := mul_le_mul_of_nonneg_right (Nat.le_ceil r₀) hx.le
      linarith only [hz, this]
    refine (hg2 z hz').trans ?_
    rw [hmR]
    have hsq : (L ^ 2 * ε) ^ 2 ≤ L ^ 2 * ε := by
      nlinarith only [hε2, mul_nonneg (sq_nonneg (L : ℝ)) hε0]
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hsq hC₀]

/-- **The adjoint colour gauges at a site from the plaquettes near it**: the statement of
`exists_local_adjoint_gauge_of_norm_plaquette_le` with the plaquette bound asked at the site `x`
only for the plaquettes within `d (3 ⌈r₀ + 1⌉ + 8) ℓ(x)` of `x`. -/
theorem exists_local_adjoint_gauge_of_norm_plaquette_le_of_near
    (A : Type*) [CStarAlgebra A]
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L : ℕ} (hL : 1 ≤ L) (r₀ : ℝ) :
    ∃ ε₁ > 0, ∃ C ≥ 0, ∃ D ≥ 0, ∃ ϱ₁ : ℝ, ∃ ν₁ : ℕ,
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      (∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ν₁ * L ^ k ≤ n →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      ∀ x : ι → ZMod n, (∀ p : LatticePlaquette (ι → ZMod n) ι,
        torusDist x p.site ≤
          (Fintype.card ι : ℝ) * (3 * (⌈r₀ + 1⌉₊ : ℝ) + 8) * layerScale L k Ω x →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∃ g : (ι → ZMod n) → unitary A,
        let Ug := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
        let R := selfAdjoint.adjointColour b τ hτ hb
        (∀ l : LatticeLink (ι → ZMod n) ι,
          torusDist x l.site ≤ (r₀ + 1) * layerScale L k Ω x →
          ‖(Ug l : A) - 1‖ ≤ C * ε / layerScale L k Ω x) ∧
        (∀ z, torusDist x z ≤ (r₀ + 1) * layerScale L k Ω x →
          ‖divergence (Pi.single · 1) (fun l ↦ (Ug l : A)) z‖ ≤
            C * ε / layerScale L k Ω x ^ 2) ∧
        (∀ l : LatticeLink (ι → ZMod n) ι,
          torusDist x l.site ≤ r₀ * layerScale L k Ω x →
          ‖(gaugeLink (R ∘ g) (R ∘ U) l :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            D * ε / layerScale L k Ω x) ∧
        ∀ z, torusDist x z ≤ r₀ * layerScale L k Ω x →
          ‖divergence (Pi.single · 1) (fun l ↦ (gaugeLink (R ∘ g) (R ∘ U) l :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) z‖ ≤
            D * ε / layerScale L k Ω x ^ 2 := by
  let : FiniteDimensional ℝ (selfAdjoint A) := b.finiteDimensional_of_finite
  let : FiniteDimensional ℂ A := selfAdjoint.finiteDimensional_of_finiteDimensional
  obtain ⟨ε₀, hε₀, C, hC, ϱ, ν, hlocal⟩ :=
    exists_local_gauge_of_norm_plaquette_le_of_near (ι := ι) A hL (r₀ + 1)
  let K := ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖
  have hK : 0 ≤ K := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  let D := K * (2 * C + (2 * Fintype.card ι + 1) * C ^ 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨min ε₀ 1, lt_min hε₀ zero_lt_one, C, hC, D, hD, ϱ, ν,
    fun n _ k Ω hΩ hsep hn U ε hε0 hε x hU ↦ ?_⟩
  obtain ⟨g, hlink, hdiv⟩ := hlocal n k Ω hΩ hsep hn U ε hε0
    (hε.trans (min_le_left _ _)) x hU
  let Ug := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U
  let R := selfAdjoint.adjointColour b τ hτ hb
  have hmap (l) : gaugeLink (R ∘ g) (R ∘ U) l = R (Ug l) := by
    exact (congrFun (map_gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) R g U) l).symm
  let m := layerScale L k Ω x
  have hm : 1 ≤ m := one_le_layerScale hL x
  have hm0 : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hε1 : ε ≤ 1 := hε.trans (min_le_right _ _)
  have hsq : (C * ε / m) ^ 2 ≤ C ^ 2 * ε / m ^ 2 := by
    rw [div_pow, mul_pow]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith only [hε0, hε1] : ε ^ 2 ≤ ε) (sq_nonneg C))
      (sq_nonneg m)
  have hmono {z} (hz : torusDist x z ≤ r₀ * m) : torusDist x z ≤ (r₀ + 1) * m := by
    linarith only [hz, hm0]
  refine ⟨g, hlink, hdiv, ?_, ?_⟩
  · intro l hl
    change _ ≤ D * ε / m
    rw [hmap]
    refine (selfAdjoint.norm_adjointColour_sub_one_le b hτ hb (Ug l)).trans ?_
    have hsmall := hlink l (hmono hl)
    have hscale : ε / m ^ 2 ≤ ε / m := div_le_div_of_nonneg_left hε0 hm0 (by nlinarith)
    have hsq' : (C * ε / m) ^ 2 ≤ C ^ 2 * (ε / m) := hsq.trans (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hscale (sq_nonneg C))
    have hbound := add_le_add (mul_le_mul_of_nonneg_left hsmall zero_le_two)
      ((pow_le_pow_left₀ (norm_nonneg _) hsmall 2).trans hsq')
    have hbound' := mul_le_mul_of_nonneg_left hbound hK
    dsimp only [D]
    calc
      _ ≤ K * (2 * (C * ε / m) + C ^ 2 * (ε / m)) := by
        exact hbound'
      _ ≤ _ := by
        have hc : C ^ 2 ≤ (2 * Fintype.card ι + 1) * C ^ 2 := by
          nlinarith only [sq_nonneg C, Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hc (div_nonneg hε0 hm0.le)) hK
        calc
          _ ≤ K * (2 * (C * ε / m) +
              ((2 * Fintype.card ι + 1) * C ^ 2) * (ε / m)) := by
            gcongr
          _ = _ := by ring
  · intro z hz
    change _ ≤ D * ε / m ^ 2
    have heq : (fun l ↦ (gaugeLink (R ∘ g) (R ∘ U) l :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) =
        fun l ↦ (R (Ug l) : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
      funext fun l ↦ congrArg Subtype.val (hmap l)
    rw [heq]
    refine (norm_divergence_adjointColour_le b τ hτ hb (Pi.single · 1) Ug z
      (α := C * ε / m) (β := C * ε / m ^ 2) ?_ (hdiv z (hmono hz))).trans ?_
    · intro μ
      refine ⟨hlink _ ?_, hlink _ (hmono hz)⟩
      have hstep := torusDist_add_single_le (M := n) (z - Pi.single μ 1) μ
      rw [sub_add_cancel, torusDist_comm] at hstep
      have hdist := (torusDist_triangle x z (z - Pi.single μ 1)).trans
        (add_le_add le_rfl hstep)
      change torusDist x (z - Pi.single μ 1) ≤ (r₀ + 1) * m
      linarith only [hdist, hz, hm]
    · have h := mul_le_mul_of_nonneg_left hsq
        (show 0 ≤ (2 : ℝ) * Fintype.card ι by positivity)
      have h' := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (2 * (C * ε / m ^ 2))) h) hK
      have hmore : 0 ≤ K * (C ^ 2 * ε / m ^ 2) := by positivity
      change K * (2 * (C * ε / m ^ 2) +
        2 * Fintype.card ι * (C * ε / m) ^ 2) ≤ D * ε / m ^ 2
      calc
        _ ≤ K * (2 * (C * ε / m ^ 2) +
            2 * Fintype.card ι * (C ^ 2 * ε / m ^ 2)) := h'
        _ ≤ K * (2 * (C * ε / m ^ 2) +
            2 * Fintype.card ι * (C ^ 2 * ε / m ^ 2)) +
            K * (C ^ 2 * ε / m ^ 2) := le_add_of_nonneg_right hmore
        _ = _ := by dsimp only [D]; ring

end Local

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_local_gauge_of_norm_plaquette_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_local_gauge_of_norm_plaquette_le_of_near

/-- info:
'LatticeGauge.Multiscale.exists_local_adjoint_gauge_of_norm_plaquette_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_local_adjoint_gauge_of_norm_plaquette_le_of_near
