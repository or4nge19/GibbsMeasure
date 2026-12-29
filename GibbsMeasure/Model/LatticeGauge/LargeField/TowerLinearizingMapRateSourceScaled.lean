/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapRateSource

/-!
# CMP 102b (73) for every chart on every scaled space of the fields

T. Bałaban, CMP 102 (1985) 277, (73) (Proposition 3, PDF p. 289), with the premise of the chart
on the space in which the print solves the variational problem at a background: (19), PDF p. 281,
bounds the fluctuation `A` by `|A| < ε₂ (Lʲη)⁻¹`, `|∇_{U₀} A| < ε₂ (Lʲη)⁻²` (the COVARIANT gradient
relative to `U₀`) and `|D*_{U₀} D_{U₀} A|, |Δ_{U₀} A| < ε₂ (Lʲη)⁻³` on `Ω_j`. Said first: the
statements of `norm_fderiv_linearizingMap_single_le_of_rate_of_source` and of its two inputs with
the flat layered space replaced by `ScaledSup S` for EVERY scaling `S` of the fields on the links
and the plaquettes of the finest torus of the tower; REDUCTIONS, premises named first and unpacked
on `ScaledSup S`. The flat statements are the instances at `S = layerCurlScaling`. At
`S = covariantCurlScaling (Pi.single · 1) U₀ ℓ⁻¹` the space carries the link bound and the
covariant curl (the antisymmetric part of the covariant gradient) at the scale of the site; it does
NOT carry the full covariant gradient nor the two third-order bounds of (19). The torus of the tower
carries the domain sequence; the print's operators are on `Ω₀` with Dirichlet conditions. The
premises T1, T2 on the covariant space at a background other than `1` are cited nowhere here.

* `norm_fderiv_sub_apply_le_scaledSup`: the kernel bound of the derivative difference in layered
  units from the link form of (72) on `ScaledSup S`;
* `norm_fderiv_sub_apply_le_of_towerCone_scaledSup`: the same with the cone of the row;
* `exists_layerRescale_scaledSup`: the layered coordinates `v ↦ ℓ⁻¹ v` onto `ScaledSup S`;
* `norm_fderiv_linearizingMap_single_le_of_rate_of_source_scaledSup`: (73) for every chart and
  every source `H` on `ScaledSup S`.
-/

@[expose] public section

open Complex Metric Finset NormedSpace Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

local notation "𝕋 " n => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

variable {N K Mc : ℕ} [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
  {S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (LatticePlaquette (ι → ZMod (towerSize L N K)) ι) A}

/-- Said first: a REDUCTION, the premise `hΦ` named first: the link form of CMP 102b (72), PDF
p. 288, on `ScaledSup S` (the inequality of `IsLayeredLinkAveraging` with the ball and the norm of
`ScaledSup S`), and the locality of the rows off a cone. **The kernel bound of the derivative
difference in layered units on every scaled space**: for `z` in the ball of radius `ρ` of
`ScaledSup S` and every field `w`, `‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`,
`q(l) = (2 d L^{(K-j) d})⁻¹ 1[l ∈ cone j c]`; at `S = layerCurlScaling` this is
`IsLayeredLinkAveraging.norm_fderiv_sub_apply_le`. -/
theorem norm_fderiv_sub_apply_le_scaledSup [Nonempty ι]
    {Φ : ScaledSup S → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {ρ C : ℝ} (hΦ : ∀ z ∈ ball (0 : ScaledSup S) ρ, ∀ (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ‖fderiv ℂ Φ z (ScaledSup.ofFun S (Pi.single l u)) j c -
          fderiv ℂ Φ 0 (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
        C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) /
          (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) * ‖u‖) (hC : 0 ≤ C)
    (cone : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι))
    (hloc : ∀ (z : ScaledSup S) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      l ∉ cone j c → fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    (hscale : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), l ∈ cone j c →
      (Multiscale.layerScale L K Ω l.site)⁻¹ ≤ L * levelSpacing L (K - j))
    {z : ScaledSup S} (hz : z ∈ ball 0 ρ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖(fderiv ℂ Φ z - fderiv ℂ Φ 0) (ScaledSup.ofFun _ fun l ↦
        (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
      2 * Fintype.card ι * L * C * ‖z‖ *
        ∑ l, (if l ∈ cone j c then
          (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
          ‖w l‖ := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨s, hs⟩ : ∃ s : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℂ,
      ∀ l, s l = (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) := ⟨_, fun _ ↦ rfl⟩
  have hfun : (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) =
      fun l ↦ s l • w l := funext fun l ↦ by rw [hs]
  let e : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →+
      ScaledSup S :=
    { toFun := ScaledSup.ofFun _, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsum : ScaledSup.ofFun S (fun l ↦ s l • w l) =
      ∑ l, ScaledSup.ofFun S (Pi.single l (s l • w l)) := by
    have h := map_sum e (fun l ↦ Pi.single l (s l • w l)) univ
    rw [univ_sum_single] at h
    exact h
  rw [hfun, hsum, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ ↦ ?_
  by_cases hl : l ∈ cone j c
  · rw [ite_eq_left hl]
    have h1 := hΦ z hz j c l (s l • w l)
    have hP : (fderiv ℂ Φ z - fderiv ℂ Φ 0)
        (ScaledSup.ofFun S (Pi.single l (s l • w l))) j c =
        fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c -
          fderiv ℂ Φ 0 (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c := rfl
    rw [hP]
    refine h1.trans ?_
    have hℓ : 0 ≤ (Multiscale.layerScale L K Ω l.site)⁻¹ :=
      inv_nonneg.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le
    have hsw : ‖s l • w l‖ = (Multiscale.layerScale L K Ω l.site)⁻¹ * ‖w l‖ := by
      rw [norm_smul, hs, Complex.norm_real, Real.norm_of_nonneg hℓ]
    have hsc := hscale j c l hl
    rw [levelSpacing] at hsc
    have hpos : 0 ≤ C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) /
        (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) := by positivity
    rw [hsw]
    calc C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) *
          ((Multiscale.layerScale L K Ω l.site)⁻¹ * ‖w l‖)
        ≤ C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) / (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) *
          ((L * ((L : ℝ) ^ (K - (j : ℕ)))⁻¹) * ‖w l‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsc (norm_nonneg _)) hpos
      _ = 2 * Fintype.card ι * L * C * ‖z‖ *
          ((2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ * ‖w l‖) := by
        have hd0 : (Fintype.card ι : ℝ) ≠ 0 := hd.ne'
        have hL0' : (L : ℝ) ≠ 0 := hL0.ne'
        field_simp
        try ring
  · rw [ite_eq_right hl, zero_mul, mul_zero]
    have h0 : (fderiv ℂ Φ z - fderiv ℂ Φ 0)
        (ScaledSup.ofFun S (Pi.single l (s l • w l))) j c = 0 := by
      change fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c -
        fderiv ℂ Φ 0 (ScaledSup.ofFun _ (Pi.single l (s l • w l))) j c = 0
      rw [hloc z j c l _ hl, hloc 0 j c l _ hl, sub_zero]
    rw [h0, norm_zero]

/-- Said first: a REDUCTION, the premises named first: the link form of CMP 102b (72), PDF p. 288,
on `ScaledSup S` (`hT`) and the locality of the rows on the cone of their link (`hloc`). **The
kernel bound `hC′` on every scaled space**: on a domain sequence with separation
`(d (d + 3) + 2) L ≤ ϱ`, at every `z` of the ball of radius `ρ` of `ScaledSup S`, for every field
`w` and row `(j, c)`, `‖(Φ′(z) − Φ′(0)) (ℓ⁻¹ w) (j, c)‖ ≤ 2 d L C ‖z‖ Σ_l q(l) ‖w l‖`, `q(l) =
(2 d L^{(K-j) d})⁻¹` on the cone of `c` and `0` off it; at `S = layerCurlScaling` this is
`IsLayeredLinkAveraging.norm_fderiv_sub_apply_le_of_towerCone`. -/
theorem norm_fderiv_sub_apply_le_of_towerCone_scaledSup [Nonempty ι]
    (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    {Φ : ScaledSup S → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {ρ C : ℝ} (hT : ∀ z ∈ ball (0 : ScaledSup S) ρ, ∀ (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ‖fderiv ℂ Φ z (ScaledSup.ofFun S (Pi.single l u)) j c -
          fderiv ℂ Φ 0 (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
        C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) /
          (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) * ‖u‖) (hC : 0 ≤ C)
    (hloc : ∀ (z : ScaledSup S) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ¬ ((towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    {z : ScaledSup S} (hz : z ∈ ball 0 ρ)
    (w : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖(fderiv ℂ Φ z - fderiv ℂ Φ 0) (ScaledSup.ofFun _ fun l ↦
        (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l) j c‖ ≤
      2 * Fintype.card ι * L * C * ‖z‖ *
        ∑ l, (if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                  (towerIndex L N K j l.site = c.1.site ∨
                    towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
                  (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
                    towerIndex L N K j (l.site + Pi.single l.dir 1) =
                      c.1.site + Pi.single c.1.dir 1)) then
          (2 * Fintype.card ι * (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι))⁻¹ else 0) *
          ‖w l‖ := by
  obtain ⟨cone, hcone⟩ : ∃ cone : (j : Fin (K + 1)) → retainedBonds L N K Ω j →
      Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι), ∀ j c, cone j c =
        univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          (towerIndex L N K j l.site = c.1.site ∨
            towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
          (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hloc' : ∀ (z' : ScaledSup S) (j' : Fin (K + 1))
      (c' : retainedBonds L N K Ω j') (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      l ∉ cone j' c' → fderiv ℂ Φ z' (ScaledSup.ofFun _ (Pi.single l u)) j' c' = 0 := by
    intro z' j' c' l u hl
    refine hloc z' j' c' l u fun h ↦ hl ?_
    rw [hcone, mem_filter]
    exact ⟨mem_univ _, h⟩
  have hscale : ∀ (j' : Fin (K + 1)) (c' : retainedBonds L N K Ω j')
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι), l ∈ cone j' c' →
      (Multiscale.layerScale L K Ω l.site)⁻¹ ≤ L * levelSpacing L (K - j') := by
    intro j' c' l hl
    rw [hcone, mem_filter] at hl
    exact layerScale_inv_le_of_mem_cone hΩ hϱ j'.is_le (mem_retainedBonds.1 c'.2).1 hl.2.1
  have key := norm_fderiv_sub_apply_le_scaledSup hT hC cone hloc' hscale hz w j c
  rw [hcone] at key
  exact key

variable (A Ω S) in
/-- **The layered coordinates on every scaled space**: the continuous linear equivalence
`v ↦ ℓ⁻¹ v` (`ℓ = layerScale`) from the fine fields onto `ScaledSup S`, with inverse `Z ↦ ℓ Z`;
at `S = layerCurlScaling` this is `exists_layerRescale`. -/
theorem exists_layerRescale_scaledSup [FiniteDimensional ℂ A] :
    ∃ e : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ≃L[ℂ]
        ScaledSup S,
      (∀ v, e v = ScaledSup.ofFun _ fun l ↦
        (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l) ∧
      ∀ Z l, e.symm Z l =
        ((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun Z l := by
  have hne : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (Multiscale.layerScale L K Ω l.site : ℝ) ≠ 0 := fun l ↦
    (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).ne'
  let e₀ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ≃ₗ[ℂ]
      ScaledSup S :=
    { toFun := fun v ↦ ScaledSup.ofFun _ fun l ↦
        (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l
      invFun := fun Z l ↦ ((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun Z l
      map_add' := fun v w ↦ by
        change (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • (v l + w l)) =
          fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l +
            (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • w l
        funext l
        rw [smul_add]
      map_smul' := fun a v ↦ by
        change (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • (a • v l)) =
          fun l ↦ a • ((((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l)
        funext l
        rw [smul_comm]
      left_inv := fun v ↦ by
        funext l
        change ((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
          ((((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) • v l) = v l
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hne l), Complex.ofReal_one,
          one_smul]
      right_inv := fun Z ↦ by
        change (fun l ↦ (((Multiscale.layerScale L K Ω l.site)⁻¹ : ℝ) : ℂ) •
          (((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • ScaledSup.toFun Z l)) =
            ScaledSup.toFun Z
        funext l
        rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (hne l), Complex.ofReal_one,
          one_smul] }
  exact ⟨e₀.toContinuousLinearEquiv, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Said first: a REDUCTION, premises named first: T2, the link form of CMP 102b (72), PDF p. 288,
on `ScaledSup S` (`hT`); T1 UNPACKED on `ScaledSup S` (the chart `Φ` holomorphic and bounded by
`M` on the ball of radius `ρc` of `ScaledSup S`, `Φ 0 = 0`, `Φ′(0) H = 1`, `‖H‖ ≤ η`: the first
clause of (45) and the first bound of (46), PDF p. 285, in the norm of `S`); the locality of the
rows (`hloc`); the kernel bound of `H` in layered units (`hH`, the bound used inside (69), PDF
p. 288, pointwise and independent of `S`). `S` is every scaling of the fields of the finest torus;
at `S = covariantCurlScaling (Pi.single · 1) U₀ ℓ⁻¹` T1 is the chart premise on the space of the
fluctuation with the covariant curl relative to `U₀` (CMP 102b (19), PDF p. 281: the link bound
and the antisymmetric part of the covariant gradient; NOT the full covariant gradient, NOT the
third-order bounds); no instance of T1 or T2 on that space at a background other than `1` is
cited. WEAKER THAN THE PRINT, as in `norm_fderiv_linearizingMap_single_le_of_rate_of_source`: one
tower, the chart constants bound after it; the rate `δ` and the gap `g` in the place of `½ δ₀`;
the bound below in the place of `O(1) C₃ ε₃ (Lʲη)^{-d+1} e^{-½ δ₀ d(c₋, y)}`; `H` a binder, the
second clause of (45) not among the premises. **CMP 102b (73) on every scaled space**: for
`‖A′‖ < a` in the norm of `S` and `D = linearizingMap (Φ - Φ′(0)) H`,
`‖D′(A′) (δ_l u) (j, c)‖ ≤ 4 L C e^{δ r₀} ‖A′‖ ℓ(l)^{1-d} e^{-δ D(c₋, l̄)} ‖u‖`,
`r₀ = 2 (d + 1) L + d`. The flat statement is the instance `S = layerCurlScaling`. -/
theorem norm_fderiv_linearizingMap_single_le_of_rate_of_source_scaledSup [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    {Φ : ScaledSup S → (j : Fin (K + 1)) →
      retainedBonds L N K Ω j → A}
    {H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
      ScaledSup S}
    {ρT C ρc M η B₀ δ g a : ℝ}
    (hT : ∀ z ∈ ball (0 : ScaledSup S) ρT, ∀ (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ‖fderiv ℂ Φ z (ScaledSup.ofFun S (Pi.single l u)) j c -
          fderiv ℂ Φ 0 (ScaledSup.ofFun S (Pi.single l u)) j c‖ ≤
        C * ‖z‖ * ((L : ℝ) ^ (K - (j : ℕ)) /
          (L : ℝ) ^ ((K - (j : ℕ)) * Fintype.card ι)) * ‖u‖) (hC : 0 ≤ C)
    (hρc : 0 < ρc) (han : AnalyticOnNhd ℂ Φ (ball 0 ρc))
    (hMb : ∀ z ∈ ball (0 : ScaledSup S) ρc, ‖Φ z‖ ≤ M) (h0Φ : Φ 0 = 0)
    (hHΦ : ∀ w, fderiv ℂ Φ 0 (H w) = w) (hHη : ‖H‖ ≤ η)
    (hloc : ∀ (z : ScaledSup S) (j : Fin (K + 1))
      (c : retainedBonds L N K Ω j) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ¬ ((towerIndex L N K j l.site = c.1.site ∨
          towerIndex L N K j l.site = c.1.site + Pi.single c.1.dir 1) ∧
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1)) →
      fderiv ℂ Φ z (ScaledSup.ofFun _ (Pi.single l u)) j c = 0)
    (hB₀ : 0 ≤ B₀) (hδ : 0 ≤ δ) (hg : 0 < g)
    (hH : ∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) •
          ScaledSup.toFun (H fun j b ↦ X ⟨j, b⟩) l‖ ≤
        B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          Real.exp (-((δ + g) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
              (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
                towerCorner L N K p.1 p.2.1.site
              else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
                (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖)
    (hϱ1 : 1 < ϱ) (hϱ' : ((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L ≤ ϱ)
    (hϱR : 2 * (2 * ((Fintype.card ι : ℝ) + 1)) * L ≤ ϱ)
    (hθg : Real.log L / (ϱ - 1) ≤ g / 2)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1))
    (ha1 : a ≤ min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))
    (ha2 : 2 * (24 * M / ρc ^ 2) * η * a ≤ 1) (ha3 : 2 * a ≤ ρT) (ha4 : 2 * a ≤ ρc)
    (ha5 : 2 * Fintype.card ι * L * C * (2 * a) *
        Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        (B₀ * L * (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4))))) ≤ 1 / 2)
    {A' : ScaledSup S} (hA' : ‖A'‖ < a)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A) (j : Fin (K + 1))
    (c : retainedBonds L N K Ω j) :
    ‖fderiv ℂ (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H)
        A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      4 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι)) *
        ‖A'‖ * (Multiscale.layerScale L K Ω l.site /
          Multiscale.layerScale L K Ω l.site ^ Fintype.card ι) *
        Real.exp (-(δ * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
          (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
          (Multiscale.layerCorner L K Ω l.site))) * ‖u‖ := by
  obtain ⟨Sg, hS⟩ : ∃ Sg : ℝ, Sg =
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (g / 2)) *
          Multiscale.layerSumConst (Fintype.card ι) L (g / 2 / 4)))) := ⟨_, rfl⟩
  rw [← hS] at ha5
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, r₀ = 2 * ((Fintype.card ι : ℝ) + 1) * L + Fintype.card ι :=
    ⟨_, rfl⟩
  rw [← hr₀] at ha5 ⊢
  set D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H with hDdef
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hM : 0 ≤ M := (norm_nonneg _).trans (hMb 0 (mem_ball_self hρc))
  have hη : 0 ≤ η := (norm_nonneg _).trans hHη
  have hK0 : 0 ≤ 24 * M / ρc ^ 2 := by have := hρc; positivity
  obtain ⟨hDan, hDB⟩ := linearizingMap_spec_of_fderiv H hρc han hMb h0Φ hHΦ hHη
  have hDan' : AnalyticOnNhd ℂ D
      (ball 0 (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1)))) := hDan
  have hA'b : A' ∈ ball (0 : ScaledSup S)
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))) :=
    mem_ball_zero_iff.2 (hA'.trans_le ha1)
  have hDle : ‖D A'‖ ≤ 2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2 := (hDB A' hA'b).2.1
  -- the point `z = A′ − H D(A′)` of the derivative of the chart
  have hz : ‖A' - H (D A')‖ ≤ 2 * ‖A'‖ := by
    have h1 := norm_sub_le A' (H (D A'))
    have h2 := H.le_opNorm (D A')
    have h3 : ‖H‖ * ‖D A'‖ ≤ η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) :=
      mul_le_mul hHη hDle (norm_nonneg _) hη
    have hA0 := norm_nonneg A'
    have h4 : 2 * (24 * M / ρc ^ 2) * η * ‖A'‖ ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left hA'.le (by positivity)) ha2
    have h5 : η * (2 * (24 * M / ρc ^ 2) * ‖A'‖ ^ 2) ≤ ‖A'‖ := by nlinarith
    linarith
  have hza : ‖A' - H (D A')‖ ≤ 2 * a := hz.trans (by linarith)
  have hzT : A' - H (D A') ∈ ball (0 : ScaledSup S) ρT :=
    mem_ball_zero_iff.2 (by linarith)
  have hzc : A' - H (D A') ∈ ball (0 : ScaledSup S) ρc :=
    mem_ball_zero_iff.2 (by linarith)
  have hΦz : DifferentiableAt ℂ Φ (A' - H (D A')) :=
    (han _ hzc).differentiableAt
  -- the fixed-point identity (49) for the nonlinear part
  have hfix : ∀ B ∈ ball (0 : ScaledSup S)
      (min (ρc / 8) (1 / (4 * (24 * M / ρc ^ 2) * η + 1))),
      D B = (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (B - H (D B)) := by
    intro B hB
    have h1 : Φ (B - H (D B)) = fderiv ℂ Φ 0 B := (hDB B hB).1
    change _ = Φ (B - H (D B)) - fderiv ℂ Φ 0 (B - H (D B))
    rw [h1, map_sub, hHΦ, sub_sub_cancel]
  -- coordinates
  obtain ⟨e₁, he₁, he₁'⟩ := exists_layerRescale_scaledSup A Ω S
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : ((Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ≃L[ℂ]
      ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A),
      (∀ X, e₂ X = fun j b ↦ X ⟨j, b⟩) ∧ ∀ Y p, e₂.symm Y p = Y p.1 p.2 :=
    ⟨(LinearEquiv.piCurry ℂ fun (j : Fin (K + 1)) (_ : retainedBonds L N K Ω j) ↦
      A).toContinuousLinearEquiv, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  -- the weights of the averaging
  obtain ⟨q, hq⟩ : ∃ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ, ∀ p l, q p l =
        if l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          (towerIndex L N K p.1 l.site = p.2.1.site ∨
            towerIndex L N K p.1 l.site = p.2.1.site + Pi.single p.2.1.dir 1) ∧
          (towerIndex L N K p.1 (l.site + Pi.single l.dir 1) = p.2.1.site ∨
            towerIndex L N K p.1 (l.site + Pi.single l.dir 1) =
              p.2.1.site + Pi.single p.2.1.dir 1)) then
          (2 * Fintype.card ι * (L : ℝ) ^ ((K - (p.1 : ℕ)) * Fintype.card ι))⁻¹
        else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hq0 : ∀ p l, 0 ≤ q p l := fun p l ↦ by
    rw [hq]
    split_ifs
    · positivity
    · exact le_rfl
  have hq1 : ∀ p, ∑ l, q p l ≤ 1 := fun p ↦ by
    simp only [hq]
    refine sum_ite_inv_le_one _ (by positivity) ?_
    rw [filter_mem_eq_inter, univ_inter]
    exact card_filter_towerCone_le p.1.is_le p.2.1
  have hqr : ∀ p l, q p l ≠ 0 →
      Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site) ≤ r₀ := by
    intro p l hql
    rw [hq] at hql
    have hl : l ∈ (univ.filter fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        (towerIndex L N K p.1 l.site = p.2.1.site ∨
            towerIndex L N K p.1 l.site = p.2.1.site + Pi.single p.2.1.dir 1) ∧
          (towerIndex L N K p.1 (l.site + Pi.single l.dir 1) = p.2.1.site ∨
            towerIndex L N K p.1 (l.site + Pi.single l.dir 1) =
              p.2.1.site + Pi.single p.2.1.dir 1)) := by
      by_contra h
      exact hql (ite_eq_right h)
    rw [mem_filter] at hl
    rw [hr₀]
    exact layerDist_anchor_layerCorner_le_of_mem_cone hΩ hϱR p.1 p.2 hl.2.1
  have hℓ := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω) l.site
  have hq₀ : ∀ p, q p l ≤ (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^
      Fintype.card ι)⁻¹ := by
    intro p
    rw [hq]
    split_ifs with hl
    · rw [mem_filter] at hl
      have h1 := layerScale_le_of_mem_retainedBonds_cone hΩ p.1 p.2 hl.2.1
      refine inv_anti₀ (by positivity) ?_
      rw [pow_mul]
      gcongr
    · positivity
  have hC' : ∀ (v : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      ‖e₂.symm (fderiv ℂ (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (A' - H (D A')) (e₁ v)) p‖ ≤
        2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * ∑ l, q p l * ‖v l‖ := by
    intro v p
    have hCd : fderiv ℂ (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (A' - H (D A')) =
        fderiv ℂ Φ (A' - H (D A')) - fderiv ℂ Φ 0 := by
      rw [fderiv_fun_sub hΦz (fderiv ℂ Φ 0).differentiableAt, ContinuousLinearMap.fderiv]
    rw [he₂.2, hCd, he₁]
    simp only [hq]
    exact norm_fderiv_sub_apply_le_of_towerCone_scaledSup hΩ hϱ' hT hC hloc hzT v p.1 p.2
  have hh : ∀ (X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
      (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
      ‖e₁.symm (H (e₂ X)) l‖ ≤
        B₀ * L * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          Real.exp (-((δ + g) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) * ‖X p‖ := by
    intro X l
    rw [he₁', he₂.1]
    exact hH X l
  have hSsum : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-((δ + g - δ) * Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ)
          K Ω (Multiscale.layerCorner L K Ω l.site)
          (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) ≤ Sg := by
    intro l
    rw [hS, add_sub_cancel_left]
    exact sum_exp_neg_layerDist_retainedAnchor_le hΩ hϱ1 hg hθg hcond l.site
  have hS0 : 0 ≤ Sg := by
    rw [hS]
    have := Multiscale.layerSumConst_pos (Fintype.card ι) L (by omega : 1 ≤ L)
      (a := g / 2 / 4) (by linarith)
    have h2 : 0 ≤ 1 + 2 / (g / 2) := by
      have : 0 < g / 2 := by linarith
      positivity
    positivity
  have hγ : 0 ≤ 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ := by positivity
  have hsmall : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * Real.exp (δ * r₀) *
      (B₀ * L * Sg) ≤ 1 / 2 := by
    refine le_trans ?_ ha5
    have hE : 0 ≤ Real.exp (δ * r₀) * (B₀ * L * Sg) := by positivity
    have h1 : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ ≤
        2 * Fintype.card ι * L * C * (2 * a) :=
      mul_le_mul_of_nonneg_left hza (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 hE
    linarith [h2]
  have htri : ∀ x y z : ι → ZMod (towerSize L N K),
      Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω x z ≤
        Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω x y +
          Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω y z :=
    fun x y z ↦ Multiscale.layerDist_triangle Multiscale.torus_connected hL0.le x y z
  have key := norm_fderiv_linearizingChange_single_apply_le_of_equiv (𝕜 := ℂ)
    (dP := Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω)
    (posF := fun l ↦ Multiscale.layerCorner L K Ω l.site)
    (posB := fun p ↦ (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))
    e₁ e₂ H (C := fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) (D := D) isOpen_ball hDan'.differentiableOn
    hfix hA'b (hΦz.sub (fderiv ℂ Φ 0).differentiableAt) htri
    hδ hγ (by positivity : 0 ≤ B₀ * L) hS0 (q := q) hq0 hq1 hqr
    hC' hh hSsum hsmall l hq₀ (((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • u) ⟨j, c⟩
  have hsingle : e₁ (Pi.single l (((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • u)) =
      ScaledSup.ofFun _ (Pi.single l u) := by
    rw [he₁]
    congr 1
    funext l'
    by_cases h : l' = l
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hℓ.ne', Complex.ofReal_one, one_smul]
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, smul_zero]
  rw [hsingle, he₂.2] at key
  have hnu : ‖(((Multiscale.layerScale L K Ω l.site : ℝ) : ℂ) • u)‖ =
      Multiscale.layerScale L K Ω l.site * ‖u‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ.le]
  rw [hnu] at key
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : ℝ, X₀ = Real.exp (-(δ *
      Multiscale.layerDist (𝕋 (towerSize L N K)) (L : ℝ) K Ω
        (if Multiscale.layer K Ω (towerCorner L N K j c.1.site) = K - j then
            towerCorner L N K j c.1.site
          else towerCorner L N K j c.1.site + (L ^ (K - (j : ℕ))) •
            (Pi.single c.1.dir 1 : ι → ZMod (towerSize L N K)))
        (Multiscale.layerCorner L K Ω l.site))) := ⟨_, rfl⟩
  have key' : ‖fderiv ℂ D A' (ScaledSup.ofFun _ (Pi.single l u)) j c‖ ≤
      2 * (2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ * Real.exp (δ * r₀) *
        (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^ Fintype.card ι)⁻¹ *
        (Multiscale.layerScale L K Ω l.site * ‖u‖)) * X₀ := by
    rw [hX₀]
    exact key
  rw [← hX₀]
  refine key'.trans ?_
  have hE1 := Real.exp_pos (δ * r₀)
  have hX0 : 0 < X₀ := by rw [hX₀]; exact Real.exp_pos _
  have hu := norm_nonneg u
  have hℓd : 0 < Multiscale.layerScale L K Ω l.site ^ Fintype.card ι := pow_pos hℓ _
  have h1 : 2 * Fintype.card ι * L * C * ‖A' - H (D A')‖ ≤
      2 * Fintype.card ι * L * C * (2 * ‖A'‖) :=
    mul_le_mul_of_nonneg_left hz (by positivity)
  have hw : 0 ≤ Real.exp (δ * r₀) *
      (2 * Fintype.card ι * Multiscale.layerScale L K Ω l.site ^ Fintype.card ι)⁻¹ *
      (Multiscale.layerScale L K Ω l.site * ‖u‖) := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hw
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) hX0.le
  refine le_trans (le_of_eq (by ring)) (h3.trans (le_of_eq ?_))
  field_simp
  try ring

end LatticeGauge
