/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.StressExpansion

/-!
# The stress density of a colour-diagonal field at second order

For a colour-diagonal field `h(l) = r(l) T` (`r` real, `T` a fixed matrix) and nonzero unit steps,
the second-order coefficient of the stress density (`deriv_deriv_stressDensity_expField`) is an
explicit quadratic expression in the curvature of `r`:

`∂_t² 𝔰_{στ}(p) |₀ = 2 G ∑_{ℓ ⊂ ∂p} a⁻¹ (x_ℓ - x_p)_σ s_ℓ (curl r)(p) ·`
`    (-½) (F_{μ(ℓ) τ}(x_ℓ) + F_{μ(ℓ) τ}(x_ℓ - e_τ))`

(`deriv_deriv_stressDensity_expField_smul_const`), with `G = ∑_b (Re tr (Y_b i T))²`, `s_ℓ = ±1`
the orientation of `ℓ` in `∂p` (`LatticePlaquette.linkSign`), and `F_{μτ}(x)` the curl of `r` on
the square at `x` spanned by `μ` then `τ` (`squareCurl`, antisymmetric in `μ, τ`). The two squares
`F_{μτ}(x_ℓ)`, `F_{μτ}(x_ℓ - e_τ)` are the plaquettes `p(ℓ, ±τ)` read from `ℓ`
(`colourComponentDot_plaquettePos_smul_const`, `colourComponentDot_plaquetteNeg_smul_const`).

**Constant curvature** (`deriv_deriv_stressDensity_expField_of_squareCurl_eq`): if
`F_{μν}(x) = F_{μν}` on the squares read, then for `p = {x; α, β}`
`∂_t² 𝔰_{στ}(p) |₀ = 2 G (δ_{σβ} F_{ατ} F_{αβ} + δ_{σα} F_{βτ} F_{βα})`, i.e.
`2 G F_{τμ} F_{σμ}`, `μ` the direction of `p` other than `σ`: the quadratic part
`𝔰_{σρ}(p) = η⁴ F_{ρμ} · F_{σμ}` that [CA] uses in the proof of Lemma 10.4:lem-coefficient-bounds
(iii), here proved, with the colour factor `G`.
-/

@[expose] public section

noncomputable section

open Complex Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {X ι n B : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [Fintype n]
  [DecidableEq n] [Fintype B] (e : ι → X)

/-- **The curl of a real field on the square at `x` spanned by `μ` then `ν`**:
`r(x, μ) + r(x + e_μ, ν) - r(x + e_ν, μ) - r(x, ν)`, antisymmetric in `μ, ν`. -/
def squareCurl (r : LatticeLink X ι → ℝ) (x : X) (μ ν : ι) : ℝ :=
  r ⟨x, μ⟩ + r ⟨x + e μ, ν⟩ - r ⟨x + e ν, μ⟩ - r ⟨x, ν⟩

omit [DecidableEq X] [LinearOrder ι] in
theorem squareCurl_swap (r : LatticeLink X ι → ℝ) (x : X) (μ ν : ι) :
    squareCurl e r x ν μ = -squareCurl e r x μ ν := by
  simp only [squareCurl]
  ring

omit [DecidableEq X] in
theorem curl_eq_squareCurl (r : LatticeLink X ι → ℝ) (q : LatticePlaquette X ι) :
    Abelian.curl e r q = squareCurl e r q.site q.dir1 q.dir2 :=
  Abelian.curl_apply r q

/-! ### The colour components of a colour-diagonal field -/

omit [DecidableEq X] [Fintype n] [DecidableEq n] in
/-- The boundary sum of a colour-diagonal field. -/
theorem boundarySum_smul_const (r : LatticeLink X ι → ℝ) (T : Matrix n n ℂ)
    (q : LatticePlaquette X ι) :
    q.boundarySum e (fun l ↦ (r l : ℂ) • T) = ((Abelian.curl e r q : ℝ) : ℂ) • T := by
  rw [LatticePlaquette.boundarySum, Abelian.curl_apply]
  simp only [LatticePlaquette.boundaryLink]
  push_cast
  simp only [add_smul, sub_smul]

/-- The colour factor `g(Y, T) = -Re tr (Y · i T)`. -/
def colourFactor (Y T : Matrix n n ℂ) : ℝ :=
  colourFunctional Y (I • T)

/-- **The first derivative of a colour component of a colour-diagonal field**:
`ẇ_Y(ℓ, q) = (∑_{j, ∂_j q = ℓ} s_j) (curl r)(q) g(Y, T)`. -/
theorem colourComponentDot_smul_const (r : LatticeLink X ι → ℝ) (T Y : Matrix n n ℂ)
    (ℓ : LatticeLink X ι) (q : LatticePlaquette X ι) :
    colourComponentDot e (fun l ↦ (r l : ℂ) • T) Y ℓ q =
      (∑ j : Fin 4, if q.boundaryLink e j = ℓ then LatticePlaquette.linkSign j else 0) *
        Abelian.curl e r q * colourFactor Y T := by
  simp only [colourComponentDot, Finset.sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs
  · rw [LatticePlaquette.sum_holonomyGens, boundarySum_smul_const, colourFactor,
      Complex.coe_smul, Complex.coe_smul, smul_comm I (Abelian.curl e r q) T, smul_smul, map_smul,
      smul_eq_mul]
  · simp

/-! ### The four boundary links are distinct -/

omit [DecidableEq X] in
theorem LatticePlaquette.boundaryLink_ne {q : LatticePlaquette X ι} (he : ∀ i, e i ≠ 0)
    {j j' : Fin 4} (hjj : j ≠ j') : q.boundaryLink e j ≠ q.boundaryLink e j' := by
  have h12 := q.dir1_lt_dir2.ne
  have h1 := he q.dir1
  have h2 := he q.dir2
  fin_cases j <;> fin_cases j' <;>
    simp_all [LatticePlaquette.boundaryLink, LatticeLink.mk.injEq, h12.symm]

/-- The orientation sum at a boundary link of `q` is its sign. -/
theorem LatticePlaquette.sum_linkSign_boundaryLink {q : LatticePlaquette X ι}
    (he : ∀ i, e i ≠ 0) (k : Fin 4) :
    (∑ j : Fin 4, if q.boundaryLink e j = q.boundaryLink e k then
      LatticePlaquette.linkSign j else 0) = LatticePlaquette.linkSign k := by
  rw [sum_eq_single k (fun j _ hj ↦ by rw [ite_eq_right (q.boundaryLink_ne e he hj)])
    (fun h ↦ (h (mem_univ k)).elim), ite_eq_left rfl]

/-! ### The plaquettes spanned by a link and `±e_τ`, read from the link -/

theorem colourComponentDot_plaquettePos_smul_const (he : ∀ i, e i ≠ 0)
    (r : LatticeLink X ι → ℝ) (T Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι)
    (hd : ℓ.dir ≠ τ) :
    colourComponentDot e (fun l ↦ (r l : ℂ) • T) Y ℓ (ℓ.plaquettePos τ hd) =
      squareCurl e r ℓ.site ℓ.dir τ * colourFactor Y T := by
  rw [colourComponentDot_smul_const]
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · have hq : ℓ.plaquettePos τ hd = ⟨ℓ.site, ℓ.dir, τ, hlt⟩ := dite_eq_left hlt
    have hk : (ℓ.plaquettePos τ hd).boundaryLink e 0 = ℓ := by
      rw [hq]; rfl
    have hs := LatticePlaquette.sum_linkSign_boundaryLink e he (q := ℓ.plaquettePos τ hd) 0
    rw [hk] at hs
    rw [hs, curl_eq_squareCurl, hq]
    simp [LatticePlaquette.linkSign]
  · have hq : ℓ.plaquettePos τ hd = ⟨ℓ.site, τ, ℓ.dir, hgt⟩ := dite_eq_right (not_lt.2 hgt.le)
    have hk : (ℓ.plaquettePos τ hd).boundaryLink e 3 = ℓ := by
      rw [hq]; rfl
    have hs := LatticePlaquette.sum_linkSign_boundaryLink e he (q := ℓ.plaquettePos τ hd) 3
    rw [hk] at hs
    rw [hs, curl_eq_squareCurl, hq]
    simp only [LatticePlaquette.linkSign]
    rw [squareCurl_swap e r ℓ.site ℓ.dir τ]
    ring

theorem colourComponentDot_plaquetteNeg_smul_const (he : ∀ i, e i ≠ 0)
    (r : LatticeLink X ι → ℝ) (T Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι)
    (hd : ℓ.dir ≠ τ) :
    colourComponentDot e (fun l ↦ (r l : ℂ) • T) Y ℓ (ℓ.plaquetteNeg e τ hd) =
      -(squareCurl e r (ℓ.site - e τ) ℓ.dir τ * colourFactor Y T) := by
  rw [colourComponentDot_smul_const]
  have hsite : ℓ.site - e τ + e τ = ℓ.site := sub_add_cancel _ _
  rcases lt_or_gt_of_ne hd with hlt | hgt
  · have hq : ℓ.plaquetteNeg e τ hd = ⟨ℓ.site - e τ, ℓ.dir, τ, hlt⟩ := dite_eq_left hlt
    have hk : (ℓ.plaquetteNeg e τ hd).boundaryLink e 2 = ℓ := by
      rw [hq]
      simp [LatticePlaquette.boundaryLink, hsite]
    have hs := LatticePlaquette.sum_linkSign_boundaryLink e he (q := ℓ.plaquetteNeg e τ hd) 2
    rw [hk] at hs
    rw [hs, curl_eq_squareCurl, hq]
    simp only [LatticePlaquette.linkSign]
    ring
  · have hq : ℓ.plaquetteNeg e τ hd = ⟨ℓ.site - e τ, τ, ℓ.dir, hgt⟩ :=
      dite_eq_right (not_lt.2 hgt.le)
    have hk : (ℓ.plaquetteNeg e τ hd).boundaryLink e 1 = ℓ := by
      rw [hq]
      simp [LatticePlaquette.boundaryLink, hsite]
    have hs := LatticePlaquette.sum_linkSign_boundaryLink e he (q := ℓ.plaquetteNeg e τ hd) 1
    rw [hk] at hs
    rw [hs, curl_eq_squareCurl, hq]
    simp only [LatticePlaquette.linkSign]
    rw [squareCurl_swap e r (ℓ.site - e τ) ℓ.dir τ]
    ring

theorem displacementDot_smul_const (he : ∀ i, e i ≠ 0) (r : LatticeLink X ι → ℝ)
    (T Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (τ : ι) :
    displacementDot e (fun l ↦ (r l : ℂ) • T) Y ℓ τ =
      if ℓ.dir = τ then 0 else -(squareCurl e r ℓ.site ℓ.dir τ +
        squareCurl e r (ℓ.site - e τ) ℓ.dir τ) / 2 * colourFactor Y T := by
  unfold displacementDot
  split_ifs with hd
  · rfl
  · rw [colourComponentDot_plaquettePos_smul_const e he,
      colourComponentDot_plaquetteNeg_smul_const e he]
    ring

/-! ### The second-order coefficient -/

/-- **The stress density of a colour-diagonal field at second order**:
`∂_t² 𝔰_{στ}(p) |₀ = 2 G ∑_k o_k(σ) s_k (curl r)(p) (-½) (F_{μ_k τ}(x_k) + F_{μ_k τ}(x_k - e_τ))`,
`G = ∑_b g(Y_b, T)²`, the terms with `μ_k = τ` absent. -/
theorem deriv_deriv_stressDensity_expField_smul_const (he : ∀ i, e i ≠ 0)
    (r : LatticeLink X ι → ℝ) (T : Matrix n n ℂ) (Y : B → Matrix n n ℂ)
    (hY : ∀ b, (trace (Y b)).re = 0) (p : LatticePlaquette X ι) (σ τ : ι) :
    deriv (deriv fun t : ℝ ↦ stressDensity e (Units.coeHom (Matrix n n ℂ)) Y p σ τ
        (expField (t • fun l ↦ (r l : ℂ) • T))) 0 =
      2 * (∑ b, colourFactor (Y b) T ^ 2) * ∑ k : Fin 4, p.linkOffset k σ *
        LatticePlaquette.linkSign k * Abelian.curl e r p *
        (if (p.boundaryLink e k).dir = τ then 0 else
          -(squareCurl e r (p.boundaryLink e k).site (p.boundaryLink e k).dir τ +
            squareCurl e r ((p.boundaryLink e k).site - e τ) (p.boundaryLink e k).dir τ) / 2) := by
  rw [deriv_deriv_stressDensity_expField e _ Y hY]
  have hk (k : Fin 4) : ∑ b, displacementDot e (fun l ↦ (r l : ℂ) • T) (Y b)
      (p.boundaryLink e k) τ * colourComponentDot e (fun l ↦ (r l : ℂ) • T) (Y b)
        (p.boundaryLink e k) p =
      (∑ b, colourFactor (Y b) T ^ 2) * (LatticePlaquette.linkSign k * Abelian.curl e r p *
        (if (p.boundaryLink e k).dir = τ then 0 else
          -(squareCurl e r (p.boundaryLink e k).site (p.boundaryLink e k).dir τ +
            squareCurl e r ((p.boundaryLink e k).site - e τ) (p.boundaryLink e k).dir τ) /
              2)) := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [displacementDot_smul_const e he, colourComponentDot_smul_const,
      LatticePlaquette.sum_linkSign_boundaryLink e he]
    split_ifs <;> ring
  simp only [hk]
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

end LatticeGauge
