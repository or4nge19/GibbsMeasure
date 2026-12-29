/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalMinusHolder
public import GibbsMeasure.Model.AbelianGauge.ReplacementTorus

/-!
# The antiperiodic background of `C(n)` gauged to `D'(a, n, n)` on the `ℓ₋` cylinder, any side

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:fold-any-side`, first
fold `C(n) → D'(m/2, n, n)` (L4496–4503): the cross-section `Ξ₁ = ⟨n e₊, n e₃⟩` of `C(n)` along
`ℓ₋ = x₁ - x₂` carries the characters `+1`, `-1` (L4497–4498), the same as on `D'(a, n, n)`
(L1941–1942), and `prop:unequal-slabs` (L4297–4299) uses that the slab operators depend only on
the cross-section and the endpoints. On the common cylinder `ℤ³ ⧸ Ξ₁` the two backgrounds are
therefore gauge equivalent. For even `n = 2k` this is a gauge of the torus `C(n)` itself
(`cubicBackground_mul_cubicDiagGauge`); for odd `n` the seam of `x₁ - x₂` does not close on `C(n)`
and the gauge lives on the cylinder only:

* `cubicDiagMinusExp`, `even_cubicDiagMinusExp_sub`, `cubicDiagMinusGauge`: the gauge
  `g = (-1)^{⌊x₁/n⌋ + ⌊x₂/n⌋ + ⌊(x₁ - x₂)/2a⌋}`, a function on the cylinder of every cross-section
  of `C(n)` along `ℓ₋` (its periods `γ`, `γ₁ = γ₂ ∈ nℤ`, change the exponent by `2γ₁/n`);
* `readLinkField_cubicTorus_eq_diagTorus_mul_gauge` (GAUGE-ODD): for every side `n`, every `a`
  and every base point `x₀`, the read of the background of `C(n)` (the seams of `x₁`, `x₂`, `x₃`
  mod `n`) is the read of the background of `D'(a, n, n)` (the seams of `x₁ - x₂ mod 2a` and
  `x₃ mod n`) times the coboundary of `g(· + x₀)`; witness at the odd side `n = 7`
  (`readLinkField_cubicTorus_seven_eq_diagTorus_mul_gauge`).

The gauge is NOT trivial along the levels of `ℓ₋`: it flips across the planes `x₁ ≡ 0`,
`x₂ ≡ 0 mod n`, which cut every `ℓ₋` slab; the slab operators of the two backgrounds are
conjugate by the gauge unitaries of BOTH boundary spaces of a slab.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host, archived under `QED3/OLD/`), §10 `prop:unequal-slabs`, `prop:fold-any-side`.
-/

@[expose] public section

open CubicalCochain CubicalCell AffineSignedPerm LatticeGauge

namespace AbelianGauge

section OddGauge

variable (n a : ℕ)

/-- **The diagonal exponent of `C(n)` relative to `D'(a, n, n)`** on the covering lattice:
`⌊y₁/n⌋ + ⌊y₂/n⌋ + ⌊(y₁ - y₂)/2a⌋`. -/
def cubicDiagMinusExp (y : Fin 3 → ℤ) : ℤ :=
  y 0 / (n : ℤ) + y 1 / (n : ℤ) + (y 0 - y 1) / ((2 * a : ℕ) : ℤ)

/-- **The diagonal exponent changes by an even integer along the periods of `C(n)` in the
mirrors of `ℓ₋`**: `γ₁ = γ₂ = n i` adds `2i`. -/
theorem even_cubicDiagMinusExp_sub {γ : Fin 3 → ℤ} (hγ : γ ∈ cubicTorus (n : ℤ))
    (h01 : diagMinusNormal ⬝ᵥ γ = 0) (y : Fin 3 → ℤ) :
    Even (cubicDiagMinusExp n a (y + γ) - cubicDiagMinusExp n a y) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, -⟩ := mem_cubicTorus_iff.1 hγ
  have h01' : γ 0 = γ 1 := by
    rw [diagMinusNormal_dotProduct] at h01
    omega
  have hd : (y + γ) 0 - (y + γ) 1 = y 0 - y 1 := by
    simp only [Pi.add_apply]
    rw [h01']
    ring
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : γ 0 = 0 := by rw [hi]; simp
    have h1 : γ 1 = 0 := by rw [hj]; simp
    refine ⟨0, ?_⟩
    simp only [cubicDiagMinusExp, Pi.add_apply, h0, h1, add_zero]
    ring
  · have hK : (0 : ℤ) < (n : ℤ) := by positivity
    have hij : i = j := by
      have h := h01'
      rw [hi, hj] at h
      exact mul_left_cancel₀ hK.ne' h
    refine ⟨i, ?_⟩
    simp only [cubicDiagMinusExp, hd]
    simp only [Pi.add_apply]
    rw [hi, hj, Int.add_mul_ediv_left _ _ hK.ne', Int.add_mul_ediv_left _ _ hK.ne', hij]
    ring

variable {S : AddSubgroup (Fin 3 → ℤ)} (hSC : S ≤ cubicTorus (n : ℤ))
  (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- **The diagonal gauge of `C(n)` relative to `D'(a, n, n)` on the `ℓ₋` cylinder**:
`(-1)^{⌊x₁/n⌋ + ⌊x₂/n⌋ + ⌊(x₁ - x₂)/2a⌋}`, a function on the cylinder of a cross-section `S` of
`C(n)` along `ℓ₋` (`even_cubicDiagMinusExp_sub`), at every side `n`. -/
noncomputable def cubicDiagMinusGauge : PlaneCylinder S → Circle :=
  Quotient.lift (fun y ↦ (-1 : Circle) ^ cubicDiagMinusExp n a y) fun y y' h ↦ by
    have hγ : -y + y' ∈ S := QuotientAddGroup.leftRel_apply.1 h
    have he := even_cubicDiagMinusExp_sub n a (hSC hγ) (hS _ hγ) y
    rw [add_neg_cancel_left] at he
    exact (neg_one_zpow_eq_of_even_sub he).symm

theorem cubicDiagMinusGauge_planeCylinderHom (y : Fin 3 → ℤ) :
    cubicDiagMinusGauge n a hSC hS (planeCylinderHom S y) = (-1) ^ cubicDiagMinusExp n a y :=
  rfl

variable (hSD : S ≤ diagTorus (a : ℤ) (n : ℤ) (n : ℤ))

/-- **GAUGE-ODD: the background of `C(n)` read on the `ℓ₋` cylinder is that of `D'(a, n, n)` up
to a gauge, at every side** ([LP1] `prop:unequal-slabs` L4297–4299 for the first fold of
`prop:fold-any-side`, L4496–4503: the boundary data of a slab depend only on the cross-section
`⟨n e₊, n e₃⟩`, whose characters `+1`, `-1` are those of `D'(a, n, n)`, L4497–4498, L1941–1942):
for a cross-section `S` of `C(n)` along `ℓ₋` contained in `D'(a, n, n)` and every base point
`x₀`, the read at `x₀` of the seams of `x₁`, `x₂`, `x₃ mod n` (the characters `-1` of `C(n)`) is
the read of the seams of `x₁ - x₂ mod 2a` and `x₃ mod n` (the background of `D'(a, n, n)`) times
the coboundary of `cubicDiagMinusGauge (· + x₀)`. For `n = 2k` and `a = k` the exponent is
`cubicDiagExp`, the torus gauge of `cubicBackground_mul_cubicDiagGauge`; here `n` is arbitrary. -/
theorem readLinkField_cubicTorus_eq_diagTorus_mul_gauge [NeZero n] [NeZero a]
    (x₀ : PlaneCylinder S) :
    readLinkField (planeProj hSC) x₀ (axisCoordSeam 0 (cubicTorus_dvd n 0) *
        axisCoordSeam 1 (cubicTorus_dvd n 1) * axisCoordSeam 2 (cubicTorus_dvd n 2)) =
      readLinkField (planeProj hSD) x₀ (diagTorusBackground a n n 1 0 1) *
        gaugeLinkField (planeCylinderHom S) (fun v ↦ cubicDiagMinusGauge n a hSC hS (v + x₀)) := by
  funext ℓ
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective ℓ
  obtain ⟨y, rfl⟩ : ∃ y, planeCylinderHom S y = x := QuotientAddGroup.mk_surjective x
  obtain ⟨y₀, rfl⟩ : ∃ y, planeCylinderHom S y = x₀ := QuotientAddGroup.mk_surjective x₀
  have hd : diagTorusBackground a n n 1 0 1 = diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a n n) *
      axisCoordSeam 2 (dvd_two_of_mem_diagTorus a n n) := by
    simp only [diagTorusBackground, zpow_one, zpow_zero, mul_one]
  rw [hd, Pi.mul_apply, readLinkField_linkEquiv, readLinkField_linkEquiv, gaugeLinkField_linkEquiv,
    add_right_comm (planeCylinderHom S y) (planeCylinderHom S (Pi.single ν 1))
      (planeCylinderHom S y₀)]
  simp only [← map_add, planeProj_planeCylinderHom, cubicDiagMinusGauge_planeCylinderHom,
    Pi.mul_apply, axisCoordSeam_mk_eq_zpow,
    diagCoordSeam_mk_eq_zpow (by decide : (0 : Fin 3) ≠ 1)]
  simp only [← zpow_add, ← zpow_neg]
  refine neg_one_zpow_eq_of_even_sub ⟨((y + y₀) 0 - (y + y₀) 1) / ((2 * a : ℕ) : ℤ) -
    ((y + y₀ + Pi.single ν 1 : Fin 3 → ℤ) 0 - (y + y₀ + Pi.single ν 1 : Fin 3 → ℤ) 1) /
      ((2 * a : ℕ) : ℤ), ?_⟩
  simp only [cubicDiagMinusExp]
  ring

end OddGauge

/-! ### The witness at an odd side -/

/-- **GAUGE-ODD at the odd side `n = 7`** (`a = 5`, the cross-section `⟨7 e₊, 7 e₃⟩` of `C(7)` and
`D'(5, 7, 7)` along `ℓ₋`, `isSection_cubicTorus_diagMinus_anySide`): the instance of
`readLinkField_cubicTorus_eq_diagTorus_mul_gauge` at a side where `C(n)` has no torus gauge to a
seam of `x₁ - x₂` (`7` is odd). -/
theorem readLinkField_cubicTorus_seven_eq_diagTorus_mul_gauge
    (x₀ : PlaneCylinder (planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal)) :
    readLinkField (planeProj (le_of_isSection (isSection_cubicTorus_diagMinus_anySide
        ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ)))) x₀ (diagTorusBackground 5 7 7 1 0 1) *
      gaugeLinkField (planeCylinderHom (planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal))
        (fun v ↦ cubicDiagMinusGauge 7 5 (fun _ hv ↦ (mem_planeSection.1 hv).1 :
          planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal ≤ cubicTorus ((7 : ℕ) : ℤ))
          (dotProduct_eq_zero_of_isSection (isSection_cubicTorus_diagMinus_anySide
            ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ))) (v + x₀)) =
      readLinkField (planeProj (fun _ hv ↦ (mem_planeSection.1 hv).1 :
        planeSection (cubicTorus ((7 : ℕ) : ℤ)) diagMinusNormal ≤ cubicTorus ((7 : ℕ) : ℤ))) x₀
          (axisCoordSeam 0 (cubicTorus_dvd 7 0) * axisCoordSeam 1 (cubicTorus_dvd 7 1) *
            axisCoordSeam 2 (cubicTorus_dvd 7 2)) :=
  (readLinkField_cubicTorus_eq_diagTorus_mul_gauge 7 5 _
    (dotProduct_eq_zero_of_isSection (isSection_cubicTorus_diagMinus_anySide ((5 : ℕ) : ℤ)
      ((7 : ℕ) : ℤ)))
    (le_of_isSection (isSection_cubicTorus_diagMinus_anySide ((5 : ℕ) : ℤ) ((7 : ℕ) : ℤ)))
    x₀).symm

end AbelianGauge
