/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AxisFold
public import GibbsMeasure.Mathlib.Data.ZMod.IntEdiv

/-!
# The seam background of `D(a, 2a, c)` read along `x₁`

The torus `D(a, 2a, c) = ℤ³ / Γ_D` (periods `a e₋`, `2a e₊`, `c e₃`, all with character `-1`)
carries the seam background `diagTorusBackground a (2a) c 1 1 1`: the seams of `x₁ - x₂ mod 2a`,
`x₁ + x₂ mod 4a` and `x₃ mod c`. Cut along `x₁` it shares its cylinder `ℤ³ / S` with
`C(a, 4a, c)`, whose transverse seams `σ₂ σ₃` (`x₂ mod 4a`, `x₃ mod c`) read on the cylinder as
`τ'`. Every level seam is the coboundary of the parity of a floor quotient on the covering lattice
(`axisCoordSeam_mk_eq_zpow`, `diagCoordSeam_mk_eq_zpow`, `antidiagCoordSeam_mk_eq_zpow`), so the
two backgrounds compare by floor arithmetic:

* `diagTorusAxisGauge`: a gauge transformation of `D(a, 2a, c)` after which the background is
  `(-1)^{Δ E} σ₃` on the covering lattice, `E(y) = ⌊y₁/a⌋ + ⌊(y₂ + a⌊y₁/a⌋)/4a⌋` the floor of
  `x₂ / 4a` read after carrying `y` into the strip `0 ≤ x₁ < a` by the period `a e₋`
  (`diagTorusBackground_mul_gaugeLinkField_mk`);
* read at `B e₁` the gauged background is `τ'` on the window of a slab whose links run in
  `0 ≤ x₁ < a` (`readLinkField_diagTorusAxis_of_lt`), and `τ' · dG` on the window of a slab whose
  links run in `0 ≤ x₁ - B ≤ t`, `B + t = a`, `G = ±1` equal to `1` below the height `2t`
  (`exists_readLinkField_diagTorusAxis_last`): `G` carries the closing seam of `x₁ mod a` and the
  twist of the closing vector `a e₋ = a e₁ - a e₂`. The straight chain `s_j = j t e₁`
  (`a = (N + 1) t`) and the chain site → link → site through `(t - 1) e₁` (`a = 2t - 1`) read
  the background this way.

These are the background reads of the twisted chain of [LP1] `prop:slab-fold-holder` (second
line) for the straightening `D(a, 2a, c) → C(a, 4a, c)` of `eq:slab-chessboard-coordinate`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.3,
  `prop:slab-fold-holder`, `thm:slab-chessboard`.
-/

@[expose] public section

open CubicalCochain CubicalCell AffineSignedPerm LatticeGauge

namespace AbelianGauge

/-! ### Level seams as coboundaries on the covering lattice -/

section Floor

/-- Two parities of the circle agree when their exponents differ by an even integer. -/
theorem neg_one_zpow_eq_of_even_sub {m n : ℤ} (h : Even (m - n)) :
    (-1 : Circle) ^ m = (-1) ^ n := by
  rw [show m = n + (m - n) by ring, zpow_add, h.neg_one_zpow, mul_one]

theorem neg_one_zpow_eq_one_or (n : ℤ) : (-1 : Circle) ^ n = 1 ∨ (-1 : Circle) ^ n = -1 := by
  rcases Int.even_or_odd n with h | h
  · exact Or.inl h.neg_one_zpow
  · exact Or.inr h.neg_one_zpow

/-- The parities of a product of coboundaries. -/
theorem neg_one_zpow_mul_mul_inv_mul (x : Circle) (A B C D : ℤ) :
    (-1 : Circle) ^ A * (-1) ^ B * x * (((-1 : Circle) ^ C)⁻¹ * (-1) ^ D) =
      (-1) ^ (A + B - C + D) * x := by
  rw [zpow_add, zpow_sub, zpow_add]
  ac_rfl

/-- `-1` from `u ≡ -1 (mod m)` is the coboundary of the parity of `⌊u / m⌋` under `u ↦ u + 1`. -/
theorem ite_neg_one_eq_zpow_add_one {m : ℕ} [NeZero m] (u : ℤ) :
    (if ((u : ZMod m) = -1) then (-1 : Circle) else 1) = (-1) ^ ((u + 1) / m - u / m) := by
  rw [Int.add_one_ediv_eq_ite, add_sub_cancel_left]
  split_ifs <;> simp

/-- `-1` from `u ≡ 0 (mod m)` is the coboundary of the parity of `⌊u / m⌋` under `u ↦ u - 1`. -/
theorem ite_zero_eq_zpow_sub_one {m : ℕ} [NeZero m] (u : ℤ) :
    (if ((u : ZMod m) = 0) then (-1 : Circle) else 1) = (-1) ^ ((u - 1) / m - u / m) := by
  rw [Int.sub_one_ediv_eq_ite, sub_sub_cancel_left]
  split_ifs <;> simp

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}

/-- **The coordinate seam on the covering lattice**: on the link `y → y + e_ν`,
`σ_μ = (-1)^{⌊(y + e_ν)_μ / m⌋ - ⌊y_μ / m⌋}`. -/
theorem axisCoordSeam_mk_eq_zpow {μ : Fin d} {m : ℕ} [NeZero m] (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ)
    (y : Fin d → ℤ) (ν : Fin d) :
    axisCoordSeam μ hΓ (linkEquiv ((y : (Fin d → ℤ) ⧸ Γ), ν)) =
      (-1) ^ ((y + Pi.single ν 1 : Fin d → ℤ) μ / m - y μ / m) := by
  rw [axisCoordSeam_linkEquiv, axisCoord_mk]
  by_cases h : ν = μ
  · subst h
    simp [ite_neg_one_eq_zpow_add_one]
  · simp [h]

/-- **The diagonal seam on the covering lattice**: on the link `y → y + e_ν`,
`(-1)^{Δ ⌊(y_τ - y_σ) / 2m⌋}`. -/
theorem diagCoordSeam_mk_eq_zpow {τ σ : Fin d} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (y : Fin d → ℤ) (ν : Fin d) :
    diagCoordSeam τ σ hdvd (linkEquiv ((y : (Fin d → ℤ) ⧸ Γ), ν)) =
      (-1) ^ (((y + Pi.single ν 1 : Fin d → ℤ) τ - (y + Pi.single ν 1 : Fin d → ℤ) σ) /
        ((2 * m : ℕ) : ℤ) - (y τ - y σ) / ((2 * m : ℕ) : ℤ)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  rw [diagCoordSeam_linkEquiv, diagCoord_mk, sub_zero]
  by_cases hτ : ν = τ
  · subst hτ
    have e : (y + Pi.single ν 1 : Fin d → ℤ) ν - (y + Pi.single ν 1 : Fin d → ℤ) σ =
        y ν - y σ + 1 := by
      simp [Pi.single_eq_of_ne' hτσ]
      ring
    simp only [true_and, hτσ, false_and, or_false, e]
    exact ite_neg_one_eq_zpow_add_one _
  · by_cases hσ : ν = σ
    · subst hσ
      have e : (y + Pi.single ν 1 : Fin d → ℤ) τ - (y + Pi.single ν 1 : Fin d → ℤ) ν =
        y τ - y ν - 1 := by
        simp [Pi.single_eq_of_ne' (Ne.symm hτσ)]
        ring
      simp only [hτ, false_and, true_and, false_or, e]
      exact ite_zero_eq_zpow_sub_one _
    · simp [hτ, hσ]

/-- **The antidiagonal seam on the covering lattice**: on the link `y → y + e_ν`,
`(-1)^{Δ ⌊(y_τ + y_σ) / 2m⌋}`. -/
theorem antidiagCoordSeam_mk_eq_zpow {τ σ : Fin d} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
    (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) (y : Fin d → ℤ) (ν : Fin d) :
    antidiagCoordSeam τ σ hadd (linkEquiv ((y : (Fin d → ℤ) ⧸ Γ), ν)) =
      (-1) ^ (((y + Pi.single ν 1 : Fin d → ℤ) τ + (y + Pi.single ν 1 : Fin d → ℤ) σ) /
        ((2 * m : ℕ) : ℤ) - (y τ + y σ) / ((2 * m : ℕ) : ℤ)) := by
  have : NeZero (2 * m) := ⟨by have := NeZero.ne m; omega⟩
  rw [antidiagCoordSeam_linkEquiv, antidiagCoord_mk, sub_zero]
  by_cases hτ : ν = τ
  · subst hτ
    have e : (y + Pi.single ν 1 : Fin d → ℤ) ν + (y + Pi.single ν 1 : Fin d → ℤ) σ =
        y ν + y σ + 1 := by
      simp [Pi.single_eq_of_ne' hτσ]
      ring
    simp only [true_or, true_and, e]
    exact ite_neg_one_eq_zpow_add_one _
  · by_cases hσ : ν = σ
    · subst hσ
      have e : (y + Pi.single ν 1 : Fin d → ℤ) τ + (y + Pi.single ν 1 : Fin d → ℤ) ν =
        y τ + y ν + 1 := by
        simp [Pi.single_eq_of_ne' (Ne.symm hτσ)]
        ring
      simp only [or_true, true_and, e]
      exact ite_neg_one_eq_zpow_add_one _
    · simp [hτ, hσ]

end Floor

/-- **A link field of the torus read on the cylinder**, on the link `x → x + e_ν`. -/
theorem readLinkField_linkEquiv {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T]
    (π : X →+ T) (v x : X) (u : CubicalCell T (Fin (n + 1)) 1 → Circle) (ν : Fin (n + 1)) :
    readLinkField π v u (linkEquiv (x, ν)) = u (linkEquiv (π (x + v), ν)) :=
  rfl

/-! ### The axis gauge of `D(a, 2a, c)` -/

section DiagTorus

variable (a c : ℕ) [NeZero a]

/-- **The twist exponent of `D(a, 2a, c)` along `x₁`** on the covering lattice:
`E(y) = ⌊y₁/a⌋ + ⌊(y₂ + a ⌊y₁/a⌋)/4a⌋`, the floor of `x₂ / 4a` read after carrying `y` into the
strip `0 ≤ x₁ < a` by the period `a e₋`. -/
def axisTwistExp (y : Fin 3 → ℤ) : ℤ :=
  y 0 / a + (y 1 + a * (y 0 / a)) / ((2 * (2 * a) : ℕ) : ℤ)

/-- The exponent `⌊(y₁ - y₂)/2a⌋ + ⌊(y₁ + y₂)/4a⌋` of the diagonal and antidiagonal seams of
`D(a, 2a, c)` on the covering lattice. -/
def diagSeamExp (y : Fin 3 → ℤ) : ℤ :=
  (y 0 - y 1) / ((2 * a : ℕ) : ℤ) + (y 0 + y 1) / ((2 * (2 * a) : ℕ) : ℤ)

/-- **The exponents of the axis gauge change by an even integer along the periods of
`D(a, 2a, c)`.** -/
theorem even_diagSeamExp_add_axisTwistExp_sub {γ : Fin 3 → ℤ}
    (hγ : γ ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) (y : Fin 3 → ℤ) :
    Even ((diagSeamExp a (y + γ) + axisTwistExp a (y + γ)) -
      (diagSeamExp a y + axisTwistExp a y)) := by
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, -⟩ := mem_diagTorus.1 hγ
  have hA : (0 : ℤ) < a := by exact_mod_cast NeZero.pos a
  simp only [diagSeamExp, axisTwistExp, Pi.add_apply]
  push_cast at hi hj ⊢
  have e1 : (y 0 + γ 0 - (y 1 + γ 1)) / (2 * (a : ℤ)) = (y 0 - y 1) / (2 * a) + i := by
    rw [show y 0 + γ 0 - (y 1 + γ 1) = (y 0 - y 1) + 2 * a * i by linarith]
    exact Int.add_mul_ediv_left _ _ (by positivity)
  have e2 : (y 0 + γ 0 + (y 1 + γ 1)) / (2 * (2 * (a : ℤ))) =
      (y 0 + y 1) / (2 * (2 * a)) + j := by
    rw [show y 0 + γ 0 + (y 1 + γ 1) = (y 0 + y 1) + 2 * (2 * a) * j by linarith]
    exact Int.add_mul_ediv_left _ _ (by positivity)
  have e3 : (y 0 + γ 0) / (a : ℤ) = y 0 / a + (i + 2 * j) := by
    rw [show y 0 + γ 0 = y 0 + a * (i + 2 * j) by linarith]
    exact Int.add_mul_ediv_left _ _ hA.ne'
  have e4 : (y 1 + γ 1 + a * (y 0 / a + (i + 2 * j))) / (2 * (2 * (a : ℤ))) =
      (y 1 + a * (y 0 / a)) / (2 * (2 * a)) + j := by
    rw [show y 1 + γ 1 + a * (y 0 / a + (i + 2 * j)) =
      (y 1 + a * (y 0 / a)) + 2 * (2 * a) * j by linarith]
    exact Int.add_mul_ediv_left _ _ (by positivity)
  rw [e1, e2, e3, e4]
  exact ⟨i + 2 * j, by ring⟩

/-- **The axis gauge of `D(a, 2a, c)`**: `(-1)^{⌊(y₁ - y₂)/2a⌋ + ⌊(y₁ + y₂)/4a⌋ + E(y)}`, a
function on the torus (`even_diagSeamExp_add_axisTwistExp_sub`). It turns the diagonal and
antidiagonal seams into `(-1)^{Δ E}` (`diagTorusBackground_mul_gaugeLinkField_mk`). -/
noncomputable def diagTorusAxisGauge :
    (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) → Circle :=
  Quotient.lift (fun y ↦ (-1 : Circle) ^ (diagSeamExp a y + axisTwistExp a y)) fun y y' h ↦ by
    have hγ : -y + y' ∈ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ) :=
      QuotientAddGroup.leftRel_apply.1 h
    have he := even_diagSeamExp_add_axisTwistExp_sub a c hγ y
    rw [add_neg_cancel_left] at he
    exact (neg_one_zpow_eq_of_even_sub he).symm

theorem diagTorusAxisGauge_mk (y : Fin 3 → ℤ) :
    diagTorusAxisGauge a c (y : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) =
      (-1) ^ (diagSeamExp a y + axisTwistExp a y) :=
  rfl

/-- **The gauged seam background of `D(a, 2a, c)` on the covering lattice**: on the link
`y → y + e_ν`, `τ_D · dg = (-1)^{E(y + e_ν) - E(y)} σ₃`. -/
theorem diagTorusBackground_mul_gaugeLinkField_mk (y : Fin 3 → ℤ) (ν : Fin 3) :
    (diagTorusBackground a (2 * a) c 1 1 1 *
        gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
          (diagTorusAxisGauge a c))
      (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)), ν)) =
      (-1) ^ (axisTwistExp a (y + Pi.single ν 1) - axisTwistExp a y) *
        axisCoordSeam 2 (dvd_two_of_mem_diagTorus a (2 * a) c)
          (linkEquiv ((y : (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)), ν)) := by
  have : NeZero (2 * a) := ⟨by have := NeZero.ne a; omega⟩
  simp only [diagTorusBackground, zpow_one, Pi.mul_apply, gaugeLinkField_linkEquiv,
    QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add, diagTorusAxisGauge_mk,
    diagCoordSeam_mk_eq_zpow (by decide : (0 : Fin 3) ≠ 1),
    antidiagCoordSeam_mk_eq_zpow (by decide : (0 : Fin 3) ≠ 1), neg_one_zpow_mul_mul_inv_mul]
  congr 1
  refine neg_one_zpow_eq_of_even_sub ⟨(((y + Pi.single ν 1 : Fin 3 → ℤ) 0 -
    (y + Pi.single ν 1 : Fin 3 → ℤ) 1) / ((2 * a : ℕ) : ℤ) - (y 0 - y 1) / ((2 * a : ℕ) : ℤ)) +
    (((y + Pi.single ν 1 : Fin 3 → ℤ) 0 + (y + Pi.single ν 1 : Fin 3 → ℤ) 1) /
      ((2 * (2 * a) : ℕ) : ℤ) - (y 0 + y 1) / ((2 * (2 * a) : ℕ) : ℤ)), ?_⟩
  simp only [diagSeamExp]
  ring

omit [NeZero a] in
/-- **On the strip `0 ≤ x₁ < a` the twist exponent is `⌊x₂ / 4a⌋`.** -/
theorem axisTwistExp_of_lt {z : Fin 3 → ℤ} (h0 : 0 ≤ z 0) (h1 : z 0 < a) :
    axisTwistExp a z = z 1 / ((2 * (2 * a) : ℕ) : ℤ) := by
  simp [axisTwistExp, Int.ediv_eq_zero_of_lt h0 h1]

/-- **On the plane `x₁ = a` the twist exponent is `1 + ⌊(x₂ + a) / 4a⌋`.** -/
theorem axisTwistExp_of_eq {z : Fin 3 → ℤ} (h : z 0 = a) :
    axisTwistExp a z = 1 + (z 1 + a) / ((2 * (2 * a) : ℕ) : ℤ) := by
  have hA : (a : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne a
  simp [axisTwistExp, h, Int.ediv_self hA]

end DiagTorus

/-! ### The gauged background read along the straight chain -/

section Read

variable {a c : ℕ} [NeZero a] {S Λ : AddSubgroup (Fin 3 → ℤ)}
  (hS : ∀ v ∈ S, axisNormal ⬝ᵥ v = 0) (hSΓ : S ≤ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ))
  (hSΛ : S ≤ Λ) (h₂ : ∀ γ ∈ Λ, ((2 * (2 * a) : ℕ) : ℤ) ∣ γ 1) (h₃ : ∀ γ ∈ Λ, (c : ℤ) ∣ γ 2)

theorem add_single_apply_zero (y : Fin 3 → ℤ) (ν : Fin 3) :
    (y + Pi.single ν 1 : Fin 3 → ℤ) 0 = y 0 + if ν = 0 then 1 else 0 := by
  by_cases h : ν = 0
  · subst h
    simp
  · simp [h]

/-- **The transverse seams `σ₂ σ₃` of the straight torus read on the cylinder**: on the link
`y → y + e_ν`, `(-1)^{Δ ⌊y₂ / 4a⌋}` times the seam of `x₃ mod c`. -/
theorem readLinkField_transverseSeams_mk (y : Fin 3 → ℤ) (ν : Fin 3) :
    readLinkField (planeProj hSΛ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃)
        (linkEquiv ((y : PlaneCylinder S), ν)) =
      (-1) ^ ((y + Pi.single ν 1 : Fin 3 → ℤ) 1 / ((2 * (2 * a) : ℕ) : ℤ) -
        y 1 / ((2 * (2 * a) : ℕ) : ℤ)) * if ν = 2 ∧ ((y 2 : ℤ) : ZMod c) = -1 then -1 else 1 := by
  have : NeZero (2 * (2 * a)) := ⟨by have := NeZero.ne a; omega⟩
  change (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃)
    (linkEquiv (((y + 0 : Fin 3 → ℤ) : (Fin 3 → ℤ) ⧸ Λ), ν)) = _
  rw [add_zero, Pi.mul_apply, axisCoordSeam_mk_eq_zpow, axisCoordSeam_linkEquiv, axisCoord_mk]

/-- **The gauged background of `D(a, 2a, c)` read on the cylinder at `s e₁`**: on the link
`y → y + e_ν`, `(-1)^{E(y + s e₁ + e_ν) - E(y + s e₁)}` times the seam of `x₃ mod c`. -/
theorem readLinkField_diagTorusAxis_mk (s : ℤ) (y : Fin 3 → ℤ) (ν : Fin 3) :
    readLinkField (planeProj hSΓ) (axisStep s)
        (diagTorusBackground a (2 * a) c 1 1 1 *
          gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
            (diagTorusAxisGauge a c))
        (linkEquiv ((y : PlaneCylinder S), ν)) =
      (-1) ^ (axisTwistExp a (y + Pi.single ν 1 + s • Pi.single 0 1) -
        axisTwistExp a (y + s • Pi.single 0 1)) *
        if ν = 2 ∧ ((y 2 : ℤ) : ZMod c) = -1 then -1 else 1 := by
  have hx : planeProj hSΓ ((y : PlaneCylinder S) + axisStep s) =
      ((y + s • Pi.single 0 1 : Fin 3 → ℤ) :
        (Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)) := by
    rw [axisStep, show ((y : PlaneCylinder S)) = planeCylinderHom S y from rfl, ← map_add,
      planeProj_planeCylinderHom]
  rw [readLinkField_linkEquiv, hx, diagTorusBackground_mul_gaugeLinkField_mk,
    axisCoordSeam_linkEquiv, axisCoord_mk, add_right_comm]
  simp

variable {hS} in
/-- **A link in the window `[o - δ, H + δ]` of a slab** starts at `o - δ ≤ 2 x₁` and ends at
`2 x₁ ≤ H + δ`. -/
theorem coord_bounds_of_mem_slabWindowCells {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {δ o H : ℤ} {y : Fin 3 → ℤ} {ν : Fin 3}
    (hb : linkEquiv ((y : PlaneCylinder S), ν) ∈
      slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1) :
    o - δ ≤ 2 * y 0 ∧ 2 * (y + Pi.single ν 1 : Fin 3 → ℤ) 0 ≤ H + δ := by
  have hb' := (mem_windowCells hfin).1 hb
  have h1 : o - δ ≤ planeHeight hS (y : PlaneCylinder S) := by
    have := hb'.1
    rwa [heightMin_plane_axis] at this
  have h2 := hb'.2
  rw [heightMax_plane_axis] at h2
  have hy : planeHeight hS (y : PlaneCylinder S) = 2 * y 0 := planeHeight_axis_mk hS y
  rw [add_single_apply_zero]
  change planeHeight hS (y : PlaneCylinder S) + _ ≤ _ at h2
  by_cases h : ν = 0
  · subst h
    have hd : (0 : Fin 3) ∈ ((linkEquiv ((y : PlaneCylinder S), (0 : Fin 3))).dirs :
        Finset (Fin 3)) := by simp
    simp only [hd, ↓reduceIte] at h2 ⊢
    omega
  · have hd : (0 : Fin 3) ∉ ((linkEquiv ((y : PlaneCylinder S), ν)).dirs : Finset (Fin 3)) := by
      simp [Ne.symm h]
    simp only [hd, ↓reduceIte, h] at h2 ⊢
    omega

omit [NeZero a] in
/-- On the window of a slab below `x₁ = a` the twist exponent is `⌊x₂ / 4a⌋`. -/
theorem axisTwistExp_add_smul_of_lt {y : Fin 3 → ℤ} {s : ℤ} (h0 : 0 ≤ y 0 + s)
    (h1 : y 0 + s < a) :
    axisTwistExp a (y + s • Pi.single 0 1) = y 1 / ((2 * (2 * a) : ℕ) : ℤ) := by
  rw [axisTwistExp_of_lt a (by simpa using h0) (by simpa using h1)]
  simp

/-- **The gauged background of `D(a, 2a, c)` on the window `[o - δ, H + δ]` of a slab at `B e₁`
whose links run in `0 ≤ x₁ < a` is `τ'`** (`-1 ≤ o - δ + 2B`, `H + δ + 2B < 2a`), the pullback of
the transverse seams `σ₂ σ₃` of the straight torus. -/
theorem readLinkField_diagTorusAxis_of_lt {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite}
    {v : PlaneCylinder S} {B δ o H : ℤ} (hv : v = axisStep B) (hlo : -1 ≤ o - δ + 2 * B)
    (hhi : H + δ + 2 * B < 2 * a) {b : CubicalCell (PlaneCylinder S) (Fin 3) 1}
    (hb : b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1) :
    readLinkField (planeProj hSΓ) v
        (diagTorusBackground a (2 * a) c 1 1 1 *
          gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
            (diagTorusAxisGauge a c)) b =
      readLinkField (planeProj hSΛ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃) b := by
  subst hv
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨hy0, hy1⟩ := coord_bounds_of_mem_slabWindowCells hb
  have hle : y 0 ≤ (y + Pi.single ν 1 : Fin 3 → ℤ) 0 := by
    rw [add_single_apply_zero]
    split_ifs <;> omega
  rw [readLinkField_diagTorusAxis_mk, readLinkField_transverseSeams_mk,
    axisTwistExp_add_smul_of_lt (a := a) (y := y + Pi.single ν 1) (s := B) (by omega)
      (by omega),
    axisTwistExp_add_smul_of_lt (a := a) (y := y) (s := B) (by omega) (by omega)]

/-- **On the window `[o - δ, H + δ]` of a slab at `B e₁`, `B + t = a`, the gauged background of
`D(a, 2a, c)` is `τ' · dG`** when the links of the window run in `0 ≤ x₁ - B ≤ t`
(`-1 ≤ o - δ`, `H + δ ≤ 2t + 1`): `G = ±1` equal to `1` below the height `2t`; at the height `2t`,
`G = -(-1)^{⌊(x₂ + a)/4a⌋ - ⌊x₂/4a⌋}` carries the closing seam of `x₁ mod a` and the twist of the
closing vector `a e₋ = a e₁ - a e₂`. -/
theorem exists_readLinkField_diagTorusAxis_last
    {hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite} {v : PlaneCylinder S} {t B δ o H : ℤ}
    (hv : v = axisStep B) (hB0 : 0 ≤ B) (hB : B + t = a) (hlo : -1 ≤ o - δ)
    (hhi : H + δ ≤ 2 * t + 1) :
    ∃ G : PlaneCylinder S → Circle, (∀ x, G x = 1 ∨ G x = -1) ∧
      (∀ x, planeHeight hS x < 2 * t → G x = 1) ∧
      ∀ b ∈ slabWindowCells (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin δ o H 1,
        readLinkField (planeProj hSΓ) v
            (diagTorusBackground a (2 * a) c 1 1 1 *
              gaugeLinkField (QuotientAddGroup.mk' (diagTorus (a : ℤ) ((2 * a : ℕ) : ℤ) (c : ℤ)))
                (diagTorusAxisGauge a c)) b =
          (readLinkField (planeProj hSΛ) 0 (axisCoordSeam 1 h₂ * axisCoordSeam 2 h₃) *
            gaugeLinkField (planeCylinderHom S) G) b := by
  subst hv
  have hq0 : ((2 * (2 * a) : ℕ) : ℤ) ≠ 0 := by
    have := NeZero.ne a
    positivity
  let E : (Fin 3 → ℤ) → ℤ := fun y ↦
    if t ≤ y 0 then 1 + (y 1 + a) / ((2 * (2 * a) : ℕ) : ℤ) - y 1 / ((2 * (2 * a) : ℕ) : ℤ)
    else 0
  have hE : ∀ y v, v ∈ S → E (y + v) = E y := by
    intro y v hv
    have h0 : v 0 = 0 := apply_zero_eq_zero_of_axisNormal hS v hv
    obtain ⟨n, hn⟩ := h₂ v (hSΛ hv)
    simp only [E, Pi.add_apply, h0, add_zero]
    split_ifs
    · rw [show y 1 + v 1 + a = (y 1 + a) + ((2 * (2 * a) : ℕ) : ℤ) * n by rw [hn]; ring,
        hn, Int.add_mul_ediv_left _ _ hq0, Int.add_mul_ediv_left _ _ hq0]
      ring
    · rfl
  let G : PlaneCylinder S → Circle := Quotient.lift (fun y ↦ (-1 : Circle) ^ E y)
    fun y y' h ↦ by
      have he := hE y (-y + y') (QuotientAddGroup.leftRel_apply.1 h)
      rw [add_neg_cancel_left] at he
      simp only [he]
  have hG : ∀ y : Fin 3 → ℤ, G (y : PlaneCylinder S) = (-1) ^ E y := fun _ ↦ rfl
  have hEt : ∀ y : Fin 3 → ℤ, 0 ≤ y 0 → y 0 ≤ t →
      axisTwistExp a (y + B • Pi.single 0 1) =
        y 1 / ((2 * (2 * a) : ℕ) : ℤ) + E y := by
    intro y h0 h1
    by_cases h : t ≤ y 0
    · have hy : y 0 = t := le_antisymm h1 h
      rw [axisTwistExp_of_eq a (z := y + B • Pi.single 0 1)
        (by simp [hy]; linarith)]
      simp only [E, h, ↓reduceIte]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ne_eq, one_ne_zero, not_false_eq_true,
        Pi.single_eq_of_ne, mul_zero, add_zero]
      ring
    · rw [axisTwistExp_of_lt a (z := y + B • Pi.single 0 1) (by simp; linarith)
        (by simp; linarith)]
      simp only [E, h, ↓reduceIte]
      simp
  refine ⟨G, fun x ↦ ?_, fun x hx ↦ ?_, fun b hb ↦ ?_⟩
  · induction x using QuotientAddGroup.induction_on with
    | H y => exact neg_one_zpow_eq_one_or _
  · induction x using QuotientAddGroup.induction_on with
    | H y =>
      have hy : planeHeight hS (y : PlaneCylinder S) = 2 * y 0 := planeHeight_axis_mk hS y
      rw [hG]
      simp only [E, show ¬t ≤ y 0 by omega, ↓reduceIte, zpow_zero]
  · obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨hy0, hy1⟩ := coord_bounds_of_mem_slabWindowCells hb
    have hle : y 0 ≤ (y + Pi.single ν 1 : Fin 3 → ℤ) 0 := by
      rw [add_single_apply_zero]
      split_ifs <;> omega
    have hy0' : 0 ≤ (y + Pi.single ν 1 : Fin 3 → ℤ) 0 := by omega
    have hy1' : (y + Pi.single ν 1 : Fin 3 → ℤ) 0 ≤ t := by omega
    have hy0'' : 0 ≤ y 0 := by omega
    have hy1'' : y 0 ≤ t := by omega
    rw [readLinkField_diagTorusAxis_mk, Pi.mul_apply,
      readLinkField_transverseSeams_mk, gaugeLinkField_linkEquiv, hEt _ hy0' hy1',
      hEt _ hy0'' hy1'', show ((y : PlaneCylinder S) + planeCylinderHom S (Pi.single ν 1)) =
        ((y + Pi.single ν 1 : Fin 3 → ℤ) : PlaneCylinder S) from rfl, hG, hG,
      show (y + Pi.single ν 1 : Fin 3 → ℤ) 1 / ((2 * (2 * a) : ℕ) : ℤ) + E (y + Pi.single ν 1) -
          (y 1 / ((2 * (2 * a) : ℕ) : ℤ) + E y) =
        ((y + Pi.single ν 1 : Fin 3 → ℤ) 1 / ((2 * (2 * a) : ℕ) : ℤ) -
          y 1 / ((2 * (2 * a) : ℕ) : ℤ)) + (-E y + E (y + Pi.single ν 1)) by ring,
      zpow_add, zpow_add, zpow_neg]
    ac_rfl

end Read

end AbelianGauge
