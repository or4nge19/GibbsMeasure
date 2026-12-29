/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenSchauderMixed

/-!
# Base-scale Hölder bounds read at the scale of an observation site

On a multiscale geometry, a field with a weighted value bound `B ℓ(z)^p e^{-λ D(z, c₀)}` whose
transported differences along the words of length at most `ℓ(x)` from `x` are at most
`B_H ℓ(x)^p (|w| / ℓ(x))^β e^{-λ D(x, c₀)}` has the transported Hölder bound of CMP 99 (3.40) at
the scale `ℓ(y)` of an observation site `y`, and its product with a cutoff `ζ` near `y` has the
form of the left sides of (3.43)–(3.45), `(‖ζ‖_β + |ζ|) ℓ(y)^{-β}` times the weight.

* `norm_apply_sub_le_zpow_of_torusDist_le_of_holder`: the reading at `y`, for `x` near `y` and
  `|w| ≤ ℓ(y)`;
* `norm_apply_smul_sub_smul_le_zpow_of_holder`: the cut form, at every site and for every word;
* `le_mul_mul_of_le_mul_of_le_mul`, `add_le_mul_mul_of_le_mul_of_one_le`: the two cases of the
  reading, as real algebra.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, Comm. Math. Phys.
  99 (1985), 389–434, (3.40)–(3.45), pp. 397–398.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

/-- The short words of the reading: `v ≤ B_H W_x r_x`, `W_x ≤ L_f W_y`, `r_x ≤ L r_y` give
`v ≤ (B_H + 2 B) (L_f L) W_y r_y`. -/
theorem le_mul_mul_of_le_mul_of_le_mul {v BH B Lf L Wx Wy rx ry : ℝ} (hBH : 0 ≤ BH) (hB : 0 ≤ B)
    (hWx0 : 0 ≤ Wx) (hrx0 : 0 ≤ rx) (hWx : Wx ≤ Lf * Wy) (hrx : rx ≤ L * ry)
    (hv : v ≤ BH * Wx * rx) : v ≤ (BH + 2 * B) * (Lf * L) * Wy * ry := by
  have h1 : 0 ≤ Lf * Wy := hWx0.trans hWx
  have h2 : 0 ≤ L * ry := hrx0.trans hrx
  calc v ≤ BH * Wx * rx := hv
    _ ≤ BH * (Lf * Wy) * (L * ry) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hWx hBH) hrx hrx0 (mul_nonneg hBH h1)
    _ = BH * ((Lf * Wy) * (L * ry)) := by ring
    _ ≤ (BH + 2 * B) * ((Lf * Wy) * (L * ry)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg h1 h2)
    _ = (BH + 2 * B) * (Lf * L) * Wy * ry := by ring

/-- The long words of the reading: `v ≤ B W' + B W`, `W', W ≤ L_f W_y` and `1 ≤ L r_y` give
`v ≤ (B_H + 2 B) (L_f L) W_y r_y`. -/
theorem add_le_mul_mul_of_le_mul_of_one_le {v BH B Lf L W' W Wy ry : ℝ} (hBH : 0 ≤ BH)
    (hB : 0 ≤ B) (hLf : 0 ≤ Lf) (hWy : 0 ≤ Wy) (hW' : W' ≤ Lf * Wy) (hW : W ≤ Lf * Wy)
    (hLr : 1 ≤ L * ry) (hv : v ≤ B * W' + B * W) : v ≤ (BH + 2 * B) * (Lf * L) * Wy * ry := by
  have h0 : 0 ≤ Lf * Wy := mul_nonneg hLf hWy
  calc v ≤ B * W' + B * W := hv
    _ ≤ 2 * B * (Lf * Wy) := by linarith [mul_le_mul_of_nonneg_left hW' hB,
        mul_le_mul_of_nonneg_left hW hB]
    _ ≤ 2 * B * (Lf * Wy) * (L * ry) :=
      le_mul_of_one_le_right (mul_nonneg (mul_nonneg zero_le_two hB) h0) hLr
    _ = 2 * B * ((Lf * L) * Wy * ry) := by ring
    _ ≤ (BH + 2 * B) * ((Lf * L) * Wy * ry) := by
      have h3 : 0 ≤ (Lf * L) * Wy * ry := by
        have h4 := mul_nonneg h0 (zero_le_one.trans hLr)
        linarith
      exact mul_le_mul_of_nonneg_right (by linarith) h3
    _ = (BH + 2 * B) * (Lf * L) * Wy * ry := by ring

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **A base-scale Hölder bound read at the scale of an observation site**: if
`‖f z‖ ≤ B ℓ(z)^p e^{-λ D(z, c₀)}` at every site and the transported differences of `f` along the
words `w` of length at most `ℓ(x)` from `x` are at most `B_H ℓ(x)^p (|w| / ℓ(x))^β e^{-λ D(x, c₀)}`,
`0 ≤ β ≤ 1`, then for `x` within `r₁ ℓ(y)` of `y` and `|w| ≤ ℓ(y)` they are at most
`(B_H + 2 B) L^{|p|+1} e^{λ (r₁ + 1) L} ℓ(y)^p e^{-λ D(y, c₀)} (|w| / ℓ(y))^β`
(`ϱ ≥ 2 (r₁ + 1) L`): for `|w| ≤ ℓ(x)` the scales compare (`ℓ(y) ≤ L ℓ(x)`), otherwise the values at
both ends with `1 ≤ L (|w| / ℓ(y))^β`. -/
theorem norm_apply_sub_le_zpow_of_torusDist_le_of_holder {E : Type*} [SeminormedAddCommGroup E]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hϱ : 2 * (r₁ + 1) * L ≤ ϱ) (p : ℤ) {lam : ℝ} (hlam : 0 ≤ lam)
    (c₀ : ι → ZMod n) {f : (ι → ZMod n) → E} {T : (ι → ZMod n) → List (ι × Bool) → E → E}
    (hT : ∀ x w a, ‖T x w a‖ ≤ ‖a‖) {B BH β : ℝ} (hB : 0 ≤ B) (hBH : 0 ≤ BH) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1)
    (hf : ∀ z, ‖f z‖ ≤
      B * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)))
    (hfH : ∀ x (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - f x‖ ≤
        BH * layerScale L k Ω x ^ p * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))
    {x y : ι → ZMod n} (hx : torusDist y x ≤ r₁ * layerScale L k Ω y) {w : List (ι × Bool)}
    (hw : (w.length : ℝ) ≤ layerScale L k Ω y) :
    ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - f x‖ ≤
      (BH + 2 * B) * ((L : ℝ) ^ (p.natAbs + 1) * Real.exp (lam * ((r₁ + 1) * L))) *
        (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) *
          ((w.length : ℝ) / layerScale L k Ω y) ^ β := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have hℓy := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hr0 : 0 ≤ r₁ + 1 := by linarith
  have hx0 : torusDist y x ≤ (r₁ + 1) * layerScale L k Ω y :=
    hx.trans (mul_le_mul_of_nonneg_right (by linarith) hℓy.le)
  have hxw : torusDist y (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤
      (r₁ + 1) * layerScale L k Ω y := by
    have h1 := torusDist_triangle y x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)
    have h2 := torusDist_pathEnd_le x w
    rw [torusDist_comm] at h2
    calc _ ≤ _ := h1
      _ ≤ r₁ * layerScale L k Ω y + layerScale L k Ω y := add_le_add hx (h2.trans hw)
      _ = (r₁ + 1) * layerScale L k Ω y := by ring
  have hcx := layerScale_zpow_mul_exp_le_of_torusDist_le hgeom hsep hr0 hϱ p hlam c₀ y x hx0
  have hcw := layerScale_zpow_mul_exp_le_of_torusDist_le hgeom hsep hr0 hϱ p hlam c₀ y _ hxw
  obtain ⟨h1, -, -⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep hr0 hϱ hx0
  have hℓyx : layerScale L k Ω y ≤ L * layerScale L k Ω x := by
    unfold layerScale
    calc (L : ℝ) ^ layer k Ω y ≤ (L : ℝ) ^ (layer k Ω x + 1) := pow_le_pow_right₀ hL1 (by omega)
      _ = L * (L : ℝ) ^ layer k Ω x := by ring
  have hWx0 : 0 ≤ layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
    mul_nonneg (zpow_pos hℓx p).le (Real.exp_pos _).le
  have hry0 : 0 ≤ ((w.length : ℝ) / layerScale L k Ω y) ^ β := by positivity
  refine le_trans ?_ (le_of_eq (by ring : (BH + 2 * B) * (((L : ℝ) ^ p.natAbs *
    Real.exp (lam * ((r₁ + 1) * L))) * L) *
      (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) *
        ((w.length : ℝ) / layerScale L k Ω y) ^ β = _))
  by_cases hwx : (w.length : ℝ) ≤ layerScale L k Ω x
  · have h3 : (w.length : ℝ) / layerScale L k Ω x ≤
        L * ((w.length : ℝ) / layerScale L k Ω y) := by
      rw [mul_div_assoc', div_le_div_iff₀ hℓx hℓy]
      have h4 := mul_le_mul_of_nonneg_left hℓyx (Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)
      linarith
    have hr : ((w.length : ℝ) / layerScale L k Ω x) ^ β ≤
        L * ((w.length : ℝ) / layerScale L k Ω y) ^ β :=
      calc _ ≤ (L * ((w.length : ℝ) / layerScale L k Ω y)) ^ β :=
            Real.rpow_le_rpow (by positivity) h3 hβ0
        _ = (L : ℝ) ^ β * ((w.length : ℝ) / layerScale L k Ω y) ^ β :=
            Real.mul_rpow hL0.le (by positivity)
        _ ≤ L * ((w.length : ℝ) / layerScale L k Ω y) ^ β :=
            mul_le_mul_of_nonneg_right
              ((Real.rpow_le_rpow_of_exponent_le hL1 hβ1).trans_eq (Real.rpow_one _)) hry0
    exact le_mul_mul_of_le_mul_of_le_mul hBH hB hWx0 (by positivity) hcx hr
      ((hfH x w hwx).trans_eq (by ring))
  · have h3 : 1 / (L : ℝ) ≤ (w.length : ℝ) / layerScale L k Ω y := by
      rw [div_le_div_iff₀ hL0 hℓy, one_mul]
      have h4 := mul_le_mul_of_nonneg_right (not_le.1 hwx).le hL0.le
      linarith
    have h5 : 1 / (L : ℝ) ≤ (1 / (L : ℝ)) ^ β := by
      have h := Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / L)
        (div_le_one_of_le₀ hL1 hL0.le) hβ1
      rwa [Real.rpow_one] at h
    have hLr : 1 ≤ (L : ℝ) * ((w.length : ℝ) / layerScale L k Ω y) ^ β := by
      have h := mul_le_mul_of_nonneg_left (h5.trans (Real.rpow_le_rpow (by positivity) h3 hβ0))
        hL0.le
      rwa [mul_one_div_cancel hL0.ne'] at h
    refine add_le_mul_mul_of_le_mul_of_one_le hBH hB (by positivity)
      (mul_nonneg (zpow_pos hℓy p).le (Real.exp_pos _).le) hcw hcx hLr ?_
    exact (norm_sub_le _ _).trans (add_le_add ((hT _ _ _).trans ((hf _).trans_eq (by ring)))
      ((hf x).trans_eq (by ring)))

/-- **The cut form of a base-scale Hölder bound at the scale of an observation site**: under the
hypotheses of `norm_apply_sub_le_zpow_of_torusDist_le_of_holder`, with `T` `ℂ`-linear, for a scalar
`ζ` with `‖ζ‖ ≤ Z`, vanishing outside `r₁ ℓ(y)` of `y` and with
`ℓ(y)^β ‖ζ(z') - ζ(z)‖ ≤ Z_β d(z, z')^β` whenever `d(z, z') ≤ ℓ(y)`, at every site `x` and for
every word `w` from `x`: `‖T_w (ζ f)(x_w) - (ζ f)(x)‖ ≤
(B_H + 4 B) L^{|p|+1} e^{λ (r₁ + 1) L} (Z_β + Z) ℓ(y)^{1-β} |w|^β ℓ(y)^{p-1} e^{-λ D(y, c₀)}`
(`norm_apply_smul_sub_smul_le_rpow` at the scale `ℓ(y)`). -/
theorem norm_apply_smul_sub_smul_le_zpow_of_holder {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    {r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hϱ : 2 * (r₁ + 1) * L ≤ ϱ) (p : ℤ) {lam : ℝ} (hlam : 0 ≤ lam)
    (c₀ : ι → ZMod n) {f : (ι → ZMod n) → E} {T : (ι → ZMod n) → List (ι × Bool) → E →L[ℂ] E}
    (hT : ∀ x w a, ‖T x w a‖ ≤ ‖a‖) {B BH β : ℝ} (hB : 0 ≤ B) (hBH : 0 ≤ BH) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1)
    (hf : ∀ z, ‖f z‖ ≤
      B * layerScale L k Ω z ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)))
    (hfH : ∀ x (w : List (ι × Bool)), (w.length : ℝ) ≤ layerScale L k Ω x →
      ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - f x‖ ≤
        BH * layerScale L k Ω x ^ p * ((w.length : ℝ) / layerScale L k Ω x) ^ β *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))
    {y : ι → ZMod n} {ζ : (ι → ZMod n) → ℂ} {Z Zβ : ℝ} (hZβ : 0 ≤ Zβ) (hζZ : ∀ z, ‖ζ z‖ ≤ Z)
    (hζy : ∀ z, ζ z ≠ 0 → torusDist y z ≤ r₁ * layerScale L k Ω y)
    (hζβ : ∀ z z', torusDist z z' ≤ layerScale L k Ω y →
      layerScale L k Ω y ^ β * ‖ζ z' - ζ z‖ ≤ Zβ * torusDist z z' ^ β)
    (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖T x w (ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) •
        f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - ζ x • f x‖ ≤
      (BH + 4 * B) * ((L : ℝ) ^ (p.natAbs + 1) * Real.exp (lam * ((r₁ + 1) * L))) * (Zβ + Z) *
        layerScale L k Ω y ^ (1 - β) * (w.length : ℝ) ^ β *
          (layerScale L k Ω y ^ (p - 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓy := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  have hr0 : 0 ≤ r₁ + 1 := by linarith
  have hLf : 0 ≤ (L : ℝ) ^ (p.natAbs + 1) * Real.exp (lam * ((r₁ + 1) * L)) := by positivity
  have hval : ∀ z, ζ z ≠ 0 → ‖f z‖ ≤
      B * ((L : ℝ) ^ (p.natAbs + 1) * Real.exp (lam * ((r₁ + 1) * L))) *
        layerScale L k Ω y ^ (p : ℝ) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    intro z hz
    have hz' : torusDist y z ≤ (r₁ + 1) * layerScale L k Ω y :=
      (hζy z hz).trans (mul_le_mul_of_nonneg_right (by linarith) hℓy.le)
    have hc := layerScale_zpow_mul_exp_le_of_torusDist_le hgeom hsep hr0 hϱ p hlam c₀ y z hz'
    have hLL : (L : ℝ) ^ p.natAbs ≤ (L : ℝ) ^ (p.natAbs + 1) := pow_le_pow_right₀ hL1 (by omega)
    rw [Real.rpow_intCast]
    calc ‖f z‖ ≤ B * (layerScale L k Ω z ^ p *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀))) := (hf z).trans_eq (by ring)
      _ ≤ B * ((L : ℝ) ^ p.natAbs * Real.exp (lam * ((r₁ + 1) * L)) *
          (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))) :=
        mul_le_mul_of_nonneg_left hc hB
      _ ≤ B * ((L : ℝ) ^ (p.natAbs + 1) * Real.exp (lam * ((r₁ + 1) * L)) *
          (layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLL
          (Real.exp_pos _).le) (mul_nonneg (zpow_pos hℓy p).le (Real.exp_pos _).le)) hB
      _ = _ := by ring
  have hexp : layerScale L k Ω y ^ ((p : ℝ) - β) =
      layerScale L k Ω y ^ (1 - β) * layerScale L k Ω y ^ (p - 1) := by
    rw [← Real.rpow_intCast, ← Real.rpow_add hℓy]
    congr 1
    push_cast
    ring
  have hQ : ζ x ≠ 0 → (w.length : ℝ) ≤ layerScale L k Ω y →
      ‖T x w (f (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - f x‖ ≤
        (BH + 2 * B) * ((L : ℝ) ^ (p.natAbs + 1) * Real.exp (lam * ((r₁ + 1) * L))) *
          layerScale L k Ω y ^ ((p : ℝ) - β) * (w.length : ℝ) ^ β *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) := by
    intro hx hw
    refine (norm_apply_sub_le_zpow_of_torusDist_le_of_holder hgeom hsep hr₁ hϱ p hlam c₀
      (fun x w a ↦ hT x w a) hB hBH hβ0 hβ1 hf hfH (hζy x hx) hw).trans_eq ?_
    rw [Real.div_rpow (Nat.cast_nonneg _) hℓy.le, Real.rpow_sub hℓy, ← Real.rpow_intCast]
    ring
  have hζ' : (w.length : ℝ) ≤ layerScale L k Ω y → layerScale L k Ω y ^ β *
      ‖ζ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) - ζ x‖ ≤ Zβ * (w.length : ℝ) ^ β := by
    intro hw
    have hd : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ w.length := by
      rw [torusDist_comm]
      exact torusDist_pathEnd_le x w
    have hd0 : 0 ≤ torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) := by
      unfold torusDist
      exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    exact (hζβ _ _ (hd.trans hw)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd0 hd hβ0) hZβ)
  refine (norm_apply_smul_sub_smul_le_rpow (T x w) (hT x w) hℓy (Nat.cast_nonneg _) hβ0 hZβ
    (mul_nonneg hB hLf) (mul_nonneg (by linarith) hLf) (Real.exp_pos _).le (hζZ _) (hζZ _)
    (hval _) (hval _) hQ hζ').trans_eq ?_
  rw [hexp]
  ring

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.le_mul_mul_of_le_mul_of_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.le_mul_mul_of_le_mul_of_le_mul

/-- info:
'LatticeGauge.Multiscale.add_le_mul_mul_of_le_mul_of_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.add_le_mul_mul_of_le_mul_of_one_le

/-- info:
'LatticeGauge.Multiscale.norm_apply_sub_le_zpow_of_torusDist_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_sub_le_zpow_of_torusDist_le_of_holder

/-- info:
'LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le_zpow_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_smul_sub_smul_le_zpow_of_holder
