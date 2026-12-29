/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ContourRadii
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomain
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceBasis

/-!
# The contour domains of the fluctuation localization

[NL1, prop:rgnl-contour-domains] (Proposition 5.1) at the charge constants, on the straight-line
block step of `Abelian/LineDomain`. The thresholds of the connection domains are
`θᵢ = e^{-3/4 + i ε}` (`connectionThreshold e ε i`), the external domain `𝔛_k` has the bounds
`e^{-1 + 2ε}`, `e^{-1 + 3ε}`, and the total-connection domain `G̃_k` the bound `e^{-1 + ε}`.

* `exists_isLocallyRegular_weakenedFluctuation_contour` (the fluctuation bound): with the
  polydisc data of MBM1 and the box `Box_k = {|ζ(Υ)| ≤ p₀}`, `p₀ ≤ e^{-ε/4}`, of the coordinates
  `ζ` of the fluctuation space in its orthonormal basis `{Υ}` (`sliceBasis`), the weakened
  fluctuation field `Z(s, s') = 𝒵(s, s') ζ = H(s) C C^{1/2}(s') ζ` has the three norms at most
  `½ e^{-ε/2}` (`|Z|_* ≤ ½ e^{-ε/2}`), under the charge condition
  `2 C R^{n_P + n_R} e^{ε/4} ≤ 1` ([NL1]'s `2 c_C C_w² c_γ² e^{ε/4} ≤ 1`, with the constant `C`
  of the fluctuation bound, which contains the row sums `∑_Υ |E(l, Υ)| ≤ #κ + 1` of the basis).
* `isLocallyGaugeRegular_add_smul_of_isSplitGaugeRegular` (the first inclusion): for `A ∈ R̃_k^-`
  (global bounds `(1 - e^ε) θᵢ`, local real bounds `θᵢ`), `|Z|_* ≤ ½ e^{-ε/2}` and `|t| ≤ r₁`,
  `A + t Z ∈ R̃_k`.
* `isLocallyGaugeBounded_add_of_isDifferenceBounded` (the second
  inclusion, [NL1, eq:rg-total-domain-inclusion]): `R̃_k + 𝔛_k ⊆ G̃_k` under
  `e^{1/4} + e^ε ≤ 1`.
* `contourDomain_mem` (Proposition 5.1): for `A ∈ R̃_k^-`, `C ∈ 𝔛_k` (open domains,
  `Extraction.splitGaugeDomain`, `Extraction.differenceDomain`), the polydisc parameters, the box
  and `|t| ≤ r₁`, `(A + t Z, C) ∈ R̃_k × 𝔛_k` and `A + C + t Z ∈ G̃_k`.
* `charge_mul_abs_im_add_le`, `charge_mul_norm_curlC_add_le`
  ([NL1, eq:rg-total-imaginary-curvature-bounds]): on `R̃_k + 𝔛_k`,
  `𝔦 = e n ‖Im (A + C)‖ ≤ e^{1/4 + ε} + e^{2ε}` (at most `1`,
  `rpow_add_rpow_imaginary_le_one`) and, for `1 ≤ R`,
  `q_d = e n ‖n curl (A + C)‖ ≤ 4 e^{1/4 + 2ε} + 2 e^{3ε}`, from the split-domain bounds
  `IsSplitGaugeRegular.mul_norm_curlC_le` and `Extraction.IsDifferenceBounded.mul_norm_curlC_le`.

The balls of `G̃_k` here have the radius `R` of those of `R̃_k`; NLM1's enlarged cubes
`□^{∼5} ⊆ □^†` are reached by `IsLocallyGaugeBounded.mono_radius`.

The radii of Proposition 5.1 are `Renormalization/ContourRadii` (`contourRadii_le`, with the
repaired second radius `contourRadius₂'` of `contourRadius₂'_le`).

The box is [NL1]'s `Box_k` (`ζ ∈ Box_k` in prop:rgnl-contour-domains), the box of [MB1,
eq:photon-Gaussian-box-mass] on the basis coordinates, which is the box of the photon tower
(`Abelian/LineTowerDensity`); the weakened root acts on the fluctuation `E ζ`.

## References

* [NL1] *Nonlinear renormalization step* (`NLM1.tex` of the paper host), §2.3 and §5.1,
  Proposition 5.1 `prop:rgnl-contour-domains`.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace LatticeGauge.Abelian

variable {M : ℕ}

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]
  {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ} {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}

/-- **The curvature on the split domain** ([NL1, eq:rg-total-imaginary-curvature-bounds]): for
`1 ≤ R`, `n ‖n curl B‖ ≤ 2 t₂ + 2 u₂` on every plaquette. The plaquette lies in the ball of
blocks about the block of its base site, where the real-gauge part has the curl of its local
representative. -/
theorem IsSplitGaugeRegular.mul_norm_curlC_le (hM : 0 < M) (hR : 1 ≤ R)
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B)
    (p : LatticePlaquette (ι → ZMod (n * N)) ι) :
    (n : ℝ) * ‖(n : ℂ) * curlC (fun μ ↦ Pi.single μ 1) B p‖ ≤ 2 * t₂ + 2 * u₂ := by
  obtain ⟨B₀, B₁, rfl, -, h₁, h₀⟩ := h
  obtain ⟨ν, hν⟩ := h₀ (torusBlockIndex n N p.site)
  set D : LatticeLink (ι → ZMod (n * N)) ι → ℂ :=
    fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ) with hD
  have hy := mem_enlargedCube_torusBlockIndex hM (by linarith) p.site
  have hy1 := add_single_mem_enlargedCube_torusBlockIndex hM hR p.site p.dir1
  have hy2 := add_single_mem_enlargedCube_torusBlockIndex hM hR p.site p.dir2
  set s := p.site
  have key : (n : ℂ) * curlC (fun μ ↦ Pi.single μ 1) (B₀ + B₁) p =
      ((n : ℂ) * (D ⟨s + Pi.single p.dir1 1, p.dir2⟩ - D ⟨s, p.dir2⟩) -
        (n : ℂ) * (D ⟨s + Pi.single p.dir2 1, p.dir1⟩ - D ⟨s, p.dir1⟩)) +
      ((n : ℂ) * (B₁ ⟨s + Pi.single p.dir1 1, p.dir2⟩ - B₁ ⟨s, p.dir2⟩) -
        (n : ℂ) * (B₁ ⟨s + Pi.single p.dir2 1, p.dir1⟩ - B₁ ⟨s, p.dir1⟩)) := by
    rw [curlC_eq_sub]
    simp only [hD, Pi.add_apply, gradient_apply, LatticeLink.target]
    rw [add_right_comm s (Pi.single p.dir1 1) (Pi.single p.dir2 1)]
    push_cast
    ring
  rw [key]
  have hne := p.dir1_lt_dir2.ne
  have a1 := hν.2.1 s hy p.dir1 hy1 p.dir2 hy2
    (add_single_add_single_mem_enlargedCube_torusBlockIndex hM hR s hne)
  have a2 := hν.2.1 s hy p.dir2 hy2 p.dir1 hy1
    (add_single_add_single_mem_enlargedCube_torusBlockIndex hM hR s hne.symm)
  have b1 := h₁.2.1 s (Set.mem_univ _) p.dir1 (Set.mem_univ _) p.dir2 (Set.mem_univ _)
    (Set.mem_univ _)
  have b2 := h₁.2.1 s (Set.mem_univ _) p.dir2 (Set.mem_univ _) p.dir1 (Set.mem_univ _)
    (Set.mem_univ _)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _)
    (norm_sub_le _ _))) hn).trans ?_
  nlinarith

end LatticeGauge.Abelian

namespace AbelianGauge

variable {M : ℕ}

/-- **The thresholds of the connection domains** `θᵢ = e^{-3/4 + i ε}`
([NL1, eq:connection-domains]). -/
def connectionThreshold (e ε : ℝ) (i : ℕ) : ℝ := e ^ (-3 / 4 + i * ε)

theorem connectionThreshold_pos {e ε : ℝ} (he : 0 < e) (i : ℕ) : 0 < connectionThreshold e ε i :=
  Real.rpow_pos_of_pos he _

/-- `e^x e^y = e^{x + y}` for a positive charge. -/
theorem rpow_mul_rpow_charge {e : ℝ} (he : 0 < e) (x y : ℝ) : e ^ x * e ^ y = e ^ (x + y) :=
  (Real.rpow_add he x y).symm

/-- `e e^x = e^{1 + x}` for a positive charge. -/
theorem mul_rpow_charge {e : ℝ} (he : 0 < e) (x : ℝ) : e * e ^ x = e ^ (1 + x) := by
  rw [Real.rpow_add he, Real.rpow_one]

/-- **The contour margin**: on the disc `|t| ≤ r₁`, a field of norms `½ e^{-ε/2}` adds at most
`e^ε θᵢ` (`i ≤ 3`): `r₁ ½ e^{-ε/2} = ¼ e^{-3/4 + 4ε} ≤ e^{-3/4 + (i + 1) ε}`. -/
theorem contourRadius₁_mul_le {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε) {i : ℕ}
    (hi : i ≤ 3) :
    contourRadius₁ e ε * (e ^ (-ε / 2) / 2) ≤ e ^ ε * connectionThreshold e ε i := by
  have h1 : contourRadius₁ e ε * (e ^ (-ε / 2) / 2) = e ^ (-3 / 4 + 4 * ε) / 4 := by
    rw [contourRadius₁, show e ^ (-3 / 4 + 4 * ε) = e ^ (-3 / 4 + 9 * ε / 2) * e ^ (-ε / 2) by
      rw [rpow_mul_rpow_charge he]; ring_nf]
    ring
  have h2 : e ^ ε * connectionThreshold e ε i = e ^ (-3 / 4 + (i + 1) * ε) := by
    rw [connectionThreshold, rpow_mul_rpow_charge he]; ring_nf
  rw [h1, h2]
  have hi' : ((i : ℝ) + 1) * ε ≤ 4 * ε := by
    have : (i : ℝ) + 1 ≤ 4 := by exact_mod_cast (show i + 1 ≤ 4 by omega)
    nlinarith
  have h3 : e ^ (-3 / 4 + 4 * ε) ≤ e ^ (-3 / 4 + (i + 1) * ε) :=
    Real.rpow_le_rpow_of_exponent_ge he he1 (by linarith)
  have h4 : 0 ≤ e ^ (-3 / 4 + 4 * ε) := (Real.rpow_pos_of_pos he _).le
  linarith

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Inclusion

variable {n N : ℕ} {R θ : ℝ} {A Z : LatticeLink (ι → ZMod (n * N)) ι → ℂ}

/-- **`A + t Z ∈ R̃_k`** ([NL1, prop:rgnl-contour-domains], first inclusion): for `A ∈ R̃_k^-`
(global bounds `(1 - e^ε) θᵢ`, local real bounds `θᵢ`), a field `Z` with `|Z|_* ≤ ½ e^{-ε/2}`
and `|t| ≤ r₁`. -/
theorem isLocallyGaugeRegular_add_smul_of_isSplitGaugeRegular {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1)
    (hε : 0 ≤ ε)
    (hA : IsSplitGaugeRegular n N M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) A)
    (hZ : IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      Z) {t : ℂ} (ht : ‖t‖ ≤ contourRadius₁ e ε) :
    IsLocallyGaugeRegular n N M R θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
      (connectionThreshold e ε 3) (A + t • Z) := by
  have hz : 0 ≤ e ^ (-ε / 2) / 2 := by positivity
  have hb (i : ℕ) (hi : i ≤ 3) :
      (1 - e ^ ε) * connectionThreshold e ε i + ‖t‖ * (e ^ (-ε / 2) / 2) ≤
        connectionThreshold e ε i := by
    have h := contourRadius₁_mul_le he he1 hε hi
    have h' : ‖t‖ * (e ^ (-ε / 2) / 2) ≤ contourRadius₁ e ε * (e ^ (-ε / 2) / 2) :=
      mul_le_mul_of_nonneg_right ht hz
    nlinarith
  exact (hA.add_isLocallyRegular (hZ.smul t)).mono (hb 1 (by norm_num)) (hb 2 (by norm_num))
    (hb 3 le_rfl) le_rfl le_rfl le_rfl

/-- **`R̃_k + 𝔛_k ⊆ G̃_k`** ([NL1, eq:rg-total-domain-inclusion]): under `e^{1/4} + e^ε ≤ 1`,
`e^{-3/4 + ε} + e^{-1 + 2ε} ≤ e^{-1 + ε}`. -/
theorem isLocallyGaugeBounded_add_of_isDifferenceBounded {e ε t₂ t₃ : ℝ}
    (he : 0 < e) (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1)
    (hA : IsLocallyGaugeRegular n N M R θ (connectionThreshold e ε 1) t₂ t₃ A)
    {C : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hC : Extraction.IsDifferenceBounded n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) C) :
    IsLocallyGaugeBounded n N M R (e ^ (-1 + ε)) (A + C) := by
  refine (IsLocallyGaugeRegular.isLocallyGaugeBounded_add hA (Real.rpow_pos_of_pos he _).le
    fun l ↦ hC.1 l.site l.dir).mono ?_
  have h1 : connectionThreshold e ε 1 = e ^ (1 / 4 : ℝ) * e ^ (-1 + ε) := by
    rw [connectionThreshold, rpow_mul_rpow_charge he]; ring_nf
  have h2 : e ^ (-1 + 2 * ε) = e ^ ε * e ^ (-1 + ε) := by
    rw [rpow_mul_rpow_charge he]; ring_nf
  rw [h1, h2, ← add_mul]
  have h0 : 0 ≤ e ^ (-1 + ε) := (Real.rpow_pos_of_pos he _).le
  nlinarith

omit [Fintype ι] in
/-- **The curvature on `𝔛_k`**: `n ‖n curl C‖ ≤ 2 t₂`. -/
theorem Extraction.IsDifferenceBounded.mul_norm_curlC_le {m : ℕ} {t₁ t₂ : ℝ}
    {C : LatticeLink (ι → ZMod m) ι → ℂ} (h : Extraction.IsDifferenceBounded n t₁ t₂ C)
    (p : LatticePlaquette (ι → ZMod m) ι) :
    (n : ℝ) * ‖(n : ℂ) * curlC (fun μ ↦ Pi.single μ 1) C p‖ ≤ 2 * t₂ := by
  have key : (n : ℂ) * curlC (fun μ ↦ Pi.single μ 1) C p =
      (n : ℂ) * (C ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ - C ⟨p.site, p.dir2⟩) -
        (n : ℂ) * (C ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - C ⟨p.site, p.dir1⟩) := by
    rw [curlC_eq_sub]
    ring
  rw [key]
  have b1 := h.2 p.site p.dir1 p.dir2
  have b2 := h.2 p.site p.dir2 p.dir1
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Nat.cast_nonneg _)).trans ?_
  nlinarith

/-- **The imaginary part on `R̃_k + 𝔛_k`** ([NL1, eq:rg-total-imaginary-curvature-bounds]):
`𝔦(A + C) = e n ‖Im (A + C)‖_∞ ≤ e^{1/4 + ε} + e^{2ε}`. -/
theorem charge_mul_abs_im_add_le {e ε t₂ t₃ : ℝ} (he : 0 < e)
    (hA : IsLocallyGaugeRegular n N M R θ (connectionThreshold e ε 1) t₂ t₃ A)
    {C : LatticeLink (ι → ZMod (n * N)) ι → ℂ} {t : ℝ}
    (hC : Extraction.IsDifferenceBounded n (e ^ (-1 + 2 * ε)) t C)
    (l : LatticeLink (ι → ZMod (n * N)) ι) :
    e * ((n : ℝ) * |((A + C) l).im|) ≤ e ^ (1 / 4 + ε) + e ^ (2 * ε) := by
  have m1 : e * connectionThreshold e ε 1 = e ^ (1 / 4 + ε) := by
    rw [connectionThreshold, mul_rpow_charge he]; ring_nf
  have m2 : e * e ^ (-1 + 2 * ε) = e ^ (2 * ε) := by
    rw [mul_rpow_charge he]; ring_nf
  have hA' := IsSplitGaugeRegular.mul_abs_im_le hA l
  have hC' : (n : ℝ) * |(C l).im| ≤ e ^ (-1 + 2 * ε) :=
    (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (Nat.cast_nonneg _)).trans
      (hC.1 l.site l.dir)
  have hsum : (n : ℝ) * |((A + C) l).im| ≤ connectionThreshold e ε 1 + e ^ (-1 + 2 * ε) := by
    rw [Pi.add_apply, Complex.add_im]
    refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    exact add_le_add hA' hC'
  rw [← m1, ← m2, ← mul_add]
  exact mul_le_mul_of_nonneg_left hsum he.le

/-- **The curvature on `R̃_k + 𝔛_k`** ([NL1, eq:rg-total-imaginary-curvature-bounds]): for
`1 ≤ R`, `q_d(A + C) = e n ‖n curl (A + C)‖_∞ ≤ 4 e^{1/4 + 2ε} + 2 e^{3ε}`. -/
theorem charge_mul_norm_curlC_add_le [NeZero n] [NeZero N] {e ε t₁ t₃ : ℝ} (he : 0 < e)
    (hM : 0 < M) (hR : 1 ≤ R)
    (hA : IsLocallyGaugeRegular n N M R θ t₁ (connectionThreshold e ε 2) t₃ A)
    {C : LatticeLink (ι → ZMod (n * N)) ι → ℂ} {t : ℝ}
    (hC : Extraction.IsDifferenceBounded n t (e ^ (-1 + 3 * ε)) C)
    (p : LatticePlaquette (ι → ZMod (n * N)) ι) :
    e * ((n : ℝ) * ‖(n : ℂ) * curlC (fun μ ↦ Pi.single μ 1) (A + C) p‖) ≤
      4 * e ^ (1 / 4 + 2 * ε) + 2 * e ^ (3 * ε) := by
  have m1 : e * connectionThreshold e ε 2 = e ^ (1 / 4 + 2 * ε) := by
    rw [connectionThreshold, mul_rpow_charge he]; ring_nf
  have m2 : e * e ^ (-1 + 3 * ε) = e ^ (3 * ε) := by
    rw [mul_rpow_charge he]; ring_nf
  have hA' := IsSplitGaugeRegular.mul_norm_curlC_le hM hR hA p
  have hC' := hC.mul_norm_curlC_le p
  have hadd : curlC (fun μ ↦ Pi.single μ 1) (A + C) p =
      curlC (fun μ ↦ Pi.single μ 1) A p + curlC (fun μ ↦ Pi.single μ 1) C p := by
    simp only [curlC_eq_sub, Pi.add_apply]
    ring
  have hsum : (n : ℝ) * ‖(n : ℂ) * curlC (fun μ ↦ Pi.single μ 1) (A + C) p‖ ≤
      4 * connectionThreshold e ε 2 + 2 * e ^ (-1 + 3 * ε) := by
    rw [hadd, mul_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_add]
    linarith
  rw [← m1, ← m2]
  nlinarith

/-- **The imaginary bound is at most one** ([NL1, eq:rg-total-imaginary-curvature-bounds]):
`e^{1/4 + ε} + e^{2ε} = e^ε (e^{1/4} + e^ε) ≤ 1` under `e^{1/4} + e^ε ≤ 1`. -/
theorem rpow_add_rpow_imaginary_le_one {e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) : e ^ (1 / 4 + ε) + e ^ (2 * ε) ≤ 1 := by
  have h1 : e ^ (1 / 4 + ε) + e ^ (2 * ε) = e ^ ε * (e ^ (1 / 4 : ℝ) + e ^ ε) := by
    rw [mul_add, rpow_mul_rpow_charge he, rpow_mul_rpow_charge he]; ring_nf
  have h2 : e ^ ε ≤ 1 := Real.rpow_le_one he.le he1 hε
  have h3 : 0 ≤ e ^ ε := (Real.rpow_pos_of_pos he _).le
  rw [h1]
  nlinarith

end Inclusion

section Fluctuation

/-- **The fluctuation bound at the charge constants** ([NL1, prop:rgnl-contour-domains]): on the
polydiscs `‖s_a‖, ‖s'_a‖ ≤ R` of MBM1 and for the basis coordinates `ζ ∈ Box_k`,
`|ζ(Υ)| ≤ p₀ ≤ e^{-ε/4}`, the weakened fluctuation field `Z = 𝒵(s, s') ζ`
(NLM1 eq:rgnl-weakened-photon) has `|Z|_* ≤ ½ e^{-ε/2}` whenever `2 C R^{n_P + n_R} e^{ε/4} ≤ 1`,
`C` the constant of the fluctuation bound. -/
theorem exists_isLocallyRegular_weakenedFluctuation_contour (L : ℕ) [NeZero L] (hL : Odd L)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (n N M K M' K' k : ℕ) [NeZero n] [NeZero N] [NeZero K]
      [NeZero K'], Odd n → M * K = L * N → 9 ≤ n * M → 2 ≤ K → M' * K' = N → 2 ≤ M' →
      ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      rootParamCount ι * Real.log R ≤ γ / 2 * (L * M') →
      ∀ {e ε p₀ : ℝ}, 0 < e → 0 ≤ p₀ → p₀ ≤ e ^ (-ε / 4) →
      2 * (C * R ^ (minimizerParamCount ι + rootParamCount ι)) * e ^ (ε / 4) ≤ 1 →
      ∀ (s : (ι → ZMod K) → ℂ) (s' : (ι → ZMod K') → ℂ), (∀ a, ‖s a‖ ≤ R) →
      (∀ a, ‖s' a‖ ≤ R) → ∀ ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ,
      (∀ c, |ζ c| ≤ p₀) →
        IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
          (weakenedFluctuation n L M K M' K' k b s s' *ᵥ fun Υ ↦ (ζ Υ : ℂ)) := by
  obtain ⟨C, γ, hC, hγ, h⟩ :=
    exists_isLocallyRegular_weakenedFluctuation (ι := ι) L hL hθ0 hθ1 b
  refine ⟨C, γ, hC, hγ, fun n N M K M' K' k _ _ _ _ _ hN h9 hK hN' hM'
    R hR hRγ hRγ' e ε p₀ he hp₀ hp hcharge s s' hs hs' ζ hζ ↦ ?_⟩
  have hreg := h n N M K M' K' k hN h9 hK hN' hM' R hR hRγ hRγ' s s' hs hs'
    (fun Υ ↦ (ζ Υ : ℂ)) p₀ hp₀ (fun Υ ↦ by rw [Complex.norm_real, Real.norm_eq_abs]; exact hζ Υ)
  set CR := C * R ^ (minimizerParamCount ι + rootParamCount ι)
  have hCR : 0 ≤ CR := mul_nonneg hC (pow_nonneg (by linarith) _)
  have hb : CR * p₀ ≤ e ^ (-ε / 2) / 2 := by
    have e1 : e ^ (-ε / 2) = e ^ (-ε / 4) * e ^ (-ε / 4) := by
      rw [rpow_mul_rpow_charge he]; ring_nf
    have e2 : e ^ (ε / 4) * e ^ (-ε / 4) = 1 := by
      rw [rpow_mul_rpow_charge he, show ε / 4 + -ε / 4 = 0 by ring, Real.rpow_zero]
    have hpos : 0 < e ^ (-ε / 4) := Real.rpow_pos_of_pos he _
    have h1 : CR * p₀ ≤ CR * e ^ (-ε / 4) := mul_le_mul_of_nonneg_left hp hCR
    have h2 : 2 * CR ≤ e ^ (-ε / 4) := by
      have := mul_le_mul_of_nonneg_right hcharge hpos.le
      rw [mul_assoc, e2, mul_one, one_mul] at this
      exact this
    rw [e1]
    nlinarith
  exact hreg.mono le_rfl hb hb hb

end Fluctuation

section Domains

/-- **The contour domains** ([NL1, prop:rgnl-contour-domains]): for `A ∈ R̃_k^-`, `C ∈ 𝔛_k` (the
open domains, strict bounds), a field `Z` with `|Z|_* ≤ ½ e^{-ε/2}` (the weakened fluctuation
field of the box, `exists_isLocallyRegular_weakenedFluctuation_contour`) and `|t| ≤ r₁`, the
connection pair `(A + t Z, C)` lies in `R̃_k × 𝔛_k` and the total connection `A + C + t Z` in
`G̃_k` (closed bound), under the charge condition `e^{1/4} + e^ε ≤ 1`
([NL1, eq:rg-domain-charge-conditions]). -/
theorem contourDomain_mem {n N : ℕ} {R θ e ε : ℝ} (he : 0 < e) (he1 : e ≤ 1) (hε : 0 ≤ ε)
    (hsmall : e ^ (1 / 4 : ℝ) + e ^ ε ≤ 1) {A Z C : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : A ∈ Extraction.splitGaugeDomain n N M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
      ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
      (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3))
    (hC : C ∈ Extraction.differenceDomain n (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    (hZ : IsLocallyRegular n Set.univ θ (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2) (e ^ (-ε / 2) / 2)
      Z) {t : ℂ} (ht : ‖t‖ ≤ contourRadius₁ e ε) :
    (A + t • Z, C) ∈ Extraction.connectionDomain (ι := ι) n N M R θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ∧
      IsLocallyGaugeBounded n N M R (e ^ (-1 + ε)) (A + C + t • Z) := by
  have h1 := isLocallyGaugeRegular_add_smul_of_isSplitGaugeRegular he he1 hε
    (Extraction.isSplitGaugeRegular_of_mem_splitGaugeDomain hA) hZ ht
  refine ⟨⟨?_, hC⟩, ?_⟩
  · obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA'⟩ := hA
    have hz : 0 ≤ e ^ (-ε / 2) / 2 := by positivity
    have hb (i : ℕ) (hi : i ≤ 3) {a : ℝ} (ha : a < (1 - e ^ ε) * connectionThreshold e ε i) :
        a + ‖t‖ * (e ^ (-ε / 2) / 2) < connectionThreshold e ε i := by
      have h := contourRadius₁_mul_le he he1 hε hi
      have h' : ‖t‖ * (e ^ (-ε / 2) / 2) ≤ contourRadius₁ e ε * (e ^ (-ε / 2) / 2) :=
        mul_le_mul_of_nonneg_right ht hz
      linarith
    exact ⟨_, hb 1 (by norm_num) h₁, _, hb 2 (by norm_num) h₂, _, hb 3 le_rfl h₃, b₁, h₄, b₂, h₅,
      b₃, h₆, hA'.add_isLocallyRegular (hZ.smul t)⟩
  · rw [add_right_comm]
    exact isLocallyGaugeBounded_add_of_isDifferenceBounded he hsmall h1
      (Extraction.isDifferenceBounded_of_mem_differenceDomain hC)

end Domains

end AbelianGauge
