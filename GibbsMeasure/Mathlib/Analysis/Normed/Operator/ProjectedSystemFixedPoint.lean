/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.NeumannComposite
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# A perturbed projected linear system as a fixed point

Let `P` be a projection on `Y`, `Δ : E → Y` and `Q : E → Z` linear, `G : Y → E` and `H : Z → E`
with `Q H = 1`, `Q G = 0` and `Δ G = 1` on the range of `P`, and every `μ ∈ ker Q` with
`P Δ μ = Δ μ` and `G Δ μ = μ` (the Landau system `P Δ λ = f`, `Q λ = r` of a constrained Green
function). For perturbations `V` (linear) and `a`, the system

  `P (Δ λ + V Δ λ + a) = f`,  `Q λ = r`

is equivalent to the fixed-point equation `λ = H r + G (1 + P V P)⁻¹ (f - P (Δ H r + V Δ H r + a))`
(`eq_add_apply_iff_of_projected`). With `λ`-dependent `V`, `a` and `r = r₀ - 𝒞(λ)`, Lipschitz on a
ball with small constants, the right side maps the ball into itself and contracts, and the
nonlinear system has exactly one solution in the ball (`existsUnique_projected_of_lipschitz`).
All constants are those of the hypotheses: no dimension enters.

## Main results

* `eq_add_apply_iff_of_projected`: the fixed-point form;
* `mapsTo_and_norm_sub_le_of_projected`: invariance of the ball and the contraction;
* `existsUnique_projected_of_lipschitz`: existence and uniqueness of the small solution.
-/

@[expose] public section

open Metric Set

/-- Recover `l` from the projected equation by splitting off a lift `h` with image `b`.
Only the remainder `d - b` needs to be fixed by `P` and recovered by `G`.
A left inverse of `1 + P V P` suffices. -/
theorem add_apply_eq_of_projected {E Y F F' : Type*} [AddCommGroup E] [AddCommGroup Y]
    [FunLike F Y Y] [AddMonoidHomClass F Y Y] [FunLike F' Y Y] [AddMonoidHomClass F' Y Y]
    (P : F) (V : F') (J : Y → Y) (G : Y → E) (h : E) (b d a : Y) {f : Y} {l : E}
    (hJ₁ : ∀ y, J (y + P (V (P y))) = y) (hp : P (d + V d + a) = f)
    (hy : P (d - b) = d - b) (hg : G (d - b) = l - h) :
    h + G (J (f - P (b + V b + a))) = l := by
  have he : f - P (b + V b + a) = (d - b) + P (V (P (d - b))) := by
    rw [← hp, ← map_sub, add_sub_add_right_eq_sub, add_sub_add_comm, ← map_sub, map_add, hy]
  rw [he, hJ₁, hg, add_sub_cancel]

/-- **The fixed-point form of a perturbed projected system**: let `P` be a projection, `Q H = 1`,
`Q G = 0` and `Δ G = 1` on the range of `P`, and every `μ ∈ ker Q` have `Δ μ ∈ ran P` and
`G Δ μ = μ`. If `J` inverts `1 + P V P` on both sides, then `P (Δ l + V Δ l + a) = f` and
`Q l = r` (`P f = f`) iff `l = H r + G J (f - P (Δ H r + V Δ H r + a))`. -/
theorem eq_add_apply_iff_of_projected {R E Y Z : Type*} [Ring R] [AddCommGroup E] [Module R E]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    {Δ : E →ₗ[R] Y} {P : Y →ₗ[R] Y} {Q : E →ₗ[R] Z} {G : Y →ₗ[R] E} {H : Z →ₗ[R] E}
    (hP : ∀ y, P (P y) = P y) (hQH : ∀ r, Q (H r) = r)
    (hQG : ∀ g, P g = g → Q (G g) = 0) (hΔG : ∀ g, P g = g → Δ (G g) = g)
    (hker : ∀ μ, Q μ = 0 → P (Δ μ) = Δ μ ∧ G (Δ μ) = μ)
    {V J : Y →ₗ[R] Y} (hJ₁ : ∀ y, J (y + P (V (P y))) = y)
    (hJ₂ : ∀ y, J y + P (V (P (J y))) = y) {f : Y} (hf : P f = f) (r : Z) (a : Y) (l : E) :
    l = H r + G (J (f - P (Δ (H r) + V (Δ (H r)) + a))) ↔
      P (Δ l + V (Δ l) + a) = f ∧ Q l = r := by
  obtain ⟨y, hy⟩ : ∃ y, y = f - P (Δ (H r) + V (Δ (H r)) + a) := ⟨_, rfl⟩
  rw [← hy]
  have hPy : P y = y := by rw [hy, map_sub, hP, hf]
  constructor
  · rintro rfl
    have hF : P (J y) = J y := by
      have hF' : J y = y - P (V (P (J y))) := eq_sub_of_add_eq (hJ₂ y)
      rw [hF', map_sub, hPy, hP]
    have key : P (Δ (H r + G (J y)) + V (Δ (H r + G (J y))) + a) =
        P (Δ (H r) + V (Δ (H r)) + a) + (J y + P (V (P (J y)))) := by
      rw [map_add Δ, hΔG _ hF]
      simp only [map_add, hF]
      abel
    refine ⟨?_, ?_⟩
    · rw [key, hJ₂, hy]
      abel
    · rw [map_add, hQH, hQG _ hF, add_zero]
  · rintro ⟨h1, h2⟩
    have hμ : Q (l - H r) = 0 := by rw [map_sub, h2, hQH, sub_self]
    obtain ⟨hPμ, hGμ⟩ := hker _ hμ
    rw [map_sub Δ] at hPμ hGμ
    rw [hy]
    exact (add_apply_eq_of_projected P V J G (H r) (Δ (H r)) (Δ l) a hJ₁ h1 hPμ hGμ).symm

namespace ContinuousLinearMap

variable {𝕜 Y : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **The Neumann series of `1 + P V P`**: if `‖P‖² ‖V‖ ≤ 1/2`, then `1 + P V P` is invertible
and its inverse has norm at most `2`. -/
theorem isUnit_one_add_comp_comp_and_norm_ringInverse_le [CompleteSpace Y] {P V : Y →L[𝕜] Y}
    (h : ‖P‖ ^ 2 * ‖V‖ ≤ 1 / 2) :
    IsUnit (1 + P ∘L V ∘L P) ∧ ‖Ring.inverse (1 + P ∘L V ∘L P)‖ ≤ 2 := by
  have hn : ‖-(P ∘L V ∘L P)‖ ≤ 1 / 2 := by
    rw [norm_neg]
    calc ‖P ∘L V ∘L P‖ ≤ ‖P‖ * (‖V‖ * ‖P‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ = ‖P‖ ^ 2 * ‖V‖ := by ring
      _ ≤ 1 / 2 := h
  have := norm_ringInverse_one_sub_le hn
  rwa [sub_neg_eq_add] at this

/-- **Inverses applied to two vectors**: for invertible `u`, `w` with inverses of norm at most `2`,
`‖u⁻¹ y - w⁻¹ z‖ ≤ 2 ‖y - z‖ + 4 (‖u - w‖ ‖z‖)`. -/
theorem norm_ringInverse_apply_sub_ringInverse_apply_le {u w : Y →L[𝕜] Y} (hu : IsUnit u)
    (hw : IsUnit w) (hu2 : ‖Ring.inverse u‖ ≤ 2) (hw2 : ‖Ring.inverse w‖ ≤ 2) (y z : Y) :
    ‖Ring.inverse u y - Ring.inverse w z‖ ≤ 2 * ‖y - z‖ + 4 * (‖u - w‖ * ‖z‖) := by
  have hsub : Ring.inverse u - Ring.inverse w = Ring.inverse u * (w - u) * Ring.inverse w :=
    Ring.inverse_sub_inverse ⟨fun _ ↦ hw, fun _ ↦ hu⟩
  have hd : ‖Ring.inverse u - Ring.inverse w‖ ≤ 4 * ‖u - w‖ := by
    rw [hsub]
    calc ‖Ring.inverse u * (w - u) * Ring.inverse w‖ ≤
          ‖Ring.inverse u‖ * ‖w - u‖ * ‖Ring.inverse w‖ := norm_mul₃_le
      _ ≤ 2 * ‖w - u‖ * 2 := by gcongr
      _ = 4 * ‖u - w‖ := by rw [norm_sub_rev]; ring
  have hsplit : Ring.inverse u y - Ring.inverse w z =
      Ring.inverse u (y - z) + (Ring.inverse u - Ring.inverse w) z := by
    rw [map_sub, _root_.sub_apply]
    abel
  rw [hsplit]
  calc _ ≤ ‖Ring.inverse u (y - z)‖ + ‖(Ring.inverse u - Ring.inverse w) z‖ := norm_add_le _ _
    _ ≤ ‖Ring.inverse u‖ * ‖y - z‖ + ‖Ring.inverse u - Ring.inverse w‖ * ‖z‖ :=
        add_le_add (le_opNorm _ _) (le_opNorm _ _)
    _ ≤ 2 * ‖y - z‖ + 4 * ‖u - w‖ * ‖z‖ := by gcongr
    _ = 2 * ‖y - z‖ + 4 * (‖u - w‖ * ‖z‖) := by ring

/-- `‖f - P (K r + V (K r) + a)‖ ≤ ‖f‖ + ‖P‖ (‖K‖ ‖r‖ + ‖V‖ ‖K‖ ‖r‖ + ‖a‖)`. -/
theorem norm_sub_apply_add_apply_add_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (P V : Y →L[𝕜] Y) (K : Z →L[𝕜] Y) (f a : Y) (r : Z) :
    ‖f - P (K r + V (K r) + a)‖ ≤ ‖f‖ + ‖P‖ * (‖K‖ * ‖r‖ + ‖V‖ * ‖K‖ * ‖r‖ + ‖a‖) := by
  have hK := le_opNorm K r
  have hV : ‖V (K r)‖ ≤ ‖V‖ * ‖K‖ * ‖r‖ := by
    rw [mul_assoc]
    exact (le_opNorm V (K r)).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  have h1 : ‖K r + V (K r) + a‖ ≤ ‖K‖ * ‖r‖ + ‖V‖ * ‖K‖ * ‖r‖ + ‖a‖ :=
    norm_add₃_le.trans (by linarith)
  calc _ ≤ ‖f‖ + ‖P (K r + V (K r) + a)‖ := norm_sub_le _ _
    _ ≤ ‖f‖ + ‖P‖ * (‖K‖ * ‖r‖ + ‖V‖ * ‖K‖ * ‖r‖ + ‖a‖) :=
        add_le_add le_rfl ((le_opNorm P _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)))

/-- The difference of `f - P (K rᵢ + Vᵢ (K rᵢ) + aᵢ)` at two data is at most
`‖P‖ (‖K‖ ‖r₁ - r₂‖ + ‖V₁‖ ‖K‖ ‖r₁ - r₂‖ + ‖V₁ - V₂‖ ‖K‖ ‖r₂‖ + ‖a₁ - a₂‖)`. -/
theorem norm_sub_apply_add_apply_add_sub_le {Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace 𝕜 Z] (P V₁ V₂ : Y →L[𝕜] Y) (K : Z →L[𝕜] Y) (f a₁ a₂ : Y) (r₁ r₂ : Z) :
    ‖(f - P (K r₁ + V₁ (K r₁) + a₁)) - (f - P (K r₂ + V₂ (K r₂) + a₂))‖ ≤
      ‖P‖ * (‖K‖ * ‖r₁ - r₂‖ + ‖V₁‖ * ‖K‖ * ‖r₁ - r₂‖ + ‖V₁ - V₂‖ * ‖K‖ * ‖r₂‖ +
        ‖a₁ - a₂‖) := by
  have he : (f - P (K r₁ + V₁ (K r₁) + a₁)) - (f - P (K r₂ + V₂ (K r₂) + a₂)) =
      -P (K (r₁ - r₂) + V₁ (K (r₁ - r₂)) + (V₁ - V₂) (K r₂) + (a₁ - a₂)) := by
    simp only [map_add, map_sub, _root_.sub_apply]
    abel
  rw [he, norm_neg]
  refine (le_opNorm P _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have hK := le_opNorm K (r₁ - r₂)
  have hV₁ : ‖V₁ (K (r₁ - r₂))‖ ≤ ‖V₁‖ * ‖K‖ * ‖r₁ - r₂‖ := by
    rw [mul_assoc]
    exact (le_opNorm V₁ _).trans (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
  have hV : ‖(V₁ - V₂) (K r₂)‖ ≤ ‖V₁ - V₂‖ * ‖K‖ * ‖r₂‖ := by
    rw [mul_assoc]
    exact (le_opNorm _ _).trans (mul_le_mul_of_nonneg_left (le_opNorm K r₂) (norm_nonneg _))
  exact norm_add₄_le.trans (by linarith)

end ContinuousLinearMap

section Contraction

variable {𝕜 E Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y] [NormedAddCommGroup Z]
  [NormedSpace 𝕜 Z]

/-- **The fixed-point map of a perturbed projected system contracts on a ball**: for
`T l = H r(l) + G (1 + P V(l) P)⁻¹ (f - P (K r(l) + V(l) K r(l) + a(l)))` with `r`, `a`, `V`
Lipschitz on the closed ball of radius `α` (constants `ℓr`, `ℓa`, `ℓV`) and bounded there (`br`,
`v`, `ba`), `T` maps the ball into itself and is `1/2`-Lipschitz on it, under the numeric
conditions `cP² v ≤ 1/2`, `(L)` and `(M)` on the operator bounds `cG`, `cH`, `cP`, `cK`. -/
theorem mapsTo_and_norm_sub_le_of_projected {G : Y →L[𝕜] E} {H : Z →L[𝕜] E} {P : Y →L[𝕜] Y}
    {K : Z →L[𝕜] Y} {r : E → Z} {a : E → Y} {V : E → Y →L[𝕜] Y} {f : Y} {T : E → E}
    (hT : ∀ l, T l = H (r l) + G (Ring.inverse (1 + P ∘L V l ∘L P)
      (f - P (K (r l) + V l (K (r l)) + a l))))
    {α cG cH cP cK v ℓr ℓa ℓV br ba : ℝ} (hG : ‖G‖ ≤ cG) (hH : ‖H‖ ≤ cH) (hP : ‖P‖ ≤ cP)
    (hK : ‖K‖ ≤ cK)
    (hr : ∀ l ∈ closedBall (0 : E) α, ∀ m ∈ closedBall (0 : E) α, ‖r l - r m‖ ≤ ℓr * ‖l - m‖)
    (ha : ∀ l ∈ closedBall (0 : E) α, ∀ m ∈ closedBall (0 : E) α, ‖a l - a m‖ ≤ ℓa * ‖l - m‖)
    (hV : ∀ l ∈ closedBall (0 : E) α, ∀ m ∈ closedBall (0 : E) α, ‖V l - V m‖ ≤ ℓV * ‖l - m‖)
    (hVb : ∀ l ∈ closedBall (0 : E) α, ‖V l‖ ≤ v) (hrb : ∀ l ∈ closedBall (0 : E) α, ‖r l‖ ≤ br)
    (hab : ∀ l ∈ closedBall (0 : E) α, ‖a l‖ ≤ ba) (hN : cP ^ 2 * v ≤ 1 / 2)
    (hL : cH * ℓr + cG * (2 * (cP * (cK * ℓr + v * cK * ℓr + ℓV * cK * br + ℓa)) +
      4 * (cP ^ 2 * ℓV) * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ 1 / 2)
    (hM : cH * br + cG * (2 * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ α) :
    MapsTo T (closedBall 0 α) (closedBall 0 α) ∧
      ∀ l ∈ closedBall (0 : E) α, ∀ m ∈ closedBall (0 : E) α, ‖T l - T m‖ ≤ 1 / 2 * ‖l - m‖ := by
  have hcP : 0 ≤ cP := (norm_nonneg _).trans hP
  have hcK : 0 ≤ cK := (norm_nonneg _).trans hK
  have hcG : 0 ≤ cG := (norm_nonneg _).trans hG
  have hcH : 0 ≤ cH := (norm_nonneg _).trans hH
  have hunit : ∀ l ∈ closedBall (0 : E) α, IsUnit (1 + P ∘L V l ∘L P) ∧
      ‖Ring.inverse (1 + P ∘L V l ∘L P)‖ ≤ 2 := fun l hl ↦
    ContinuousLinearMap.isUnit_one_add_comp_comp_and_norm_ringInverse_le
      ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hP 2) (hVb l hl) (norm_nonneg _)
        (sq_nonneg _)).trans hN)
  have hyb : ∀ l ∈ closedBall (0 : E) α, ‖f - P (K (r l) + V l (K (r l)) + a l)‖ ≤
      ‖f‖ + cP * (cK * br + v * cK * br + ba) := fun l hl ↦ by
    have hv : 0 ≤ v := (norm_nonneg _).trans (hVb l hl)
    have h1 := hrb l hl
    refine (ContinuousLinearMap.norm_sub_apply_add_apply_add_le P (V l) K f (a l) (r l)).trans
      (add_le_add le_rfl (mul_le_mul hP (add_le_add (add_le_add
        (mul_le_mul hK h1 (norm_nonneg _) hcK)
        (mul_le_mul (mul_le_mul (hVb l hl) hK (norm_nonneg _) hv) h1 (norm_nonneg _)
          (mul_nonneg hv hcK))) (hab l hl)) (by positivity) hcP))
  refine ⟨fun l hl ↦ ?_, fun l hl m hm ↦ ?_⟩
  · rw [mem_closedBall_zero_iff, hT]
    refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans hM)
    · exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hH (hrb l hl) (norm_nonneg _) hcH)
    · refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hG ?_ (norm_nonneg _) hcG)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hunit l hl).2 (hyb l hl) (norm_nonneg _) zero_le_two)
  · have hu := hunit l hl
    have hu' := hunit m hm
    have hv : 0 ≤ v := (norm_nonneg _).trans (hVb l hl)
    have hDr := hr l hl m hm
    have hDV := hV l hl m hm
    have hDa := ha l hl m hm
    have hrm := hrb m hm
    have hDr0 : 0 ≤ ℓr * ‖l - m‖ := (norm_nonneg _).trans hDr
    have hDV0 : 0 ≤ ℓV * ‖l - m‖ := (norm_nonneg _).trans hDV
    have hDu : ‖(1 + P ∘L V l ∘L P) - (1 + P ∘L V m ∘L P)‖ ≤ cP ^ 2 * (ℓV * ‖l - m‖) := by
      rw [add_sub_add_left_eq_sub, ← ContinuousLinearMap.comp_sub,
        ← ContinuousLinearMap.sub_comp]
      calc ‖P ∘L ((V l - V m) ∘L P)‖ ≤ ‖P‖ * (‖V l - V m‖ * ‖P‖) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ cP * (ℓV * ‖l - m‖ * cP) :=
            mul_le_mul hP (mul_le_mul hDV hP (norm_nonneg _) hDV0) (by positivity) hcP
        _ = cP ^ 2 * (ℓV * ‖l - m‖) := by ring
    have hDy := ContinuousLinearMap.norm_sub_apply_add_apply_add_sub_le P (V l) (V m) K f
      (a l) (a m) (r l) (r m)
    have e1 : ‖K‖ * ‖r l - r m‖ ≤ cK * (ℓr * ‖l - m‖) := mul_le_mul hK hDr (norm_nonneg _) hcK
    have e2 : ‖V l‖ * ‖K‖ * ‖r l - r m‖ ≤ v * cK * (ℓr * ‖l - m‖) :=
      mul_le_mul (mul_le_mul (hVb l hl) hK (norm_nonneg _) hv) hDr (norm_nonneg _)
        (mul_nonneg hv hcK)
    have e3 : ‖V l - V m‖ * ‖K‖ * ‖r m‖ ≤ ℓV * ‖l - m‖ * cK * br :=
      mul_le_mul (mul_le_mul hDV hK (norm_nonneg _) hDV0) hrm (norm_nonneg _)
        (mul_nonneg hDV0 hcK)
    have e5 : ‖P‖ * (‖K‖ * ‖r l - r m‖ + ‖V l‖ * ‖K‖ * ‖r l - r m‖ +
        ‖V l - V m‖ * ‖K‖ * ‖r m‖ + ‖a l - a m‖) ≤ cP * (cK * (ℓr * ‖l - m‖) +
          v * cK * (ℓr * ‖l - m‖) + ℓV * ‖l - m‖ * cK * br + ℓa * ‖l - m‖) :=
      mul_le_mul hP (by linarith) (by positivity) hcP
    have hJ := ContinuousLinearMap.norm_ringInverse_apply_sub_ringInverse_apply_le hu.1 hu'.1
      hu.2 hu'.2 (f - P (K (r l) + V l (K (r l)) + a l)) (f - P (K (r m) + V m (K (r m)) + a m))
    have e6 := mul_le_mul hDu (hyb m hm) (norm_nonneg _) (mul_nonneg (sq_nonneg cP) hDV0)
    have hTd : T l - T m = H (r l - r m) + G (Ring.inverse (1 + P ∘L V l ∘L P)
        (f - P (K (r l) + V l (K (r l)) + a l)) - Ring.inverse (1 + P ∘L V m ∘L P)
          (f - P (K (r m) + V m (K (r m)) + a m))) := by
      rw [hT, hT, map_sub H, map_sub G]
      abel
    have e7 := (ContinuousLinearMap.le_opNorm H (r l - r m)).trans
      (mul_le_mul hH hDr (norm_nonneg _) hcH)
    have hW := hJ.trans (add_le_add (mul_le_mul_of_nonneg_left (hDy.trans e5) zero_le_two)
      (mul_le_mul_of_nonneg_left e6 (by norm_num : (0 : ℝ) ≤ 4)))
    have e8 := (ContinuousLinearMap.le_opNorm G _).trans
      (mul_le_mul hG hW (norm_nonneg _) hcG)
    have hL' := mul_le_mul_of_nonneg_right hL (norm_nonneg (l - m))
    rw [hTd]
    refine (norm_add_le _ _).trans ((add_le_add e7 e8).trans (Eq.trans_le ?_ hL'))
    ring

/-- **The small solution of a perturbed projected system** (the contraction argument of
T. Bałaban, CMP 99 (1985), 75, Proposition 5, without the linearising change): under the
hypotheses of
`eq_add_apply_iff_of_projected` (with `K = Δ H`) and the numeric conditions of
`mapsTo_and_norm_sub_le_of_projected` for `r(l) = r₀ - 𝒞(l)`, the system
`P (Δ l + V(l) Δ l + a(l)) = f`, `Q l + 𝒞(l) = r₀` has exactly one solution in the closed ball of
radius `α`. -/
theorem existsUnique_projected_of_lipschitz [CompleteSpace E] {Δ : E →ₗ[𝕜] Y} {Q : E →ₗ[𝕜] Z}
    {G : Y →L[𝕜] E} {H : Z →L[𝕜] E} {P : Y →L[𝕜] Y} {K : Z →L[𝕜] Y}
    (hP2 : ∀ y, P (P y) = P y) (hQH : ∀ r, Q (H r) = r)
    (hQG : ∀ g, P g = g → Q (G g) = 0) (hΔG : ∀ g, P g = g → Δ (G g) = g)
    (hker : ∀ μ, Q μ = 0 → P (Δ μ) = Δ μ ∧ G (Δ μ) = μ) (hK : ∀ r, Δ (H r) = K r)
    {𝒞 : E → Z} {a : E → Y} {V : E → Y →L[𝕜] Y} {f : Y} (hf : P f = f) {r₀ : Z}
    {α cG cH cP cK v ℓr ℓa ℓV br ba : ℝ} (hα : 0 ≤ α) (hG : ‖G‖ ≤ cG) (hH : ‖H‖ ≤ cH)
    (hPn : ‖P‖ ≤ cP) (hKn : ‖K‖ ≤ cK)
    (hr : ∀ l ∈ closedBall (0 : E) α, ∀ m ∈ closedBall (0 : E) α,
      ‖(r₀ - 𝒞 l) - (r₀ - 𝒞 m)‖ ≤ ℓr * ‖l - m‖)
    (ha : ∀ l ∈ closedBall (0 : E) α, ∀ m ∈ closedBall (0 : E) α, ‖a l - a m‖ ≤ ℓa * ‖l - m‖)
    (hV : ∀ l ∈ closedBall (0 : E) α, ∀ m ∈ closedBall (0 : E) α, ‖V l - V m‖ ≤ ℓV * ‖l - m‖)
    (hVb : ∀ l ∈ closedBall (0 : E) α, ‖V l‖ ≤ v)
    (hrb : ∀ l ∈ closedBall (0 : E) α, ‖r₀ - 𝒞 l‖ ≤ br)
    (hab : ∀ l ∈ closedBall (0 : E) α, ‖a l‖ ≤ ba) (hN : cP ^ 2 * v ≤ 1 / 2)
    (hL : cH * ℓr + cG * (2 * (cP * (cK * ℓr + v * cK * ℓr + ℓV * cK * br + ℓa)) +
      4 * (cP ^ 2 * ℓV) * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ 1 / 2)
    (hM : cH * br + cG * (2 * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ α) :
    ∃! l, l ∈ closedBall (0 : E) α ∧ P (Δ l + V l (Δ l) + a l) = f ∧ Q l + 𝒞 l = r₀ := by
  obtain ⟨T, hT⟩ : ∃ T : E → E, ∀ l, T l = H (r₀ - 𝒞 l) + G (Ring.inverse
      (1 + P ∘L V l ∘L P) (f - P (K (r₀ - 𝒞 l) + V l (K (r₀ - 𝒞 l)) + a l))) := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨hmaps, hlip⟩ := mapsTo_and_norm_sub_le_of_projected hT hG hH hPn hKn hr ha hV hVb
    hrb hab hN hL hM
  have hunit : ∀ l ∈ closedBall (0 : E) α, IsUnit (1 + P ∘L V l ∘L P) := fun l hl ↦
    (ContinuousLinearMap.isUnit_one_add_comp_comp_and_norm_ringInverse_le
      ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hPn 2) (hVb l hl) (norm_nonneg _)
        (sq_nonneg _)).trans hN)).1
  have hfix : ∀ l ∈ closedBall (0 : E) α,
      (T l = l ↔ P (Δ l + V l (Δ l) + a l) = f ∧ Q l + 𝒞 l = r₀) := by
    intro l hl
    have hu := hunit l hl
    obtain ⟨J, hJ⟩ : ∃ J : Y →L[𝕜] Y, J = Ring.inverse (1 + P ∘L V l ∘L P) := ⟨_, rfl⟩
    have hJ₁ : ∀ y, J (y + P (V l (P y))) = y := fun y ↦ by
      have h := congrArg (fun A : Y →L[𝕜] Y ↦ A y) (Ring.inverse_mul_cancel _ hu)
      rw [← hJ] at h
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply,
        one_apply_eq_self] using h
    have hJ₂ : ∀ y, J y + P (V l (P (J y))) = y := fun y ↦ by
      have h := congrArg (fun A : Y →L[𝕜] Y ↦ A y) (Ring.mul_inverse_cancel _ hu)
      rw [← hJ] at h
      simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, add_apply,
        one_apply_eq_self] using h
    have key := eq_add_apply_iff_of_projected (Δ := Δ) (P := (P : Y →ₗ[𝕜] Y)) (Q := Q)
      (G := (G : Y →ₗ[𝕜] E)) (H := (H : Z →ₗ[𝕜] E)) (V := (V l : Y →ₗ[𝕜] Y))
      (J := (J : Y →ₗ[𝕜] Y)) hP2 hQH hQG hΔG hker hJ₁ hJ₂ hf (r₀ - 𝒞 l) (a l) l
    rw [hT, eq_comm, ← eq_sub_iff_add_eq, ← hJ]
    simpa only [ContinuousLinearMap.coe_coe, hK] using key
  have hcontr : ContractingWith (1 / 2 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    simp only [Subtype.dist_eq, MapsTo.val_restrict_apply, dist_eq_norm]
    push_cast
    exact hlip x x.2 y y.2
  obtain ⟨y, hy, hTy, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hα) (edist_ne_top _ _)
  refine ⟨y, ⟨hy, (hfix y hy).1 hTy⟩, fun l ⟨hl, hsys⟩ ↦ ?_⟩
  have hTl : T l = l := (hfix l hl).2 hsys
  have h := hlip l hl y hy
  rw [hTl, show T y = y from hTy] at h
  have h0 : ‖l - y‖ = 0 := le_antisymm (by linarith [norm_nonneg (l - y)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h0)


/-- **A joint witness of `existsUnique_projected_of_lipschitz`** on `E = ℝ × ℝ`, `Y = Z = ℝ`, with
`Δ = fst`, `Q = snd`, `G = inl`, `H = inr`, `P = 1`, the nonlinear constraint `𝒞(l) = l₁² / 8`,
`V(l) = (l₁ / 8) • 1`, `a(l) = l₂ / 8` and the data `f = r₀ = 1/100`: the system
`l₁ + (l₁ / 8) l₁ + l₂ / 8 = 1/100`, `l₂ + l₁² / 8 = 1/100` has exactly one solution in the closed
ball of radius `1/2`.
Exercises: (iii) non-degeneracy: both equations are nonlinear and the data are nonzero; all the
premises of the theorem hold together. -/
theorem existsUnique_projected_of_lipschitz_witness :
    ∃! l : ℝ × ℝ, l ∈ closedBall (0 : ℝ × ℝ) (1 / 2) ∧
      ContinuousLinearMap.id ℝ ℝ (LinearMap.fst ℝ ℝ ℝ l +
        ((l.1 / 8) • ContinuousLinearMap.id ℝ ℝ) (LinearMap.fst ℝ ℝ ℝ l) + l.2 / 8) = 1 / 100 ∧
      LinearMap.snd ℝ ℝ ℝ l + l.1 ^ 2 / 8 = 1 / 100 := by
  have hfst : ∀ l : ℝ × ℝ, l ∈ closedBall (0 : ℝ × ℝ) (1 / 2) → |l.1| ≤ 1 / 2 := fun l hl ↦
    (Real.norm_eq_abs l.1 ▸ norm_fst_le l).trans (mem_closedBall_zero_iff.1 hl)
  have hsnd : ∀ l : ℝ × ℝ, l ∈ closedBall (0 : ℝ × ℝ) (1 / 2) → |l.2| ≤ 1 / 2 := fun l hl ↦
    (Real.norm_eq_abs l.2 ▸ norm_snd_le l).trans (mem_closedBall_zero_iff.1 hl)
  have hd1 : ∀ l m : ℝ × ℝ, |l.1 - m.1| ≤ ‖l - m‖ := fun l m ↦
    Real.norm_eq_abs (l - m).1 ▸ norm_fst_le (l - m)
  have hd2 : ∀ l m : ℝ × ℝ, |l.2 - m.2| ≤ ‖l - m‖ := fun l m ↦
    Real.norm_eq_abs (l - m).2 ▸ norm_snd_le (l - m)
  have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  refine existsUnique_projected_of_lipschitz (Δ := LinearMap.fst ℝ ℝ ℝ)
    (Q := LinearMap.snd ℝ ℝ ℝ) (G := ContinuousLinearMap.inl ℝ ℝ ℝ)
    (H := ContinuousLinearMap.inr ℝ ℝ ℝ) (P := ContinuousLinearMap.id ℝ ℝ) (K := 0)
    (𝒞 := fun l ↦ l.1 ^ 2 / 8) (a := fun l ↦ l.2 / 8)
    (V := fun l ↦ (l.1 / 8) • ContinuousLinearMap.id ℝ ℝ) (f := 1 / 100) (r₀ := 1 / 100)
    (α := 1 / 2) (cG := 1) (cH := 1) (cP := 1) (cK := 0)
    (v := 1 / 16) (ℓr := 1 / 8) (ℓa := 1 / 8) (ℓV := 1 / 8) (br := 1 / 20) (ba := 1 / 16)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun μ h ↦ ⟨rfl, Prod.ext rfl h.symm⟩) (fun _ ↦ rfl) rfl (by norm_num) ?_ ?_ hid
    norm_zero.le ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) ?_ ?_
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ le_of_eq (by
      simp [Prod.norm_def])
  · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g ↦ le_of_eq (by
      simp [Prod.norm_def])
  · intro l hl m hm
    have e : (1 / 100 - l.1 ^ 2 / 8) - (1 / 100 - m.1 ^ 2 / 8) =
        (m.1 - l.1) * (m.1 + l.1) / 8 := by
      ring
    rw [Real.norm_eq_abs, e, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
      abs_sub_comm]
    have h1 : |m.1 + l.1| ≤ 1 := (abs_add_le _ _).trans (by linarith [hfst l hl, hfst m hm])
    have h2 := mul_le_mul (hd1 l m) h1 (abs_nonneg _) (norm_nonneg _)
    linarith
  · intro l hl m hm
    rw [Real.norm_eq_abs, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [hd2 l m]
  · intro l hl m hm
    rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [mul_le_mul (hd1 l m) hid (norm_nonneg _) (norm_nonneg _)]
  · intro l hl
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [mul_le_mul (hfst l hl) hid (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  · intro l hl
    rw [Real.norm_eq_abs]
    have h1 := hfst l hl
    have h2 : l.1 ^ 2 ≤ 1 / 4 := by nlinarith [abs_nonneg l.1, sq_abs l.1]
    rw [abs_le]
    constructor <;> linarith [sq_nonneg l.1]
  · intro l hl
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [hsnd l hl]
  · rw [show ‖(1 / 100 : ℝ)‖ = 1 / 100 by rw [Real.norm_eq_abs]; norm_num]
    norm_num
  · rw [show ‖(1 / 100 : ℝ)‖ = 1 / 100 by rw [Real.norm_eq_abs]; norm_num]
    norm_num

end Contraction

/-- info:
'eq_add_apply_iff_of_projected' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_add_apply_iff_of_projected

/-- info:
'ContinuousLinearMap.isUnit_one_add_comp_comp_and_norm_ringInverse_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.isUnit_one_add_comp_comp_and_norm_ringInverse_le

/-- info:
'ContinuousLinearMap.norm_ringInverse_apply_sub_ringInverse_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.norm_ringInverse_apply_sub_ringInverse_apply_le

/-- info:
'ContinuousLinearMap.norm_sub_apply_add_apply_add_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.norm_sub_apply_add_apply_add_le

/-- info:
'ContinuousLinearMap.norm_sub_apply_add_apply_add_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ContinuousLinearMap.norm_sub_apply_add_apply_add_sub_le

/-- info:
'mapsTo_and_norm_sub_le_of_projected' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mapsTo_and_norm_sub_le_of_projected

/-- info:
'existsUnique_projected_of_lipschitz' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_projected_of_lipschitz

/-- info:
'existsUnique_projected_of_lipschitz_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms existsUnique_projected_of_lipschitz_witness
