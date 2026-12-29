/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeLandau

/-!
# The complement of the Landau projection in weighted sup norms, at a frame kernel

T. Bałaban, CMP 99 (1985), 389, (3.25): `P = 1 - R(U) = G′ Q′* (Q′ G′² Q′*)⁻¹ Q′ G′` with the
multiscale Green function `G′` of the whole torus and the kernel `Q′` of an averaging frame. This
file proves that `P` maps the weighted sup space `Y_p` into itself and that its covariant
differences `D_U P` map `Y_p` into `X_{p-1}`, for every integer `p`, with a constant uniform in the
volume, the depth, the domains, the contour choice and the small field, and with the exponential
weight `e^{λ D(·, c₀)}` kept at the same rate `λ ≤ λ₀`. Here
`‖g‖_{Y_p} = sup_x e^{λ D(x, c₀)} ℓ(x)^{-p} ‖g(x)‖`, `‖g(x)‖` the norm of the colour vector at `x`.

The proof composes POINTWISE bounds only:

* the cell bounds of `G′` and of `D_U G′` (CMP 99 (3.42)): for a source `f` on one cell with colour
  vectors of norm at most `m₀`, `‖(G′ f)(x)‖ ≤ B ℓ(x)² e^{-δ ρ(x)} m₀` and
  `‖(D_U G′ f)(x, μ)‖ ≤ B ℓ(x) e^{-δ ρ(x)} m₀` (`ρ` the layer distance to the cell);
* the entry decay of `(Q′ G′² Q′*)⁻¹` (CMP 99 (3.48)): the absolute value of each scalar entry,
  times `√(ℓ_i^{d+4}) √(ℓ_j^{d+4})`, is at most `B₀ e^{-β D(i, j)}`;
* the two corner sums (CMP 96 (1984), Lemma 2.1).

No `ℓ²` block norm is used: a bound of the `ℓ²` operator norm of the blocks between cells loses a
factor `ℓ^{d/2}` in sup norms (the row `(m^{-1/2}, …, m^{-1/2})` of length `m` has `ℓ²` norm `1` and
sup-to-sup norm `m^{1/2}`).

## Main statements

* `Multiscale.layerScale_zpow_le_mul_exp`: `ℓ(c)^p ≤ ℓ(x)^p L^{|p|} e^{b ρ(x)}` for integer `p`;
* `Multiscale.norm_apply_le_of_forall_cell_zpow`: cell bounds give `Y_p → Y_{p+s}` at the rate of
  the source, for all integers `p, s`;
* `Multiscale.norm_euclideanField_landauSource_le`: the coarse source `Q′* K⁻¹ Q′ G′ f` of a cell
  source;
* `Multiscale.norm_one_sub_multiscaleLandauProjection_cell_le`: `P` and `D_U P` on a cell source;
* `Multiscale.norm_one_sub_multiscaleLandauProjection_zpow_le`: `P : Y_p → Y_p`,
  `D_U P : Y_p → X_{p-1}` under the two inputs, for every kernel with cells and entries at most `1`;
* `Multiscale.exists_separation_le_of_rates`: the separation that the rate conditions need;
* `IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`: the same with
  uniform constants for every uniformly averaging frame family;
* `exists_norm_one_sub_multiscaleLandauProjection_contourFrame_zpow_le`: the contour frames of the
  tower (`gaugeAverageKernel`).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Integer powers of the scale -/

section Scale

/-- **Integer powers of scales across layers**: `ℓ(c)^p ≤ ℓ(x)^p L^{|p|} e^{b ρ(x)}` for every
integer `p` with `|p| log L ≤ b (ϱ - 1)`, `ρ` the layer distance to the cell of the corner `c`.
Both signs of `p`; `layerScale_pow_le_mul_exp` is the bound of `ℓ(x)^q` for natural `q`. -/
theorem layerScale_zpow_le_mul_exp (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) {b : ℝ} (hb : 0 ≤ b) (p : ℤ)
    (hp : (p.natAbs : ℝ) * Real.log L ≤ b * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    layerScale L k Ω c ^ p ≤ layerScale L k Ω x ^ p * ((L : ℝ) ^ p.natAbs *
      Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0 : (0 : ℝ) < L := by linarith
  have h := pow_mul_natDist_le_exp hgeom hsep hϱ1 hb p.natAbs (by exact_mod_cast hp) hc x
  set u := layer k Ω c
  set v := layer k Ω x
  have hdist : ((Nat.dist u v : ℕ) : ℤ) = |(u : ℤ) - v| := by
    unfold Nat.dist
    rcases le_total u v with huv | huv
    · rw [abs_of_nonpos (by omega)]
      omega
    · rw [abs_of_nonneg (by omega)]
      omega
  have hint : (u : ℤ) * p ≤ (v : ℤ) * p + ((p.natAbs * Nat.dist u v : ℕ) : ℤ) := by
    have h2 := le_abs_self (((u : ℤ) - v) * p)
    rw [abs_mul, ← hdist] at h2
    push_cast
    nlinarith [h2]
  have e1 : layerScale L k Ω c ^ p = (L : ℝ) ^ ((u : ℤ) * p) := by
    rw [layerScale, ← zpow_natCast, ← _root_.zpow_mul]
  have e2 : layerScale L k Ω x ^ p * (L : ℝ) ^ (p.natAbs * Nat.dist u v) =
      (L : ℝ) ^ ((v : ℤ) * p + ((p.natAbs * Nat.dist u v : ℕ) : ℤ)) := by
    rw [layerScale, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_natCast (L : ℝ) (p.natAbs * Nat.dist u v),
      ← zpow_add₀ hL0.ne']
  have hkey : layerScale L k Ω c ^ p ≤
      layerScale L k Ω x ^ p * (L : ℝ) ^ (p.natAbs * Nat.dist u v) := by
    rw [e1, e2]
    exact zpow_le_zpow_right₀ hL1 hint
  exact hkey.trans (mul_le_mul_of_nonneg_left h
    (zpow_nonneg (layerScale_pos hgeom.one_le x).le _))

end Scale

/-! ### Local to global at integer powers, at the rate of the source -/

section Global

/-- **Local bounds on cells give the weighted sup bounds at every integer power, at the rate of
the source** (CMP 96 (1984), Lemma 2.1; `norm_apply_le_of_forall_cell_of_decay` is the form with
natural powers that halves the rate). If a linear map `T` sends every source supported on the cell
of a corner `c`, with colour vectors of norm at most `m₀`, to the POINTWISE bound
`‖(T f)(z)‖ ≤ B ℓ(x)^s e^{-δ ρ_c(x)} m₀` (`x` the site of `z`, `ρ_c` the layer distance to the
cell), then a source with `‖f(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` at every site (colour-vector norms)
is sent to `‖(T f)(z)‖ ≤ B L^{|p|} e^{(2λ + b) d} S(d, L, b) A ℓ(x)^{p+s} e^{-λ D(x, c₀)}`, for all
integers `p, s`, every rate `λ ≥ 0` and every `b > 0` with `|p| log L ≤ (δ - λ - b)(ϱ - 1)` and
`2 d log L ≤ (b / 2)(ϱ - 1)`: `T : Y_p → Y_{p+s}` at the rate `λ` of the source. -/
theorem norm_apply_le_of_forall_cell_zpow {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] (Z → E)) (posZ : Z → ι → ZMod n)
    {s : ℤ} {B δ : ℝ} (hB : 0 ≤ B)
    (hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖T f z‖ ≤ B * layerScale L k Ω (posZ z) ^ s *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * m₀)
    (p : ℤ) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 < b)
    (hrate : (p.natAbs : ℝ) * Real.log L ≤ (δ - lam - b) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (f : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ y, ‖euclideanField f y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (z : Z) :
    ‖T f z‖ ≤ B * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω (posZ z) ^ (p + s) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hb' : 0 ≤ δ - lam - b := by
    have h1 : 0 ≤ (p.natAbs : ℝ) * Real.log L :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL1)
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h1.trans hrate) (by linarith)
  have hℓx : 0 < layerScale L k Ω (posZ z) := layerScale_pos hL0 _
  have hK₀ : 0 ≤ B * (L : ℝ) ^ p.natAbs * Real.exp (2 * lam * Fintype.card ι) * A *
      layerScale L k Ω (posZ z) ^ (p + s) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB (pow_nonneg hL0' _))
      (Real.exp_pos _).le) hA) (zpow_nonneg hℓx.le _)) (Real.exp_pos _).le
  have hpiece : ∀ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      ‖T (fun q ↦ if layerCorner L k Ω q.1 = c.1 then f q else 0) z‖ ≤
        B * (L : ℝ) ^ p.natAbs * Real.exp (2 * lam * Fintype.card ι) * A *
          layerScale L k Ω (posZ z) ^ (p + s) *
            Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) *
          Real.exp (-(b * infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2)
            (posZ z))) := fun c ↦ by
    have hℓc : 0 < layerScale L k Ω c.1 := layerScale_pos hL0 _
    have hEc : 0 ≤ Real.exp (lam * Fintype.card ι) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)) :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    have hfc : ∀ y, (fun q ↦ if layerCorner L k Ω q.1 = c.1 then f q else 0) y ≠ 0 →
        layerCorner L k Ω y.1 = c.1 := fun y hy ↦ by
      by_contra h
      exact hy (by simp [h])
    have hmc : ∀ y, ‖euclideanField (fun q ↦ if layerCorner L k Ω q.1 = c.1 then f q else 0) y‖ ≤
        A * layerScale L k Ω c.1 ^ p * (Real.exp (lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀))) := fun y ↦ by
      by_cases hy : layerCorner L k Ω y = c.1
      · have hfe : euclideanField (fun q ↦ if layerCorner L k Ω q.1 = c.1 then f q else 0) y =
            euclideanField f y := by
          ext i
          simp [euclideanField, hy]
        obtain ⟨hℓ, hDc⟩ := layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hy
        have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' c.1 y c₀
        have hexp : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) ≤
            Real.exp (lam * Fintype.card ι) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left hDc hlam, mul_le_mul_of_nonneg_left htri hlam]
        rw [hfe]
        refine (hf y).trans ?_
        rw [hℓ]
        exact mul_le_mul_of_nonneg_left hexp (mul_nonneg hA (zpow_nonneg hℓc.le p))
      · have hfe : euclideanField (fun q ↦ if layerCorner L k Ω q.1 = c.1 then f q else 0) y =
            0 := by
          ext i
          simp [euclideanField, hy]
        rw [hfe, norm_zero]
        exact mul_nonneg (mul_nonneg hA (zpow_nonneg hℓc.le p)) hEc
    have h1 := hT c.1 c.2 _ _ hfc hmc z
    have hsc := layerScale_zpow_le_mul_exp hgeom hsep hϱ1 hb' p hrate c.2 (posZ z)
    have hxc := layerDist_le_infLayerDist_add hgeom c.2 (posZ z)
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' (posZ z) c.1 c₀
    generalize infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) (posZ z) = ρ
      at h1 hsc hxc ⊢
    generalize layerScale L k Ω (posZ z) = ℓx at h1 hsc hℓx ⊢
    have hexp : Real.exp (-(δ * ρ)) * Real.exp ((δ - lam - b) * ρ) *
        (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀))) ≤
        Real.exp (2 * lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) * Real.exp (-(b * ρ)) := by
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left htri hlam, mul_le_mul_of_nonneg_left hxc hlam]
    have hpre : 0 ≤ B * ℓx ^ s * Real.exp (-(δ * ρ)) :=
      mul_nonneg (mul_nonneg hB (zpow_nonneg hℓx.le s)) (Real.exp_pos _).le
    calc ‖T (fun q ↦ if layerCorner L k Ω q.1 = c.1 then f q else 0) z‖
        ≤ B * ℓx ^ s * Real.exp (-(δ * ρ)) * (A * layerScale L k Ω c.1 ^ p *
            (Real.exp (lam * Fintype.card ι) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)))) := h1
      _ ≤ B * ℓx ^ s * Real.exp (-(δ * ρ)) *
            (A * (ℓx ^ p * ((L : ℝ) ^ p.natAbs * Real.exp ((δ - lam - b) * ρ))) *
              (Real.exp (lam * Fintype.card ι) *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsc hA) hEc) hpre
      _ = B * (L : ℝ) ^ p.natAbs * A * (ℓx ^ p * ℓx ^ s) *
            (Real.exp (-(δ * ρ)) * Real.exp ((δ - lam - b) * ρ) *
              (Real.exp (lam * Fintype.card ι) *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)))) := by ring
      _ ≤ B * (L : ℝ) ^ p.natAbs * A * (ℓx ^ p * ℓx ^ s) *
            (Real.exp (2 * lam * Fintype.card ι) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) * Real.exp (-(b * ρ))) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg (mul_nonneg hB
            (pow_nonneg hL0' _)) hA) (mul_nonneg (zpow_nonneg hℓx.le p) (zpow_nonneg hℓx.le s)))
      _ = _ := by
          rw [zpow_add₀ hℓx.ne']
          ring
  have hTf : T f z = ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      T (fun q ↦ if layerCorner L k Ω q.1 = c.1 then f q else 0) z := by
    have := congrArg T (sum_cellPart (κ := κ) hgeom f)
    rw [map_sum] at this
    rw [← this, Finset.sum_apply]
  have hS := sum_exp_neg_infLayerDist_le hgeom hϱ1 hsep hb hsum (posZ z)
  have e : Real.exp ((2 * lam + b) * Fintype.card ι) =
      Real.exp (2 * lam * Fintype.card ι) * Real.exp (b * Fintype.card ι) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hTf]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ ↦ hpiece c).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hS hK₀).trans (le_of_eq ?_)
  rw [e]
  ring

end Global

/-! ### The coarse source of a cell source -/

section Source

variable [DecidableEq κ]

/-- **The coarse source of a cell source** (T. Bałaban, CMP 99 (1985), 389, (3.42), the averages
and (3.48) composed; the first half of the proof of `norm_landauComposite_mulVec_le`). Inputs,
both pointwise: the cell bound of the Dirichlet solution on `S`,
`‖(G′ f)(x)‖ ≤ B₁ ℓ(x)² e^{-δ' ρ_c(x)} m₀` (colour-vector norms, `f` on the cell of `c` with colour
vectors of norm at most `m₀`), and the entry decay of `K = Q′ G′² Q′*`,
`‖K⁻¹(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤ B₃ e^{-δ₃ D(i, j)}` (the absolute value of each scalar
entry). Then for a source `f` on the cell of `c₀` with colour vectors of norm at most `m₀`, the
coarse field `F = Q′* K⁻¹ Q′ G′ f`, extended by `0` outside `S`, has
`‖F(x)‖ ≤ |κ|⁴ B₁ B₃ e^{2 δ' d} L^d S(d, L, δ₄/2) e^{(δ₄/2) d} m₀ ℓ(x)^{-2} e^{-(δ₄/2) D(x, c₀)}`,
for `0 < δ₄ ≤ min (δ₃ - d log L / (ϱ - 1)) δ'` and `2 d log L ≤ (δ₄/4)(ϱ - 1)`. -/
theorem norm_euclideanField_landauSource_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ : ℝ} (hB₁ : 0 ≤ B₁) (hδ' : 0 < δ') (hB₃ : 0 ≤ B₃)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ, ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄b : δ₄ ≤ δ') (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 * (ϱ - 1))
    {c₀ : ι → ZMod n} (hc₀ : layerCorner L k Ω c₀ = c₀) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ)
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c₀) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (x : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val ((averageOn S L k Ω Q)ᴴ *ᵥ
        ((cornerGreenSq S L k Ω U Q a)⁻¹ *ᵥ (averageOn S L k Ω Q *ᵥ
          ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ fun q ↦ f q.1)))) 0) x‖ ≤
      (Fintype.card κ : ℝ) ^ 4 * B₁ * B₃ * Real.exp (2 * δ' * Fintype.card ι) *
        (L : ℝ) ^ Fintype.card ι * layerSumConst (Fintype.card ι) L (δ₄ / 2) *
          Real.exp (δ₄ / 2 * Fintype.card ι) * m₀ * layerScale L k Ω x ^ (-2 : ℤ) *
            Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm c₀)
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  set P := averageOn S L k Ω Q
  set K := cornerGreenSq S L k Ω U Q a
  set u : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ := G *ᵥ fun q ↦ f q.1
  set A₁ := B₁ * Real.exp (δ' * Fintype.card ι) * m₀
  have hA₁ : 0 ≤ A₁ := by positivity
  have hu : ∀ p : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ‖u p‖ ≤ A₁ * layerScale L k Ω p.1.1 ^ 2 *
      Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀)) := fun p ↦ by
    have e : u p = dirichletSolution S L k Ω U Q a f p.1 :=
      inv_multiscaleOperatorOn_mulVec_apply S U Q a f p
    have h1 := norm_le_norm_euclideanField (dirichletSolution S L k Ω U Q a f) p.1.1 p.1.2
    have h2 := hG c₀ hc₀ f m₀ hfc hm p.1.1
    have h3 := layerDist_le_infLayerDist_add hgeom hc₀ p.1.1
    have hexp : Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c₀)
        (cellSites_nonempty hc₀) p.1.1)) ≤ Real.exp (δ' * Fintype.card ι) *
          Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left h3 hδ'.le]
    rw [e]
    refine h1.trans (h2.trans ?_)
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 p.1.1
    calc B₁ * layerScale L k Ω p.1.1 ^ 2 * Real.exp (-(δ' * infLayerDist L k Ω
          (cellSites L k Ω c₀) (cellSites_nonempty hc₀) p.1.1)) * m₀
        ≤ B₁ * layerScale L k Ω p.1.1 ^ 2 * (Real.exp (δ' * Fintype.card ι) *
            Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀))) * m₀ := by gcongr
      _ = _ := by simp only [A₁]; ring
  have hv := norm_averageOn_mulVec_le hgeom hsupp hent S hA₁ hδ'.le 2 c₀ u hu
  set A₂ := Fintype.card κ * A₁ * Real.exp (δ' * Fintype.card ι)
  have hA₂ : 0 ≤ A₂ := by positivity
  have hw := norm_mulVec_le_of_cornerGreenSq_decay hgeom hϱ1 hsep S hB₃ hA₂ hδ' hK hδ₄ hδ₄a hδ₄b
    hcond c₀ (P *ᵥ u) hv
  set A₃ := B₃ * A₂ * (L : ℝ) ^ Fintype.card ι *
    (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))
  have hA₃ : 0 ≤ A₃ := by positivity
  have hg := norm_averageOn_conjTranspose_mulVec_le hgeom hsupp hent S hA₃
    (by positivity : 0 ≤ δ₄ / 2) 2 c₀ (K⁻¹ *ᵥ (P *ᵥ u)) hw
  set g := Pᴴ *ᵥ (K⁻¹ *ᵥ (P *ᵥ u))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hzp : layerScale L k Ω x ^ (-2 : ℤ) = (layerScale L k Ω x ^ 2)⁻¹ := by
    rw [_root_.zpow_neg, zpow_ofNat]
  have he : Real.exp (2 * δ' * Fintype.card ι) =
      Real.exp (δ' * Fintype.card ι) * Real.exp (δ' * Fintype.card ι) := by
    rw [← Real.exp_add]
    ring_nf
  by_cases hx : x ∈ S
  · have hcomp : ∀ i, ‖Function.extend Subtype.val g 0 (x, i)‖ ≤
        Fintype.card κ * A₃ * Real.exp (δ₄ / 2 * Fintype.card ι) / layerScale L k Ω x ^ 2 *
          Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := fun i ↦ by
      have e : Function.extend Subtype.val g 0 (x, i) = g ⟨(x, i), hx⟩ :=
        Subtype.val_injective.extend_apply g 0 ⟨(x, i), hx⟩
      rw [e]
      exact hg ⟨(x, i), hx⟩
    calc ‖euclideanField (Function.extend Subtype.val g 0) x‖
        ≤ ∑ i, ‖Function.extend Subtype.val g 0 (x, i)‖ := norm_euclideanField_le_sum _ x
      _ ≤ ∑ _i : κ, Fintype.card κ * A₃ * Real.exp (δ₄ / 2 * Fintype.card ι) /
            layerScale L k Ω x ^ 2 * Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
          sum_le_sum fun i _ ↦ hcomp i
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, hzp, he]
          simp only [A₃, A₂, A₁]
          ring
  · have hF0 : euclideanField (Function.extend Subtype.val g 0) x = 0 := by
      ext i
      have e : Function.extend Subtype.val g 0 (x, i) = 0 := by
        rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hx (by
          have := q.2
          rw [hq] at this
          exact this)]
        rfl
      simp [euclideanField, e]
    rw [hF0, norm_zero, hzp]
    positivity

/-- **`P = 1 - R(U)` and `D_U P` on a cell source, on the whole torus** (T. Bałaban, CMP 99 (1985),
389, (3.25), (3.42), (3.48) composed; CMP 96 (1984), Lemma 2.1). Inputs, both POINTWISE: the cell
bounds of `G′ = B⁻¹` and of `D_U G′` (CMP 99 (3.42)),
`‖(G′ f)(x)‖ ≤ B₁ ℓ(x)² e^{-δ' ρ_c(x)} m₀` and `‖(D_U G′ f)(x, μ)‖ ≤ B₁ ℓ(x) e^{-δ' ρ_c(x)} m₀`
(colour-vector norms, `f` on the cell of `c` with colour vectors of norm at most `m₀`), and the
entry decay of `K = Q′ G′² Q′*` (CMP 99 (3.48)),
`‖K⁻¹(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤ B₃ e^{-δ₃ D(i, j)}` (the absolute value of each scalar
entry). Then a source `f` on the cell of `c₀` with colour vectors of norm at most `m₀` has
`‖(P f)(x)‖ ≤ C m₀ e^{-(δ₄/2) D(x, c₀)}` and
`‖(D_U P f)(x, μ)‖ ≤ C m₀ ℓ(x)^{-1} e^{-(δ₄/2) D(x, c₀)}`,
`C = B₁² B₃ |κ|⁴ L^{d+2} S(d, L, δ₄/2)² e^{(2δ' + 2δ₄) d}`, for
`0 < δ₄ ≤ min (δ₃ - d log L / (ϱ - 1)) δ'`, `2 log L ≤ (δ' - δ₄)(ϱ - 1)` and
`2 d log L ≤ (δ₄/4)(ϱ - 1)`. The proof writes `P f = G′ F` with the coarse source `F` of
`norm_euclideanField_landauSource_le` and applies `norm_apply_le_of_forall_cell_zpow` to `G′` and
to `D_U G′` at the power `-2`. -/
theorem norm_one_sub_multiscaleLandauProjection_cell_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {B₁ δ' B₃ δ₃ δ₄ : ℝ} (hB₁ : 0 ≤ B₁) (hδ' : 0 < δ') (hB₃ : 0 ≤ B₃)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hK : ∀ i j : CornerIndex L k Ω univ κ, ‖(cornerGreenSq univ L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄b : δ₄ ≤ δ') (hq : 2 * Real.log L ≤ (δ' - δ₄) * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 * (ϱ - 1))
    {c₀ : ι → ZMod n} (hc₀ : layerCorner L k Ω c₀ = c₀) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ)
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c₀) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (x : ι → ZMod n) :
    ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ fun y ↦ f y.1)
          ⟨q, mem_univ _⟩) x‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * m₀ *
            Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun q : (ι → ZMod n) × κ ↦
        ((1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ fun y ↦ f y.1) ⟨q, mem_univ _⟩)
          (x, μ)‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * m₀ * layerScale L k Ω x ^ (-1 : ℤ) *
            Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  classical
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm c₀)
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hdir : ∀ g : (ι → ZMod n) × κ → ℂ,
      dirichletSolution univ L k Ω U Q a g = (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ g :=
    fun g ↦ funext fun q ↦ by
      unfold dirichletSolution
      exact (Subtype.val_injective.extend_apply _ (0 : (ι → ZMod n) × κ → ℂ)
        (⟨q, mem_univ _⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ univ})).trans
          (congrFun (inv_multiscaleOperatorOn_univ_mulVec U Q a g) ⟨q, mem_univ _⟩)
  have hG' : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z,
        ‖euclideanField (dirichletSolution univ L k Ω U Q a g) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m := fun c hc g m hgc hgm z ↦ by
    rw [hdir]
    exact (hG c hc g m hgc hgm z).1
  set F : (ι → ZMod n) × κ → ℂ := Function.extend Subtype.val ((averageOn univ L k Ω Q)ᴴ *ᵥ
      ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ (averageOn univ L k Ω Q *ᵥ
        ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ fun q ↦ f q.1)))) 0 with hFdef
  have hF := norm_euclideanField_landauSource_le hgeom hsep hϱ1 hsupp hent univ hB₁ hδ' hB₃ hG'
    hK hδ₄ hδ₄a hδ₄b hcond hc₀ f m₀ hfc hm
  have hFS : (fun y : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ↦ F y.1) =
      (averageOn univ L k Ω Q)ᴴ *ᵥ ((cornerGreenSq univ L k Ω U Q a)⁻¹ *ᵥ
        (averageOn univ L k Ω Q *ᵥ ((multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ
          fun q ↦ f q.1))) :=
    funext fun y ↦ Subtype.val_injective.extend_apply _ _ _
  have hPf : (fun q : (ι → ZMod n) × κ ↦
      ((1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ fun y ↦ f y.1) ⟨q, mem_univ _⟩) =
      (multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ F := by
    funext q
    have hP : (1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ (fun y ↦ f y.1) =
        (multiscaleOperatorOn univ L k Ω U Q a)⁻¹ *ᵥ (fun y ↦ F y.1) := by
      rw [multiscaleLandauProjection, sub_sub_cancel, hFS]
      simp only [← mulVec_mulVec]
    rw [hP]
    exact congrFun (inv_multiscaleOperatorOn_univ_mulVec U Q a F) ⟨q, mem_univ _⟩
  have hA : 0 ≤ (Fintype.card κ : ℝ) ^ 4 * B₁ * B₃ * Real.exp (2 * δ' * Fintype.card ι) *
      (L : ℝ) ^ Fintype.card ι * layerSumConst (Fintype.card ι) L (δ₄ / 2) *
        Real.exp (δ₄ / 2 * Fintype.card ι) * m₀ := by positivity
  have hrate : (((-2 : ℤ).natAbs : ℕ) : ℝ) * Real.log L ≤ (δ' - δ₄ / 2 - δ₄ / 2) * (ϱ - 1) := by
    have h2 : (((-2 : ℤ).natAbs : ℕ) : ℝ) = 2 := by norm_num
    rw [h2]
    linarith
  have hb : 0 < δ₄ / 2 := half_pos hδ₄
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ
            ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m := fun c hc g m hgc hgm z ↦ by
    have h := (hG c hc g m hgc hgm z).1
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m) → ∀ z : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
            ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              z.1)) * m := fun c hc g m hgc hgm z ↦ by
    have h := (hG c hc g m hgc hgm z.1).2 z.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin)
    (fun z ↦ z) hB₁ hTv (-2) hb.le hb hrate hcond c₀ F hA hF x
  have hd := fun μ : ι ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
    (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
      ((multiscaleOperator L k Ω U Q a)⁻¹).mulVecLin)
    Prod.fst hB₁ hTd (-2) hb.le hb hrate hcond c₀ F hA hF (x, μ)
  have e : Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) =
      Real.exp ((2 * (δ₄ / 2) + δ₄ / 2) * Fintype.card ι) *
        Real.exp (2 * δ' * Fintype.card ι) * Real.exp (δ₄ / 2 * Fintype.card ι) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hn2 : (-2 : ℤ).natAbs = 2 := rfl
  have hz0 : (-2 : ℤ) + 2 = 0 := by norm_num
  have hz1 : (-2 : ℤ) + 1 = -1 := by norm_num
  rw [hPf]
  refine ⟨hv.trans_eq ?_, fun μ ↦ (hd μ).trans_eq ?_⟩
  · rw [hn2, hz0, _root_.zpow_zero, e]
    ring
  · dsimp only
    rw [hn2, hz1, e]
    ring

/-- **`P = 1 - R(U)` in weighted sup norms on the whole torus** (`R(U)` the Landau projection of
T. Bałaban, CMP 99 (1985), 389, (3.25); inputs (3.42), (3.48); CMP 96 (1984), Lemma 2.1). Under the
POINTWISE cell
bounds of `G′` and `D_U G′` and the entry decay of `(Q′ G′² Q′*)⁻¹` (the absolute value of each
scalar entry) of `norm_one_sub_multiscaleLandauProjection_cell_le`, and its conditions on `δ₄`:
for every integer `p` with `|p| log L ≤ (δ₄/4)(ϱ - 1)`, under `2 d log L ≤ (δ₄/16)(ϱ - 1)`, every
rate `0 ≤ λ ≤ δ₄/8`, corner `c₀` and source with `‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` at every
site, `‖(P s)(x)‖ ≤ C A ℓ(x)^p e^{-λ D(x, c₀)}` and
`‖(D_U P s)(x, μ)‖ ≤ C A ℓ(x)^{p-1} e^{-λ D(x, c₀)}` (`Y_p → Y_p` and `Y_p → X_{p-1}` at the same
rate `λ`), `C = C_P L^{|p|} e^{(3δ₄/8) d} S(d, L, δ₄/8)`, `C_P` the constant of the cell bound. All
norms are sup norms of colour vectors. -/
theorem norm_one_sub_multiscaleLandauProjection_zpow_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {B₁ δ' B₃ δ₃ δ₄ : ℝ} (hB₁ : 0 ≤ B₁) (hδ' : 0 < δ') (hB₃ : 0 ≤ B₃)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ x : ι → ZMod n,
      ‖euclideanField ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f) x‖ ≤
          B₁ * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
              m₀ ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀)
    (hK : ∀ i j : CornerIndex L k Ω univ κ, ‖(cornerGreenSq univ L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄b : δ₄ ≤ δ') (hq : 2 * Real.log L ≤ (δ' - δ₄) * (ϱ - 1))
    (hcond : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 * (ϱ - 1))
    (p : ℤ) (hpX : (p.natAbs : ℝ) * Real.log L ≤ δ₄ / 4 * (ϱ - 1))
    (hsumF : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 8 / 2 * (ϱ - 1))
    {lam : ℝ} (hlam : 0 ≤ lam) (hlam₀ : lam ≤ δ₄ / 8) (c₀ : ι → ZMod n)
    (s : (ι → ZMod n) × κ → ℂ) {A : ℝ}
    (hs : ∀ y, ‖euclideanField s y‖ ≤
      A * layerScale L k Ω y ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (x : ι → ZMod n) :
    ‖euclideanField (fun q : (ι → ZMod n) × κ ↦
        ((1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ fun y ↦ s y.1)
          ⟨q, mem_univ _⟩) x‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
            Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L (δ₄ / 8) * A * layerScale L k Ω x ^ p *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun q : (ι → ZMod n) × κ ↦
        ((1 - multiscaleLandauProjection univ L k Ω U Q a) *ᵥ fun y ↦ s y.1)
          ⟨q, mem_univ _⟩) (x, μ)‖ ≤
      B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
            Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L (δ₄ / 8) * A * layerScale L k Ω x ^ (p - 1) *
                Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hS₈ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 8) := layerSumConst_nonneg _ _ _
  have hCP : 0 ≤ B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
      layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
        Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) := by positivity
  have hD := fun (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ) (hgc : ∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c)
      (hgm : ∀ y, ‖euclideanField g y‖ ≤ m) (y : ι → ZMod n) ↦
    norm_one_sub_multiscaleLandauProjection_cell_le hgeom hsep hϱ1 hsupp hent hB₁ hδ' hB₃ hG hK
      hδ₄ hδ₄a hδ₄b hq hcond hc g m hgc hgm y
  let ext : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun q : (ι → ZMod n) × κ ↦
        (⟨q, mem_univ _⟩ : {x : (ι → ZMod n) × κ // x.1 ∈ univ})) ∘ₗ
      (1 - multiscaleLandauProjection univ L k Ω U Q a).mulVecLin ∘ₗ
      LinearMap.funLeft ℂ ℂ Subtype.val
  let TP := euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ ext
  let TD := euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ ext
  have hδ₄2 : 0 ≤ δ₄ / 2 := by positivity
  have hTP : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField g y‖ ≤ m) →
      ∀ z, ‖TP g z‖ ≤ B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 *
        (L : ℝ) ^ (Fintype.card ι + 2) * layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * layerScale L k Ω z ^ (0 : ℤ) *
            Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              z)) * m := fun c hc g m hgc hgm z ↦ by
    have h := (hD c hc g m hgc hgm z).1
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hgm z)
    have hexp : Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω z c)) ≤
        Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
        (infLayerDist_cellSites_le hc z) hδ₄2))
    rw [_root_.zpow_zero, mul_one]
    exact (show ‖TP g z‖ ≤ _ from h).trans
      ((mul_le_mul_of_nonneg_left hexp (mul_nonneg hCP hm0)).trans_eq (by ring))
  have hTD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField g y‖ ≤ m) →
      ∀ z : (ι → ZMod n) × ι, ‖TD g z‖ ≤ B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 *
        (L : ℝ) ^ (Fintype.card ι + 2) * layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
          Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * layerScale L k Ω z.1 ^ (-1 : ℤ) *
            Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c)
              (cellSites_nonempty hc) z.1)) * m := fun c hc g m hgc hgm z ↦ by
    have h := (hD c hc g m hgc hgm z.1).2 z.2
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hgm z.1)
    have hℓ : 0 ≤ layerScale L k Ω z.1 ^ (-1 : ℤ) := zpow_nonneg (layerScale_pos hL0 _).le _
    have hexp : Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω z.1 c)) ≤
        Real.exp (-(δ₄ / 2 * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
          z.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
        (infLayerDist_cellSites_le hc z.1) hδ₄2))
    exact (show ‖TD g z‖ ≤ _ from h).trans
      ((mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hCP hm0) hℓ)).trans_eq (by ring))
  have hA : 0 ≤ A := by
    have h := (norm_nonneg _).trans (hs c₀)
    rw [mul_assoc] at h
    exact nonneg_of_mul_nonneg_left h
      (mul_pos (_root_.zpow_pos (layerScale_pos hL0 c₀) _) (Real.exp_pos _))
  have hb8 : 0 < δ₄ / 8 := by positivity
  have hX : 0 ≤ ϱ - 1 := by linarith
  have hrateF : (p.natAbs : ℝ) * Real.log L ≤ (δ₄ / 2 - lam - δ₄ / 8) * (ϱ - 1) :=
    hpX.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  have hv := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1 TP (fun z ↦ z) hCP hTP p hlam
    hb8 hrateF hsumF c₀ s hA hs x
  have hg := fun μ : ι ↦ norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1 TD Prod.fst hCP hTD
    p hlam hb8 hrateF hsumF c₀ s hA hs (x, μ)
  have hℓx := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hexpl : Real.exp ((2 * lam + δ₄ / 8) * Fintype.card ι) ≤
      Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hd)
  refine ⟨(show ‖TP s x‖ ≤ _ from hv).trans ?_,
    fun μ ↦ (show ‖TD s (x, μ)‖ ≤ _ from hg μ).trans ?_⟩
  · rw [add_zero]
    gcongr
  · dsimp only
    rw [← sub_eq_add_neg]
    gcongr

end Source

/-- **A separation for the weighted sup bounds of `P`** (arithmetic of the rate conditions of
`norm_one_sub_multiscaleLandauProjection_zpow_le`): for `L ≥ 1`, rates `β, δ' > 0`, an integer
`p` and three lower bounds, with `δ₄ = min (β / 2) (δ' / 2)` there is `ϱ₀` above the three bounds
with `1 < ϱ₀`, `δ₄ ≤ β - d log L / (ϱ₀ - 1)`, `2 log L ≤ (δ' - δ₄)(ϱ₀ - 1)`,
`2 d log L ≤ (δ₄/4)(ϱ₀ - 1)`, `|p| log L ≤ (δ₄/4)(ϱ₀ - 1)` and `2 d log L ≤ (δ₄/16)(ϱ₀ - 1)`. -/
theorem exists_separation_le_of_rates (d : ℕ) {L : ℕ} (hL : 1 ≤ L) {β δ' : ℝ} (hβ : 0 < β)
    (hδ' : 0 < δ') (p : ℤ) (r₁ r₂ r₃ : ℝ) :
    ∃ ϱ₀ : ℝ, r₁ ≤ ϱ₀ ∧ r₂ ≤ ϱ₀ ∧ r₃ ≤ ϱ₀ ∧ 1 < ϱ₀ ∧
      min (β / 2) (δ' / 2) ≤ β - d * (Real.log L / (ϱ₀ - 1)) ∧
      2 * Real.log L ≤ (δ' - min (β / 2) (δ' / 2)) * (ϱ₀ - 1) ∧
      2 * d * Real.log L ≤ min (β / 2) (δ' / 2) / 2 / 2 * (ϱ₀ - 1) ∧
      (p.natAbs : ℝ) * Real.log L ≤ min (β / 2) (δ' / 2) / 4 * (ϱ₀ - 1) ∧
      2 * d * Real.log L ≤ min (β / 2) (δ' / 2) / 8 / 2 * (ϱ₀ - 1) := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hpn : (0 : ℝ) ≤ p.natAbs := Nat.cast_nonneg _
  set δ₄ := min (β / 2) (δ' / 2) with hδ₄def
  have hδ₄ : 0 < δ₄ := lt_min (half_pos hβ) (half_pos hδ')
  have hδ₄β : δ₄ ≤ β / 2 := min_le_left _ _
  have hδ₄δ : δ₄ ≤ δ' / 2 := min_le_right _ _
  set M := (2 * (d : ℝ) + 2 + p.natAbs) * Real.log L with hMdef
  have hM : 0 ≤ M := mul_nonneg (by positivity) hlog
  have hMt : 0 ≤ M / (δ₄ / 16) := div_nonneg hM (by positivity)
  refine ⟨max (max (max r₁ r₂) r₃) (2 + M / (δ₄ / 16)),
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans (le_max_left _ _), ?_⟩
  set ϱ₀ := max (max (max r₁ r₂) r₃) (2 + M / (δ₄ / 16)) with hϱ₀def
  have hR : 2 + M / (δ₄ / 16) ≤ ϱ₀ := le_max_right _ _
  have hX : 0 < ϱ₀ - 1 := by linarith
  have htX : M ≤ δ₄ / 16 * (ϱ₀ - 1) := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < δ₄ / 16)).1
      (show M / (δ₄ / 16) ≤ ϱ₀ - 1 by linarith)
    linarith
  have hdM : (d : ℝ) * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have h2M : 2 * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have h2dM : 2 * (d : ℝ) * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have hpM : (p.natAbs : ℝ) * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have hmono : ∀ {τ : ℝ}, δ₄ / 16 ≤ τ → δ₄ / 16 * (ϱ₀ - 1) ≤ τ * (ϱ₀ - 1) :=
    fun hτ ↦ mul_le_mul_of_nonneg_right hτ hX.le
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (d : ℝ) * Real.log L ≤ β / 2 * (ϱ₀ - 1) :=
      hdM.trans (htX.trans (hmono (by linarith)))
    have h4 : (d : ℝ) * (Real.log L / (ϱ₀ - 1)) ≤ β / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hX]
      exact h1
    linarith
  · exact h2M.trans (htX.trans (hmono (by linarith)))
  · exact h2dM.trans (htX.trans (hmono (by linarith)))
  · exact hpM.trans (htX.trans (hmono (by linarith)))
  · exact h2dM.trans (htX.trans (hmono (by linarith)))

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The complement of the Landau projection in weighted sup norms at every uniformly averaging
frame family** (`P = 1 - R(U)`, `R(U)` the Landau projection of T. Bałaban, CMP 99 (1985), 389,
(3.25); `P : Y_p → Y_p` and `D_U P : Y_p → X_{p-1}`). If `Φ` is uniformly
averaging at `(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then
for `L ≥ 2`, `a > 0` and every integer `p` there are `C ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀`
such that on every torus with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, contour
choice and field whose plaquettes `p` are within `ε ℓ(p)^{-2}` of `1` (read through `φ`),
`ε ≤ ε₂`, with `P = 1 - R(U)` on the whole torus for the represented field `ρ ∘ φ ∘ U` and the
kernel of `Φ`: for every rate `0 ≤ λ ≤ λ₀`, corner `c₀` and source `s` with
`‖s(y)‖ ≤ A ℓ(y)^p e^{-λ D(y, c₀)}` at every site,
`‖(P s)(x)‖ ≤ C A ℓ(x)^p e^{-λ D(x, c₀)}` and `‖(D_U P s)(x, μ)‖ ≤ C A ℓ(x)^{p-1} e^{-λ D(x, c₀)}`.
Every norm is a sup norm of colour vectors, with the same exponential weight on both sides.
The inputs and their norms: the cell bounds of `G′` and `D_U G′`
(`Multiscale.exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`: POINTWISE colour-vector
norms for a source on one cell), the entry decay of `(Q′ G′² Q′*)⁻¹`
(`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`: the ABSOLUTE VALUE of each
scalar entry with the weights `√(ℓ^{d+4})`), and two corner sums
(`Multiscale.norm_one_sub_multiscaleLandauProjection_cell_le`,
`Multiscale.norm_apply_le_of_forall_cell_zpow`). No `ℓ²` block norm enters. -/
theorem IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          ((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) *ᵥ
              fun y ↦ s y.1) ⟨q, mem_univ _⟩) x‖ ≤
        C * A * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (φ (U l))) *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          ((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c z ↦ Φ N K F U (layer k Ω c) z)) a) *ᵥ
              fun y ↦ s y.1) ⟨q, mem_univ _⟩) (x, μ)‖ ≤
        C * A * layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  classical
  obtain ⟨B₁, δ', ϱ₁, δ₀, ε₁', ν₀, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨B₃, β, ϱ₃, ε₃, hB₃, hβ, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨ϱ₀, hϱϱ₀, hϱ₁ϱ₀, hϱ₃ϱ₀, hϱ₀1, hδ₄a, hq, hcond, hpX, hsumF⟩ :=
    exists_separation_le_of_rates (Fintype.card ι) (by omega : 1 ≤ L) hβ hδ' p ϱ ϱ₁ ϱ₃
  have hL0 : 0 < L := by omega
  set δ₄ := min (β / 2) (δ' / 2) with hδ₄def
  have hδ₄ : 0 < δ₄ := lt_min (half_pos hβ) (half_pos hδ')
  have hδ₄b : δ₄ ≤ δ' := (min_le_right _ _).trans (half_le_self hδ'.le)
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hS₈ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 8) := layerSumConst_nonneg _ _ _
  refine ⟨B₁ ^ 2 * B₃ * (Fintype.card κ : ℝ) ^ 4 * (L : ℝ) ^ (Fintype.card ι + 2) *
      layerSumConst (Fintype.card ι) L (δ₄ / 2) ^ 2 *
        Real.exp ((2 * δ' + 2 * δ₄) * Fintype.card ι) * (L : ℝ) ^ p.natAbs *
          Real.exp ((2 * (δ₄ / 8) + δ₄ / 8) * Fintype.card ι) *
            layerSumConst (Fintype.card ι) L (δ₄ / 8), δ₄ / 8, ϱ₀,
      min (min ε₁ ε₃) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, by positivity,
      by positivity, by positivity, fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε
        hεε hU lam hlam hlamle c₀ s A hs x ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₀) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hεa : ε ≤ ε₁ := hεε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεb : ε ≤ ε₃ := hεε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : Cρ * ε ≤ ε₁' :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hεd : C₀ * ε ≤ δ₀ :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε).trans
      ((le_div_iff₀' (by positivity)).1
        (hεε.trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ₀) o ho ho' F hF U ε hε hεa hU
  have hνk : ν₀ * L ^ k ≤ towerSize L N K := by
    rw [towerSize_eq]
    calc ν₀ * L ^ k ≤ N * L ^ K := Nat.mul_le_mul hν (Nat.pow_le_pow_right hL0 hkK)
      _ = L ^ K * N := Nat.mul_comm _ _
  have hUρ : ∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω pl.site ^ 2 := by
    intro pl
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) pl =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U pl)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω pl.site ^ 2) := mul_le_mul_of_nonneg_left (hU pl) hCρ
      _ = Cρ * ε / layerScale L k Ω pl.site ^ 2 := by ring
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱ₁ϱ₀) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  have hKu := (hK N K k Ω hgeom hkK hM₀ (hsep' hϱ₃ϱ₀) o ho ho' F hF U ε hε hεb hU univ
    (fun x _ ↦ mem_univ x)).2
  exact norm_one_sub_multiscaleLandauProjection_zpow_le hgeom hsep hϱ₀1 hQ.supp
    hQ.norm_apply_le hB₁ hδ' hB₃ hG hKu hδ₄ hδ₄a hδ₄b hq hcond p hpX hsumF hlam hlamle c₀ s hs x

/-- **The complement of the Landau projection in weighted sup norms at the contour frames of the
tower** (the (0.4) instance of
`IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le`: the kernel
`contourFrame` of `levelFieldN`, i.e. `gaugeAverageKernel … ρ`, whose frame family is uniformly
averaging by `exists_isUniformAveragingFrame_contourFrame`, with `M₀ = 0`). For a unitary
representation `ρ` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, `L ≥ 2`, `a > 0` and every integer `p`:
`P = 1 - R(U)` maps `Y_p` into itself and `D_U P` maps `Y_p` into `X_{p-1}`, at every rate
`0 ≤ λ ≤ λ₀`, in sup norms of colour vectors. Exercises: (i) PREMISE SATISFIABILITY of the frame
premises of the general theorem (all of them come from `exists_isUniformAveragingFrame_contourFrame`
here); the premise on `ρ` holds for the colour representation of `SU(n)`
(`Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm`). -/
theorem exists_norm_one_sub_multiscaleLandauProjection_contourFrame_zpow_le
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) (p : ℤ) :
    ∃ C lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₀ ≤ N →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L N K)) (s : (ι → ZMod (towerSize L N K)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y c₀))) →
      ∀ x : ι → ZMod (towerSize L N K),
      ‖euclideanField (fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          ((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a) *ᵥ
              fun y ↦ s y.1) ⟨q, mem_univ _⟩) x‖ ≤
        C * A * layerScale L k Ω x ^ p *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix (fun l ↦ ρ (U l)) *ᵥ
          fun q : (ι → ZMod (towerSize L N K)) × κ ↦
          ((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (U l))
            (cellKernelMatrix L k Ω (fun c z ↦ contourFrame _ L N K F U (layer k Ω c) z ρ)) a) *ᵥ
              fun y ↦ s y.1) ⟨q, mem_univ _⟩) (x, μ)‖ ≤
        C * A * layerScale L k Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω x c₀)) := by
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ
    hL ha
  obtain ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_one_sub_multiscaleLandauProjection_zpow_le hγ hε₁ (by positivity) hCρ hρ hL
      ha p
  exact ⟨C, lam₀, ϱ₀, ε₂, ν₀, hC, hlam₀, hε₂,
    fun N K _ k Ω hgeom hkK hν hsep o ho ho' F hF U ε hε hεε hU ↦
      H N K k Ω hgeom hkK (Nat.zero_le _) hν hsep o ho ho' F hF U ε hε hεε hU⟩

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.layerScale_zpow_le_mul_exp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_zpow_le_mul_exp

/-- info:
'LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_zpow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_zpow

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_landauSource_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_landauSource_le

/-- info:
'LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_cell_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_cell_le

/-- info:
'LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_zpow_le

/-- info:
'LatticeGauge.Multiscale.exists_separation_le_of_rates'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_separation_le_of_rates

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_one_sub_multiscaleLandauProjection_zpow_le

/-- info:
'LatticeGauge.exists_norm_one_sub_multiscaleLandauProjection_contourFrame_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_one_sub_multiscaleLandauProjection_contourFrame_zpow_le
