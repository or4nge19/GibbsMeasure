/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatGreenWeighted

/-!
# Local to global at real powers of the scale, for `1`-forms

T. Bałaban, CMP 99 (1985), 389, p. 398: "the global inequalities (3.47) are consequences of the
local ones (3.42) and Lemma 2.1", for the weights `|A|_(α) = sup ℓ(b)^{-α} |A(b)|` (3.41) at every
real `α`.

* `norm_apply_le_of_forall_cell_bondOn_of_weight`: the cell-source bound summed against an
  exponential weight.
* `norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn`: `ℓ^γ e^{-r₀ w₀}` to `ℓ^{p+γ} e^{-r₀ w₀}`
  at every real `γ`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **Local bounds on cells give the globally weighted bounds, for `1`-forms, at an exponential
weight**: under the cell-source bound of `norm_apply_le_of_forall_cell_bondOn` at the rate `δ`, for
`t, δ' ≥ 0` with `t + δ' ≤ δ` and `w` one-sided `1`-Lipschitz in the layer distance,
`‖f(x, ν)‖ ≤ F e^{-t w(x)} ℓ(x)^{-(m+p)}` gives `‖(T f)(z)‖ ≤ B W F e^{-t w(z)} ℓ(z)^{-m}`,
`W = e^{δ d} e^{2 t d} L^{m+p} e^{δ' d / 2} S(d, L, δ' / 2) d`
(`norm_apply_le_of_forall_cell_of_weight` read on the site fields with colours `ι × κ`). -/
theorem norm_apply_le_of_forall_cell_bondOn_of_weight {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ] (Z → E))
    (posZ : Z → ι → ZMod n) {p : ℕ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hT : ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) → ∀ z,
        ‖T f z‖ ≤ B * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω (posZ z)) c)) * M)
    {t δ' : ℝ} (ht : 0 ≤ t) (hδ' : 0 < δ') (htδ : t + δ' ≤ δ) (w : (ι → ZMod n) → ℝ)
    (hw : ∀ x y, w x ≤ layerDist 𝕋 (L : ℝ) k Ω x y + w y)
    (m : ℕ) (hq : ((m + p : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ' / 2 / 2 * (ϱ - 1))
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      F * Real.exp (-(t * w x)) * (layerScale L k Ω x ^ (m + p))⁻¹) (z : Z) :
    ‖T f z‖ ≤ B * (Real.exp (δ * Fintype.card ι) * Real.exp (2 * t * Fintype.card ι) *
        (L : ℝ) ^ (m + p) *
        (Real.exp (δ' / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ' / 2)) *
        Fintype.card ι) * F * Real.exp (-(t * w (posZ z))) *
          (layerScale L k Ω (posZ z) ^ m)⁻¹ := by
  have hL0 : 0 < L := hgeom.one_le
  set R : ((ι → ZMod n) × (ι × κ) → ℂ) →ₗ[ℂ] (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :=
    LinearMap.funLeft ℂ ℂ fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      (i.1.1.1, (i.1.1.2, i.1.2)) with hR
  have hT' : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (h : (ι → ZMod n) × (ι × κ) → ℂ) (m₀ : ℝ),
      (∀ y, h y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField h y‖ ≤ m₀) → ∀ z,
        ‖(T ∘ₗ R) h z‖ ≤ B * Real.exp (δ * Fintype.card ι) * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * m₀ := by
    intro c hc h m₀ hh hm z
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm 0)
    have h1 := hT c hc (R h) (fun i hi ↦ hh _ hi) m₀
      (fun q ↦ (norm_euclideanField_bond_le h q.1 q.2).trans (hm q.1)) z
    have hρ := infLayerDist_cellSites_le_layerDist_layerCorner_add hgeom hc (posZ z)
    have he : Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω (posZ z)) c)) ≤
        Real.exp (δ * Fintype.card ι) * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) (posZ z))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hℓ : 0 ≤ layerScale L k Ω (posZ z) ^ p := (pow_pos (layerScale_pos hL0 _) p).le
    calc ‖(T ∘ₗ R) h z‖ = ‖T (R h) z‖ := rfl
      _ ≤ B * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω (posZ z)) c)) * m₀ := h1
      _ ≤ B * layerScale L k Ω (posZ z) ^ p * (Real.exp (δ * Fintype.card ι) *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z)))) * m₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hB hℓ)) hm0
      _ = _ := by ring
  set g : (ι → ZMod n) × (ι × κ) → ℂ :=
    fun q ↦ f ⟨((q.1, q.2.1), q.2.2), Or.inl (mem_univ _)⟩ with hgdef
  have hRg : R g = f := funext fun _ ↦ rfl
  have hg : ∀ y, layerScale L k Ω y ^ (m + p) * ‖euclideanField g y‖ ≤
      Fintype.card ι * F * Real.exp (-(t * w y)) := by
    intro y
    have hℓ := pow_pos (layerScale_pos (k := k) (Ω := Ω) hL0 y) (m + p)
    have h := norm_euclideanField_site_le (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) y
      (mul_nonneg (mul_nonneg hF (Real.exp_pos _).le) (inv_nonneg.2 hℓ.le)) (hf y)
    calc layerScale L k Ω y ^ (m + p) * ‖euclideanField g y‖
        ≤ layerScale L k Ω y ^ (m + p) *
            (Fintype.card ι * (F * Real.exp (-(t * w y)) * (layerScale L k Ω y ^ (m + p))⁻¹)) :=
          mul_le_mul_of_nonneg_left h hℓ.le
      _ = Fintype.card ι * F * Real.exp (-(t * w y)) := by field_simp
  have key := norm_apply_le_of_forall_cell_of_weight hgeom hsep hϱ1 (T ∘ₗ R) posZ
    (mul_nonneg hB (Real.exp_pos _).le) hT' ht hδ' htδ w hw m hq hsum g hg z
  rw [LinearMap.comp_apply, hRg] at key
  have hℓm := pow_pos (layerScale_pos (k := k) (Ω := Ω) hL0 (posZ z)) m
  rw [le_mul_inv_iff₀ hℓm]
  calc ‖T f z‖ * layerScale L k Ω (posZ z) ^ m = layerScale L k Ω (posZ z) ^ m * ‖T f z‖ :=
        mul_comm _ _
    _ ≤ _ := key
    _ = _ := by ring

/-- **Local bounds on cells give the global bounds at real powers of the scale and an exponential
weight, for `1`-forms** (T. Bałaban, CMP 99 (1985), 389, (3.42) ⇒ (3.47), p. 398, through Lemma 2.1
of CMP 96 (1984) as the weight `logScaleWeight`): under the cell-source bound of
`norm_apply_le_of_forall_cell_bondOn` at the rate `δ`, for real `γ` with `|p + γ| ≤ c₀`, a weight
`w₀` that is one-sided `1`-Lipschitz in the layer distance, `r₀ ≥ 0`,
`c₀ log L / (ϱ - 1) + r₀ ≤ δ / 2` and the counting conditions at `δ / 2`,
`‖f(x, ν)‖ ≤ F ℓ(x)^γ e^{-r₀ w₀(x)}` gives `‖(T f)(z)‖ ≤ B W L^{2 c₀} F ℓ(z)^{p + γ} e^{-r₀ w₀(z)}`,
`W = e^{2 δ d} L^p e^{δ d / 4} S(d, L, δ / 4) d`. -/
theorem norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω) (hL : 2 ≤ L)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ] (Z → E))
    (posZ : Z → ι → ZMod n) {p : ℕ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hT : ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) → ∀ z,
        ‖T f z‖ ≤ B * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω (posZ z)) c)) * M)
    {γ c₀ r₀ : ℝ} (hc₀ : 0 < c₀) (hγ : |(p : ℝ) + γ| ≤ c₀) (hr₀ : 0 ≤ r₀)
    (w₀ : (ι → ZMod n) → ℝ) (hw₀ : ∀ x y, w₀ x ≤ layerDist 𝕋 (L : ℝ) k Ω x y + w₀ y)
    (hθ : c₀ * (Real.log L / (ϱ - 1)) + r₀ ≤ δ / 2)
    (hq : ((0 + p : ℕ) : ℝ) * Real.log L ≤ δ / 2 / 2 * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 / 2 * (ϱ - 1))
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      F * layerScale L k Ω x ^ γ * Real.exp (-(r₀ * w₀ x))) (z : Z) :
    ‖T f z‖ ≤ B * (Real.exp (δ * Fintype.card ι) * Real.exp (δ * Fintype.card ι) *
        (L : ℝ) ^ (0 + p) *
        (Real.exp (δ / 2 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2 / 2)) *
        Fintype.card ι) * Real.exp (2 * (c₀ * Real.log L)) * F *
          layerScale L k Ω (posZ z) ^ ((p : ℝ) + γ) * Real.exp (-(r₀ * w₀ (posZ z))) := by
  have hL0 : 0 < L := hgeom.one_le
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast hL)
  have hθ0 : 0 < Real.log L / (ϱ - 1) := div_pos hlogL (by linarith)
  have hcθ : 0 < c₀ * (Real.log L / (ϱ - 1)) := mul_pos hc₀ hθ0
  have ht0 : 0 < (c₀ * (Real.log L / (ϱ - 1)) + r₀) := by linarith
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (ι → ZMod n) → ℝ,
      ψ = logScaleWeight L k Ω (Real.log L / (ϱ - 1)) := ⟨_, rfl⟩
  have hψlip : ∀ x y, |ψ x - ψ y| ≤ Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y := by
    intro x y
    rw [hψ]
    exact abs_logScaleWeight_sub_le hθ0.le x y
  have hψle : ∀ x, ψ x ≤ Real.log (layerScale L k Ω x) := by
    intro x
    rw [hψ]
    exact logScaleWeight_le _ x
  have hψge : ∀ x, Real.log (layerScale L k Ω x) ≤ Real.log L + ψ x := by
    intro x
    have h := (inv_layerScale_le_exp_neg_logScaleWeight_and hgeom hϱ1 hsep x).2
    rw [← hψ] at h
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
    have h2 := Real.log_le_log (Real.exp_pos _) h
    rw [Real.log_exp, Real.log_mul (Nat.cast_pos.2 hL0).ne' (inv_pos.2 hℓ).ne',
      Real.log_inv] at h2
    linarith
  obtain ⟨w, hwd⟩ : ∃ w : (ι → ZMod n) → ℝ,
      w = fun y ↦ (-(((p : ℝ) + γ) * ψ y) + r₀ * w₀ y) /
        (c₀ * (Real.log L / (ϱ - 1)) + r₀) := ⟨_, rfl⟩
  have htw : ∀ y, (c₀ * (Real.log L / (ϱ - 1)) + r₀) * w y =
      -(((p : ℝ) + γ) * ψ y) + r₀ * w₀ y := by
    intro y
    have hne : (c₀ * (Real.log L / (ϱ - 1)) + r₀) ≠ 0 := ht0.ne'
    rw [hwd]
    exact mul_div_cancel₀ _ hne
  have hw : ∀ x y, w x ≤ layerDist 𝕋 (L : ℝ) k Ω x y + w y := by
    intro x y
    have hD : 0 ≤ layerDist 𝕋 (L : ℝ) k Ω x y := layerDist_nonneg (Nat.cast_nonneg L) x y
    have h1 : -(((p : ℝ) + γ) * (ψ x - ψ y)) ≤
        c₀ * (Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      calc |((p : ℝ) + γ)| * |ψ x - ψ y|
          ≤ c₀ * (Real.log L / (ϱ - 1) * layerDist 𝕋 (L : ℝ) k Ω x y) :=
            mul_le_mul hγ (hψlip x y) (abs_nonneg _) hc₀.le
        _ = c₀ * (Real.log L / (ϱ - 1)) * layerDist 𝕋 (L : ℝ) k Ω x y := by ring
    have h2 : r₀ * (w₀ x - w₀ y) ≤ r₀ * layerDist 𝕋 (L : ℝ) k Ω x y :=
      mul_le_mul_of_nonneg_left (by linarith [hw₀ x y]) hr₀
    have h3 : (c₀ * (Real.log L / (ϱ - 1)) + r₀) * (w x - w y) ≤
        (c₀ * (Real.log L / (ϱ - 1)) + r₀) * layerDist 𝕋 (L : ℝ) k Ω x y := by
      have e : (c₀ * (Real.log L / (ϱ - 1)) + r₀) * (w x - w y) =
          -(((p : ℝ) + γ) * (ψ x - ψ y)) + r₀ * (w₀ x - w₀ y) := by
        rw [mul_sub, htw, htw]
        ring
      rw [e]
      linarith
    have h4 := le_of_mul_le_mul_left h3 ht0
    linarith
  -- the scale against the weight, both ways
  have hin : ∀ x, ((p : ℝ) + γ) * Real.log (layerScale L k Ω x) ≤
      ((p : ℝ) + γ) * ψ x + c₀ * Real.log L := by
    intro x
    rcases le_total 0 ((p : ℝ) + γ) with hs | hs
    · have h1 := mul_le_mul_of_nonneg_left (hψge x) hs
      have h2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hγ) hlogL.le
      linarith
    · have h1 := mul_le_mul_of_nonpos_left (hψle x) hs
      have h2 := mul_nonneg hc₀.le hlogL.le
      linarith
  have hout : ∀ x, ((p : ℝ) + γ) * ψ x ≤
      ((p : ℝ) + γ) * Real.log (layerScale L k Ω x) + c₀ * Real.log L := by
    intro x
    rcases le_total 0 ((p : ℝ) + γ) with hs | hs
    · have h1 := mul_le_mul_of_nonneg_left (hψle x) hs
      have h2 := mul_nonneg hc₀.le hlogL.le
      linarith
    · have h1 := mul_le_mul_of_nonpos_left (hψge x) hs
      have h2 := mul_le_mul_of_nonneg_right ((neg_le_abs _).trans hγ) hlogL.le
      linarith
  have hf' : ∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      Real.exp (c₀ * Real.log L) * F * Real.exp (-((c₀ * (Real.log L / (ϱ - 1)) + r₀) * w x)) *
        (layerScale L k Ω x ^ (0 + p))⁻¹ := by
    intro x ν
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
    have hℓp := pow_pos hℓ (0 + p)
    have hL1 : layerScale L k Ω x ^ γ * layerScale L k Ω x ^ (0 + p) =
        Real.exp (((p : ℝ) + γ) * Real.log (layerScale L k Ω x)) := by
      rw [zero_add, ← Real.rpow_natCast, ← Real.rpow_add hℓ, Real.rpow_def_of_pos hℓ]
      congr 1
      ring
    refine (hf x ν).trans ?_
    rw [le_mul_inv_iff₀ hℓp, htw]
    calc F * layerScale L k Ω x ^ γ * Real.exp (-(r₀ * w₀ x)) * layerScale L k Ω x ^ (0 + p)
        = F * Real.exp (((p : ℝ) + γ) * Real.log (layerScale L k Ω x) + -(r₀ * w₀ x)) := by
          rw [Real.exp_add, ← hL1]
          ring
      _ ≤ F * Real.exp (c₀ * Real.log L + (((p : ℝ) + γ) * ψ x + -(r₀ * w₀ x))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [hin x])) hF
      _ = Real.exp (c₀ * Real.log L) * F * Real.exp (-(-(((p : ℝ) + γ) * ψ x) + r₀ * w₀ x)) := by
          rw [Real.exp_add, show -(-(((p : ℝ) + γ) * ψ x) + r₀ * w₀ x) =
            ((p : ℝ) + γ) * ψ x + -(r₀ * w₀ x) by ring]
          ring
  have key := norm_apply_le_of_forall_cell_bondOn_of_weight hgeom hsep hϱ1 T posZ hB hδ hT
    ht0.le (half_pos hδ) (by linarith) w hw 0 hq hsum f
    (mul_nonneg (Real.exp_pos _).le hF) hf' z
  rw [pow_zero, inv_one, mul_one, htw] at key
  have hE : Real.exp (2 * (c₀ * (Real.log L / (ϱ - 1)) + r₀) * Fintype.card ι) ≤
      Real.exp (δ * Fintype.card ι) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have hA4 : 0 ≤ Real.exp (δ / 2 / 2 * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ / 2 / 2) :=
    mul_nonneg (Real.exp_pos _).le (layerSumConst_nonneg _ _ _)
  have hW : Real.exp (δ * Fintype.card ι) *
        Real.exp (2 * (c₀ * (Real.log L / (ϱ - 1)) + r₀) * Fintype.card ι) *
        (L : ℝ) ^ (0 + p) *
        (Real.exp (δ / 2 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2 / 2)) *
        Fintype.card ι ≤
      Real.exp (δ * Fintype.card ι) * Real.exp (δ * Fintype.card ι) * (L : ℝ) ^ (0 + p) *
        (Real.exp (δ / 2 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2 / 2)) *
        Fintype.card ι :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le) (by positivity)) hA4)
      (Nat.cast_nonneg _)
  have hW0 : 0 ≤ Real.exp (δ * Fintype.card ι) * Real.exp (δ * Fintype.card ι) *
      (L : ℝ) ^ (0 + p) *
      (Real.exp (δ / 2 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2 / 2)) *
      Fintype.card ι :=
    mul_nonneg (mul_nonneg (by positivity) hA4) (Nat.cast_nonneg _)
  have hℓz := layerScale_pos (k := k) (Ω := Ω) hL0 (posZ z)
  have hO : Real.exp (-(-(((p : ℝ) + γ) * ψ (posZ z)) + r₀ * w₀ (posZ z))) ≤
      Real.exp (c₀ * Real.log L) * layerScale L k Ω (posZ z) ^ ((p : ℝ) + γ) *
        Real.exp (-(r₀ * w₀ (posZ z))) := by
    rw [Real.rpow_def_of_pos hℓz, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h := hout (posZ z)
    have e : Real.log (layerScale L k Ω (posZ z)) * ((p : ℝ) + γ) =
        ((p : ℝ) + γ) * Real.log (layerScale L k Ω (posZ z)) := by ring
    linarith
  refine key.trans ?_
  calc B * (Real.exp (δ * Fintype.card ι) *
        Real.exp (2 * (c₀ * (Real.log L / (ϱ - 1)) + r₀) * Fintype.card ι) *
        (L : ℝ) ^ (0 + p) *
        (Real.exp (δ / 2 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2 / 2)) *
        Fintype.card ι) * (Real.exp (c₀ * Real.log L) * F) *
          Real.exp (-(-(((p : ℝ) + γ) * ψ (posZ z)) + r₀ * w₀ (posZ z)))
      ≤ B * (Real.exp (δ * Fintype.card ι) * Real.exp (δ * Fintype.card ι) * (L : ℝ) ^ (0 + p) *
        (Real.exp (δ / 2 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2 / 2)) *
        Fintype.card ι) * (Real.exp (c₀ * Real.log L) * F) *
          (Real.exp (c₀ * Real.log L) * layerScale L k Ω (posZ z) ^ ((p : ℝ) + γ) *
            Real.exp (-(r₀ * w₀ (posZ z)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hB)
          (mul_nonneg (Real.exp_pos _).le hF)) hO (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg hB hW0) (mul_nonneg (Real.exp_pos _).le hF))
    _ = _ := by
        rw [show 2 * (c₀ * Real.log L) = c₀ * Real.log L + c₀ * Real.log L by ring, Real.exp_add]
        ring


end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_bondOn_of_weight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_bondOn_of_weight

/-- info:
'LatticeGauge.Multiscale.norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_le_mul_rpow_mul_exp_of_forall_cell_bondOn
