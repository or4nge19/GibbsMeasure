/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCurlUnbounded

/-!
# The `(-3)` bound of `𝒬ᴴ Hᴴ` and the curl entry of CMP 102b (165) at `U = 1`

T. Bałaban, CMP 102 (1985) 277 (CMP 102b), (165) (F.md:145–149, local `reference_docs/
balaban1985-3`) bounds `|∂^{η*}∂^η A₁|_(-3)` for `A₁ = -G̃ V′(A₁ + HB)` ((158)) through an
operator bound of `∂*∂ G̃` that is false (`not_exists_forall_norm_half_curl_constrainedGreen_
mulVec_le`). The equation gives `∂*∂ A₁ = -(1 - 𝒬ᴴ Hᴴ) f` instead ((165a),
`half_curl_mulVec_eq_neg_of_eq_neg_constrainedGreen`), and this file proves the estimate that
turns it into the printed entry (GAP-165 (N1), R3; lgt `.axiomatic/work/lanes/gap165/note.md`).

Norms: `|f|_(-3) = sup ℓ(x)^3 |f(x, ν)|` in lattice units, `ℓ(x) = L^{j(x)}` (`layerScale`);
`m_c = L^{j(c)}` for a bond `c` of the levels; the line sums `𝒬` are sums (Bałaban's `Q_j` times
`m_c^{d+1}`), so `H = G 𝒬ᴴ (𝒬 G 𝒬ᴴ)⁻¹` carries the factor `m_c^{-d-1}` (`flatVariationalH`).

## Main statements

* `norm_conjTranspose_mulVec_le`, `norm_conjTranspose_mul_conjTranspose_mulVec_le`: a weighted
  Schur bound for `Qᴴ Hᴴ` from the weighted column sums of `H` and of `Q`.
* `sum_inv_layerScale_pow_three_mul_exp_le`: the fine-site count at weight `ℓ⁻³`
  (the site twin of `sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale`).
* `sum_norm_mul_inv_layerScale_pow_three_le_of_kernel`: the `ℓ⁻³`-weighted column sums of a
  kernel with the decay of `H` are `O(m_c^{-4})` — CMP 99b (balaban1985-2, D.md:219: "from the
  regularity condition (3.36) and the inequality (3.133) we have `|(H* J)(b)| ≤ O(1) M α₀
  (L^j η)^{-3}`"), in the sum normalisation.
* `norm_levelLineSumMatrix_apply_le`, `sum_norm_levelLineSumMatrix_apply_mul_inv_pow_le`: an entry
  of the line sums is at most `m_c`, and a link is read by at most `4 d` bonds of the levels per
  colour, all of level at least its own.
* `exists_norm_conjTranspose_mul_conjTranspose_flatVariationalH_mulVec_le` ((N1)):
  `|𝒬ᴴ Hᴴ f|_(-3) ≤ B♯ |f|_(-3)`, uniformly in the volume, the depth and the domains.
* `exists_norm_half_curl_mulVec_le_of_eq_neg_constrainedGreen` (R3, the `∂*∂` entry of (165)
  from the equation): `A₁ = -G̃ f` with the Landau rows has `𝒬 A₁ = 0` and
  `|∂*∂ A₁|_(-3) ≤ (1 + B♯) |f|_(-3)`; `zero_eq_neg_mulVec_zero_and_mulVec_zero` witnesses its
  hypotheses on the fixed point (`f = A₁ = 0`).

Not here: CMP 99b (3.49), fourth entry, `|𝒟 (1 - ℛ) 𝒟ᴴ A|_(-3) ≤ B_P |A|_(-1)` ((N2)), which
gives the `Δ` entry of (165) through `Δ A₁ = ∂*∂ A₁ + 𝒟 (1 - ℛ) 𝒟ᴴ A₁`; the first-order entries
of `G̃` (`|G̃ f|_(-1)`, `|∇ G̃ f|_(-2)`, Divergences E2-ROUTE); the Landau rows of the fixed point
(CMP 102b (123)–(127)).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

/-! ### A weighted Schur bound -/

section Schur

variable {m p : Type*} [Fintype m] [Fintype p]

omit [Fintype m] in
/-- An entry of `Mᴴ v` is at most the `‖M‖`-weighted sum of `‖v‖` over its column of `M`. -/
theorem norm_conjTranspose_mulVec_le (M : Matrix p m ℂ) (v : p → ℂ) (b : m) :
    ‖(Mᴴ *ᵥ v) b‖ ≤ ∑ c, ‖M c b‖ * ‖v c‖ := by
  simp only [mulVec, dotProduct, conjTranspose_apply]
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun c _ ↦ by rw [norm_mul, norm_star])

/-- **A weighted Schur bound for `Qᴴ Hᴴ`**: if the `w`-weighted column sums of `H` are at most
`A u` and the `u`-weighted column sums of `Q` at most `B w` (`w > 0`), then `|f| ≤ F w` gives
`|Qᴴ Hᴴ f| ≤ A B F w`. -/
theorem norm_conjTranspose_mul_conjTranspose_mulVec_le (Q : Matrix p m ℂ) (H : Matrix m p ℂ)
    {w : m → ℝ} {u : p → ℝ} {A B F : ℝ} (hA : 0 ≤ A) (hH : ∀ c, ∑ b, ‖H b c‖ * w b ≤ A * u c)
    (hQ : ∀ b, ∑ c, ‖Q c b‖ * u c ≤ B * w b) (hw : ∀ b, 0 < w b) {f : m → ℂ}
    (hf : ∀ b, ‖f b‖ ≤ F * w b) (b : m) :
    ‖((Qᴴ * Hᴴ) *ᵥ f) b‖ ≤ A * B * F * w b := by
  have hF : 0 ≤ F :=
    le_of_mul_le_mul_right (by rw [zero_mul]; exact (norm_nonneg _).trans (hf b)) (hw b)
  have hg : ∀ c, ‖(Hᴴ *ᵥ f) c‖ ≤ F * A * u c := fun c ↦
    calc ‖(Hᴴ *ᵥ f) c‖ ≤ ∑ b', ‖H b' c‖ * ‖f b'‖ := norm_conjTranspose_mulVec_le H f c
      _ ≤ ∑ b', ‖H b' c‖ * (F * w b') :=
          sum_le_sum fun b' _ ↦ mul_le_mul_of_nonneg_left (hf b') (norm_nonneg _)
      _ = F * ∑ b', ‖H b' c‖ * w b' := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ F * (A * u c) := mul_le_mul_of_nonneg_left (hH c) hF
      _ = F * A * u c := by ring
  rw [← mulVec_mulVec]
  calc ‖(Qᴴ *ᵥ (Hᴴ *ᵥ f)) b‖ ≤ ∑ c, ‖Q c b‖ * ‖(Hᴴ *ᵥ f) c‖ :=
        norm_conjTranspose_mulVec_le Q _ b
    _ ≤ ∑ c, ‖Q c b‖ * (F * A * u c) :=
        sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hg c) (norm_nonneg _)
    _ = F * A * ∑ c, ‖Q c b‖ * u c := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ ↦ by ring
    _ ≤ F * A * (B * w b) := mul_le_mul_of_nonneg_left (hQ b) (mul_nonneg hF hA)
    _ = A * B * F * w b := by ring

end Schur

/-! ### The column sums of `H` and of the line sums -/

section Columns

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The fine-site count at weight `ℓ⁻³`** (the site twin of
`sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale`): for a cell corner `a`, over all sites,
`∑_x ℓ(x)^{-3} e^{-δ D(y_x, a)} ≤ ℓ(a)^d ℓ(a)^{-3} L^{d+3} C(d, L, δ / 2)`, `y_x` the corner of
`x`, for `(2 d + 3) log L ≤ (δ / 4) (ϱ - 1)`: the cell of `y` has `ℓ(y)^d` sites, and
`ℓ(y)^d ≤ ℓ(a)^d L^d e^{(δ/4) D}`, `ℓ(a)^3 ≤ ℓ(y)^3 L^3 e^{(δ/4) D}` across layers
(`layerScale_pow_le_mul_exp`). -/
theorem sum_inv_layerScale_pow_three_mul_exp_le [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hcond : (2 * Fintype.card ι + 3) * Real.log L ≤ δ / 4 * (ϱ - 1))
    {a : ι → ZMod n} (ha : layerCorner L k Ω a = a) :
    ∑ x, (layerScale L k Ω x ^ 3)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a)) ≤
      layerScale L k Ω a ^ Fintype.card ι * (layerScale L k Ω a ^ 3)⁻¹ *
        ((L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L (δ / 2)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg _) hlog
  have hb : (0 : ℝ) ≤ δ / 4 := by positivity
  have hq₁ : ((Fintype.card ι : ℕ) : ℝ) * Real.log L ≤ δ / 4 * (ϱ - 1) := by nlinarith
  have hq₃ : ((3 : ℕ) : ℝ) * Real.log L ≤ δ / 4 * (ϱ - 1) := by push_cast; nlinarith
  have hq₂ : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 * (ϱ - 1) := by
    rw [show δ / 2 / 2 = δ / 4 by ring]
    nlinarith
  have hℓa := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le a
  set G : (ι → ZMod n) → ℝ := fun z ↦ (layerScale L k Ω z ^ 3)⁻¹ *
    Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω z a)) with hG
  have hmaps : ∀ x ∈ (univ : Finset (ι → ZMod n)),
      layerCorner L k Ω x ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z) := fun x _ ↦
    mem_filter.2 ⟨mem_univ _, layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block x⟩
  have hterm : ∀ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
      layerScale L k Ω z ^ Fintype.card ι * G z ≤
        layerScale L k Ω a ^ Fintype.card ι * (layerScale L k Ω a ^ 3)⁻¹ *
          ((L : ℝ) ^ (Fintype.card ι + 3) *
            Real.exp (-(δ / 2 * layerDist 𝕋 (L : ℝ) k Ω a z))) := by
    intro z hz
    have hz' : layerCorner L k Ω z = z := (mem_filter.1 hz).2
    have hℓz := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le z
    set t := layerDist 𝕋 (L : ℝ) k Ω z a with ht
    have hta : layerDist 𝕋 (L : ℝ) k Ω a z = t := layerDist_comm (Nat.cast_nonneg L) a z
    have r1 := infLayerDist_cellSites_le ha z
    have r2 := (infLayerDist_cellSites_le hz' a).trans_eq hta
    have E1 : layerScale L k Ω z ^ Fintype.card ι ≤ layerScale L k Ω a ^ Fintype.card ι *
        ((L : ℝ) ^ Fintype.card ι * Real.exp (δ / 4 * t)) := by
      refine (layerScale_pow_le_mul_exp hgeom hsep hϱ hb _ hq₁ ha z).trans ?_
      gcongr
    have E2' : layerScale L k Ω a ^ 3 ≤ layerScale L k Ω z ^ 3 *
        ((L : ℝ) ^ 3 * Real.exp (δ / 4 * t)) := by
      refine (layerScale_pow_le_mul_exp hgeom hsep hϱ hb 3 hq₃ hz' a).trans ?_
      gcongr
    have E2 : (layerScale L k Ω z ^ 3)⁻¹ ≤
        (layerScale L k Ω a ^ 3)⁻¹ * ((L : ℝ) ^ 3 * Real.exp (δ / 4 * t)) := by
      rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hℓa 3)]
      calc (layerScale L k Ω z ^ 3)⁻¹ * layerScale L k Ω a ^ 3
          ≤ (layerScale L k Ω z ^ 3)⁻¹ * (layerScale L k Ω z ^ 3 *
            ((L : ℝ) ^ 3 * Real.exp (δ / 4 * t))) :=
            mul_le_mul_of_nonneg_left E2' (inv_nonneg.2 (pow_pos hℓz 3).le)
        _ = (L : ℝ) ^ 3 * Real.exp (δ / 4 * t) := by
            field_simp
    have hexp : Real.exp (δ / 4 * t) * Real.exp (δ / 4 * t) * Real.exp (-(δ * t)) =
        Real.exp (-(δ / 2 * t)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc layerScale L k Ω z ^ Fintype.card ι * G z
        ≤ (layerScale L k Ω a ^ Fintype.card ι *
            ((L : ℝ) ^ Fintype.card ι * Real.exp (δ / 4 * t))) *
          (((layerScale L k Ω a ^ 3)⁻¹ * ((L : ℝ) ^ 3 * Real.exp (δ / 4 * t))) *
            Real.exp (-(δ * t))) :=
          mul_le_mul E1 (mul_le_mul_of_nonneg_right E2 (Real.exp_pos _).le)
            (mul_nonneg (inv_nonneg.2 (pow_pos hℓz 3).le) (Real.exp_pos _).le)
            (mul_nonneg (pow_pos hℓa _).le (by positivity))
      _ = layerScale L k Ω a ^ Fintype.card ι * (layerScale L k Ω a ^ 3)⁻¹ *
            ((L : ℝ) ^ (Fintype.card ι + 3) * (Real.exp (δ / 4 * t) *
              Real.exp (δ / 4 * t) * Real.exp (-(δ * t)))) := by
          rw [pow_add]
          ring
      _ = _ := by rw [hexp, hta]
  calc ∑ x, (layerScale L k Ω x ^ 3)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) a))
      = ∑ x, G (layerCorner L k Ω x) :=
        sum_congr rfl fun x _ ↦ by simp only [hG, layerScale_layerCorner hgeom x]
    _ = ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = z), G z :=
        (sum_fiberwise_of_maps_to' hmaps G).symm
    _ = ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
          layerScale L k Ω z ^ Fintype.card ι * G z := by
        refine sum_congr rfl fun z hz ↦ ?_
        rw [sum_const, nsmul_eq_mul, card_filter_layerCorner_eq hgeom.one_le hgeom.pow_dvd
          hgeom.nested hgeom.block (mem_filter.1 hz).2]
    _ ≤ ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
          layerScale L k Ω a ^ Fintype.card ι * (layerScale L k Ω a ^ 3)⁻¹ *
            ((L : ℝ) ^ (Fintype.card ι + 3) *
              Real.exp (-(δ / 2 * layerDist 𝕋 (L : ℝ) k Ω a z))) := sum_le_sum hterm
    _ = layerScale L k Ω a ^ Fintype.card ι * (layerScale L k Ω a ^ 3)⁻¹ *
          ((L : ℝ) ^ (Fintype.card ι + 3) * ∑ z ∈ univ.filter (fun z ↦ layerCorner L k Ω z = z),
            Real.exp (-(δ / 2 * layerDist 𝕋 (L : ℝ) k Ω a z))) := by
        rw [mul_sum, mul_sum]
    _ ≤ _ := by
        gcongr
        exact sum_exp_neg_layerDist_layerCorner_le hgeom.one_le hgeom.pow_dvd hϱ hgeom.nested
          hgeom.block hsep (by positivity) hq₂ a

/-- **The `ℓ⁻³`-weighted column sums of a kernel with the decay of `H`** (CMP 99b, balaban1985-2
D.md:219: from the regularity condition (3.36) and (3.133), `|(H* J)(b)| ≤ O(1) M α₀ (L^j η)^{-3}`
for `b ∈ Λ_j`; here at one colour and in the sum normalisation of the line sums): if a `1`-form
`g` has `|g(x, ν)| ≤ B₀ m_c^{-d} e^{-δ D(y_x, c₋)} m_c^{-1}` (the kernel bound of a column of
`H`, `exists_norm_flatVariationalH_le`), `y_x` the corner of `x` and `c₋` the anchor of the bond
`c` of the levels, then `∑_b |g(b)| ℓ(b)^{-3} ≤ d B₀ L^{d+3} C(d, L, δ / 2) m_c^{-4}`. -/
theorem sum_norm_mul_inv_layerScale_pow_three_le_of_kernel [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (hcond : (2 * Fintype.card ι + 3) * Real.log L ≤ δ / 4 * (ϱ - 1))
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (g : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ)
    (hg : ∀ x ν, ‖g ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
      B₀ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) :
    ∑ b, ‖g b‖ * (layerScale L k Ω b.1.1.1 ^ 3)⁻¹ ≤
      Fintype.card ι * (B₀ * ((L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (δ / 2))) * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ := by
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  have ha := layerCorner_anchor_of_isLevelBond hgeom hjk c.2
  have hma : layerScale L k Ω (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) =
      (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom hjk c.2).1]
  have hcount := sum_inv_layerScale_pow_three_mul_exp_le hgeom hϱ hsep hδ hcond ha
  rw [hma] at hcount
  set m := (L : ℝ) ^ (c.1.1.1 : ℕ) with hm
  have hm0 : 0 < m := pow_pos (by exact_mod_cast hgeom.one_le) _
  set S := (L : ℝ) ^ (Fintype.card ι + 3) * layerSumConst (Fintype.card ι) L (δ / 2)
  have hre : ∑ b : BondOn (univ : Finset (ι → ZMod n)) Unit,
      ‖g b‖ * (layerScale L k Ω b.1.1.1 ^ 3)⁻¹ =
      ∑ x, ∑ ν : ι, ‖g ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ * (layerScale L k Ω x ^ 3)⁻¹ := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ((Equiv.subtypeUnivEquiv fun _ ↦ Or.inl (mem_univ _)).trans
      (Equiv.prodPUnit _)) _ _ fun _ ↦ rfl
  have hK : 0 ≤ Fintype.card ι * (B₀ * (m ^ Fintype.card ι)⁻¹ * m⁻¹) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hB₀ (inv_nonneg.2 (pow_pos hm0 _).le))
      (inv_nonneg.2 hm0.le))
  rw [hre]
  calc ∑ x, ∑ ν : ι, ‖g ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ * (layerScale L k Ω x ^ 3)⁻¹
      ≤ ∑ x, ∑ _ν : ι, B₀ * (m ^ Fintype.card ι)⁻¹ * m⁻¹ * ((layerScale L k Ω x ^ 3)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))))) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun ν _ ↦ by
          refine (mul_le_mul_of_nonneg_right (hg x ν) (inv_nonneg.2 (pow_nonneg
            (layerScale_pos hgeom.one_le x).le 3))).trans_eq ?_
          ring
    _ = Fintype.card ι * (B₀ * (m ^ Fintype.card ι)⁻¹ * m⁻¹) *
          ∑ x, (layerScale L k Ω x ^ 3)⁻¹ *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
              (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
                else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [sum_const, card_univ, nsmul_eq_mul]
        ring
    _ ≤ Fintype.card ι * (B₀ * (m ^ Fintype.card ι)⁻¹ * m⁻¹) *
          (m ^ Fintype.card ι * (m ^ 3)⁻¹ * S) := mul_le_mul_of_nonneg_left hcount hK
    _ = Fintype.card ι * (B₀ * S) * (m ^ 4)⁻¹ := by
        field_simp

omit [LinearOrder ι] in
/-- **An entry of the line sums is at most the side of the blocks of its bond**: for every unitary
field and colours, `‖𝒬((j, y, μ), i; (w, ν), i′)‖ ≤ L^j` (each of the `L^j` steps of a line meets
the link at most once, `norm_levelLineSum_le_of_bond`). -/
theorem norm_levelLineSumMatrix_apply_le [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (o : List ι) {S : Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (r : LevelBond S L k Ω × κ) (b : ((ι → ZMod n) × ι) × κ) :
    ‖levelLineSumMatrix S o L k Ω U r b‖ ≤ (L : ℝ) ^ (r.1.1.1.1 : ℕ) := by
  have he : levelLineSumMatrix S o L k Ω U r b =
      (levelLineSumMatrix S o L k Ω U *ᵥ Pi.single b 1) r := by
    rw [mulVec_single_one, col_apply]
  have h1 : ‖euclideanField (Pi.single b (1 : ℂ)) (b.1.1, b.1.2)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_eq_single b.2 fun i hi ↦ ?_]
    · simp [euclideanField]
    · simp [euclideanField, Pi.single_apply, Prod.ext_iff, hi]
  rw [he, levelLineSumMatrix_mulVec]
  refine (PiLp.norm_apply_le _ _).trans ((norm_levelLineSum_le_of_bond o L _ U
    (v := Pi.single b 1) (x := b.1.1) (ν := b.1.2) (fun b' hb' ↦ ?_) _ _).trans ?_)
  · by_contra h
    exact hb' (Pi.single_eq_of_ne (fun e ↦ h (by rw [e])) _)
  · rw [h1, mul_one]

/-- **The `m_c^{-4}`-weighted column sums of the line sums** (the column count of `𝒬ᴴ`; YM3
eq:reduced-corner-adjoint): under the separation `4 d L ≤ ϱ`, for every unitary field,
`∑_c ‖𝒬(c, (w, ν), i′)‖ m_c^{-4} ≤ 4 d #κ ℓ(w)^{-3}`: an entry is at most `m_c`
(`norm_levelLineSumMatrix_apply_le`), vanishes unless `w` lies in the two blocks of `c`
(`levelLineSumMatrix_apply_eq_zero`), where `ℓ(w) ≤ m_c` (`IsLevelBond`), and the cell of `w` is
read by at most `4 d` bonds of the levels (`card_filter_levelBond_reads_le`). -/
theorem sum_norm_levelLineSumMatrix_apply_mul_inv_pow_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (o : List ι) {S : Finset (ι → ZMod n)}
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (b : ((ι → ZMod n) × ι) × κ) :
    ∑ r : LevelBond S L k Ω × κ,
        ‖levelLineSumMatrix S o L k Ω U r b‖ * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹ ≤
      4 * Fintype.card ι * Fintype.card κ * (layerScale L k Ω b.1.1 ^ 3)⁻¹ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1
  have hK : 0 ≤ (layerScale L k Ω b.1.1 ^ 3)⁻¹ := inv_nonneg.2 (pow_pos hℓ 3).le
  have hsum : ∀ g : LevelBond S L k Ω → ℝ,
      ∑ r : LevelBond S L k Ω × κ, g r.1 = Fintype.card κ * ∑ c, g c := fun g ↦ by
    rw [Fintype.sum_prod_type, mul_sum]
    exact sum_congr rfl fun c _ ↦ by simp only [sum_const, card_univ, nsmul_eq_mul]
  have hterm : ∀ r : LevelBond S L k Ω × κ,
      ‖levelLineSumMatrix S o L k Ω U r b‖ * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹ ≤
        if (∃ w, layerCorner L k Ω w = layerCorner L k Ω b.1.1 ∧
          (blockCorner L r.1.1.1.1 w = r.1.1.1.2 ∨ blockCorner L r.1.1.1.1 w =
            r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n)))
        then (layerScale L k Ω b.1.1 ^ 3)⁻¹ else 0 := by
    intro r
    by_cases h : b.1.2 = r.1.1.2 ∧ (blockCorner L r.1.1.1.1 b.1.1 = r.1.1.1.2 ∨
        blockCorner L r.1.1.1.1 b.1.1 =
          r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n))
    · rw [ite_eq_left ⟨b.1.1, rfl, h.2⟩]
      have hlay : layer k Ω b.1.1 ≤ r.1.1.1.1 := h.2.elim (r.1.2.2.1 _) (r.1.2.2.2.1 _)
      have hmℓ : layerScale L k Ω b.1.1 ≤ (L : ℝ) ^ (r.1.1.1.1 : ℕ) :=
        pow_le_pow_right₀ hL1 hlay
      have hm0 : (0 : ℝ) < (L : ℝ) ^ (r.1.1.1.1 : ℕ) := hℓ.trans_le hmℓ
      calc ‖levelLineSumMatrix S o L k Ω U r b‖ * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹
          ≤ (L : ℝ) ^ (r.1.1.1.1 : ℕ) * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_levelLineSumMatrix_apply_le o U r b)
              (inv_nonneg.2 (pow_pos hm0 4).le)
        _ = (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 3)⁻¹ := by
            field_simp
        _ ≤ (layerScale L k Ω b.1.1 ^ 3)⁻¹ :=
            inv_anti₀ (pow_pos hℓ 3) (pow_le_pow_left₀ hℓ.le hmℓ 3)
    · rw [levelLineSumMatrix_apply_eq_zero o hgeom U r b h, norm_zero, zero_mul]
      split_ifs
      · exact hK
      · exact le_rfl
  calc ∑ r : LevelBond S L k Ω × κ,
        ‖levelLineSumMatrix S o L k Ω U r b‖ * (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹
      ≤ ∑ r : LevelBond S L k Ω × κ,
          if (∃ w, layerCorner L k Ω w = layerCorner L k Ω b.1.1 ∧
            (blockCorner L r.1.1.1.1 w = r.1.1.1.2 ∨ blockCorner L r.1.1.1.1 w =
              r.1.1.1.2 + (L ^ (r.1.1.1.1 : ℕ)) • (Pi.single r.1.1.2 1 : ι → ZMod n)))
          then (layerScale L k Ω b.1.1 ^ 3)⁻¹ else 0 := sum_le_sum fun r _ ↦ hterm r
    _ = Fintype.card κ * ∑ c : LevelBond S L k Ω,
          if (∃ w, layerCorner L k Ω w = layerCorner L k Ω b.1.1 ∧
            (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
              c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))
          then (layerScale L k Ω b.1.1 ^ 3)⁻¹ else 0 :=
        hsum fun c ↦ if (∃ w, layerCorner L k Ω w = layerCorner L k Ω b.1.1 ∧
            (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
              c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))
          then (layerScale L k Ω b.1.1 ^ 3)⁻¹ else 0
    _ = Fintype.card κ * ((univ.filter fun c : LevelBond S L k Ω ↦ ∃ w,
          layerCorner L k Ω w = layerCorner L k Ω b.1.1 ∧
            (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
              c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))).card *
          (layerScale L k Ω b.1.1 ^ 3)⁻¹) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ Fintype.card κ * ((4 * Fintype.card ι : ℕ) * (layerScale L k Ω b.1.1 ^ 3)⁻¹) := by
        gcongr
        exact_mod_cast card_filter_levelBond_reads_le hgeom hϱ hsep (layerCorner L k Ω b.1.1)
    _ = 4 * Fintype.card ι * Fintype.card κ * (layerScale L k Ω b.1.1 ^ 3)⁻¹ := by
        push_cast
        ring

end Columns

/-! ### (N1) and the curl entry of (165) -/

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **(N1): the `(-3)` bound of `𝒬ᴴ Hᴴ`, uniformly** (GAP-165 R2; CMP 99b (3.132)–(3.133) and
D.md:219 at `U = 1`, composed with the column count of `𝒬ᴴ`): there are `B♯ ≥ 0` and `ϱ₀`,
depending on `d` and `L` only, such that for separated domains (`ϱ ≥ ϱ₀`), every axial order `o`
and every `1`-form `f` (one colour) with `|f(x, ν)| ≤ F ℓ(x)^{-3}`,
`|(𝒬ᴴ Hᴴ f)(x, ν)| ≤ B♯ F ℓ(x)^{-3}`, `H = flatVariationalH`, `𝒬` the line sums on the bonds of
the levels. This is the bound `‖Q* H*‖_{(-3) → (-3)} = B♯` of the corrected (165)
(`exists_norm_half_curl_mulVec_le_of_eq_neg_constrainedGreen`). -/
theorem exists_norm_conjTranspose_mul_conjTranspose_flatVariationalH_mulVec_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (f : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ) (F : ℝ),
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        ∀ x ν, ‖((((levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _))ᴴ *
            (flatVariationalH Unit o L k Ω)ᴴ) *ᵥ f) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          B * F * (layerScale L k Ω x ^ 3)⁻¹ := by
  obtain ⟨B₀, δ₀, ϱ₀, hB₀, hδ₀, HH⟩ := exists_norm_flatVariationalH_le ι hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hS := layerSumConst_pos (Fintype.card ι) L (by omega) (a := δ₀ / 2) (by positivity)
  have hA : 0 ≤ Fintype.card ι * (B₀ * ((L : ℝ) ^ (Fintype.card ι + 3) *
      layerSumConst (Fintype.card ι) L (δ₀ / 2))) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB₀ (mul_nonneg (by positivity) hS.le))
  refine ⟨Fintype.card ι * (B₀ * ((L : ℝ) ^ (Fintype.card ι + 3) *
      layerSumConst (Fintype.card ι) L (δ₀ / 2))) * (4 * Fintype.card ι * Fintype.card Unit),
    max (max ϱ₀ (4 * Fintype.card ι * L)) (2 + 4 * ((2 * Fintype.card ι + 3) * Real.log L) / δ₀),
    mul_nonneg hA (by positivity), fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep f F hf x ν ↦ ?_⟩
  have hϱ₀ : ϱ₀ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱQ : 4 * Fintype.card ι * L ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱc := (le_max_right _ _).trans hϱ
  have hX : 0 ≤ 4 * ((2 * Fintype.card ι + 3) * Real.log L) / δ₀ := by positivity
  have hϱ1 : 1 < ϱ := by linarith
  have hcond : (2 * Fintype.card ι + 3) * Real.log L ≤ δ₀ / 4 * (ϱ - 1) := by
    have h : 4 * ((2 * Fintype.card ι + 3) * Real.log L) / δ₀ ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδ₀] at h
    linarith
  obtain ⟨-, -, hker⟩ := HH ϱ hϱ₀ n k Ω o hgeom ho ho' hsep
  exact norm_conjTranspose_mul_conjTranspose_mulVec_le _ (flatVariationalH Unit o L k Ω)
    (w := fun b ↦ (layerScale L k Ω b.1.1.1 ^ 3)⁻¹)
    (u := fun r ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ 4)⁻¹) hA
    (fun r ↦ sum_norm_mul_inv_layerScale_pow_three_le_of_kernel hgeom hϱ1 hsep hδ₀ hcond hB₀ r.1
      (fun b ↦ flatVariationalH Unit o L k Ω b r) fun x ν ↦ (hker x ν r.1).1)
    (fun b ↦ sum_norm_levelLineSumMatrix_apply_mul_inv_pow_le hgeom hϱQ hsep o _ b.1)
    (fun b ↦ inv_pos.2 (pow_pos (layerScale_pos hgeom.one_le _) 3)) (fun b ↦ hf _ _) _

variable (ι) in
/-- **CMP 102b (165), the `∂*∂` entry, corrected (R3)** (GAP-165; F.md:145–149, the route of §E
(133) and YM3_main L25590–25621): there are `B♯ ≥ 0` and `ϱ₀`, depending on `d` and `L` only,
such that for separated domains (`ϱ ≥ ϱ₀`), every axial order `o` and every `1`-form `A₁` (one
colour) with `A₁ = -G̃ f` (CMP 102b (158), `f = (δV/δA′)(A₁ + HB)`, `G̃ = (1 - H 𝒬) 𝒯⁻¹`,
`H = flatVariationalH`, `𝒯` the operator of the `1`-forms at `a = 1`) and the Landau rows
`ℛ 𝒟ᴴ A₁ = 0` (`flatLandauCodiff`; (153), (157)): `𝒬 A₁ = 0` and
`|∂*∂ A₁(x, ν)| ≤ (1 + B♯) F ℓ(x)^{-3}` whenever `|f| ≤ F ℓ^{-3}` — the printed entry
`|∂^{η*}∂^η A₁|_(-3) ≤ B₀′ C₄ (36 d L² B₁ M ε₀)²` of (165) with `B₀′ ≥ 1 + B♯`, at `U = 1`. It
comes from the equation, `∂*∂ A₁ = -(1 - 𝒬ᴴ Hᴴ) f`
(`half_curl_mulVec_eq_neg_of_eq_neg_constrainedGreen`), and (N1)
(`exists_norm_conjTranspose_mul_conjTranspose_flatVariationalH_mulVec_le`); no operator bound of
`∂*∂ G̃` enters (there is none, `not_exists_forall_norm_half_curl_constrainedGreen_mulVec_le`).
The Landau rows of the fixed point are what (158) owes (CMP 102b (123)–(127); Divergences
CMP102b-P4-C4). -/
theorem exists_norm_half_curl_mulVec_le_of_eq_neg_constrainedGreen [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (f A₁ : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ) (F : ℝ),
        A₁ = -(((1 - flatVariationalH Unit o L k Ω *
            (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f) →
        flatLandauCodiff Unit o L k Ω *ᵥ A₁ = 0 →
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ A₁ = 0 ∧
          ∀ x ν, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
                unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
              covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
                (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val *ᵥ A₁)
              ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ (1 + B) * F * (layerScale L k Ω x ^ 3)⁻¹ := by
  obtain ⟨B, ϱN, hB, HN⟩ :=
    exists_norm_conjTranspose_mul_conjTranspose_flatVariationalH_mulVec_le ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨B, max ϱN ϱP, hB, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep f A₁ F hA hR hf ↦ ?_⟩
  have hT := HP ϱ ((le_max_right _ _).trans hϱ) n k Ω o hgeom ho ho' hsep Unit
  have h := half_curl_mulVec_eq_neg_of_eq_neg_constrainedGreen hgeom ho ho' one_pos hT hA
    ((mulVec_mulVec _ _ _).trans hR)
  refine ⟨h.1, fun x ν ↦ ?_⟩
  have hN := HN ϱ ((le_max_left _ _).trans hϱ) n k Ω o hgeom ho ho' hsep f F hf x ν
  rw [h.2, Pi.neg_apply, norm_neg, sub_mulVec, one_mulVec, Pi.sub_apply]
  calc _ ≤ ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ + ‖((((levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _))ᴴ *
            (flatVariationalH Unit o L k Ω)ᴴ) *ᵥ f) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ :=
        norm_sub_le _ _
    _ ≤ F * (layerScale L k Ω x ^ 3)⁻¹ + B * F * (layerScale L k Ω x ^ 3)⁻¹ :=
        add_le_add (hf x ν) hN
    _ = (1 + B) * F * (layerScale L k Ω x ^ 3)⁻¹ := by ring

/-- **Witness of the hypotheses of `exists_norm_half_curl_mulVec_le_of_eq_neg_constrainedGreen`**
on the fixed point and its Landau rows: `A₁ = 0` solves `A₁ = -G̃ f` at `f = 0` for every `G̃`,
and has vanishing Landau rows for every matrix in their place. -/
theorem zero_eq_neg_mulVec_zero_and_mulVec_zero {m p : Type*} [Fintype m] (M : Matrix m m ℂ)
    (R : Matrix p m ℂ) : (0 : m → ℂ) = -(M *ᵥ 0) ∧ R *ᵥ (0 : m → ℂ) = 0 := by
  simp

end Uniform

end LatticeGauge.Multiscale
