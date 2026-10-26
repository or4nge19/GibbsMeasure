/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichlet

/-!
# The global inequalities (3.47)

T. Bałaban, CMP 99 (1985), 389, (3.47): "the global inequalities (3.47) are consequences of the
local ones (3.42) and Lemma 2.1" (CMP 96 (1984), Lemma 2.1, the multiscale sum). For fields on the
torus `(ℤ/n)^ι` with nested domains of blocks and the weighted supremum norms
`|f|_{(-q)} = sup_y ℓ(y)^q ‖f(y)‖` (`ℓ = L^{j}` the scale of the layer):

* `norm_apply_le_of_forall_cell`: **local to global.** A linear map `T` of fields whose values on
  sources supported on one cell `c` with `‖f‖ ≤ m₀` obey `‖(T f)(z)‖ ≤ B ℓ(z)^p e^{-δ ρ_c(z)} m₀`
  (`ρ_c` the layer distance to the cell) satisfies
  `ℓ(z)^m ‖(T f)(z)‖ ≤ B L^{m+p} e^{δ d / 2} S(d, L, δ / 2) |f|_{(-(m+p))}`, under the separation
  conditions `(m + p) log L ≤ (δ / 2)(ϱ - 1)` and `2 d log L ≤ (δ / 4)(ϱ - 1)`. The proof cuts `f`
  into its cells, pays the change of scale by half of the decay (`layerScale_pow_le_mul_exp`) and
  sums the other half over the cells (`sum_exp_neg_infLayerDist_le`).
* `exists_norm_inv_multiscaleOperator_cellKernel_weighted_le`: **(3.47) for `G'(U)` and
  `D_U G'(U)`** under the regularity condition (3.35) in local gauges:
  `|G'(U) f|_{(-m)}, |D_U G'(U) f|_{(-(m+1))} ≤ B |f|_{(-(m+2))}` for every `m`.
* `exists_norm_dirichletSolution_cellKernel_weighted_le`: the same with Dirichlet conditions
  outside `S` (`dirichletSolution`), when `Ω₁` is separated from the complement of `S` and the
  source lies in `S`.

In Bałaban's notation `|A|_{(α)} = sup ℓ^{-α} |A|`, these are (3.47) with `γ = -(m + 2)`; in the
scaled norms of `LatticeGauge.TruncatedResponseTower.scaledData` they are the bounds
`|G' f|_{(-m)}, |∇ G' f|_{(-(m+1))} ≤ B |f|_{(-(m+2))}` (`ScaledSup.norm_le_iff`).
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-! ### Fields as colour vectors -/

section Colour

/-- **The colour vectors of a field**, as a linear map: `v ↦ (x ↦ (v (x, i))_i)`. -/
noncomputable def euclideanFieldLinearMap (X κ : Type*) :
    (X × κ → ℂ) →ₗ[ℂ] (X → EuclideanSpace ℂ κ) where
  toFun v x := euclideanField v x
  map_add' v w := by
    funext x
    ext i
    simp [euclideanField]
  map_smul' c v := by
    funext x
    ext i
    simp [euclideanField]

@[simp] theorem euclideanFieldLinearMap_apply {X κ : Type*} (v : X × κ → ℂ) (x : X) :
    euclideanFieldLinearMap X κ v x = euclideanField v x :=
  rfl

end Colour

/-! ### Local to global -/

section Global

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The corner and the cell**: `d(x, c) ≤ ρ_c(x) + d`, `ρ_c` the layer distance to the cell
of the corner `c`. -/
theorem layerDist_le_infLayerDist_add (hgeom : IsMultiscaleGeometry L k Ω) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    layerDist 𝕋 (L : ℝ) k Ω x c ≤
      infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x + Fintype.card ι := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨z, hz, hρ⟩ := exists_mem_eq_inf' (cellSites_nonempty hc)
    fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x
  have hzc : layerCorner L k Ω z = c := (mem_filter.1 hz).2
  have h1 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  rw [hzc, layerDist_comm hL0] at h1
  have h2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x z c
  have h3 : infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x =
      layerDist 𝕋 (L : ℝ) k Ω z x := hρ
  rw [h3, layerDist_comm hL0 z x]
  linarith

/-- **The multiscale sum over the cells** (CMP 96 (1984), Lemma 2.1):
`∑_c e^{-a ρ_c(x)} ≤ e^{a d} S(d, L, a)` for `2 d log L ≤ (a / 2)(ϱ - 1)`, uniformly in the depth,
the volume and the domains. -/
theorem sum_exp_neg_infLayerDist_le (hgeom : IsMultiscaleGeometry L k Ω) (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
        Real.exp (-(a * infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) x)) ≤
      Real.exp (a * Fintype.card ι) * layerSumConst (Fintype.card ι) L a := by
  have hterm : ∀ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      Real.exp (-(a * infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) x)) ≤
        Real.exp (a * Fintype.card ι) * Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x c.1)) :=
    fun c ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := layerDist_le_infLayerDist_add hgeom c.2 x
      nlinarith
  refine (sum_le_sum fun c _ ↦ hterm c).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (sum_exp_neg_layerDist_layerCorner_le
    hgeom.one_le hgeom.pow_dvd hϱ1 hgeom.nested hgeom.block hsep ha hcond x)) (by positivity)
  exact (Finset.sum_subtype (univ.filter fun y ↦ layerCorner L k Ω y = y)
    (p := fun y ↦ layerCorner L k Ω y = y) (fun y ↦ by simp)
    (fun y ↦ Real.exp (-(a * layerDist 𝕋 (L : ℝ) k Ω x y)))).symm

omit [Fintype κ] in
/-- **The cells of a field**: `f = ∑_c f 1_{cell c}`. -/
theorem sum_cellPart (hgeom : IsMultiscaleGeometry L k Ω) (f : (ι → ZMod n) × κ → ℂ) :
    ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      (fun y ↦ if layerCorner L k Ω y.1 = c.1 then f y else 0) = f := by
  classical
  funext y
  rw [Finset.sum_apply]
  have hc0 : layerCorner L k Ω (layerCorner L k Ω y.1) = layerCorner L k Ω y.1 :=
    layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block y.1
  rw [Finset.sum_eq_single (⟨layerCorner L k Ω y.1, hc0⟩ :
      {c : ι → ZMod n // layerCorner L k Ω c = c})
    (fun c _ hc ↦ by
      rw [ite_eq_right_iff.2 fun h ↦ absurd (Subtype.ext h.symm) hc]) (by simp)]
  simp

/-- **Local bounds on cells give the global weighted bounds** (T. Bałaban, CMP 99 (1985) (3.42)
⇒ (3.47), by CMP 96 (1984), Lemma 2.1): if a linear map `T` of fields satisfies, for every source
supported on the cell of a corner `c` with `‖f‖ ≤ m₀`, `‖(T f)(z)‖ ≤ B ℓ(z)^p e^{-δ ρ_c(z)} m₀`,
then `ℓ(z)^m ‖(T f)(z)‖ ≤ B L^{m+p} e^{δ d / 2} S(d, L, δ / 2) N` whenever
`ℓ(y)^{m+p} ‖f(y)‖ ≤ N` everywhere, under `(m + p) log L ≤ (δ / 2)(ϱ - 1)` and
`2 d log L ≤ (δ / 4)(ϱ - 1)`. -/
theorem norm_apply_le_of_forall_cell {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] (Z → E)) (posZ : Z → ι → ZMod n)
    {p : ℕ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖T f z‖ ≤ B * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * m₀)
    (m : ℕ) (hq : ((m + p : ℕ) : ℝ) * Real.log L ≤ δ / 2 * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 * (ϱ - 1))
    (f : (ι → ZMod n) × κ → ℂ) {N : ℝ}
    (hf : ∀ y, layerScale L k Ω y ^ (m + p) * ‖euclideanField f y‖ ≤ N) (z : Z) :
    layerScale L k Ω (posZ z) ^ m * ‖T f z‖ ≤
      B * (L : ℝ) ^ (m + p) *
        (Real.exp (δ / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2)) * N := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  set x := posZ z
  set fc : {c : ι → ZMod n // layerCorner L k Ω c = c} → (ι → ZMod n) × κ → ℂ :=
    fun c y ↦ if layerCorner L k Ω y.1 = c.1 then f y else 0
  have hN0 : 0 ≤ N := (mul_nonneg (by
    have := layerScale_pos (k := k) (Ω := Ω) hL0 x; positivity) (norm_nonneg _)).trans (hf x)
  have hℓx : 0 < layerScale L k Ω x := layerScale_pos hL0 x
  -- one cell
  have hpiece : ∀ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      layerScale L k Ω x ^ m * ‖T (fc c) z‖ ≤ B * (L : ℝ) ^ (m + p) * N *
        Real.exp (-(δ / 2 * infLayerDist L k Ω (cellSites L k Ω c.1)
          (cellSites_nonempty c.2) x)) := fun c ↦ by
    set ρ := infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) x
    set ℓc := layerScale L k Ω c.1
    have hℓc : 0 < ℓc := layerScale_pos hL0 _
    have hfc : ∀ y, fc c y ≠ 0 → layerCorner L k Ω y.1 = c.1 := fun y hy ↦ by
      by_contra h
      exact hy (by simp [fc, h])
    have hmc : ∀ y, ‖euclideanField (fc c) y‖ ≤ N / ℓc ^ (m + p) := fun y ↦ by
      by_cases hy : layerCorner L k Ω y = c.1
      · have hfe : euclideanField (fc c) y = euclideanField f y := by
          ext i
          simp [euclideanField, fc, hy]
        have hℓ : layerScale L k Ω y = ℓc := by
          simp only [layerScale, ℓc]
          rw [← layer_layerCorner hL0 hgeom.nested hgeom.block y, hy]
        rw [hfe, le_div_iff₀ (by positivity), mul_comm, ← hℓ]
        exact hf y
      · have hfe : euclideanField (fc c) y = 0 := by
          ext i
          simp [euclideanField, fc, hy]
        rw [hfe, norm_zero]
        positivity
    have h1 := hT c.1 c.2 (fc c) _ hfc hmc z
    have hsc := layerScale_pow_le_mul_exp hgeom hsep hϱ1 (by positivity : 0 ≤ δ / 2) (m + p)
      hq c.2 x
    have hρ0 : 0 ≤ ρ := infLayerDist_nonneg _ x
    have hexp : Real.exp (δ / 2 * ρ) * Real.exp (-(δ * ρ)) = Real.exp (-(δ / 2 * ρ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc layerScale L k Ω x ^ m * ‖T (fc c) z‖
        ≤ layerScale L k Ω x ^ m * (B * layerScale L k Ω x ^ p * Real.exp (-(δ * ρ)) *
            (N / ℓc ^ (m + p))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = B * Real.exp (-(δ * ρ)) * (N / ℓc ^ (m + p)) * layerScale L k Ω x ^ (m + p) := by
          rw [pow_add]
          ring
      _ ≤ B * Real.exp (-(δ * ρ)) * (N / ℓc ^ (m + p)) *
            (ℓc ^ (m + p) * ((L : ℝ) ^ (m + p) * Real.exp (δ / 2 * ρ))) :=
          mul_le_mul_of_nonneg_left hsc (by positivity)
      _ = B * (L : ℝ) ^ (m + p) * N * (Real.exp (δ / 2 * ρ) * Real.exp (-(δ * ρ))) := by
          field_simp
      _ = _ := by rw [hexp]
  -- the sum over the cells
  have hTf : T f z = ∑ c, T (fc c) z := by
    have := congrArg T (sum_cellPart (κ := κ) hgeom f)
    rw [map_sum] at this
    rw [← this, Finset.sum_apply]
  have hS := sum_exp_neg_infLayerDist_le hgeom hϱ1 hsep (half_pos hδ) hsum x
  rw [hTf]
  calc layerScale L k Ω x ^ m * ‖∑ c, T (fc c) z‖
      ≤ layerScale L k Ω x ^ m * ∑ c, ‖T (fc c) z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ c, layerScale L k Ω x ^ m * ‖T (fc c) z‖ := mul_sum _ _ _
    _ ≤ ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c}, B * (L : ℝ) ^ (m + p) * N *
          Real.exp (-(δ / 2 * infLayerDist L k Ω (cellSites L k Ω c.1)
            (cellSites_nonempty c.2) x)) := sum_le_sum fun c _ ↦ hpiece c
    _ = B * (L : ℝ) ^ (m + p) * N * ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
          Real.exp (-(δ / 2 * infLayerDist L k Ω (cellSites L k Ω c.1)
            (cellSites_nonempty c.2) x)) := (mul_sum _ _ _).symm
    _ ≤ B * (L : ℝ) ^ (m + p) * N *
          (Real.exp (δ / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

end Global

/-! ### (3.47) for `G'(U)` -/

section Main

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **The global inequalities (3.47) for `G'(U)` and `D_U G'(U)`** (T. Bałaban, CMP 99 (1985)
(3.47), from (3.42), Corollaries 3.5–3.6; in units of the fine spacing). For odd `L ≥ 3`, `a > 0`,
a lower bound `γ > 0` of the cell averages and `m ∈ ℕ` there are `B`, a separation `ϱ₀` and
`α₀ > 0` such that, under the hypotheses of `exists_norm_inv_multiscaleOperator_cellKernel_le`
with separation `ϱ₀`, `ℓ(y)^{m+2} ‖f(y)‖ ≤ N` everywhere gives

  `ℓ(x)^m ‖(G'(U) f)(x)‖ ≤ B N`,  `ℓ(x)^{m+1} ‖(D_U G'(U) f)(x, μ)‖ ≤ B N`. -/
theorem exists_norm_inv_multiscaleOperator_cellKernel_weighted_le [Nonempty ι] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x : ι → ZMod n, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (f : (ι → ZMod n) × κ → ℂ) (N : ℝ),
      (∀ y, layerScale L k Ω y ^ (m + 2) * ‖euclideanField f y‖ ≤ N) → ∀ x : ι → ZMod n,
      layerScale L k Ω x ^ m * ‖euclideanField
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f) x‖ ≤ B * N ∧
      ∀ μ : ι, layerScale L k Ω x ^ (m + 1) * ‖euclideanField (torusDiffMatrix U *ᵥ
          ((multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a)⁻¹ *ᵥ f)) (x, μ)‖ ≤
        B * N := by
  classical
  obtain ⟨B₀, δ', ϱ₀, α₀, hB₀, hδ', hα₀, h⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le ι κ hL hLo ha hγ
  set d := Fintype.card ι
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  set ϱ₁ := max ϱ₀ (2 + 2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ')
  have hϱ₁ : 2 + 2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ' ≤ ϱ₁ := le_max_right _ _
  have hX : 0 ≤ 2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ' := by positivity
  have hϱ1 : 1 < ϱ₁ := by linarith
  have hkey : (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L ≤ δ' / 2 * (ϱ₁ - 1) := by
    have h1 : δ' / 2 * (2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ') =
        (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L := by
      field_simp
    have h2 : δ' / 2 * (2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ') ≤
        δ' / 2 * (ϱ₁ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hq : ((m + 2 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ₁ - 1) := by
    have : 0 ≤ 4 * (d : ℝ) * Real.log L := by positivity
    nlinarith
  have hsum : 2 * (d : ℝ) * Real.log L ≤ δ' / 2 / 2 * (ϱ₁ - 1) := by
    have : 0 ≤ ((m + 2 : ℕ) : ℝ) * Real.log L := by positivity
    nlinarith
  set S₀ := Real.exp (δ' / 2 * d) * layerSumConst d L (δ' / 2)
  have hS₀ : 0 ≤ S₀ := by
    simp only [S₀, layerSumConst]
    have : 0 ≤ ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(δ' / 2 / 2) * j) :=
      tsum_nonneg fun j ↦ by positivity
    positivity
  refine ⟨B₀ * (L : ℝ) ^ (m + 2) * S₀, ϱ₁, α₀, by positivity, hα₀,
    fun n _ k Ω hgeom hsep o ho ho' U M δ hM hδ hQ α hα hαδ hloc f N hf x ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hloc' := h n k Ω hgeom hsep₀ o ho ho' U M δ hM hδ hQ α hα hαδ hloc
  set Bm := multiscaleOperator L k Ω U (cellKernelMatrix L k Ω M) a
  -- the values
  have h1 := norm_apply_le_of_forall_cell hgeom hsep hϱ1
    (euclideanFieldLinearMap _ κ ∘ₗ Bm⁻¹.mulVecLin) id hB₀ hδ' (p := 2)
    (fun c hc f m₀ hfc hm z ↦ (hloc' c hc f m₀ hfc hm z).1) m hq hsum f hf x
  -- the differences
  have hf' : ∀ y, layerScale L k Ω y ^ (m + 1 + 1) * ‖euclideanField f y‖ ≤ N := hf
  have hq' : ((m + 1 + 1 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ₁ - 1) := hq
  refine ⟨h1, fun μ ↦ ?_⟩
  have h2 := norm_apply_le_of_forall_cell hgeom hsep hϱ1
    (euclideanFieldLinearMap _ κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ Bm⁻¹.mulVecLin) Prod.fst
    hB₀ hδ' (p := 1)
    (fun c hc f m₀ hfc hm b ↦ by
      rw [pow_one]; exact (hloc' c hc f m₀ hfc hm b.1).2 b.2) (m + 1) hq' hsum f hf' (x, μ)
  exact h2

/-- **The global inequalities (3.47) with Dirichlet conditions** (T. Bałaban, CMP 99 (1985)
(3.47), `Ω₀ = S`): under the hypotheses of `exists_norm_dirichletSolution_cellKernel_le` with
separation `ϱ₀`, for a source `f` in `S` with `ℓ(y)^{m+2} ‖f(y)‖ ≤ N` everywhere, the Dirichlet
solution `ũ = G'(U) f` (`dirichletSolution`) satisfies `ℓ(x)^m ‖ũ(x)‖ ≤ B N` and
`ℓ(x)^{m+1} ‖(D_U ũ)(x, μ)‖ ≤ B N` at every site of the torus. -/
theorem exists_norm_dirichletSolution_cellKernel_weighted_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hLo : Odd L) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ) (m : ℕ) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
        (M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (δ : ℝ), IsAveragingKernel o L k Ω U M δ → 0 ≤ δ →
      IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ →
      ∀ α : ℝ, 0 ≤ α → α + δ ≤ α₀ →
      (∀ x : ι → ZMod n, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (f : (ι → ZMod n) × κ → ℂ) (N : ℝ),
      (∀ y, layerScale L k Ω y ^ (m + 2) * ‖euclideanField f y‖ ≤ N) → ∀ x : ι → ZMod n,
      layerScale L k Ω x ^ m *
          ‖euclideanField (dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) x‖ ≤
        B * N ∧
      ∀ μ : ι, layerScale L k Ω x ^ (m + 1) * ‖euclideanField (torusDiffMatrix U *ᵥ
          dirichletSolution S L k Ω U (cellKernelMatrix L k Ω M) a f) (x, μ)‖ ≤ B * N := by
  classical
  obtain ⟨B₀, δ', ϱ₀, α₀, hB₀, hδ', hα₀, h⟩ :=
    exists_norm_dirichletSolution_cellKernel_le ι κ hL hLo ha hγ
  set d := Fintype.card ι
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  set ϱ₁ := max ϱ₀ (2 + 2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ')
  have hϱ₁ : 2 + 2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ' ≤ ϱ₁ := le_max_right _ _
  have hX : 0 ≤ 2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ' := by positivity
  have hϱ1 : 1 < ϱ₁ := by linarith
  have hkey : (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L ≤ δ' / 2 * (ϱ₁ - 1) := by
    have h1 : δ' / 2 * (2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ') =
        (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L := by
      field_simp
    have h2 : δ' / 2 * (2 * (((m + 2 : ℕ) : ℝ) + 4 * d) * Real.log L / δ') ≤
        δ' / 2 * (ϱ₁ - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hq : ((m + 2 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ₁ - 1) := by
    have : 0 ≤ 4 * (d : ℝ) * Real.log L := by positivity
    nlinarith
  have hsum : 2 * (d : ℝ) * Real.log L ≤ δ' / 2 / 2 * (ϱ₁ - 1) := by
    have : 0 ≤ ((m + 2 : ℕ) : ℝ) * Real.log L := by positivity
    nlinarith
  set S₀ := Real.exp (δ' / 2 * d) * layerSumConst d L (δ' / 2)
  have hS₀ : 0 ≤ S₀ := by
    simp only [S₀, layerSumConst]
    have : 0 ≤ ∑' j : ℕ, (j : ℝ) ^ d * Real.exp (-(δ' / 2 / 2) * j) :=
      tsum_nonneg fun j ↦ by positivity
    positivity
  refine ⟨B₀ * (L : ℝ) ^ (m + 2) * S₀, ϱ₁, α₀, by positivity, hα₀,
    fun n _ k Ω hgeom hsep S hS o ho ho' U M δ hM hδ hQ α hα hαδ hloc f N hf x ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₀' : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hloc' := h n k Ω hgeom hsep₀ S hS₀' o ho ho' U M δ hM hδ hQ α hα hαδ hloc
  set Q := cellKernelMatrix L k Ω M
  set Bm := multiscaleOperatorOn S L k Ω U Q a
  -- the Dirichlet solution as a linear map
  set Tsol : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ) :=
    Function.ExtendByZero.linearMap ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      Bm⁻¹.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val
  have hTsol : ∀ f, Tsol f = dirichletSolution S L k Ω U Q a f := fun f ↦ rfl
  -- only the values in `S` matter
  have hrestrict : ∀ f : (ι → ZMod n) × κ → ℂ, dirichletSolution S L k Ω U Q a f =
      dirichletSolution S L k Ω U Q a (fun y ↦ if y.1 ∈ S then f y else 0) := fun f ↦ by
    simp only [dirichletSolution]
    congr 2
    funext p
    simp [p.2]
  have hcell : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
            B₀ * layerScale L k Ω z ^ 2 * Real.exp (-(δ' * infLayerDist L k Ω
              (cellSites L k Ω c) (cellSites_nonempty hc) z)) * m₀ ∧
          ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ
              dirichletSolution S L k Ω U Q a f) (z, μ)‖ ≤
            B₀ * layerScale L k Ω z * Real.exp (-(δ' * infLayerDist L k Ω
              (cellSites L k Ω c) (cellSites_nonempty hc) z)) * m₀ := by
    intro c hc f m₀ hfc hm z
    set f' : (ι → ZMod n) × κ → ℂ := fun y ↦ if y.1 ∈ S then f y else 0
    have hfc' : ∀ y, f' y ≠ 0 → layerCorner L k Ω y.1 = c := fun y hy ↦ hfc y (by
      by_contra h0
      exact hy (by simp [f', h0]))
    have hfS' : ∀ y, f' y ≠ 0 → y.1 ∈ S := fun y hy ↦ by
      by_contra h0
      exact hy (by simp [f', h0])
    have hm' : ∀ y, ‖euclideanField f' y‖ ≤ m₀ := fun y ↦ by
      by_cases hy : y ∈ S
      · have : euclideanField f' y = euclideanField f y := by
          ext i
          simp [euclideanField, f', hy]
        rw [this]
        exact hm y
      · have : euclideanField f' y = 0 := by
          ext i
          simp [euclideanField, f', hy]
        rw [this, norm_zero]
        exact (norm_nonneg _).trans (hm y)
    rw [hrestrict f]
    exact hloc' c hc f' m₀ hfc' hfS' hm' z
  have h1 := norm_apply_le_of_forall_cell hgeom hsep hϱ1
    (euclideanFieldLinearMap _ κ ∘ₗ Tsol) id hB₀ hδ' (p := 2)
    (fun c hc f m₀ hfc hm z ↦ (hcell c hc f m₀ hfc hm z).1) m hq hsum f hf x
  have hf' : ∀ y, layerScale L k Ω y ^ (m + 1 + 1) * ‖euclideanField f y‖ ≤ N := hf
  have hq' : ((m + 1 + 1 : ℕ) : ℝ) * Real.log L ≤ δ' / 2 * (ϱ₁ - 1) := hq
  refine ⟨h1, fun μ ↦ ?_⟩
  exact norm_apply_le_of_forall_cell hgeom hsep hϱ1
    (euclideanFieldLinearMap _ κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ Tsol) Prod.fst
    hB₀ hδ' (p := 1)
    (fun c hc f m₀ hfc hm b ↦ by
      rw [pow_one]; exact (hcell c hc f m₀ hfc hm b.1).2 b.2) (m + 1) hq' hsum f hf' (x, μ)

end Main

/-! ### Theorem 3.2 pointwise -/

section Coarse

variable (ι κ : Type*) [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

/-- **Theorem 3.2 pointwise** (T. Bałaban, CMP 99 (1985), 389, (3.48), with the scale factors
split symmetrically, `ℓ_y^{-4} ℓ_{y'}^{-d}` ↦ `ℓ_y^{-(d+4)/2} ℓ_{y'}^{-(d+4)/2}`): under the
hypotheses of `exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le` there are `B ≥ 0`, a rate
`δ > 0` and a separation `ϱ` such that for every volume, domains separated by `ϱ`, union of cells
`S` and field with plaquettes on the cell of `c` within `ε₀ ℓ(c)^{-2}` of `1`,

  `‖(Q' G'² Q'*)⁻¹(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤ B e^{-δ d(i, j)}`. -/
theorem exists_norm_inv_cornerGreenSq_apply_le [Nonempty ι] [Nonempty κ] {L : ℕ} (hL : 1 ≤ L)
    {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ B δ ϱ : ℝ, 0 ≤ B ∧ 0 < δ ∧
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
      (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (o : List ι), IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (S : Finset (ι → ZMod n)), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      ∀ i j : CornerIndex L k Ω S κ,
        ‖(cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ i j‖ *
            (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
              Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B * Real.exp (-(δ * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  classical
  obtain ⟨ε, ϱ, ε', η, ε'', η'', hε'', hw, hc₂, h⟩ :=
    exists_norm_star_dotProduct_inv_cornerGreenSq_mulVec_le (κ := κ) hL ha hε₀ hsmall
  set c := cornerSqLowerInv (Fintype.card ι) (Fintype.card κ) L ε₀ a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η
  set C := (1 - cornerSqInvError (Fintype.card ι) (Fintype.card κ) L ε₀ a
    (cellBound (Fintype.card ι) (1 / 2) a ε₀) ε ϱ ε' η ε'' η'')⁻¹
  have hC : 0 ≤ C := inv_nonneg.2 (by linarith [hw.sqInvError_lt])
  refine ⟨C * c, ε'', ϱ, mul_nonneg hC hc₂.le, hε'',
    fun n _ k Ω U o hgeom ho ho' hU hsep S hS i j ↦ ?_⟩
  have hL0 : 0 < L := hgeom.one_le
  set X := (cornerGreenSq S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹
  set w : CornerIndex L k Ω S κ → ℝ := fun i ↦ Real.sqrt (layerScale L k Ω i.1.1 ^
    (Fintype.card ι + 4))
  have hw0 : ∀ i, 0 < w i := fun i ↦ Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hF : ({j.1.1} : Finset (ι → ZMod n)).Nonempty := singleton_nonempty _
  set D := layerDist (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
    (L : ℝ) k Ω i.1.1 j.1.1
  have h1 := h n k Ω U o hgeom ho ho' hU hsep S hS {j.1.1} hF (Pi.single j 1) (Pi.single i 1)
    (ε'' * D) (fun i' hi' ↦ by
      have : i' = j := by
        by_contra hne
        exact hi' (by simp [hne])
      simp [this]) (fun i' hi' ↦ by
      have : i' = i := by
        by_contra hne
        exact hi' (by simp [hne])
      rw [this, infLayerDist, inf'_singleton, layerDist_comm (Nat.cast_nonneg L)])
  have hdot : star (Pi.single i (1 : ℂ) : CornerIndex L k Ω S κ → ℂ) ⬝ᵥ
      (X *ᵥ Pi.single j 1) = X i j := by
    rw [mulVec_single_one, dotProduct, sum_eq_single i (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp
  have hsum : ∀ i' : CornerIndex L k Ω S κ, ∑ y, ‖(Pi.single i' (1 : ℂ) :
      CornerIndex L k Ω S κ → ℂ) y‖ ^ 2 / (c⁻¹ * w y ^ 2) = c / w i' ^ 2 := fun i' ↦ by
    rw [sum_eq_single i' (fun y _ hy ↦ by simp [hy]) (by simp)]
    simp only [Pi.single_eq_same, norm_one, one_pow]
    field_simp [(hw0 i').ne', hc₂.ne']
  rw [hdot, hsum i, hsum j, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq (hw0 i).le, Real.sqrt_sq (hw0 j).le] at h1
  have hwij : 0 < w i * w j := mul_pos (hw0 i) (hw0 j)
  have hcc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc₂.le
  calc ‖X i j‖ * (w i * w j) ≤ C * Real.exp (-(ε'' * D)) *
        (Real.sqrt c / w i * (Real.sqrt c / w j)) * (w i * w j) :=
        mul_le_mul_of_nonneg_right h1 hwij.le
    _ = C * (Real.sqrt c * Real.sqrt c) * Real.exp (-(ε'' * D)) := by
        field_simp [(hw0 i).ne', (hw0 j).ne']
    _ = C * c * Real.exp (-(ε'' * D)) := by rw [hcc]

end Coarse

end LatticeGauge.Multiscale
