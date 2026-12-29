/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.Activity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerGeometry
public import GibbsMeasure.Model.LatticeGauge.Abelian.CornerBoxGauge

/-!
# FBM1 Proposition 6.2 on the connection domain `R̃_k × 𝔛_k`

FBM1 §6 (QED3.tex 31a47c5 `prop:determinant-small-field-gain`, l.8411–8496): the small-field
gain `|E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)| ≤ 8 C_d M³ e_k^{1/4} e^{-κ d_M(X)}` for `𝒜 ∈ R̃_k`,
`𝒞 ∈ 𝔛_k` and `X ∈ 𝒫_k` under eq:determinant-gain-conditions.

* **Reduction of the proposition**
  (`AffineSignedPerm.exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le`; carrier `C_w`,
  periodic boundary, constants uniform in `b ∈ [b₀, b₁]` — NOT the source statement):
  all of eq:determinant-gain-conditions, the printed-numeral form
  `8 C_d M³ e_k^{1/4} e^{-κ d_M(X)}`,
  by cases on `d_M(X) ≶ v_k / 4`, `v_k = -log e_k`.
* The domain inclusions (l.8424–8433): `R̃_k + 𝔛_k ⊆ G̃_k`
  (`AbelianGauge.Extraction.isLocallyGaugeBounded_add_of_mem_gaugeDomain`) and `𝔛_k ⊆ G̃_k`
  (`AbelianGauge.Extraction.isLocallyGaugeBounded_of_mem_differenceDomain`).
* The large-polymer case `d_M(X) > v_k / 4` (l.8452–8454: both terms bounded by the printed
  eq:local-determinant-bound, `e^{-d_M(X)} ≤ e_k^{1/4}`):
  `AffineSignedPerm.exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_lt_size`.
* The small-polymer case `d_M(X) ≤ v_k / 4` with the stronger decay `e^{-(κ+1) d_M(X)}`
  (l.8455–8502): `AffineSignedPerm.exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_size_le`.
  Its steps: the box of the polymer (`EuclideanSpace.exists_corner_of_torusFreeTreeLength_le`,
  `LatticeGauge.exists_eq_cornerBoxSite_of_cubeIndex_eq`: `⌈d_M(X)⌉ + 2` cubes per side, inside
  FBM1's `s_W = M (d_M(X) + 3)`), the curl bound `‖dA₀‖ ≤ 2 e^{-3/4+2ε}`
  (`LatticeGauge.Abelian.mul_sq_abs_curl_re_le_of_isLocallyRegular`, l.8462–8463), the axial
  gauge of the box (`LatticeGauge.Abelian.exists_abs_sub_gradient_le_of_cubeIndex`) and FBM1's
  `B = A₀ - dλ + A₁` (`AbelianGauge.Extraction.exists_norm_sub_gradient_lt_of_mem_gaugeDomain`,
  l.8464–8484), locality with local gauge invariance of `Ẽ`, `E^d` (l.8288–8289:
  `AffineSignedPerm.symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near`), and the
  disc step for every `ℬ` with `‖ℬ‖_∞ ≤ (3/2) e^{-3/4+ε}` (l.8483–8502:
  `AffineSignedPerm.exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_norm_le`).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell EuclideanSpace LatticeGauge LatticeGauge.Abelian

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι] {N : ℕ}

/-- **A corner of a lift of a set of torus cubes** (QED3.tex 31a47c5 l.8455–8459, the polymer
lift and diameter estimates): if `X` has free-net size at most `D`, a lift of `X` has its
coordinates in `[qᵢ, qᵢ + D + 1]` for a corner `q`
(`exists_image_eq_treeLength_eq_torusFreeTreeLength`, `ofReal_abs_sub_le_treeLength_add_one`).
Home: `TreeLength/TorusLift`. -/
theorem exists_corner_of_torusFreeTreeLength_le {X : Finset (ι → ZMod N)} {D : ℕ}
    (hX : torusFreeTreeLength N X ≤ ENNReal.ofReal D) :
    ∃ q : ι → ℤ, ∀ x ∈ X, ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod N)) = x ∧
      ∀ i, q i ≤ z i ∧ z i - q i ≤ D + 1 := by
  classical
  obtain ⟨Z, hZ, hZd⟩ := exists_image_eq_treeLength_eq_torusFreeTreeLength
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hX)
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun x hx ↦ by simp [← hZ] at hx⟩
  refine ⟨fun i ↦ Z.inf' hne (· i), fun x hx ↦ ?_⟩
  rw [← hZ] at hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  refine ⟨z, rfl, fun i ↦ ⟨Finset.inf'_le (· i) hz, ?_⟩⟩
  obtain ⟨z', hz', hq⟩ := Finset.exists_mem_eq_inf' hne (· i)
  have h1 := ofReal_abs_sub_le_treeLength_add_one Set.univ hz hz' i
  rw [hZd] at h1
  have h2 : ENNReal.ofReal |(z i : ℝ) - z' i| ≤ ENNReal.ofReal ((D : ℝ) + 1) := by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_one]
    exact h1.trans (by gcongr)
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  have h4 : ((z i - z' i : ℤ) : ℝ) ≤ (D : ℝ) + 1 := by
    push_cast
    exact (le_abs_self _).trans h3
  change z i - Z.inf' hne (· i) ≤ D + 1
  rw [hq]
  exact_mod_cast h4

end EuclideanSpace

namespace LatticeGauge

/-- **The cubes of a lift in a corner box**: on `(ℤ/m)^ι` with `m = s K`, a site of the cube of
side `s` of index `z mod K`, `qᵢ ≤ zᵢ ≤ qᵢ + D`, is a site `c + j` of the box with corner
`cᵢ = s qᵢ` and `s (D + 1) + 1` sites per side, with `jᵢ + 1 < s (D + 1) + 1`.
Home: `LatticeGauge/CornerBox`. -/
theorem exists_eq_cornerBoxSite_of_cubeIndex_eq {ι : Type*} {m s K : ℕ} [NeZero m]
    (hm : s * K = m) {q z : ι → ℤ} {D : ℕ} (hq : ∀ i, q i ≤ z i ∧ z i - q i ≤ D)
    {x : ι → ZMod m} (hx : cubeIndex s K x = fun i ↦ (z i : ZMod K)) :
    ∃ j : ι → Fin (s * (D + 1) + 1),
      x = cornerBoxSite (fun i ↦ ((s * q i : ℤ) : ZMod m)) j ∧
        ∀ i, (j i : ℕ) + 1 < s * (D + 1) + 1 := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [← hm, h, zero_mul])
  have hb : ∀ i, s * (z i - q i).toNat + (x i).val % s + 1 < s * (D + 1) + 1 := fun i ↦ by
    have hw : (z i - q i).toNat ≤ D := by have := hq i; omega
    have hr := Nat.mod_lt (x i).val hs
    nlinarith
  refine ⟨fun i ↦ ⟨s * (z i - q i).toNat + (x i).val % s, by have := hb i; omega⟩,
    funext fun i ↦ ?_, hb⟩
  simp only [cornerBoxSite]
  have hxi := congrFun hx i
  simp only [cubeIndex] at hxi
  rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at hxi
  obtain ⟨c, hc⟩ := hxi
  have htn : (((z i - q i).toNat : ℕ) : ℤ) = z i - q i :=
    Int.toNat_of_nonneg (by linarith [(hq i).1])
  have hm' : (m : ℤ) = s * K := by exact_mod_cast hm.symm
  have hdm := Nat.div_add_mod (x i).val s
  generalize (x i).val / s = a at hc hdm
  generalize (x i).val % s = r at hdm ⊢
  have e1 : x i = (((s * a + r : ℕ) : ℤ) : ZMod m) := by
    rw [Int.cast_natCast, hdm, ZMod.natCast_zmod_val]
  have e2 : ((s * q i : ℤ) : ZMod m) + ((s * (z i - q i).toNat + r : ℕ) : ZMod m) =
      ((s * q i + ((s * (z i - q i).toNat + r : ℕ) : ℤ) : ℤ) : ZMod m) := by
    push_cast
    ring
  rw [e1, e2, ZMod.intCast_eq_intCast_iff_dvd_sub]
  refine ⟨c, ?_⟩
  push_cast [htn]
  linear_combination (s : ℤ) * hc - c * hm'

end LatticeGauge

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N : ℕ} [NeZero n] [NeZero N]

/-- **The curl of the real part of the gauge domain** (QED3.tex 31a47c5 l.8462–8463, "on each
plaquette, the local real representative gives `‖dA₀‖_∞ < 2 e_k^{-3/4+2ε}`"): if a real field
`B₀` is, on the enlarged cube of every block (enlargement `R ≥ 1`), regular with difference bound
`u₂` after subtracting the gradient of a real potential, then its mesh-normalized curl is at most
`2 u₂` on every plaquette: `n² |curl B₀| ≤ 2 u₂` (`curl ∇ν = 0`; the plaquette lies in the
enlarged cube of the block of its corner). -/
theorem mul_sq_abs_curl_re_le_of_isLocallyRegular {M : ℕ} (hM : 0 < M) {R : ℝ} (hR : 1 ≤ R)
    {θ u₁ u₂ u₃ : ℝ} {B₀ : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hre : ∀ l, (B₀ l).im = 0)
    (h₀ : ∀ z₀ : ι → ZMod N, ∃ ν : (ι → ZMod (n * N)) → ℝ,
      IsLocallyRegular n (enlargedCube n N M z₀ R) θ u₁ u₂ u₃
        fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ))
    (p : LatticePlaquette (ι → ZMod (n * N)) ι) :
    (n : ℝ) ^ 2 * |curl (Pi.single · 1) (fun l ↦ (B₀ l).re) p| ≤ 2 * u₂ := by
  obtain ⟨y, α, μ, hαμ⟩ := p
  obtain ⟨ν, -, h2, -⟩ := h₀ (torusBlockIndex n N y)
  have hsub : torusBlockBall n N (torusBlockIndex n N y) R ⊆
      enlargedCube n N M (torusBlockIndex n N y) R :=
    torusBlockBall_subset_enlargedCube hM _
  have hy := hsub (mem_torusBlockBall_torusBlockIndex (by linarith) y)
  have hyα := hsub (add_single_mem_torusBlockBall_torusBlockIndex hR y α)
  have hyμ := hsub (add_single_mem_torusBlockBall_torusBlockIndex hR y μ)
  have hyαμ := hsub (add_single_add_single_mem_torusBlockBall_torusBlockIndex hR y hαμ.ne)
  have hyμα := hsub (add_single_add_single_mem_torusBlockBall_torusBlockIndex hR y hαμ.ne')
  set g : LatticeLink (ι → ZMod (n * N)) ι → ℝ :=
    fun l ↦ (B₀ l).re - gradient (Pi.single · 1) ν l with hg
  have hG : ∀ l, B₀ l - (gradient (Pi.single · 1) ν l : ℂ) = (g l : ℂ) := fun l ↦ by
    apply Complex.ext <;> simp [hg, hre l]
  have hdiff : ∀ a b, (n : ℝ) * ‖(n : ℂ) * (B₀ a - (gradient (Pi.single · 1) ν a : ℂ) -
      (B₀ b - (gradient (Pi.single · 1) ν b : ℂ)))‖ = (n : ℝ) ^ 2 * |g a - g b| := fun a b ↦ by
    rw [hG, hG, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs]
    ring
  have e1 : (n : ℝ) ^ 2 * |g ⟨y + Pi.single α 1, μ⟩ - g ⟨y, μ⟩| ≤ u₂ :=
    (hdiff ⟨y + Pi.single α 1, μ⟩ ⟨y, μ⟩).symm.le.trans (h2 y hy α hyα μ hyμ hyαμ)
  have e2 : (n : ℝ) ^ 2 * |g ⟨y + Pi.single μ 1, α⟩ - g ⟨y, α⟩| ≤ u₂ :=
    (hdiff ⟨y + Pi.single μ 1, α⟩ ⟨y, α⟩).symm.le.trans (h2 y hy μ hyμ α hyα hyμα)
  have hsplit : (fun l ↦ (B₀ l).re) = g + gradient (Pi.single · 1) ν := by
    funext l
    simp [hg]
  have hc : curl (Pi.single · 1) (fun l ↦ (B₀ l).re) ⟨y, α, μ, hαμ⟩ =
      (g ⟨y + Pi.single α 1, μ⟩ - g ⟨y, μ⟩) - (g ⟨y + Pi.single μ 1, α⟩ - g ⟨y, α⟩) := by
    rw [hsplit, map_add, curl_gradient, add_zero]
    simp only [curl_apply]
    ring
  rw [hc]
  calc (n : ℝ) ^ 2 * |(g ⟨y + Pi.single α 1, μ⟩ - g ⟨y, μ⟩) -
        (g ⟨y + Pi.single μ 1, α⟩ - g ⟨y, α⟩)| ≤
        (n : ℝ) ^ 2 * (|g ⟨y + Pi.single α 1, μ⟩ - g ⟨y, μ⟩| +
          |g ⟨y + Pi.single μ 1, α⟩ - g ⟨y, α⟩|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
    _ ≤ 2 * u₂ := by linarith

/-- **The axial gauge of the box of a set of cubes** (QED3.tex 31a47c5 l.8455–8478): on
`(ℤ/m)^ι`, `m = s K`, if the cubes of side `s` of `X` lift into `∏ [qᵢ, qᵢ + D]` with
`D + 2 ≤ K` and every plaquette has `|curl A| ≤ δ`, a real potential `χ` has
`|A - ∇χ| ≤ (d - 1) s (D + 1) δ` on every link based in a cube of `X`: the box with corner `s q`
and `s (D + 1) + 1 ≤ m` sites per side contains these links
(`exists_eq_cornerBoxSite_of_cubeIndex_eq`, `exists_abs_sub_gradient_le_of_cornerBox`). -/
theorem exists_abs_sub_gradient_le_of_cubeIndex {m s K : ℕ} [NeZero m] (hm : s * K = m)
    {A : LatticeLink (ι → ZMod m) ι → ℝ} {δ : ℝ}
    (hA : ∀ p : LatticePlaquette (ι → ZMod m) ι, |curl (Pi.single · 1) A p| ≤ δ) (hδ : 0 ≤ δ)
    {X : Set (ι → ZMod K)} {q : ι → ℤ} {D : ℕ} (hDK : D + 2 ≤ K)
    (hX : ∀ x ∈ X, ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod K)) = x ∧
      ∀ i, q i ≤ z i ∧ z i - q i ≤ D) :
    ∃ χ : (ι → ZMod m) → ℝ, ∀ x, cubeIndex s K x ∈ X → ∀ μ,
      |A ⟨x, μ⟩ - gradient (Pi.single · 1) χ ⟨x, μ⟩| ≤
        ((Fintype.card ι : ℝ) - 1) * (s * (D + 1)) * δ := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [← hm, h, zero_mul])
  have hℓ : s * (D + 1) + 1 ≤ m := by
    rw [← hm]
    nlinarith
  obtain ⟨χ, -, hχ⟩ := exists_abs_sub_gradient_le_of_cornerBox Finset.univ.nodup_toList
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) hℓ
    (c := fun i ↦ ((s * q i : ℤ) : ZMod m)) (fun p _ ↦ hA p) hδ
  refine ⟨χ, fun x hx μ ↦ ?_⟩
  obtain ⟨z, hz, hq⟩ := hX _ hx
  obtain ⟨j, rfl, hj⟩ := exists_eq_cornerBoxSite_of_cubeIndex_eq hm hq hz.symm
  refine (hχ j μ (hj μ)).trans_eq ?_
  push_cast
  ring

end LatticeGauge.Abelian

namespace AbelianGauge.Extraction

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N M : ℕ}

/-- **`R̃_k + 𝔛_k ⊆ G̃_k`** (QED3.tex 31a47c5 l.8424–8431): a connection of the gauge domain with
enlargement `R ≥ 5 M` (FBM1: `□† = □^{∼L}`, `R = L M`, `L ≥ 5`) and field bound `θ₁` plus one of
`𝔛_k` with field bound `t₁ ≥ 0` lies in the total-connection domain with enlargement `5 M` and
bound `t ≥ θ₁ + t₁`. FBM1: `θ₁ = e^{-3/4+ε}`, `t₁ = e^{-1+2ε}`, `t = e^{-1+ε}`. -/
theorem isLocallyGaugeBounded_add_of_mem_gaugeDomain {R θ θ₁ θ₂ θ₃ t₁ t₂ t : ℝ}
    {B C : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hB : B ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃)
    (hC : C ∈ differenceDomain n t₁ t₂) (hR : ((5 * M : ℕ) : ℝ) ≤ R) (ht₁ : 0 ≤ t₁)
    (ht : θ₁ + t₁ ≤ t) : IsLocallyGaugeBounded n N M ((5 * M : ℕ) : ℝ) t (B + C) := by
  obtain ⟨a₁, h₁, a₂, -, a₃, -, b₁, h₁', b₂, -, b₃, -, hB⟩ := hB
  obtain ⟨c₁, hc₁, c₂, -, hC⟩ := hC
  have hB' : IsLocallyGaugeRegular n N M R θ (max a₁ b₁) (max a₂ b₂) (max a₃ b₃) B :=
    hB.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_right _ _)
      (le_max_right _ _) (le_max_right _ _)
  refine ((hB'.isLocallyGaugeBounded_add (le_max_right c₁ 0) fun l ↦
    (hC.1 l.site l.dir).trans (le_max_left _ _)).mono_radius hR).mono ?_
  have h1 := max_lt h₁ h₁'
  have h2 := max_le hc₁.le ht₁
  linarith

/-- **`𝔛_k ⊆ G̃_k`** (QED3.tex 31a47c5 l.8433, "for `𝔛_k` alone take `A₀ = A₁ = 0`"): a
connection of `𝔛_k` with field bound `t₁ ≤ t` lies in the total-connection domain with bound `t`,
for every cube side and enlargement. -/
theorem isLocallyGaugeBounded_of_mem_differenceDomain {R t₁ t₂ t : ℝ}
    {C : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hC : C ∈ differenceDomain n t₁ t₂)
    (ht₁ : 0 ≤ t₁) (ht : t₁ ≤ t) : IsLocallyGaugeBounded n N M R t C := by
  obtain ⟨c₁, hc₁, c₂, -, hC⟩ := hC
  refine ⟨0, C, (zero_add C).symm, fun _ ↦ rfl, fun l ↦ (hC.1 l.site l.dir).trans (by linarith),
    fun _ ↦ ⟨0, fun y _ μ _ ↦ ?_⟩⟩
  simp only [Pi.zero_apply, zero_sub, norm_neg]
  have h0 : gradient (Pi.single · 1) (0 : (ι → ZMod (n * N)) → ℝ) ⟨y, μ⟩ = 0 := by
    simp [gradient, fwdDiff]
  rw [h0, Complex.ofReal_zero, norm_zero, mul_zero]
  linarith
/-- **The complex connection ball lies in `G̃_k`** (QED3.tex 31a47c5 l.8490–8492,
`𝒢_k = {‖A‖_∞ < e_k^{-1+ε}} ⊆ G̃_k`, with `B₀ = 0`): if `n ‖C‖ ≤ t` on every link, then `C` lies
in the total-connection domain with bound `t`, for every cube side and enlargement. -/
theorem isLocallyGaugeBounded_of_forall_norm_le {R t : ℝ}
    {C : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hC : ∀ l, (n : ℝ) * ‖C l‖ ≤ t) :
    IsLocallyGaugeBounded n N M R t C := by
  refine ⟨0, C, (zero_add C).symm, fun _ ↦ rfl, hC, fun _ ↦ ⟨0, fun y _ μ _ ↦ ?_⟩⟩
  simp only [Pi.zero_apply, zero_sub, norm_neg]
  have h0 : gradient (Pi.single · 1) (0 : (ι → ZMod (n * N)) → ℝ) ⟨y, μ⟩ = 0 := by
    simp [gradient, fwdDiff]
  rw [h0, Complex.ofReal_zero, norm_zero, mul_zero]
  exact (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans (hC ⟨y, μ⟩)

/-- **The disc of FBM1 Proposition 6.2 lies in `G̃_k`** (QED3.tex 31a47c5 l.8485–8492): if
`n ‖B‖ ≤ θ` on every link and `C ∈ 𝔛_k` has field bound `t₁`, then `z B + C` lies in the
total-connection domain with every bound `t ≥ |z| θ + t₁`. -/
theorem isLocallyGaugeBounded_smul_add_of_mem_differenceDomain {R θ t₁ t₂ t : ℝ} {z : ℂ}
    {B C : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (hB : ∀ l, (n : ℝ) * ‖B l‖ ≤ θ)
    (hC : C ∈ differenceDomain n t₁ t₂) (ht : ‖z‖ * θ + t₁ ≤ t) :
    IsLocallyGaugeBounded n N M R t (z • B + C) := by
  obtain ⟨c₁, hc₁, c₂, -, hC⟩ := hC
  refine isLocallyGaugeBounded_of_forall_norm_le fun l ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (hB l) (norm_nonneg z)
  have h2 : (n : ℝ) * ‖C l‖ ≤ c₁ := hC.1 l.site l.dir
  have h3 : ‖(z • B + C) l‖ ≤ ‖z‖ * ‖B l‖ + ‖C l‖ := by
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (norm_add_le _ _).trans_eq (by rw [norm_mul])
  linarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- **FBM1's gauge-fixed connection on a polymer** (QED3.tex 31a47c5 l.8460–8484): for
`𝒜 = A₀ + A₁` in the gauge domain (cubes of side `M`, enlargement `R ≥ 1`, bounds `θ₁`, `θ₂ ≥ 0`)
and a set `X` of cubes of side `s = n M` lifting into `∏ [qᵢ, qᵢ + D]` with `D + 2 ≤ K`, a real
potential `χ` has `n ‖𝒜 - ∇χ‖ < 2 (d - 1) M (D + 1) θ₂ + θ₁` on every link based in a cube of
`X`: `A₁` contributes `θ₁`, and `n² |curl A₀| ≤ 2 θ₂`
(`mul_sq_abs_curl_re_le_of_isLocallyRegular`) with the axial gauge of the box of `X`
(`exists_abs_sub_gradient_le_of_cubeIndex`) gives `n |A₀ - ∇χ| ≤ 2 (d - 1) M (D + 1) θ₂` (FBM1 at
`d = 3`: `‖A₀ - dλ‖_W ≤ 2 s_W ‖dA₀‖_W`). -/
theorem exists_norm_sub_gradient_lt_of_mem_gaugeDomain [NeZero n] [NeZero N] (hM : 0 < M)
    {R θ θ₁ θ₂ θ₃ : ℝ} (hR : 1 ≤ R) (hθ₂ : 0 ≤ θ₂) {𝒜 : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h𝒜 : 𝒜 ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃) {s K : ℕ} (hs : s = n * M)
    (hK : s * K = n * N) {X : Set (ι → ZMod K)} {q : ι → ℤ} {D : ℕ} (hDK : D + 2 ≤ K)
    (hX : ∀ x ∈ X, ∃ z : ι → ℤ, (fun i ↦ (z i : ZMod K)) = x ∧
      ∀ i, q i ≤ z i ∧ z i - q i ≤ D) :
    ∃ χ : (ι → ZMod (n * N)) → ℝ, ∀ x, cubeIndex s K x ∈ X → ∀ μ,
      (n : ℝ) * ‖𝒜 ⟨x, μ⟩ - (gradient (Pi.single · 1) χ ⟨x, μ⟩ : ℂ)‖ <
        2 * ((Fintype.card ι : ℝ) - 1) * M * (D + 1) * θ₂ + θ₁ := by
  obtain ⟨t₁, ht₁, t₂, -, t₃, -, u₁, -, u₂, hu₂, u₃, -, B₀, B₁, hB, hre, hB₁, h₀⟩ := h𝒜
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hcurl := mul_sq_abs_curl_re_le_of_isLocallyRegular hM hR hre h₀
  have hδ : ∀ p : LatticePlaquette (ι → ZMod (n * N)) ι,
      |Abelian.curl (Pi.single · 1) (fun l ↦ (B₀ l).re) p| ≤ 2 * θ₂ / (n : ℝ) ^ 2 := fun p ↦ by
    rw [le_div_iff₀ (by positivity), mul_comm]
    linarith [hcurl p]
  obtain ⟨χ, hχ⟩ := exists_abs_sub_gradient_le_of_cubeIndex hK hδ (by positivity) hDK hX
  refine ⟨χ, fun x hx μ ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hχ x hx μ) hn.le
  have h2 : (n : ℝ) * ‖B₁ ⟨x, μ⟩‖ ≤ t₁ := hB₁.1 x (Set.mem_univ _) μ (Set.mem_univ _)
  have h3 : ‖𝒜 ⟨x, μ⟩ - (gradient (Pi.single · 1) χ ⟨x, μ⟩ : ℂ)‖ ≤
      |(B₀ ⟨x, μ⟩).re - gradient (Pi.single · 1) χ ⟨x, μ⟩| + ‖B₁ ⟨x, μ⟩‖ := by
    have hsplit : 𝒜 ⟨x, μ⟩ - (gradient (Pi.single · 1) χ ⟨x, μ⟩ : ℂ) =
        (((B₀ ⟨x, μ⟩).re - gradient (Pi.single · 1) χ ⟨x, μ⟩ : ℝ) : ℂ) + B₁ ⟨x, μ⟩ := by
      rw [hB, Pi.add_apply]
      apply Complex.ext <;> simp [hre]
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans_eq (by rw [Complex.norm_real, Real.norm_eq_abs])
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ⟩
  have h4 : (n : ℝ) * (((Fintype.card ι : ℝ) - 1) * ((s : ℝ) * (D + 1)) *
      (2 * θ₂ / (n : ℝ) ^ 2)) = 2 * ((Fintype.card ι : ℝ) - 1) * M * (D + 1) * θ₂ := by
    rw [hs]
    push_cast
    field_simp
  have h5 := mul_le_mul_of_nonneg_left h3 hn.le
  rw [mul_add] at h5
  linarith

end AbelianGauge.Extraction

namespace AffineSignedPerm

/-- **The large-polymer arithmetic of FBM1 Proposition 6.2** (QED3.tex 31a47c5 l.8452–8454): if
`d > v / 4`, `v = -log e`, and `|a|, |b| ≤ K e^{-(κ+1) d}`, then
`|a - b| ≤ 8 K e^{1/4} e^{-κ d}` (`e^{-d} ≤ e^{1/4}`). -/
theorem norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt {a b : ℂ} {e K κ d : ℝ} (he : 0 < e)
    (hK : 0 ≤ K) (hd : -Real.log e / 4 < d) (ha : ‖a‖ ≤ K * Real.exp (-((κ + 1) * d)))
    (hb : ‖b‖ ≤ K * Real.exp (-((κ + 1) * d))) :
    ‖a - b‖ ≤ 8 * K * e ^ (1 / 4 : ℝ) * Real.exp (-(κ * d)) := by
  have hsplit : Real.exp (-((κ + 1) * d)) = Real.exp (-(κ * d)) * Real.exp (-d) := by
    rw [← Real.exp_add]
    ring_nf
  have hed : Real.exp (-d) ≤ e ^ (1 / 4 : ℝ) := by
    rw [Real.rpow_def_of_pos he]
    exact Real.exp_le_exp.2 (by linarith)
  have he4 : 0 ≤ e ^ (1 / 4 : ℝ) := by positivity
  have hEk : 0 ≤ K * Real.exp (-(κ * d)) := by positivity
  calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
    _ ≤ 2 * (K * Real.exp (-(κ * d))) * Real.exp (-d) := by rw [hsplit] at ha hb; linarith
    _ ≤ 2 * (K * Real.exp (-(κ * d))) * e ^ (1 / 4 : ℝ) := by gcongr
    _ ≤ 8 * K * e ^ (1 / 4 : ℝ) * Real.exp (-(κ * d)) := by nlinarith

/-- **The inclusion arithmetic of FBM1** (QED3.tex 31a47c5 l.8424–8431 under
eq:determinant-gain-conditions): if `v = -log e ≥ 9` and `e^ε ≤ 1/4`, then
`e^{1/4} + e^ε ≤ 3/4 < 1` and `e^{-3/4+ε} + e^{-1+2ε} ≤ e^{-1+ε}`. -/
theorem rpow_add_rpow_le_rpow_of_le_neg_log {e ε : ℝ} (he : 0 < e) (hv : 9 ≤ -Real.log e)
    (heε : e ^ ε ≤ 1 / 4) : e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) ≤ e ^ (-1 + ε) := by
  have h1 : (2 : ℝ) ≤ Real.exp (9 / 4) := by linarith [Real.add_one_le_exp (9 / 4 : ℝ)]
  have hq : e ^ (1 / 4 : ℝ) ≤ 1 / 2 :=
    calc e ^ (1 / 4 : ℝ) = Real.exp (Real.log e * (1 / 4)) := Real.rpow_def_of_pos he _
      _ ≤ Real.exp (-(9 / 4)) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp (9 / 4))⁻¹ := Real.exp_neg _
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
      _ = 1 / 2 := by norm_num
  have e1 : e ^ (-3 / 4 + ε) = e ^ (1 / 4 : ℝ) * e ^ (-1 + ε) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have e2 : e ^ (-1 + 2 * ε) = e ^ ε * e ^ (-1 + ε) := by
    rw [← Real.rpow_add he]
    congr 1
    ring
  have hT := Real.rpow_pos_of_pos he (-1 + ε)
  rw [e1, e2]
  linarith [mul_le_mul_of_nonneg_right hq hT.le, mul_le_mul_of_nonneg_right heε hT.le]

/-- **The disc arithmetic of FBM1 Proposition 6.2** (QED3.tex 31a47c5 l.8485–8489): if
`e^ε ≤ 1/4` and `r < e^{-1/4} / 4`, then
`r · (3/2) e^{-3/4+ε} + e^{-1+2ε} ≤ e^{-1+ε}` (the source's `(1/2 + e^ε) e^{-1+ε} ≤ 3/4 e^{-1+ε}`
on its larger disc `|t| ≤ e^{-1/4} / 3`). -/
theorem mul_add_rpow_le_rpow_of_lt_inv {e ε r : ℝ} (he : 0 < e) (heε : e ^ ε ≤ 1 / 4)
    (hr : r < (4 * e ^ (1 / 4 : ℝ))⁻¹) :
    r * (3 / 2 * e ^ (-3 / 4 + ε)) + e ^ (-1 + 2 * ε) ≤ e ^ (-1 + ε) := by
  have h1 : e ^ (-3 / 4 + ε) = e ^ (1 / 4 : ℝ) * e ^ (-1 + ε) := by
    rw [← Real.rpow_add he]
    ring_nf
  have h2 : e ^ (-1 + 2 * ε) = e ^ ε * e ^ (-1 + ε) := by
    rw [← Real.rpow_add he]
    ring_nf
  have hq : 0 < 4 * e ^ (1 / 4 : ℝ) := by positivity
  have hr' : r * (4 * e ^ (1 / 4 : ℝ)) < 1 := by
    have := mul_lt_mul_of_pos_right hr hq
    rwa [inv_mul_cancel₀ hq.ne'] at this
  have hE : 0 ≤ e ^ (-1 + ε) := Real.rpow_nonneg he.le _
  rw [h1, h2]
  nlinarith [mul_le_mul_of_nonneg_right hr'.le hE, mul_le_mul_of_nonneg_right heε hE]

/-- `256 e < 1` for `v = -log e ≥ 9` (`e^9 ≥ (17/8)^8 > 256`). -/
theorem two_fifty_six_mul_lt_one_of_le_neg_log {e : ℝ} (he : 0 < e) (hv : 9 ≤ -Real.log e) :
    256 * e < 1 := by
  have h1 : e ≤ Real.exp (-9) := by
    rw [← Real.exp_log he]
    exact Real.exp_le_exp.2 (by linarith)
  have h2 : (256 : ℝ) < Real.exp 9 := by
    have h8 : Real.exp 9 = Real.exp (9 / 8) ^ 8 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h8]
    calc (256 : ℝ) < (9 / 8 + 1) ^ 8 := by norm_num
      _ ≤ Real.exp (9 / 8) ^ 8 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 8
  have h3 : Real.exp (-9) * Real.exp 9 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have h4 := mul_lt_mul_of_pos_right h2 (Real.exp_pos (-9))
  nlinarith

section Locality

open ZMod Complex LatticeGauge LatticeGauge.Abelian
open scoped Kronecker

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 6.1, locality with local gauge invariance of `Ẽ_{k₀}(Z, ·)` at FBM1's
objects** (QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8288–8289: `Ẽ(X, A)` depends only
on the bonds meeting `X` and is gauge invariant; used at l.8488–8489): on the torus
`(ℤ/L^{k₀} L N')^{n+1}`, if `A' = A - dλ` for a real `λ` on a set `near` of links containing those
based in the `L`-blocks of the coarse torus meeting the enlarged cube `W_k` of a corner `k` with
`X'_k ⊆ Z`, FBM1's local determinant term with the transported coarse mean `P_L(·)` takes the same
value at `A'` and at `A`. Proof: at depth `k₀ + 1` with the untransported mean `Π`
(`localDeterminantC_succ_torusLift_eq`) the coarse projection does not move with the connection,
and `localDeterminantC_gauge_of_near` applies (sup range of the penalty pieces:
`torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero`). -/
theorem localDeterminantC_coarseTransportMap_gauge_of_near {L N' k₀ : ℕ} [NeZero L]
    [NeZero N'] (hL : Odd L) {sc K : ℕ} [NeZero K] (hNK : sc * K = L ^ k₀ * (L * N'))
    (hdvd : L * L ^ k₀ ∣ sc) (hodd : Odd (sc / (L * L ^ k₀)))
    (hN3 : 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N')) (hsc : 4 * (L * L ^ k₀) < sc) (M : ℝ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (near : Set (CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1))
    (hnear : ∀ k, X' k ⊆ Z → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) → linkEquiv (x, μ) ∈ near)
    (lam : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l ∈ near, A' l = A l - ((lam ((linkEquiv.symm l).1 +
      torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
        lam (linkEquiv.symm l).1 : ℝ) : ℂ)) :
    localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L
        (L ^ k₀) M sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A'))
        X' Z A' =
      localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L
        (L ^ k₀) M sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
        X' Z A := by
  have hsurj : Function.Surjective (torusCoarse (ι := Fin (n + 1)) (L ^ k₀) (L * N')) :=
    fun y ↦ by
      have hpos : 0 < #{x : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')) |
          torusCoarse (L ^ k₀) (L * N') x = y} := by
        rw [card_filter_torusCoarse_eq]
        exact pow_pos (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _) _
      obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
      exact ⟨x, (Finset.mem_filter.1 hx).2⟩
  have hN : ∀ e, #{v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k₀) (L * N') v.1 = e} =
        (L ^ k₀) ^ Fintype.card (Fin (n + 1)) * Fintype.card (SignedPerm (Fin (n + 1))) :=
    fun e ↦ by
      rw [← card_filter_torusCoarse_eq (ι := Fin (n + 1)) (L := L ^ k₀) (N' := L * N') e]
      exact card_filter_fst_eq_mul (C := SignedPerm (Fin (n + 1)))
        fun x : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')) ↦ torusCoarse (L ^ k₀) (L * N') x = e
  have hβt := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) (L ^ k₀) L N'
  have hβ₁t := isTorusBlocks_torusCoarse (ι := Fin (n + 1)) (L ^ k₀) (L * N')
  have hp : ∀ μ : Fin (n + 1), torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    fun μ ↦ torusCast_single _ μ
  have hctr : ∀ x x' : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')),
      torusCoarse (L ^ k₀) (L * N') x = torusCoarse (L ^ k₀) (L * N') x' →
      blockIndex (L ^ (k₀ + 1)) (torusLift x) = blockIndex (L ^ (k₀ + 1)) (torusLift x') :=
    fun x x' h ↦ by rw [blockIndex_pow_succ_torusLift, blockIndex_pow_succ_torusLift, h]
  rw [← localDeterminantC_succ_torusLift_eq γ w ρ k₀ (torusCast _) (L ^ k₀) M sc Γ b bL q X' Z A',
    ← localDeterminantC_succ_torusLift_eq γ w ρ k₀ (torusCast _) (L ^ k₀) M sc Γ b bL q X' Z A]
  refine localDeterminantC_gauge_of_near γ w ρ hp hsurj hNK hdvd hodd hN3 hsc M Γ b bL q (k₀ + 1)
    (torusCast_torusLift _) hL (β := fun x ↦ torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x))
    (fun z x h ↦ by
      rw [torusCoarse_torusCoarse_torusCast, h, ← torusCoarse_torusCoarse_torusCast,
        torusCast_torusLift])
    hctr (fun e e' h ↦ ?_) (fun e e' h x x' hx hx' ↦ ?_) (fun ψ a x e hne ↦ ?_) X' Z near hnear
    lam hA
  · by_contra h'
    exact h (by rw [kronecker_apply, one_apply_ne h', zero_mul])
  · rw [blockMean_one] at h
    exact eq_of_blockMeanUnits_apply_ne_zero
      (ctr := fun x ↦ blockIndex (L ^ (k₀ + 1)) (torusLift x)) (fun x x' h ↦ by
        rw [blockIndex_pow_succ_torusLift, blockIndex_pow_succ_torusLift, h]) h x x' hx hx'
  · rw [blockMean_one] at hne
    exact torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp
      (fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * L ^ k₀))) hp x)
      (fun _ _ h ↦ hβt.nest hβ₁t h) Γ (torusCoarse L N')
      (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _ hN _ ψ) ψ a x e hne

/-- **FBM1 Proposition 6.1, locality with local gauge invariance of `E^d_{k₀}(Z, ·)` at FBM1's
objects** (QED3.tex 31a47c5 l.8288–8289): the symmetrized term takes the same value at `A'` and
`A` when `A' = A - dλ` on `near`; the four arguments `A`, `-A`, `Ā`, `-Ā` move by the local real
gauges `λ`, `-λ`, `λ`, `-λ` (`localDeterminantC_coarseTransportMap_gauge_of_near`). -/
theorem symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near {L N' k₀ : ℕ}
    [NeZero L] [NeZero N'] (hL : Odd L) {sc K : ℕ} [NeZero K]
    (hNK : sc * K = L ^ k₀ * (L * N')) (hdvd : L * L ^ k₀ ∣ sc) (hodd : Odd (sc / (L * L ^ k₀)))
    (hN3 : 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N')) (hsc : 4 * (L * L ^ k₀) < sc) (M : ℝ)
    (Γ : Matrix s s ℂ) (b bL q : ℝ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (near : Set (CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1))
    (hnear : ∀ k, X' k ⊆ Z → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) → linkEquiv (x, μ) ∈ near)
    (lam : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l ∈ near, A' l = A l - ((lam ((linkEquiv.symm l).1 +
      torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
        lam (linkEquiv.symm l).1 : ℝ) : ℂ)) :
    symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
        (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) M sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
        X' Z B) A' =
      symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
        (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) M sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N')
          (expPhaseC q (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
        X' Z B) A := by
  have hD := fun (lam' : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → ℝ)
      (a a' : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ)
      (h : ∀ l ∈ near, a' l = a l - ((lam' ((linkEquiv.symm l).1 +
        torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
          lam' (linkEquiv.symm l).1 : ℝ) : ℂ)) ↦
    localDeterminantC_coarseTransportMap_gauge_of_near γ w ρ hL hNK hdvd hodd hN3 hsc M Γ b bL q
      X' Z near hnear lam' h
  have hs : ∀ l ∈ near, (star A') l = (star A) l - ((lam ((linkEquiv.symm l).1 +
      torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
        lam (linkEquiv.symm l).1 : ℝ) : ℂ) := fun l hl ↦ by
    rw [Pi.star_apply, Pi.star_apply, hA l hl, star_sub, Complex.star_def, Complex.conj_ofReal]
  simp only [symmetrizedTerm]
  rw [hD lam A A' hA, hD (-lam) (-A) (-A') (fun l hl ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hA l hl, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring),
    hD lam (star A) (star A') hs, hD (-lam) (-star A) (-star A') (fun l hl ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hs l hl, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring)]

end Locality

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

open ZMod Complex SimpleGraph AbelianGauge.Extraction
open scoped Kronecker

/-- **The large-polymer case of FBM1 Proposition 6.2** (QED3.tex 31a47c5
`prop:determinant-small-field-gain` l.8444–8454, the case `d_M(X) > v_k / 4`): for FBM1's
four-component spinors, odd `L ≥ 5` and the constants of
`exists_chargeCeiling_norm_localDeterminantC_le_printed`, if `v = -log e ≥ 9` and `e^ε ≤ 1/4`
(two of eq:determinant-gain-conditions), then for `𝒜 ∈ R̃_k` (`gaugeDomain`, `R = L M`, bounds
`e^{-3/4+iε}`, any Hölder exponent `θ`), `𝒞 ∈ 𝔛_k` (`differenceDomain`, bounds `e^{-1+2ε}`,
`e^{-1+3ε}`) and face-connected `X` with `d_M(X) > v / 4`,
`|E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}` with the printed `C_d`. Proof:
`𝒜 + 𝒞, 𝒞 ∈ G̃_k` (`isLocallyGaugeBounded_add_of_mem_gaugeDomain`,
`isLocallyGaugeBounded_of_mem_differenceDomain`, `rpow_add_rpow_le_rpow_of_le_neg_log`), the
printed bound at both connections and `norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt`. -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_lt_size
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁)
    (hbL : 0 < bL)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
      (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ k₀) (L * N') (sc / L ^ k₀)
        ((L * (sc / L ^ k₀) : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ k₀)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      -Real.log e / 4 < AbelianGauge.Polymer.size K X →
      ‖symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) (𝒜 + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨_γd, -, C, hC, M₀, H⟩ := exists_chargeCeiling_norm_localDeterminantC_le_printed γ w ρ hs
    hγ hγγ hw
    hρ hw0 L hL hb₀ hb₀₁ hbL hε
  refine ⟨C, hC, M₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ (κ + 2) le_rfl
  refine ⟨ē₀, hē₀, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e
    he he₀
    hv heε θ 𝒜 𝒞 h𝒜 h𝒞 X hX hd ↦ ?_⟩
  have hb : 0 < b := hb₀.trans_le hb₀b
  have hθ := rpow_add_rpow_le_rpow_of_le_neg_log he hv heε
  have ht₁ : 0 ≤ e ^ (-1 + 2 * ε) := Real.rpow_nonneg he.le _
  have hR : ((5 * (sc / L ^ k₀) : ℕ) : ℝ) ≤ ((L * (sc / L ^ k₀) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hL5
  have hG₁ := isLocallyGaugeBounded_add_of_mem_gaugeDomain h𝒜 h𝒞 hR ht₁ hθ
  have hG₀ := isLocallyGaugeBounded_of_mem_differenceDomain (N := L * N') (M := sc / L ^ k₀)
    (R := ((5 * (sc / L ^ k₀) : ℕ) : ℝ)) h𝒞 ht₁
    (by linarith [Real.rpow_nonneg he.le (-3 / 4 + ε)])
  have h₁ := (H b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ (𝒜 + 𝒞)
    hG₁ X
    hX).2.1
  have h₀ := (H b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ 𝒞 hG₀ X
    hX).2.1
  have hmx : 0 ≤ max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) := le_max_of_le_left (by positivity)
  have hK : 0 ≤ 16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
      max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
        (2 + 58 * Real.exp 1 + b * Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 := by positivity
  exact (norm_sub_le_eight_mul_rpow_quarter_mul_exp_of_lt he hK hd h₁ h₀).trans_eq (by ring)

/-- **The disc step of FBM1 Proposition 6.2** (QED3.tex 31a47c5
`prop:determinant-small-field-gain`, l.8483–8502, after the gauge change of the case
`d_M(X) ≤ v_k / 4`): for FBM1's four-component spinors, odd `L` and the constants of
`exists_chargeCeiling_norm_localDeterminantC_le_printed`, if `v = -log e ≥ 9` and `e^ε ≤ 1/4`
(two of eq:determinant-gain-conditions), then for every connection `ℬ` with mesh-normalized
supremum `L^{k₀} ‖ℬ‖_∞ ≤ (3/2) e^{-3/4+ε}` (FBM1's `B = A₀ - dλ + A₁`, l.8483–8484),
`𝒞 ∈ 𝔛_k` (`differenceDomain`, bounds `e^{-1+2ε}`, `e^{-1+3ε}`) and face-connected `X`,
`|E^d(X, ℬ + 𝒞) - E^d(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-(κ+1) d_M(X)}` with the printed `C_d` (the
stronger decay retained, l.8501–8502). Proof: for `|t| < e^{-1/4} / 4`, `t ℬ + 𝒞 ∈ G̃_k`
(`isLocallyGaugeBounded_smul_add_of_mem_differenceDomain`, `mul_add_rpow_le_rpow_of_lt_inv`), so
`f(t) = E^d(X, t ℬ + 𝒞)` is holomorphic and bounded by the printed bound there, and the Cauchy step
`norm_sub_le_eight_mul_rpow_quarter`. The identification `E^d(X, 𝒜 + 𝒞) = E^d(X, B + 𝒞)` is
`symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near`, and FBM1's `B` with its bound
is `exists_norm_sub_gradient_lt_of_mem_gaugeDomain`
(`exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_size_le`). -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_norm_le
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      ∀ ℬ 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      (∀ l, ((L ^ k₀ : ℕ) : ℝ) * ‖ℬ l‖ ≤ 3 / 2 * e ^ (-3 / 4 + ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ k₀)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      ‖symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) (ℬ + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨_γd, -, C, hC, M₀, H⟩ := exists_chargeCeiling_norm_localDeterminantC_le_printed γ w ρ hs
    hγ hγγ hw
    hρ hw0 L hL hb₀ hb₀₁ hbL hε
  refine ⟨C, hC, M₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ (κ + 2) le_rfl
  refine ⟨ē₀, hē₀, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e
    he he₀
    hv heε ℬ 𝒞 hℬ h𝒞 X hX ↦ ?_⟩
  have hG : ∀ t ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹,
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
        (e ^ (-1 + ε)) (fun l ↦ (t • ℬ + 𝒞) (LatticeLink.equivCubicalCell l)) := fun t ht ↦
    isLocallyGaugeBounded_smul_add_of_mem_differenceDomain (fun l ↦ hℬ _) h𝒞
      (mul_add_rpow_le_rpow_of_lt_inv he heε (by rwa [mem_ball_zero_iff] at ht))
  have hH := fun t (ht : t ∈ Metric.ball (0 : ℂ) (4 * e ^ (1 / 4 : ℝ))⁻¹) ↦
    H b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ (t • ℬ + 𝒞) (hG t
      ht) X hX
  have key := norm_sub_le_eight_mul_rpow_quarter he (two_fifty_six_mul_lt_one_of_le_neg_log he hv)
    (f := fun t : ℂ ↦ symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ
      (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
      (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
      (blockMeanUnits (torusCoarse L N') (expPhaseC e
        (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
      (fun k ↦ cubeNeighbours k) X B) (t • ℬ + 𝒞))
    (fun t ht ↦ ((hH t ht).2.2.2.1.comp (f := fun u : ℂ ↦ u • ℬ + 𝒞) (x := t)
      ((analyticAt_id.smul analyticAt_const).add analyticAt_const)).differentiableAt
        |>.differentiableWithinAt) (fun t ht ↦ (hH t ht).2.1)
  beta_reduce at key
  rw [one_smul, zero_smul ℂ ℬ, zero_add 𝒞] at key
  exact key.trans_eq (by ring)

/-- **The gauge-fixed arithmetic of FBM1 Proposition 6.2** (QED3.tex 31a47c5 l.8478–8484 under
eq:determinant-gain-conditions): if `8 M (v/4 + 4) e^ε ≤ 1` and `d ≤ v/4 + 4`, then
`2 (3 - 1) M d e^{-3/4+2ε} + e^{-3/4+ε} ≤ (3/2) e^{-3/4+ε}`. -/
theorem mul_rpow_add_rpow_le_of_mul_le_one {e ε M d v : ℝ} (he : 0 < e) (hM : 0 ≤ M)
    (hd : d ≤ v / 4 + 4) (hgain : 8 * M * (v / 4 + 4) * e ^ ε ≤ 1) :
    2 * ((3 : ℝ) - 1) * M * d * e ^ (-3 / 4 + 2 * ε) + e ^ (-3 / 4 + ε) ≤
      3 / 2 * e ^ (-3 / 4 + ε) := by
  have h1 : e ^ (-3 / 4 + 2 * ε) = e ^ ε * e ^ (-3 / 4 + ε) := by
    rw [← Real.rpow_add he]
    ring_nf
  have hP := Real.rpow_pos_of_pos he (-3 / 4 + ε)
  have hQ := Real.rpow_pos_of_pos he ε
  have h2 : M * d * e ^ ε ≤ M * (v / 4 + 4) * e ^ ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hM) hQ.le
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_right h2 hP.le, mul_le_mul_of_nonneg_right hgain hP.le]

/-- **The small-polymer case of FBM1 Proposition 6.2** (QED3.tex 31a47c5
`prop:determinant-small-field-gain`, l.8455–8502, the case `d_M(X) ≤ v_k / 4`): for FBM1's
four-component spinors, odd `L` and the constants of
`exists_chargeCeiling_norm_localDeterminantC_le_printed`, under eq:determinant-gain-conditions
(`v = -log e ≥ 9`, `e^ε ≤ 1/4`, `8 M (v/4 + 4) e^ε ≤ 1`, `ℓ = L N' ≥ M v²`), for `𝒜 ∈ R̃_k`,
`𝒞 ∈ 𝔛_k` and face-connected `X` with `d_M(X) ≤ v / 4`,
`|E^d(X, 𝒜 + 𝒞) - E^d(X, 𝒞)| ≤ 8 C_d M³ e^{1/4} e^{-(κ+1) d_M(X)}` with the printed `C_d` (the
stronger decay retained, l.8501–8502). Proof: the cubes of `X` lift into a box of
`⌈d_M(X)⌉ + 2 ≤ K` cubes per side (`EuclideanSpace.exists_corner_of_torusFreeTreeLength_le`);
in its axial gauge `χ`, `ℬ = 𝒜 - dχ` on the links based in the cubes of `X` and `0` elsewhere has
`L^{k₀} ‖ℬ‖_∞ ≤ (3/2) e^{-3/4+ε}` (`exists_norm_sub_gradient_lt_of_mem_gaugeDomain`,
`mul_rpow_add_rpow_le_of_mul_le_one`); locality with local gauge invariance
(`symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near`, the `L`-blocks lie in the
cubes: `cubeIndex_eq_of_block_eq`) gives `E^d(X, 𝒜 + 𝒞) = E^d(X, ℬ + 𝒞)`, and the disc step
`exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_norm_le`. -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_size_le
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
      ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
      (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ k₀) (L * N') (sc / L ^ k₀)
        ((L * (sc / L ^ k₀) : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ k₀)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      AbelianGauge.Polymer.size K X ≤ -Real.log e / 4 →
      ‖symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) (𝒜 + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨C, hC, M₀, H⟩ := exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_norm_le γ w ρ
    hs
    hγ hγγ hw hρ hw0 L hL hb₀ hb₀₁ hbL hε
  refine ⟨C, hC, M₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e
    he he₀
    hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX hd ↦ ?_⟩
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hLk : 0 < L ^ k₀ := pow_pos hL0 k₀
  have hsc' : sc = L ^ k₀ * (sc / L ^ k₀) :=
    (Nat.mul_div_cancel' ((Dvd.intro_left L rfl).trans hdvd)).symm
  have hMpos : 0 < sc / L ^ k₀ := Nat.div_pos (by nlinarith) hLk
  have hMK : (sc / L ^ k₀) * K = L * N' := by
    refine Nat.eq_of_mul_eq_mul_left hLk ?_
    rw [← mul_assoc, ← hsc', hNK]
  have hMK' : ((sc / L ^ k₀ : ℕ) : ℝ) * K = ((L * N' : ℕ) : ℝ) := by exact_mod_cast hMK
  have hMr : (0 : ℝ) < ((sc / L ^ k₀ : ℕ) : ℝ) := by exact_mod_cast hMpos
  have hvK : (-Real.log e) ^ 2 ≤ K := le_of_mul_le_mul_left (hℓ.trans_eq hMK'.symm) hMr
  have hD := Nat.ceil_lt_add_one (AbelianGauge.Polymer.size_nonneg X)
  have hDK : ⌈AbelianGauge.Polymer.size K X⌉₊ + 1 + 2 ≤ K := by
    have : ((⌈AbelianGauge.Polymer.size K X⌉₊ + 1 + 2 : ℕ) : ℝ) ≤ K := by
      push_cast
      nlinarith
    exact_mod_cast this
  obtain ⟨q, hq⟩ := EuclideanSpace.exists_corner_of_torusFreeTreeLength_le
    (torusFreeTreeLength_le_ofReal_of_size_le hX (Nat.le_ceil _))
  have hR : (1 : ℝ) ≤ ((L * (sc / L ^ k₀) : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (NeZero.ne L) hMpos.ne')
  obtain ⟨χ, hχ⟩ := exists_norm_sub_gradient_lt_of_mem_gaugeDomain hMpos hR
    (Real.rpow_nonneg he.le _) h𝒜 hsc' hNK hDK (X := (X : Set (Fin 3 → ZMod K)))
    fun x hx ↦ (hq x hx).imp fun z hz ↦ ⟨hz.1, fun i ↦ ⟨(hz.2 i).1, by
      push_cast
      exact (hz.2 i).2⟩⟩
  have hb3 : 2 * ((Fintype.card (Fin 3) : ℝ) - 1) * ((sc / L ^ k₀ : ℕ) : ℝ) *
      (((⌈AbelianGauge.Polymer.size K X⌉₊ + 1 : ℕ) : ℝ) + 1) * e ^ (-3 / 4 + 2 * ε) +
        e ^ (-3 / 4 + ε) ≤ 3 / 2 * e ^ (-3 / 4 + ε) := by
    rw [Fintype.card_fin]
    push_cast
    exact mul_rpow_add_rpow_le_of_mul_le_one he hMr.le (by linarith) hgain
  obtain ⟨ℬ, hℬdef⟩ : ∃ ℬ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      ℬ = fun l ↦ if cubeIndex sc K (linkEquiv.symm l).1 ∈ X then 𝒜 l -
        ((χ ((linkEquiv.symm l).1 + torusCast (L ^ k₀ * (L * N'))
          (Pi.single (linkEquiv.symm l).2 1)) - χ (linkEquiv.symm l).1 : ℝ) : ℂ) else 0 :=
    ⟨_, rfl⟩
  have hℬ : ∀ l, ((L ^ k₀ : ℕ) : ℝ) * ‖ℬ l‖ ≤ 3 / 2 * e ^ (-3 / 4 + ε) := fun l ↦ by
    obtain ⟨⟨x, μ⟩, rfl⟩ := linkEquiv.surjective l
    rw [hℬdef]
    dsimp only
    rw [Equiv.symm_apply_apply]
    split_ifs with hx
    · rw [torusCast_single]
      exact (hχ x hx μ).le.trans hb3
    · rw [norm_zero, mul_zero]
      positivity
  have hβt := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ k₀) L N'
  have hnear : ∀ k, cubeNeighbours k ⊆ X → ∀ x μ,
      (∃ x', torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x') =
        torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
      linkEquiv (x, μ) ∈ {l : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 |
        cubeIndex sc K (linkEquiv.symm l).1 ∈ X} := by
    rintro k hk x μ ⟨x', hb, hx'⟩
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply, ← cubeIndex_eq_of_block_eq hdvd hβt hb]
    exact hk hx'
  have hA : ∀ l ∈ {l : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 |
      cubeIndex sc K (linkEquiv.symm l).1 ∈ X}, (ℬ + 𝒞) l = (𝒜 + 𝒞) l -
        ((χ ((linkEquiv.symm l).1 + torusCast (L ^ k₀ * (L * N'))
          (Pi.single (linkEquiv.symm l).2 1)) - χ (linkEquiv.symm l).1 : ℝ) : ℂ) := fun l hl ↦ by
    rw [Pi.add_apply, Pi.add_apply, hℬdef]
    dsimp only
    split_ifs with h
    · ring
    · exact absurd hl h
  rw [← symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near γ w ρ hL hNK hdvd
    hodd hN3 hsc (m + ρ / 2 * ∑ i, w i) Γ b bL e (fun k ↦ cubeNeighbours k) X _ hnear χ hA]
  exact H b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM e he he₀ hv heε ℬ 𝒞 hℬ
    h𝒞 X hX

/-- **Input of `exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_forall_level`, hence of the
corrected finals**: the reduction of FBM1 Proposition 6.2 (carrier `C_w`, periodic boundary) — NOT
the source statement: the small-field gain of the determinant terms (QED3.tex 31a47c5
`prop:determinant-small-field-gain`, eq:determinant-small-field-gain, l.8444–8502): for FBM1's
four-component spinors, odd `L ≥ 5` and the constants of
`exists_chargeCeiling_norm_localDeterminantC_le_printed`, under eq:determinant-gain-conditions
(`v_k = -log e_k ≥ 9`, `e_k^ε ≤ 1/4`, `8 M (v_k/4 + 4) e_k^ε ≤ 1`, `ℓ = L N' ≥ M v_k²`), for
`𝒜 ∈ R̃_k` (`gaugeDomain`, `R = L M`, bounds `e^{-3/4+iε}`, any Hölder exponent `θ`),
`𝒞 ∈ 𝔛_k` (`differenceDomain`, bounds `e^{-1+2ε}`, `e^{-1+3ε}`) and `X ∈ 𝒫_k` (face-connected),
`|E^d_k(X, 𝒜 + 𝒞) - E^d_k(X, 𝒞)| ≤ 8 C_d M³ e_k^{1/4} e^{-κ d_M(X)}` with the printed
`C_d = 16 c_X C_w max{π/2 b e(1+2e), 2+58e+be}`. Proof: by cases on `d_M(X) ≶ v_k / 4`
(`exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_lt_size`,
`exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_size_le`), with the larger constant. -/
theorem exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le
    (hs : Fintype.card s = 4) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁)
    (hbL : 0 < bL)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
      8 * ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
      ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
      ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
      (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) ∈ gaugeDomain (L ^ k₀) (L * N') (sc / L ^ k₀)
        ((L * (sc / L ^ k₀) : ℕ) : ℝ) θ (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) →
      (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ k₀)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      ‖symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) (𝒜 + 𝒞) -
        symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) 𝒞‖ ≤
        8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X)) := by
  obtain ⟨C₁, hC₁, M₁, H₁⟩ := exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_lt_size γ w
    ρ
    hs hγ hγγ hw hρ hw0 L hL hL5 hb₀ hb₀₁ hbL hε
  obtain ⟨C₂, hC₂, M₂, H₂⟩ := exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le_of_size_le γ w
    ρ
    hs hγ hγγ hw hρ hw0 L hL hb₀ hb₀₁ hbL hε
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), max M₁ M₂, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₁, hē₁, H₁⟩ := H₁ κ hκ
  obtain ⟨ē₂, hē₂, H₂⟩ := H₂ κ hκ
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _
    hNK hdvd
    hodd hN3 hsc hM e he he₀ hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX ↦ ?_⟩
  have hb : 0 < b := hb₀.trans_le hb₀b
  have hP : 0 ≤ max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) := le_max_of_le_left (by positivity)
  have hmono : ∀ {C Y Y' : ℝ}, 0 ≤ C → C ≤ max C₁ C₂ → 0 ≤ Y → Y ≤ Y' →
      8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
        max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + b * Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
        e ^ (1 / 4 : ℝ) * Y ≤
      8 * (16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * max C₁ C₂) *
        max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + b * Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
        e ^ (1 / 4 : ℝ) * Y' := fun hC hCC hY hYY ↦ by
    have hC' := hC.trans hCC
    gcongr
  have hd0 := AbelianGauge.Polymer.size_nonneg X
  by_cases hd : -Real.log e / 4 < AbelianGauge.Polymer.size K X
  · exact (H₁ b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      (mul_exp_le_of_max_mul_exp_le_left hM) e he
      (he₀.trans (min_le_left _ _)) hv heε θ 𝒜 𝒞 h𝒜 h𝒞 X hX hd).trans
      (hmono hC₁ (le_max_left _ _) (Real.exp_pos _).le le_rfl)
  · exact (H₂ b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc
      (mul_exp_le_of_max_mul_exp_le_right hM) e he
      (he₀.trans (min_le_right _ _)) hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 X hX
      (not_lt.1 hd)).trans
      (hmono hC₂ (le_max_right _ _) (Real.exp_pos _).le (Real.exp_le_exp.2 (by nlinarith)))

end AffineSignedPerm
